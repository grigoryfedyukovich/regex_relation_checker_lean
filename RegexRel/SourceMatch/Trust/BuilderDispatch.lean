module

public import RegexRel.SourceMatch.Trust.Compiler

/-! A parametric call stack for Builder::build. The repeat box passes
both MIR assertions and a typed read before the callee receives copied
bounds. The instantiation uses decoded blocks for all four handlers. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BuilderDispatch

open RustAstAdapter (Expr)
open RustNfaArena
open RustNfaBuilderLists (Builder)
open RustNfaBuilderAtoms (literalLabel)
open SourceMatch.Artifact (rows)

set_option maxRecDepth 9000

structure Memory where
  alignment : Nat
  ptr : Arena → Expr → Nat
  readable : Arena → Nat → Expr → Bool

def Memory.Valid (m : Memory) : Prop :=
  0 < m.alignment ∧ m.alignment ≤ 2^64 ∧ ∀ a e,
    m.ptr a e < 2^64 ∧ m.ptr a e &&& (m.alignment - 1) = 0 ∧
    m.ptr a e ≠ 0 ∧ m.readable a (m.ptr a e) e = true

structure Targets where
  aligned : Nat
  nonnull : Nat
  finish : Nat
  deriving DecidableEq

def expected : Targets := ⟨39,40,38⟩

def jump (body : List String) (pc : Nat) (edge : String) : Option Nat := do
  let text ← Compiler.blockAt body pc
  let [_,tail] := text.splitOn (" -> [" ++ edge ++ ": bb") | none
  let [number,""] := tail.splitOn ", unwind unreachable];\n" | none
  number.toNat?

structure Image (mir : String) where
  program : Compiler.Program
  checked : Compiler.decode mir = some program
  edges : Targets
  accepted : edges = expected

def load (mir : String) : Option (Image mir) := do
  match h : Compiler.decode mir with
  | none => none
  | some program =>
    let body ← Compiler.buildSites.capture (rows mir)
    let edges : Targets := ⟨← jump body 2 "success",← jump body 39 "success",← jump body 40 "return"⟩
    if ok : edges = expected then return ⟨program,h,edges,ok⟩ else none

/-- Blocks 2, 39 and 40. A failed native assertion is outside the
normal-return simulation. A valid address alone cannot justify reading
an unrelated body. -/
def borrow (edges : Targets) (mem : Memory) (a : Arena) (body : Expr)
    (lo : Nat) (hi : Option Nat) : Option (Expr × Nat × Option Nat) := do
  let raw := mem.ptr a body
  guard (0 < mem.alignment && mem.alignment ≤ 2^64 && raw < 2^64)
  let mask := mem.alignment - 1
  let offset := raw &&& mask
  guard (offset == 0 && edges.aligned == 39)
  let isNull := raw == 0
  guard (!(isNull && true) && edges.nonnull == 40)
  guard (mem.readable a raw body)
  return (body,lo,hi)

theorem borrow_exact {m : Memory} (h : m.Valid) (a : Arena) (body : Expr)
    (lo : Nat) (hi : Option Nat) : borrow expected m a body lo hi = some (body,lo,hi) := by
  obtain ⟨pos,width,valid⟩ := h
  obtain ⟨bounded,aligned,nonnull,readable⟩ := valid a body
  simp only [Nat.reducePow] at width bounded
  simp [borrow,expected,pos,width,bounded,aligned,nonnull,readable,guard]

theorem borrow_safe {m : Memory} {a : Arena} {body : Expr} {lo : Nat} {hi : Option Nat}
    {out : Expr × Nat × Option Nat} {t : Targets} (h : borrow t m a body lo hi = some out) :
    m.ptr a body ≠ 0 ∧ m.ptr a body &&& (m.alignment - 1) = 0 ∧
    m.readable a (m.ptr a body) body = true ∧ out = (body,lo,hi) := by
  simp [borrow,guard,Option.bind_eq_some_iff] at h
  grind

structure Handlers where
  leaf : Resources → Arena → Expr → Option Nfa
  concat : Builder → Resources → Arena → List Expr → Option Nfa
  alt : Builder → Resources → Arena → List Expr → Option Nfa
  copies : Builder → Resources → Arena → Expr → Nat → Option Nat → Option Nfa

structure Refines (ops : Handlers) : Prop where
  epsilon : ∀ rs a loc, ops.leaf rs a (.empty loc) = Compiler.atom Compiler.canonical rs a .epsilon
  start : ∀ rs a loc, ops.leaf rs a (.anchorStart loc) = Compiler.atom Compiler.canonical rs a .epsilon
  stop : ∀ rs a loc, ops.leaf rs a (.anchorEnd loc) = Compiler.atom Compiler.canonical rs a .epsilon
  literal : ∀ rs a c loc, ops.leaf rs a (.literal c loc) =
    Compiler.atom Compiler.canonical rs a (.label (literalLabel c))
  charset : ∀ rs a set loc, ops.leaf rs a (.charSet set loc) =
    Compiler.atom Compiler.canonical rs a (.label set)
  concat : ∀ b rs a cs, ops.concat b rs a cs = Compiler.concat Compiler.canonical b rs a cs
  alt : ∀ b rs a cs, ops.alt b rs a cs = Compiler.alt Compiler.canonical b rs a cs
  copies : ∀ b rs a e lo hi, ops.copies b rs a e lo hi = Compiler.repeatExpr Compiler.canonical b rs a e lo hi

variable {mir : String}

def step (im : Image mir) (m : Memory) (ops : Handlers) (child : Builder)
    (rs : Resources) (a : Arena) (e : Expr) : Option Nfa :=
  match im.program.dispatch.select (Compiler.exprTag e), e with
  | 7, .empty _ | 7, .anchorStart _ | 7, .anchorEnd _ | 6, .literal .. | 5, .charSet .. =>
    ops.leaf rs a e
  | 4, .concat cs _ => ops.concat child rs a cs
  | 3, .alt cs _ => ops.alt child rs a cs
  | 2, .repeat body lo hi _ => do
    let (arg,min,max) ← borrow im.edges m a body lo hi
    let ret ← ops.copies child rs a arg min max
    guard (im.edges.finish == 38)
    return ret
  | _, _ => none

theorem step_exact (im : Image mir) {m : Memory} (ok : m.Valid) {ops : Handlers}
    (refines : Refines ops) (child : Builder) (rs : Resources) (a : Arena) (e : Expr) :
    step im m ops child rs a e = Compiler.buildNode Compiler.canonical child rs a e := by
  unfold step
  rw [Compiler.decoded_canonical im.checked,im.accepted]
  cases e
  · exact refines.epsilon _ _ _
  · exact refines.literal _ _ _ _
  · exact refines.charset _ _ _ _
  · exact refines.concat _ _ _ _
  · exact refines.alt _ _ _ _
  · rename_i body lo hi _
    change (do
      let (arg,min,max) ← borrow expected m a body lo hi
      let ret ← ops.copies child rs a arg min max
      guard (expected.finish == 38)
      return ret) = Compiler.repeatExpr Compiler.canonical child rs a body lo hi
    rw [borrow_exact ok]
    simp [refines.copies,expected,guard]
  · exact refines.start _ _ _
  · exact refines.stop _ _ _

def build (im : Image mir) (m : Memory) (ops : Handlers) : Nat → Builder
  | 0, _, _, _ => none
  | fuel+1, rs, a, e =>
    if (RustNfaCompile.plan rs.wordMax e).admitted = true ∧
        (RustNfaCompile.plan rs.wordMax e).depth ≤ fuel+1 ∧
        checkArena rs a = true ∧ RustNfaCompile.BuildEnvelope rs a e then
      step im m ops (build im m ops fuel) rs a e
    else none

theorem recursive (im : Image mir) {m : Memory} (ok : m.Valid) {ops : Handlers}
    (refines : Refines ops) (fuel : Nat) :
    build im m ops fuel = Compiler.build im.program fuel := by
  induction fuel with
  | zero => funext rs a e; rfl
  | succ n ih =>
    funext rs a e
    rw [build,Compiler.build,ih,step_exact im ok refines]
    rw [Compiler.decoded_canonical im.checked]

def fromExpr (im : Image mir) (m : Memory) (ops : Handlers) (rs : Resources) (e : Expr) :
    Option Nfa := do
  let fragment ← build im m ops (RustNfaCompile.plan rs.wordMax e).depth rs [] e
  let states := fragment.states
  let first := im.program.entryField.pick fragment.start fragment.accept
  let last := im.program.exitField.pick fragment.start fragment.accept
  return ⟨states,first,last⟩

theorem exact_graph (im : Image mir) {m : Memory} (ok : m.Valid) {ops : Handlers}
    (refines : Refines ops) (rs : Resources) (e : Expr) :
    fromExpr im m ops rs e = RustNfaCompile.fromExpr rs e := by
  rw [← Compiler.from_expr_exact im.checked,fromExpr,recursive im ok refines]
  rfl

end RegexRel.SourceMatch.Trust.BuilderDispatch
