module

public import RegexRel.SourceMatch.Trust.NativeParserTransfer14
public import RegexRel.SourceMatch.Trust.NativeRepeatReturnCursor14

/-! The next parser choice consumes the returned frame and receiver. No
cursor needs to be invented after a diagnostic that discarded the parser.
The saved caller cells remain intact even after Try and lookahead. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeParserResume14

open NativeParserFrame14 (classRoom VacantAbove repeatFrame)
open NativeParserStack14 (Store)
open NativeParserTransfer14 (Body call callee)
open NativeRepeatReturn14 (Image Checkpoint Expr Peek Ready onLook reduced changedLocals scratch)
open NativeRepeatReturnCursor14 (State project)
open MirBorrow14 (Cell Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MirClassCursor14 (inspected)

variable {ε σ cfg : Type} {lines : List String}

def run (im : Image lines) (b cap : Nat) (s : Store Ref ε) (r : Ref)
    (start : Option Nat) (body : Body Ref ε σ) (peek : Peek σ Ref) :
    Option (Checkpoint Ref ε σ) := do
  let (state,t) ← call b cap s r start body
  im.resume cap (repeatFrame b) t state peek

def Outside (b cap : Nat) (s t : Store Ref ε) : Prop :=
  VacantAbove (b+89) cap t ∧ ∀ a, ∀ (_lt : a < b), t a = s a

variable (im : Image lines) {b cap : Nat} {s : Store Ref ε} {r : Ref} {start : Option Nat}

theorem outside {t u : Store Ref ε} (tail : VacantAbove (b+89) cap t)
    (past : ∀ a, ∀ (_lt : a < b), t a = s a)
    (frame : ∀ q, ∀ (_away : ∀ j, ∀ (_mem : j ∈ changedLocals), q ≠ b+j), u q = t q) :
    Outside b cap s u := by
  constructor
  · intro q ge lt
    rw [frame q ?_]
    · exact tail q ge lt
    intro j mem
    simp only [changedLocals,scratch,List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  · intro q lt
    exact (frame q (fun j _ => by omega)).trans (past q lt)

theorem success (room : classRoom b cap) (fresh : VacantAbove b cap s)
    {body : Body Ref ε (State cfg σ)} {c : Cell (Cursor cfg)} {payload : σ} {x : Expr}
    (ran : body (callee b s r start) = some ((c,payload),.ok x)) {cursor : Cursor cfg}
    (live : read c r = some cursor) (exclusive : r.loan.kind = .exclusive) (related : Related cursor) :
    ∃ t, Ready cap (repeatFrame b) t r (.ok x) ∧
      run im b cap s r start body NativeRepeatReturnCursor14.peek =
        some (onLook (repeatFrame b) t x (inspected c,payload)
          (project (RustParserStream.peek cursor.input cursor.pos))) ∧
      read (inspected c) r = some cursor ∧
      read (inspected c) (MirBorrow14.handle c .shared) = none ∧
      Outside b cap s (onLook (repeatFrame b) t x (inspected c,payload)
        (project (RustParserStream.peek cursor.input cursor.pos))).stack := by
  obtain ⟨t,called,ready,tail,past⟩ := NativeParserTransfer14.executes room fresh ran
  obtain ⟨done,restored,expired⟩ :=
    NativeRepeatReturnCursor14.returned im ready c cursor payload live exclusive related
  refine ⟨t,ready,?_,restored,expired,outside tail past ?_⟩
  · simpa only [run,called,Option.bind_some,Bind.bind] using done
  · exact NativeRepeatReturn14.onLook_frame (repeatFrame b) t x (inspected c,payload) (project (RustParserStream.peek cursor.input cursor.pos))

theorem diagnostic (room : classRoom b cap) (fresh : VacantAbove b cap s)
    {body : Body Ref ε σ} {state : σ} {e : ε}
    (ran : body (callee b s r start) = some (state,.error e)) (peek : Peek σ Ref) :
    ∃ t, run im b cap s r start body peek = some ⟨59,state,reduced (repeatFrame b) t e⟩ ∧
      reduced (repeatFrame b) t e b = .initialized (.result (.error e)) ∧
      (reduced (repeatFrame b) t e) (b+4) = .moved ∧
      Outside b cap s (reduced (repeatFrame b) t e) := by
  obtain ⟨t,called,ready,tail,past⟩ := NativeParserTransfer14.executes room fresh ran
  obtain ⟨ret,_,_,moved,_⟩ := NativeRepeatReturn14.reduced_cells (repeatFrame b) t e
  refine ⟨t,?_,ret,moved,outside tail past (NativeRepeatReturn14.reduced_frame (repeatFrame b) t e)⟩
  simp [run,called,NativeRepeatReturn14.Image.resume,NativeRepeatReturn14.residual ready]

theorem refused (room : classRoom b cap) (fresh : VacantAbove b cap s)
    {body : Body Ref ε σ} (failed : body (callee b s r start) = none) (peek : Peek σ Ref) :
    run im b cap s r start body peek = none := by
  simp [run,NativeParserTransfer14.blocked room fresh failed]

end RegexRel.SourceMatch.Trust.NativeParserResume14
