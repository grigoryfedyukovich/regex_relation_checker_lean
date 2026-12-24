module

public import RegexRel.SourceMatch.BuiltinPinClosure

/-!
# Exhaustive terminator inventory

The tables below are indexed by compiler emission, body position and program
counter. Every block receives exactly one entry. A first-party entry points
into the checked call table. Every other entry records the complete terminal
instruction and its proposed disposition. An out-of-scope project reference
is forbidden on an analysis or support block. The interpretation of Rust
instructions, scope selection and service contracts are independent of these
textual and indexing checks.
-/

@[expose] public section
namespace RegexRel.SourceMatch.BuiltinPin.Coverage

open PublicPin (Body Block Bound Image)

inductive UnitId where
  | pin
  | cli

def UnitId.bodies : UnitId → List Body
  | .pin => allPin
  | .cli => allCli

def UnitId.ref : UnitId → Nat → Calls.Ref
  | .pin => Calls.Ref.pin
  | .cli => Calls.Ref.cli

def UnitId.bytes (f : Files) : UnitId → ByteArray
  | .pin => f.publicFiles.nfa.mir
  | .cli => f.publicFiles.cli

theorem UnitId.bound {f : Files} {p} (admitPin : load f = some p) (u : UnitId) :
    Image (u.bytes f) u.bodies := by
  cases u
  · exact library_bound admitPin
  · exact cli_bound admitPin

inductive Scope where
  | analysis
  | argv
  | publication
  | otherCommand
  deriving DecidableEq

inductive Boundary where
  | library
  | codec
  | io
  | clock
  | drop
  | guard
  | panic
  | unreachable
  | jump
  | branch
  | exit

inductive Disposition where
  | site (i : Nat)
  | outside (target : Calls.Ref) (term : String)
  | other (kind : Boundary) (term : String)

structure Row where
  scope : Scope
  op : Disposition

def Row.check (r : Calls.Ref) (pc : Nat) (op : Block) (d : Row) : Bool :=
  match d.op with
  | .site i =>
    match Calls.sites[i]? with
    | none => false
    | some s => decide (s.source = r) && s.pc == pc && s.term == op.terminator
  | .outside _ t => decide (d.scope ≠ .analysis) && t == op.terminator
  | .other _ t => t == op.terminator

def Row.BoundTo (r : Calls.Ref) (pc : Nat) (op : Block) (d : Row) : Prop :=
  match d.op with
  | .site i => ∃ s, Calls.sites[i]? = some s ∧ s.source = r ∧ s.pc = pc ∧ s.term = op.terminator
  | .outside _ t => d.scope ≠ .analysis ∧ t = op.terminator
  | .other _ t => t = op.terminator

theorem Row.check_iff {r pc op d} : Row.check r pc op d = true ↔ Row.BoundTo r pc op d := by
  cases h : d.op with
  | site i =>
    cases h' : Calls.sites[i]? <;> simp [check, BoundTo, h, h', and_assoc]
  | outside target t => simp [check, BoundTo, h]
  | other k t => simp [check, BoundTo, h]

theorem Row.no_exclusion {r pc op d} (ok : Row.BoundTo r pc op d)
    (selected : d.scope = .analysis) {target t} (outside : d.op = .outside target t) : False := by
  simp [BoundTo, selected, outside] at ok

theorem Row.callees {f : Files} {p} (admitPin : load f = some p)
    {r pc op d} (ok : Row.BoundTo r pc op d) {i} (atSite : d.op = .site i) :
    ∃ s, Calls.sites[i]? = some s ∧ s.source = r ∧ s.pc = pc ∧ s.term = op.terminator ∧
      s.callees ≠ [] ∧ ∀ k ∈ s.callees,
        ∃ (text : String) (b : Body), k.image f = text.toUTF8 ∧
          Bound b (Artifact.rows text) ∧ b.first = k.line := by
  simp only [BoundTo, atSite] at ok
  obtain ⟨s, eq, src, pos, term⟩ := ok
  have mem := List.mem_of_getElem? eq
  exact ⟨s, eq, src, pos, term, (Calls.resolved admitPin mem).2⟩

def paired {α β : Type} (test : Nat → α → β → Bool) (start : Nat) :
    List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => test start x y && paired test (start + 1) xs ys
  | _, _ => false

theorem paired_at {α β : Type} {test : Nat → α → β → Bool} {start i : Nat}
    {xs : List α} {ys : List β} (ok : paired test start xs ys = true)
    {x : α} (atX : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ test (start + i) x y = true := by
  induction xs generalizing start i ys with
  | nil => simp at atX
  | cons a xs ih =>
    cases ys with
    | nil => simp [paired] at ok
    | cons b ys =>
      have both := Bool.and_eq_true_iff.mp ok
      cases i with
      | zero =>
        simp at atX
        subst x
        exact ⟨b, rfl, both.1⟩
      | succ j =>
        obtain ⟨y, eq, yes⟩ := ih (start := start + 1) (i := j) (ys := ys) both.2 atX
        exact ⟨y, eq, by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using yes⟩

theorem paired_length {α β : Type} {test : Nat → α → β → Bool} {start : Nat}
    {xs : List α} {ys : List β} (ok : paired test start xs ys = true) :
    xs.length = ys.length := by
  induction xs generalizing start ys with
  | nil => cases ys <;> simp_all [paired]
  | cons a xs ih =>
    cases ys with
    | nil => simp [paired] at ok
    | cons b ys =>
      simp only [paired, Bool.and_eq_true] at ok
      simp [ih ok.2]

structure Entry where
  line : Nat
  rows : List Row

def Entry.check (u : UnitId) (_ : Nat) (b : Body) (e : Entry) : Bool :=
  e.line == b.first && paired (Row.check (u.ref b.first)) 0 b.blocks e.rows

def Entry.BoundTo (u : UnitId) (b : Body) (e : Entry) : Prop :=
  e.line = b.first ∧ e.rows.length = b.blocks.length ∧ ∀ pc op, b.blocks[pc]? = some op →
    ∃ d : Row, e.rows[pc]? = some d ∧ d.BoundTo (u.ref b.first) pc op

theorem Entry.checked {u i b e} (ok : Entry.check u i b e = true) : Entry.BoundTo u b e := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨ok.1, (paired_length ok.2).symm, ?_⟩
  intro pc op h
  obtain ⟨d, row, yes⟩ := paired_at ok.2 h
  rw [Nat.zero_add] at yes
  exact ⟨d, row, Row.check_iff.mp yes⟩

set_option maxRecDepth 8192

def pin4705Entry : Entry :=
  ⟨4705, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin5461Entry : Entry :=
  ⟨5461, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin5613Entry : Entry :=
  ⟨5613, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin5678Entry : Entry :=
  ⟨5678, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin5910Entry : Entry :=
  ⟨5910, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin6470Entry : Entry :=
  ⟨6470, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin6485Entry : Entry :=
  ⟨6485, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin6499Entry : Entry :=
  ⟨6499, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin6509Entry : Entry :=
  ⟨6509, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin6526Entry : Entry :=
  ⟨6526, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin6592Entry : Entry :=
  ⟨6592, [
    ⟨.analysis, .site 0⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin6609Entry : Entry :=
  ⟨6609, [
    ⟨.analysis, .other .clock r###"_4 = Instant::now() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_5 = Duration::from_millis(move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 1⟩,
    ⟨.analysis, .other .library r###"_8 = HashSet::<Vec<usize>>::new() -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_11 = <Vec<usize> as Clone>::clone(move _12) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_9 = HashSet::<Vec<usize>>::insert(move _10, move _11) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_15 = core::str::<impl str>::chars(copy _2) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_14 = <Chars<'_> as IntoIterator>::into_iter(move _15) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .library r###"_17 = <Chars<'_> as Iterator>::next(copy _18) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _19) -> [0: bb13, 1: bb12, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .clock r###"_23 = Instant::elapsed(move _24) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_64 = Instant::elapsed(move _65) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_21 = <Duration as PartialOrd>::ge(move _22, move _25) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _21) -> [0: bb20, otherwise: bb16];"###⟩,
    ⟨.analysis, .other .library r###"_29 = HashSet::<Vec<usize>>::len(move _30) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_34 = Instant::elapsed(move _35) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_32 = Duration::as_millis(move _33) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb47;"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_36.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _13, const 1_usize) -> [success: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_38 = <Vec<usize> as Deref>::deref(copy _39) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .site 2⟩,
    ⟨.analysis, .other .library r###"_40 = HashSet::<Vec<usize>>::contains::<Vec<usize>>(move _41, copy _42) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _40) -> [0: bb25, otherwise: bb33];"###⟩,
    ⟨.analysis, .other .library r###"_44 = HashSet::<Vec<usize>>::len(move _45) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _43) -> [0: bb31, otherwise: bb27];"###⟩,
    ⟨.analysis, .other .library r###"_50 = HashSet::<Vec<usize>>::len(move _51) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_55 = Instant::elapsed(move _56) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_53 = Duration::as_millis(move _54) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_37) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_59 = <Vec<usize> as Clone>::clone(move _60) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_57 = HashSet::<Vec<usize>>::insert(move _58, move _59) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_7) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .clock r###"_62 = Duration::as_millis(move _63) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_67 = <Vec<usize> as Deref>::deref(copy _68) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.analysis, .site 3⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _66) -> [0: bb43, otherwise: bb39];"###⟩,
    ⟨.analysis, .other .library r###"_71 = <str as ToOwned>::to_owned(copy _2) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_73 = <str as ToOwned>::to_owned(move _74) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_75 = HashSet::<Vec<usize>>::len(move _76) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb45;"###⟩,
    ⟨.analysis, .other .library r###"_81 = HashSet::<Vec<usize>>::len(move _82) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb45;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_8) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_7) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_8) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_7) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7015Entry : Entry :=
  ⟨7015, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7030Entry : Entry :=
  ⟨7030, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7080Entry : Entry :=
  ⟨7080, [
    ⟨.analysis, .site 4⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7247Entry : Entry :=
  ⟨7247, [
    ⟨.analysis, .other .library r###"_3 = RefCell::<std::option::Option<OrientationSelection>>::new(move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7265Entry : Entry :=
  ⟨7265, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7275Entry : Entry :=
  ⟨7275, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7285Entry : Entry :=
  ⟨7285, [
    ⟨.analysis, .other .library r###"_5 = RefCell::<std::option::Option<OrientationSelection>>::borrow_mut(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = <RefMut<'_, std::option::Option<OrientationSelection>> as DerefMut>::deref_mut(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop((*_3)) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_5) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin8599Entry : Entry :=
  ⟨8599, [
    ⟨.analysis, .site 5⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin8614Entry : Entry :=
  ⟨8614, [
    ⟨.analysis, .site 6⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin8629Entry : Entry :=
  ⟨8629, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .site 7⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin8672Entry : Entry :=
  ⟨8672, [
    ⟨.analysis, .other .library r###"_4 = RefCell::<std::option::Option<OrientationSelection>>::borrow(move _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_2 = <Ref<'_, std::option::Option<OrientationSelection>> as Deref>::deref(move _3) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 8⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin8703Entry : Entry :=
  ⟨8703, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 9⟩,
    ⟨.analysis, .site 10⟩,
    ⟨.analysis, .site 11⟩,
    ⟨.analysis, .site 12⟩,
    ⟨.analysis, .other .library r###"_3 = <&str as PartialEq>::eq(move _4, move _6) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb9, otherwise: bb8];"###⟩,
    ⟨.analysis, .site 13⟩,
    ⟨.analysis, .other .jump r###"goto -> bb10;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin9032Entry : Entry :=
  ⟨9032, [
    ⟨.analysis, .site 14⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .site 15⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _10) -> [0: bb5, 1: bb6, 2: bb5, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 16⟩,
    ⟨.analysis, .site 17⟩,
    ⟨.analysis, .site 18⟩,
    ⟨.analysis, .site 19⟩,
    ⟨.analysis, .other .library r###"_17 = <std::string::String as Deref>::deref(copy _18) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .site 20⟩,
    ⟨.analysis, .site 21⟩,
    ⟨.analysis, .other .drop r###"drop(_13) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_12) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_11) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin9137Entry : Entry :=
  ⟨9137, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin14671Entry : Entry :=
  ⟨14671, [
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [0: bb2, 1: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb4, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb25;"###⟩,
    ⟨.analysis, .other .clock r###"_6 = Instant::now() -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .site 22⟩,
    ⟨.analysis, .site 23⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _11) -> [0: bb16, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .library r###"_21 = core::fmt::rt::Argument::<'_>::new_debug::<&str>(copy _38) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_22 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _39) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_23 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _40) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_15 = Arguments::<'_>::new::<57, 3>(move _24, copy _25) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_14 = format(move _15) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_13 = must_use::<std::string::String>(move _14) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb25;"###⟩,
    ⟨.analysis, .other .library r###"_26 = std::option::Option::<Witness>::as_mut(move _27) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _28) -> [1: bb18, 0: bb21, otherwise: bb26];"###⟩,
    ⟨.analysis, .other .library r###"_30 = <str as ToOwned>::to_owned(move _31) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(((*_29).1: std::string::String)) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb21;"###⟩,
    ⟨.analysis, .other .clock r###"_34 = Instant::elapsed(move _35) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_32 = Duration::as_millis(move _33) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .site 24⟩,
    ⟨.analysis, .other .jump r###"goto -> bb25;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩]⟩

def pin14879Entry : Entry :=
  ⟨14879, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin14890Entry : Entry :=
  ⟨14890, [
    ⟨.analysis, .site 25⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin14909Entry : Entry :=
  ⟨14909, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin14920Entry : Entry :=
  ⟨14920, [
    ⟨.analysis, .other .clock r###"_5 = Instant::now() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 26⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [0: bb5, 1: bb4, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 27⟩,
    ⟨.analysis, .other .clock r###"_22 = Instant::elapsed(move _23) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb8, otherwise: bb7];"###⟩,
    ⟨.analysis, .other .clock r###"_18 = Instant::elapsed(move _19) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .site 28⟩,
    ⟨.analysis, .site 29⟩,
    ⟨.analysis, .other .jump r###"goto -> bb26;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb26;"###⟩,
    ⟨.analysis, .other .clock r###"_24 = Instant::now() -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .site 30⟩,
    ⟨.analysis, .other .clock r###"_27 = Instant::elapsed(move _28) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .site 31⟩,
    ⟨.analysis, .site 32⟩,
    ⟨.analysis, .site 33⟩,
    ⟨.analysis, .other .library r###"_34 = <Result<(), AnalyzeError> as Try>::branch(move _35) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _38) -> [0: bb20, 1: bb21, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_25) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual(copy _39) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_32) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_6) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_25) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_6) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin15145Entry : Entry :=
  ⟨15145, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin15156Entry : Entry :=
  ⟨15156, [
    ⟨.analysis, .other .branch r###"switchInt(move _13) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .library r###"_16 = <std::option::Option<std::string::String> as Clone>::clone(move _17) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .site 34⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .library r###"_28 = Vec::<State>::len(move _29) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .site 35⟩,
    ⟨.analysis, .site 36⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _31) -> [0: bb16, otherwise: bb13];"###⟩,
    ⟨.analysis, .other .library r###"_35 = <str as ToOwned>::to_owned(copy _2) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(((_26.6: report::Diagnostic).2: std::option::Option<std::string::String>)) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb16;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin15354Entry : Entry :=
  ⟨15354, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin15365Entry : Entry :=
  ⟨15365, [
    ⟨.analysis, .site 37⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin15872Entry : Entry :=
  ⟨15872, [
    ⟨.analysis, .other .clock r###"_14 = Duration::as_millis(move _15) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_16 = Duration::as_millis(move _17) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 38⟩,
    ⟨.analysis, .site 39⟩,
    ⟨.analysis, .site 40⟩,
    ⟨.analysis, .other .library r###"_24 = <str as ToOwned>::to_owned(copy _25) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .site 41⟩,
    ⟨.analysis, .other .library r###"_26 = <str as ToOwned>::to_owned(copy _27) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .site 42⟩,
    ⟨.analysis, .other .library r###"_28 = <str as ToOwned>::to_owned(copy _29) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .site 43⟩,
    ⟨.analysis, .other .library r###"_32 = <str as ToOwned>::to_owned(copy _4) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_33 = <str as ToOwned>::to_owned(copy _5) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .site 44⟩,
    ⟨.analysis, .site 45⟩,
    ⟨.analysis, .other .drop r###"drop(_8) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin16017Entry : Entry :=
  ⟨16017, [
    ⟨.analysis, .site 46⟩,
    ⟨.analysis, .other .library r###"_8 = <str as ToOwned>::to_owned(copy _9) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 47⟩,
    ⟨.analysis, .other .library r###"_10 = <str as ToOwned>::to_owned(copy _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .site 48⟩,
    ⟨.analysis, .other .library r###"_12 = <str as ToOwned>::to_owned(copy _13) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_18 = <str as ToOwned>::to_owned(move _19) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_20 = <std::string::String as Clone>::clone(move _21) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_23 = <str as ToOwned>::to_owned(copy _2) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .site 49⟩,
    ⟨.analysis, .other .clock r###"_33 = Duration::as_millis(move _34) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .site 50⟩,
    ⟨.analysis, .site 51⟩,
    ⟨.analysis, .site 52⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin16153Entry : Entry :=
  ⟨16153, [
    ⟨.analysis, .other .library r###"_2 = Box::<[std::string::String; 6]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = <str as ToOwned>::to_owned(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 53⟩,
    ⟨.analysis, .other .library r###"_10 = Arguments::<'_>::new::<20, 1>(move _15, copy _16) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_9 = format(move _10) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_8 = must_use::<std::string::String>(move _9) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_6 = <std::string::String as Deref>::deref(move _7) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_5 = std::str::<impl str>::to_lowercase(copy _6) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_23 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _54) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_19 = Arguments::<'_>::new::<26, 1>(move _24, copy _25) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_18 = format(move _19) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_17 = must_use::<std::string::String>(move _18) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_32 = core::fmt::rt::Argument::<'_>::new_display::<u64>(copy _55) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_28 = Arguments::<'_>::new::<18, 1>(move _33, copy _34) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_27 = format(move _28) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_26 = must_use::<std::string::String>(move _27) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_41 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _56) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_37 = Arguments::<'_>::new::<17, 1>(move _42, copy _43) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_36 = format(move _37) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_35 = must_use::<std::string::String>(move _36) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_50 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _57) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_46 = Arguments::<'_>::new::<26, 1>(move _51, copy _52) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_45 = format(move _46) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_44 = must_use::<std::string::String>(move _45) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _63, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[std::string::String; 6]> as std::mem::SizedTypeProperties>::ALIGN, copy _60) -> [success: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_8) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _69, "null pointer dereference occurred") -> [success: bb28, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = std::boxed::box_assume_init_into_vec_unsafe::<std::string::String, 6>(copy _2) -> [return: bb25, unwind unreachable];"###⟩]⟩

def pin16448Entry : Entry :=
  ⟨16448, [
    ⟨.analysis, .site 54⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin27708Entry : Entry :=
  ⟨27708, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin27974Entry : Entry :=
  ⟨27974, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin27985Entry : Entry :=
  ⟨27985, [
    ⟨.analysis, .other .library r###"_3 = <usize as Ord>::min(move _4, move _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_6 = <usize as Ord>::max(move _7, move _8) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin28317Entry : Entry :=
  ⟨28317, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin28851Entry : Entry :=
  ⟨28851, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29140Entry : Entry :=
  ⟨29140, [
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb1, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .panic r###"_4 = panic(const "assertion failed: start <= end") -> unwind unreachable;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29194Entry : Entry :=
  ⟨29194, [
    ⟨.analysis, .site 55⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29407Entry : Entry :=
  ⟨29407, [
    ⟨.analysis, .other .library r###"_1 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29421Entry : Entry :=
  ⟨29421, [
    ⟨.analysis, .other .library r###"_4 = Box::<[Interval; 1]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 56⟩,
    ⟨.analysis, .other .guard r###"assert(copy _11, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _8) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _17, "null pointer dereference occurred") -> [success: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>(copy _4) -> [return: bb3, unwind unreachable];"###⟩]⟩

def pin29484Entry : Entry :=
  ⟨29484, [
    ⟨.analysis, .other .library r###"_4 = Box::<[Interval; 1]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 57⟩,
    ⟨.analysis, .other .guard r###"assert(copy _13, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _10) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .site 58⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _19, "null pointer dereference occurred") -> [success: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>(copy _4) -> [return: bb3, unwind unreachable];"###⟩]⟩

def pin29550Entry : Entry :=
  ⟨29550, [
    ⟨.analysis, .other .library r###"_3 = <Vec<Interval> as DerefMut>::deref_mut(move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 59⟩,
    ⟨.analysis, .other .library r###"_6 = Vec::<Interval>::len(move _7) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_5 = Vec::<Interval>::with_capacity(move _6) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_8 = <Vec<Interval> as IntoIterator>::into_iter(move _9) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb6;"###⟩,
    ⟨.analysis, .other .library r###"_11 = <std::vec::IntoIter<Interval> as Iterator>::next(copy _12) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _13) -> [0: bb10, 1: bb9, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_16 = <Vec<Interval> as DerefMut>::deref_mut(move _17) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_10) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_15 = core::slice::<impl [Interval]>::last_mut(copy _16) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _18) -> [1: bb13, 0: bb17, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .library r###"_22 = core::num::<impl u32>::saturating_add(move _23, const 1_u32) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _20) -> [0: bb17, otherwise: bb15];"###⟩,
    ⟨.analysis, .other .library r###"_24 = <u32 as Ord>::max(move _25, move _26) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb6;"###⟩,
    ⟨.analysis, .other .library r###"_27 = Vec::<Interval>::push(move _28, copy _14) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29690Entry : Entry :=
  ⟨29690, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29704Entry : Entry :=
  ⟨29704, [
    ⟨.analysis, .site 60⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29716Entry : Entry :=
  ⟨29716, [
    ⟨.analysis, .other .library r###"_2 = Box::<[Interval; 4]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 61⟩,
    ⟨.analysis, .site 62⟩,
    ⟨.analysis, .site 63⟩,
    ⟨.analysis, .site 64⟩,
    ⟨.analysis, .other .guard r###"assert(copy _20, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 4]> as std::mem::SizedTypeProperties>::ALIGN, copy _17) -> [success: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .site 65⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _26, "null pointer dereference occurred") -> [success: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_1 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 4>(copy _2) -> [return: bb6, unwind unreachable];"###⟩]⟩

def pin29807Entry : Entry :=
  ⟨29807, [
    ⟨.analysis, .other .library r###"_2 = Box::<[Interval; 2]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 66⟩,
    ⟨.analysis, .site 67⟩,
    ⟨.analysis, .other .guard r###"assert(copy _14, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _11) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .site 68⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _20, "null pointer dereference occurred") -> [success: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_1 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 2>(copy _2) -> [return: bb4, unwind unreachable];"###⟩]⟩

def pin29880Entry : Entry :=
  ⟨29880, [
    ⟨.analysis, .site 69⟩,
    ⟨.analysis, .site 70⟩,
    ⟨.analysis, .site 71⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _2) -> [0: bb4, otherwise: bb8];"###⟩,
    ⟨.analysis, .site 72⟩,
    ⟨.analysis, .site 73⟩,
    ⟨.analysis, .other .drop r###"drop(_3) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_9) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29936Entry : Entry :=
  ⟨29936, [
    ⟨.analysis, .other .library r###"_0 = <Vec<Interval> as Deref>::deref(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29951Entry : Entry :=
  ⟨29951, [
    ⟨.analysis, .other .library r###"_5 = <Vec<Interval> as Deref>::deref(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 74⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb4, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_14.1: bool), "attempt to compute `{} - {}`, which would overflow", copy _4, const 1_usize) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .other .library r###"_11 = <Vec<Interval> as std::ops::Index<usize>>::index(move _12, move _13) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin30018Entry : Entry :=
  ⟨30018, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin30035Entry : Entry :=
  ⟨30035, [
    ⟨.analysis, .other .library r###"_5 = Vec::<Interval>::len(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = Vec::<Interval>::len(move _8) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_9.1: bool), "attempt to compute `{} + {}`, which would overflow", move _5, move _7) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = Vec::<Interval>::with_capacity(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .library r###"_14 = Vec::<Interval>::len(move _15) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb7, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .library r###"_18 = Vec::<Interval>::len(move _19) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _16) -> [0: bb28, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .library r###"_23 = Vec::<Interval>::len(move _24) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _21) -> [0: bb12, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .library r###"_27 = Vec::<Interval>::len(move _28) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _25) -> [0: bb15, otherwise: bb14];"###⟩,
    ⟨.analysis, .other .library r###"_32 = <Vec<Interval> as std::ops::Index<usize>>::index(move _33, move _34) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .library r###"_36 = <Vec<Interval> as std::ops::Index<usize>>::index(move _37, move _38) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_42 = <Vec<Interval> as std::ops::Index<usize>>::index(move _43, move _44) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_46 = <Vec<Interval> as std::ops::Index<usize>>::index(move _47, move _48) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_20 = <(u32, u32) as PartialOrd>::le(move _29, move _39) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _50) -> [0: bb24, otherwise: bb21];"###⟩,
    ⟨.analysis, .other .library r###"_52 = <Vec<Interval> as std::ops::Index<usize>>::index(move _53, move _54) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_55.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _10, const 1_usize) -> [success: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb27;"###⟩,
    ⟨.analysis, .other .library r###"_57 = <Vec<Interval> as std::ops::Index<usize>>::index(move _58, move _59) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_60.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _11, const 1_usize) -> [success: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb27;"###⟩,
    ⟨.analysis, .site 75⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin30293Entry : Entry :=
  ⟨30293, [
    ⟨.analysis, .other .library r###"_3 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb2;"###⟩,
    ⟨.analysis, .other .library r###"_8 = Vec::<Interval>::len(move _9) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [0: bb18, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_12 = Vec::<Interval>::len(move _13) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _10) -> [0: bb18, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .library r###"_15 = <Vec<Interval> as std::ops::Index<usize>>::index(move _16, move _17) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_19 = <Vec<Interval> as std::ops::Index<usize>>::index(move _20, move _21) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_22 = <u32 as Ord>::max(move _23, move _24) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_25 = <u32 as Ord>::min(move _26, move _27) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _28) -> [0: bb13, otherwise: bb11];"###⟩,
    ⟨.analysis, .site 76⟩,
    ⟨.analysis, .other .library r###"_29 = Vec::<Interval>::push(move _30, move _31) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _32) -> [0: bb16, otherwise: bb14];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_35.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _4, const 1_usize) -> [success: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb2;"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_36.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _5, const 1_usize) -> [success: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb2;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin30460Entry : Entry :=
  ⟨30460, [
    ⟨.analysis, .other .library r###"_3 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = <&Vec<Interval> as IntoIterator>::into_iter(move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .library r###"_7 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _8) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb7, 1: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_12 = <&Vec<Interval> as IntoIterator>::into_iter(move _13) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .library r###"_15 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _16) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _17) -> [0: bb20, 1: bb11, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _19) -> [0: bb12, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _22) -> [0: bb13, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _25) -> [0: bb17, otherwise: bb14];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_34.1: bool), "attempt to compute `{} - {}`, which would overflow", move _33, const 1_u32) -> [success: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .site 77⟩,
    ⟨.analysis, .other .library r###"_28 = Vec::<Interval>::push(move _29, move _30) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_37 = core::num::<impl u32>::saturating_add(move _38, const 1_u32) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_35 = <u32 as Ord>::max(move _36, move _37) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _39) -> [0: bb9, otherwise: bb20];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _42) -> [0: bb3, otherwise: bb21];"###⟩,
    ⟨.analysis, .site 78⟩,
    ⟨.analysis, .other .library r###"_45 = Vec::<Interval>::push(move _46, move _47) -> [return: bb3, unwind unreachable];"###⟩]⟩

def pin30663Entry : Entry :=
  ⟨30663, [
    ⟨.analysis, .site 79⟩,
    ⟨.analysis, .site 80⟩,
    ⟨.analysis, .site 81⟩,
    ⟨.analysis, .site 82⟩,
    ⟨.analysis, .other .drop r###"drop(_3) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin30701Entry : Entry :=
  ⟨30701, [
    ⟨.analysis, .site 83⟩,
    ⟨.analysis, .site 84⟩,
    ⟨.analysis, .site 85⟩,
    ⟨.analysis, .site 86⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin30736Entry : Entry :=
  ⟨30736, [
    ⟨.analysis, .other .library r###"_4 = <Vec<Interval> as DerefMut>::deref_mut(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = core::slice::<impl [Interval]>::last_mut(copy _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [1: bb3, 0: bb7, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .library r###"_9 = core::num::<impl u32>::saturating_add(move _10, const 1_u32) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [0: bb7, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .library r###"_11 = <u32 as Ord>::max(move _12, move _13) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .library r###"_14 = Vec::<Interval>::push(copy _1, copy _2) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩]⟩

def pin30805Entry : Entry :=
  ⟨30805, [
    ⟨.analysis, .other .library r###"_0 = Vec::<Interval>::is_empty(move _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin30820Entry : Entry :=
  ⟨30820, [
    ⟨.analysis, .other .library r###"_2 = Vec::<Interval>::as_slice(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [0: bb2, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [0: bb2, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_0 = char::methods::<impl char>::from_u32(move _11) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32566Entry : Entry :=
  ⟨32566, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32577Entry : Entry :=
  ⟨32577, [
    ⟨.analysis, .site 87⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32594Entry : Entry :=
  ⟨32594, [
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32615Entry : Entry :=
  ⟨32615, [
    ⟨.analysis, .other .branch r###"switchInt(copy _2) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .codec r###"_5 = <__E as analysis::_::_serde::de::Error>::invalid_value(move _6, move _7) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32659Entry : Entry :=
  ⟨32659, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32675Entry : Entry :=
  ⟨32675, [
    ⟨.analysis, .other .library r###"_4 = <str as PartialEq>::eq(copy _2, const "ascii") -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .codec r###"_7 = <__E as analysis::_::_serde::de::Error>::unknown_variant(copy _2, const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::VARIANTS) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .library r###"_3 = <str as PartialEq>::eq(copy _2, const "unicode") -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb1, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32727Entry : Entry :=
  ⟨32727, [
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [0: bb7, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .codec r###"_10 = analysis::_::_serde::__private229::from_utf8_lossy(copy _2) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[0 of 5]) -> [97: bb3, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[1 of 5]) -> [115: bb4, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[2 of 5]) -> [99: bb5, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[3 of 5]) -> [105: bb6, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[4 of 5]) -> [105: bb16, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb1, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[0 of 7]) -> [117: bb9, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[1 of 7]) -> [110: bb10, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[2 of 7]) -> [105: bb11, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[3 of 7]) -> [99: bb12, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[4 of 7]) -> [111: bb13, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[5 of 7]) -> [100: bb14, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[6 of 7]) -> [101: bb15, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .library r###"_12 = <Cow<'_, str> as Deref>::deref(copy _9) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .codec r###"_11 = <__E as analysis::_::_serde::de::Error>::unknown_variant(copy _12, const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::VARIANTS) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_10) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32840Entry : Entry :=
  ⟨32840, [
    ⟨.analysis, .site 88⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32853Entry : Entry :=
  ⟨32853, [
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32873Entry : Entry :=
  ⟨32873, [
    ⟨.analysis, .site 89⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [0: bb3, 1: bb4, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb6, 1: bb5, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .codec r###"_14 = <<__A as EnumAccess<'_>>::Variant as VariantAccess<'_>>::unit_variant(copy _12) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .codec r###"_8 = <<__A as EnumAccess<'_>>::Variant as VariantAccess<'_>>::unit_variant(copy _6) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = <Result<(), <__A as EnumAccess<'_>>::Error> as Try>::branch(move _8) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb9, 1: bb10, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Alphabet, <__A as EnumAccess<'_>>::Error> as FromResidual<Result<!, <__A as EnumAccess<'_>>::Error>>>::from_residual(copy _10) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_13 = <Result<(), <__A as EnumAccess<'_>>::Error> as Try>::branch(move _14) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _15) -> [0: bb13, 1: bb14, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Alphabet, <__A as EnumAccess<'_>>::Error> as FromResidual<Result<!, <__A as EnumAccess<'_>>::Error>>>::from_residual(copy _16) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _19) -> [0: bb17, 1: bb17, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _20) -> [0: bb17, 1: bb17, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33014Entry : Entry :=
  ⟨33014, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33034Entry : Entry :=
  ⟨33034, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33053Entry : Entry :=
  ⟨33053, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33110Entry : Entry :=
  ⟨33110, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33139Entry : Entry :=
  ⟨33139, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33160Entry : Entry :=
  ⟨33160, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33173Entry : Entry :=
  ⟨33173, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33195Entry : Entry :=
  ⟨33195, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33368Entry : Entry :=
  ⟨33368, [
    ⟨.analysis, .site 90⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33385Entry : Entry :=
  ⟨33385, [
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33405Entry : Entry :=
  ⟨33405, [
    ⟨.analysis, .other .branch r###"switchInt(copy _2) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .codec r###"_9 = <__E as analysis::_::_serde::de::Error>::invalid_value(move _10, move _11) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33477Entry : Entry :=
  ⟨33477, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33493Entry : Entry :=
  ⟨33493, [
    ⟨.analysis, .other .library r###"_8 = <str as PartialEq>::eq(copy _2, const "alphabet") -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .codec r###"_15 = <__E as analysis::_::_serde::de::Error>::unknown_field(copy _2, const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Config>::deserialize::FIELDS) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .library r###"_7 = <str as PartialEq>::eq(copy _2, const "max_product_states") -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .library r###"_6 = <str as PartialEq>::eq(copy _2, const "timeout_ms") -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .library r###"_5 = <str as PartialEq>::eq(copy _2, const "max_repeat") -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .library r###"_4 = <str as PartialEq>::eq(copy _2, const "dot_matches_newline") -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .library r###"_3 = <str as PartialEq>::eq(copy _2, const "ci_exit_code") -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb1, otherwise: bb12];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb11, otherwise: bb10];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [0: bb9, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [0: bb7, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [0: bb5, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33609Entry : Entry :=
  ⟨33609, [
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb10, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .codec r###"_20 = analysis::_::_serde::__private229::from_utf8_lossy(copy _2) -> [return: bb88, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[0 of 8]) -> [97: bb3, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[1 of 8]) -> [108: bb4, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[2 of 8]) -> [112: bb5, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[3 of 8]) -> [104: bb6, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[4 of 8]) -> [97: bb7, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[5 of 8]) -> [98: bb8, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[6 of 8]) -> [101: bb9, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[7 of 8]) -> [116: bb87, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _10) -> [0: bb29, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[0 of 18]) -> [109: bb12, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[1 of 18]) -> [97: bb13, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[2 of 18]) -> [120: bb14, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[3 of 18]) -> [95: bb15, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[4 of 18]) -> [112: bb16, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[5 of 18]) -> [114: bb17, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[6 of 18]) -> [111: bb18, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[7 of 18]) -> [100: bb19, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[8 of 18]) -> [117: bb20, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[9 of 18]) -> [99: bb21, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[10 of 18]) -> [116: bb22, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[11 of 18]) -> [95: bb23, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[12 of 18]) -> [115: bb24, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[13 of 18]) -> [116: bb25, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[14 of 18]) -> [97: bb26, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[15 of 18]) -> [116: bb27, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[16 of 18]) -> [101: bb28, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[17 of 18]) -> [115: bb86, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [0: bb49, otherwise: bb30];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[0 of 10]) -> [116: bb31, 109: bb40, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[1 of 10]) -> [105: bb32, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[2 of 10]) -> [109: bb33, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[3 of 10]) -> [101: bb34, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[4 of 10]) -> [111: bb35, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[5 of 10]) -> [117: bb36, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[6 of 10]) -> [116: bb37, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[7 of 10]) -> [95: bb38, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[8 of 10]) -> [109: bb39, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[9 of 10]) -> [115: bb85, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[1 of 10]) -> [97: bb41, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[2 of 10]) -> [120: bb42, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[3 of 10]) -> [95: bb43, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[4 of 10]) -> [114: bb44, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[5 of 10]) -> [101: bb45, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[6 of 10]) -> [112: bb46, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[7 of 10]) -> [101: bb47, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[8 of 10]) -> [97: bb48, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[9 of 10]) -> [116: bb84, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [0: bb69, otherwise: bb50];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[0 of 19]) -> [100: bb51, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[1 of 19]) -> [111: bb52, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[2 of 19]) -> [116: bb53, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[3 of 19]) -> [95: bb54, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[4 of 19]) -> [109: bb55, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[5 of 19]) -> [97: bb56, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[6 of 19]) -> [116: bb57, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[7 of 19]) -> [99: bb58, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[8 of 19]) -> [104: bb59, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[9 of 19]) -> [101: bb60, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[10 of 19]) -> [115: bb61, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[11 of 19]) -> [95: bb62, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[12 of 19]) -> [110: bb63, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[13 of 19]) -> [101: bb64, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[14 of 19]) -> [119: bb65, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[15 of 19]) -> [108: bb66, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[16 of 19]) -> [105: bb67, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[17 of 19]) -> [110: bb68, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[18 of 19]) -> [101: bb83, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb1, otherwise: bb70];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[0 of 12]) -> [99: bb71, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[1 of 12]) -> [105: bb72, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[2 of 12]) -> [95: bb73, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[3 of 12]) -> [101: bb74, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[4 of 12]) -> [120: bb75, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[5 of 12]) -> [105: bb76, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[6 of 12]) -> [116: bb77, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[7 of 12]) -> [95: bb78, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[8 of 12]) -> [99: bb79, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[9 of 12]) -> [111: bb80, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[10 of 12]) -> [100: bb81, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (*_2)[11 of 12]) -> [101: bb82, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb91;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb91;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb91;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb91;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb91;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb91;"###⟩,
    ⟨.analysis, .other .library r###"_22 = <Cow<'_, str> as Deref>::deref(copy _19) -> [return: bb89, unwind unreachable];"###⟩,
    ⟨.analysis, .other .codec r###"_21 = <__E as analysis::_::_serde::de::Error>::unknown_field(copy _22, const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Config>::deserialize::FIELDS) -> [return: bb90, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_20) -> [return: bb91, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin34030Entry : Entry :=
  ⟨34030, [
    ⟨.analysis, .site 91⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin34043Entry : Entry :=
  ⟨34043, [
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin34063Entry : Entry :=
  ⟨34063, [
    ⟨.analysis, .site 92⟩,
    ⟨.analysis, .site 93⟩,
    ⟨.analysis, .other .library r###"_5 = <Result<std::option::Option<Alphabet>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _6) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _11) -> [0: bb7, 1: bb8, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _9) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .codec r###"_15 = <__A as SeqAccess<'_>>::next_element::<usize>(copy _16) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_14 = <Result<std::option::Option<usize>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _15) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _17) -> [0: bb12, 1: bb13, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _20) -> [0: bb14, 1: bb15, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _18) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb16;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb16;"###⟩,
    ⟨.analysis, .other .codec r###"_24 = <__A as SeqAccess<'_>>::next_element::<u64>(copy _25) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_23 = <Result<std::option::Option<u64>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _24) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _26) -> [0: bb19, 1: bb20, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _29) -> [0: bb21, 1: bb22, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _27) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb23;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb23;"###⟩,
    ⟨.analysis, .other .codec r###"_33 = <__A as SeqAccess<'_>>::next_element::<usize>(copy _34) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_32 = <Result<std::option::Option<usize>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _33) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _35) -> [0: bb26, 1: bb27, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _38) -> [0: bb28, 1: bb29, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _36) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb30;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb30;"###⟩,
    ⟨.analysis, .other .codec r###"_42 = <__A as SeqAccess<'_>>::next_element::<bool>(copy _43) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_41 = <Result<std::option::Option<bool>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _42) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _44) -> [0: bb33, 1: bb34, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _47) -> [0: bb35, 1: bb36, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _45) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb37;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb37;"###⟩,
    ⟨.analysis, .other .codec r###"_51 = <__A as SeqAccess<'_>>::next_element::<i32>(copy _52) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_50 = <Result<std::option::Option<i32>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _51) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _53) -> [0: bb40, 1: bb41, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _56) -> [0: bb42, 1: bb43, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _54) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb44;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb44;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin34474Entry : Entry :=
  ⟨34474, [
    ⟨.analysis, .other .jump r###"goto -> bb1;"###⟩,
    ⟨.analysis, .site 94⟩,
    ⟨.analysis, .other .library r###"_9 = <Result<std::option::Option<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field>, <__A as MapAccess<'_>>::Error> as Try>::branch(move _10) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _15) -> [1: bb8, 0: bb7, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _13) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨.analysis, .site 95⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _17) -> [0: bb14, 1: bb13, 2: bb12, 3: bb11, 4: bb10, 5: bb9, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_68 = std::option::Option::<i32>::is_some(copy _69) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_58 = std::option::Option::<bool>::is_some(copy _59) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_48 = std::option::Option::<usize>::is_some(copy _49) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_38 = std::option::Option::<u64>::is_some(copy _39) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_28 = std::option::Option::<usize>::is_some(copy _29) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_18 = std::option::Option::<Alphabet>::is_some(copy _19) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _18) -> [0: bb18, otherwise: bb16];"###⟩,
    ⟨.analysis, .other .codec r###"_20 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "alphabet") -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb82;"###⟩,
    ⟨.analysis, .site 96⟩,
    ⟨.analysis, .other .library r###"_22 = <Result<Alphabet, <__A as MapAccess<'_>>::Error> as Try>::branch(move _23) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _25) -> [0: bb21, 1: bb22, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb1;"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _26) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _28) -> [0: bb26, otherwise: bb24];"###⟩,
    ⟨.analysis, .other .codec r###"_30 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "max_product_states") -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb82;"###⟩,
    ⟨.analysis, .other .codec r###"_33 = <__A as MapAccess<'_>>::next_value::<usize>(copy _34) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_32 = <Result<usize, <__A as MapAccess<'_>>::Error> as Try>::branch(move _33) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _35) -> [0: bb29, 1: bb30, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb1;"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _36) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _38) -> [0: bb34, otherwise: bb32];"###⟩,
    ⟨.analysis, .other .codec r###"_40 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "timeout_ms") -> [return: bb33, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb82;"###⟩,
    ⟨.analysis, .other .codec r###"_43 = <__A as MapAccess<'_>>::next_value::<u64>(copy _44) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_42 = <Result<u64, <__A as MapAccess<'_>>::Error> as Try>::branch(move _43) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _45) -> [0: bb37, 1: bb38, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb1;"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _46) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _48) -> [0: bb42, otherwise: bb40];"###⟩,
    ⟨.analysis, .other .codec r###"_50 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "max_repeat") -> [return: bb41, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb82;"###⟩,
    ⟨.analysis, .other .codec r###"_53 = <__A as MapAccess<'_>>::next_value::<usize>(copy _54) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_52 = <Result<usize, <__A as MapAccess<'_>>::Error> as Try>::branch(move _53) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _55) -> [0: bb45, 1: bb46, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb1;"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _56) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _58) -> [0: bb50, otherwise: bb48];"###⟩,
    ⟨.analysis, .other .codec r###"_60 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "dot_matches_newline") -> [return: bb49, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb82;"###⟩,
    ⟨.analysis, .other .codec r###"_63 = <__A as MapAccess<'_>>::next_value::<bool>(copy _64) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_62 = <Result<bool, <__A as MapAccess<'_>>::Error> as Try>::branch(move _63) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _65) -> [0: bb53, 1: bb54, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb1;"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _66) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _68) -> [0: bb58, otherwise: bb56];"###⟩,
    ⟨.analysis, .other .codec r###"_70 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "ci_exit_code") -> [return: bb57, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb82;"###⟩,
    ⟨.analysis, .other .codec r###"_73 = <__A as MapAccess<'_>>::next_value::<i32>(copy _74) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_72 = <Result<i32, <__A as MapAccess<'_>>::Error> as Try>::branch(move _73) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _75) -> [0: bb61, 1: bb62, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb1;"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _76) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _80) -> [0: bb64, 1: bb65, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb66;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb66;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _83) -> [0: bb67, 1: bb68, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb69;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb69;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _86) -> [0: bb70, 1: bb71, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb72;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb72;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _89) -> [0: bb73, 1: bb74, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb75;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb75;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _92) -> [0: bb76, 1: bb77, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb78;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb78;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _95) -> [0: bb79, 1: bb80, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb81;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb81;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin35166Entry : Entry :=
  ⟨35166, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin35186Entry : Entry :=
  ⟨35186, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin35584Entry : Entry :=
  ⟨35584, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin35792Entry : Entry :=
  ⟨35792, [
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_str(copy _2, move _43) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_str(copy _2, move _42) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_str(copy _2, move _41) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_str(copy _2, move _40) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_25 = <&std::string::String as thiserror::__private20::AsDisplay<'_>>::as_display(move _26) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = <&std::string::String as thiserror::__private20::AsDisplay<'_>>::as_display(move _8) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_9 = <&std::io::Error as thiserror::__private20::AsDisplay<'_>>::as_display(move _10) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_18 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _44) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_19 = core::fmt::rt::Argument::<'_>::new_display::<&std::io::Error>(copy _45) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_13 = Arguments::<'_>::new::<36, 2>(move _20, copy _21) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_fmt(copy _2, move _13) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_27 = <&toml::de::Error as thiserror::__private20::AsDisplay<'_>>::as_display(move _28) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_36 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _46) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_37 = core::fmt::rt::Argument::<'_>::new_display::<&toml::de::Error>(copy _47) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_31 = Arguments::<'_>::new::<29, 2>(move _38, copy _39) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_fmt(copy _2, move _31) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin36070Entry : Entry :=
  ⟨36070, [
    ⟨.analysis, .other .io r###"_5 = std::fs::read_to_string::<&Path>(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 97⟩,
    ⟨.analysis, .other .library r###"_3 = <Result<std::string::String, ConfigError> as Try>::branch(move _4) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_11 = <std::string::String as Deref>::deref(copy _12) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Config, ConfigError> as FromResidual<Result<!, ConfigError>>>::from_residual(copy _8) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .site 98⟩,
    ⟨.analysis, .site 99⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin36151Entry : Entry :=
  ⟨36151, [
    ⟨.analysis, .other .io r###"_5 = Path::display(copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = <std::path::Display<'_> as ToString>::to_string(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin36176Entry : Entry :=
  ⟨36176, [
    ⟨.analysis, .other .io r###"_5 = Path::display(copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = <std::path::Display<'_> as ToString>::to_string(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin36201Entry : Entry :=
  ⟨36201, [
    ⟨.analysis, .other .library r###"_2 = std::ops::RangeInclusive::<i32>::contains::<i32>(move _3, copy _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [0: bb5, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb10;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb10;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb7, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb10;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb9, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb10;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb10;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin36280Entry : Entry :=
  ⟨36280, [
    ⟨.analysis, .other .library r###"_1 = std::ops::RangeInclusive::<i32>::new(const 1_i32, const 255_i32) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin51103Entry : Entry :=
  ⟨51103, [
    ⟨.analysis, .other .library r###"_1 = <Vec<usize> as Default>::default() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_2 = <Vec<Transition> as Default>::default() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin51253Entry : Entry :=
  ⟨51253, [
    ⟨.analysis, .other .library r###"_3 = Vec::<State>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 100⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin51490Entry : Entry :=
  ⟨51490, [
    ⟨.analysis, .site 101⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin51507Entry : Entry :=
  ⟨51507, [
    ⟨.analysis, .other .library r###"_5 = Vec::<State>::len(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = std::vec::from_elem::<bool>(const false, move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = Vec::<usize>::new() -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_8 = <&[usize] as IntoIterator>::into_iter(copy _2) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .library r###"_10 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _11) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb9, 1: bb8, otherwise: bb7];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_16 = <Vec<State> as std::ops::Index<usize>>::index(move _17, move _18) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .site 102⟩,
    ⟨.analysis, .other .library r###"_14 = <&Vec<Transition> as IntoIterator>::into_iter(move _15) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .library r###"_20 = <std::slice::Iter<'_, Transition> as Iterator>::next(copy _21) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _22) -> [0: bb5, 1: bb14, otherwise: bb7];"###⟩,
    ⟨.analysis, .site 103⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _24) -> [0: bb12, otherwise: bb16];"###⟩,
    ⟨.analysis, .other .library r###"_27 = <Vec<bool> as std::ops::Index<usize>>::index(move _28, move _29) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _26) -> [0: bb18, otherwise: bb12];"###⟩,
    ⟨.analysis, .other .library r###"_30 = <Vec<bool> as IndexMut<usize>>::index_mut(move _31, move _32) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_33 = Vec::<usize>::push(move _34, move _35) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin51675Entry : Entry :=
  ⟨51675, [
    ⟨.analysis, .other .library r###"_5 = core::slice::<impl [usize]>::windows(copy _2, const 2_usize) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 104⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb3, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .library r###"_7 = Arguments::<'_>::from_str(const "NFA subsets must be sorted and duplicate-free") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .panic r###"_6 = panic_fmt(move _7) -> unwind unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_9 = core::slice::<impl [usize]>::binary_search(copy _2, copy _10) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = Result::<usize, usize>::is_ok(move _8) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin51730Entry : Entry :=
  ⟨51730, [
    ⟨.analysis, .other .guard r###"assert(move _6, "index out of bounds: the length is {} but the index is {}", move _5, copy _4) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(move _10, "index out of bounds: the length is {} but the index is {}", move _9, copy _8) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin51832Entry : Entry :=
  ⟨51832, [
    ⟨.analysis, .site 105⟩,
    ⟨.analysis, .other .library r###"_5 = core::str::<impl str>::chars(copy _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = <Chars<'_> as IntoIterator>::into_iter(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .library r###"_7 = <Chars<'_> as Iterator>::next(copy _8) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb8, 1: bb7, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_12 = <Vec<usize> as Deref>::deref(copy _13) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_16 = <Vec<usize> as Deref>::deref(copy _17) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .site 106⟩,
    ⟨.analysis, .other .drop r###"drop(_3) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_14 = Vec::<usize>::is_empty(move _15) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _14) -> [0: bb4, otherwise: bb13];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_3) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .site 107⟩,
    ⟨.analysis, .other .drop r###"drop(_3) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin51939Entry : Entry :=
  ⟨51939, [
    ⟨.analysis, .other .library r###"_4 = Vec::<State>::len(move _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = std::vec::from_elem::<bool>(const false, move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_6 = Vec::<usize>::new() -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = <I as IntoIterator>::into_iter(copy _2) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .library r###"_9 = <<I as IntoIterator>::IntoIter as Iterator>::next(copy _10) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _11) -> [0: bb9, 1: bb8, otherwise: bb7];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_14 = <Vec<bool> as std::ops::Index<usize>>::index(move _15, copy _12) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_8) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _13) -> [0: bb11, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .library r###"_16 = <Vec<bool> as IndexMut<usize>>::index_mut(move _17, copy _12) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_18 = Vec::<usize>::push(move _19, copy _12) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_20 = Vec::<usize>::pop(move _21) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _22) -> [1: bb15, 0: bb24, otherwise: bb7];"###⟩,
    ⟨.analysis, .other .library r###"_26 = <Vec<State> as std::ops::Index<usize>>::index(move _27, copy _23) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_24 = <&Vec<usize> as IntoIterator>::into_iter(move _25) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb18;"###⟩,
    ⟨.analysis, .other .library r###"_29 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _30) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _31) -> [0: bb13, 1: bb20, otherwise: bb7];"###⟩,
    ⟨.analysis, .other .library r###"_34 = <Vec<bool> as std::ops::Index<usize>>::index(move _35, move _36) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _33) -> [0: bb22, otherwise: bb18];"###⟩,
    ⟨.analysis, .other .library r###"_37 = <Vec<bool> as IndexMut<usize>>::index_mut(move _38, move _39) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_40 = Vec::<usize>::push(move _41, move _42) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_45 = <Vec<bool> as IntoIterator>::into_iter(move _46) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_44 = <std::vec::IntoIter<bool> as Iterator>::enumerate(move _45) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .site 108⟩,
    ⟨.analysis, .site 109⟩,
    ⟨.analysis, .other .drop r###"drop(_6) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin52158Entry : Entry :=
  ⟨52158, [
    ⟨.analysis, .other .library r###"_0 = core::bool::<impl bool>::then_some::<usize>(copy _4, copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin52178Entry : Entry :=
  ⟨52178, [
    ⟨.analysis, .other .library r###"_0 = Vec::<State>::len(move _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 110⟩,
    ⟨.analysis, .other .library r###"_3 = Vec::<State>::push(move _4, move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin52208Entry : Entry :=
  ⟨52208, [
    ⟨.analysis, .other .library r###"_6 = <Vec<State> as IndexMut<usize>>::index_mut(move _7, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = Vec::<usize>::push(move _5, copy _3) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin52233Entry : Entry :=
  ⟨52233, [
    ⟨.analysis, .site 111⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [0: bb2, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_9 = <Vec<State> as IndexMut<usize>>::index_mut(move _10, copy _2) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = Vec::<Transition>::push(move _8, move _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _13) -> [0: bb5, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb5, unwind unreachable];"###⟩]⟩

def pin52286Entry : Entry :=
  ⟨52286, [
    ⟨.analysis, .site 112⟩,
    ⟨.analysis, .site 113⟩,
    ⟨.analysis, .site 114⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin52317Entry : Entry :=
  ⟨52317, [
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, 6: bb7, 7: bb7, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _62, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _59) -> [success: bb39, unwind unreachable];"###⟩,
    ⟨.analysis, .site 115⟩,
    ⟨.analysis, .other .library r###"_18 = <Vec<Expr> as Deref>::deref(copy _16) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .site 116⟩,
    ⟨.analysis, .site 117⟩,
    ⟨.analysis, .site 118⟩,
    ⟨.analysis, .site 119⟩,
    ⟨.analysis, .site 120⟩,
    ⟨.analysis, .site 121⟩,
    ⟨.analysis, .other .jump r###"goto -> bb38;"###⟩,
    ⟨.analysis, .site 122⟩,
    ⟨.analysis, .site 123⟩,
    ⟨.analysis, .site 124⟩,
    ⟨.analysis, .other .jump r###"goto -> bb38;"###⟩,
    ⟨.analysis, .other .library r###"_17 = core::slice::<impl [Expr]>::iter(copy _18) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_20 = <std::slice::Iter<'_, Expr> as Iterator>::next(move _21) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _22) -> [1: bb19, 0: bb20, otherwise: bb1];"###⟩,
    ⟨.analysis, .site 125⟩,
    ⟨.analysis, .site 126⟩,
    ⟨.analysis, .other .library r###"_24 = <std::slice::Iter<'_, Expr> as IntoIterator>::into_iter(move _25) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb23;"###⟩,
    ⟨.analysis, .other .library r###"_27 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _28) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _29) -> [0: bb26, 1: bb25, otherwise: bb1];"###⟩,
    ⟨.analysis, .site 127⟩,
    ⟨.analysis, .other .jump r###"goto -> bb38;"###⟩,
    ⟨.analysis, .site 128⟩,
    ⟨.analysis, .other .jump r###"goto -> bb23;"###⟩,
    ⟨.analysis, .site 129⟩,
    ⟨.analysis, .other .library r###"_39 = <&Vec<Expr> as IntoIterator>::into_iter(copy _36) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb32;"###⟩,
    ⟨.analysis, .other .library r###"_41 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _42) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _43) -> [0: bb35, 1: bb34, otherwise: bb1];"###⟩,
    ⟨.analysis, .site 130⟩,
    ⟨.analysis, .other .jump r###"goto -> bb38;"###⟩,
    ⟨.analysis, .site 131⟩,
    ⟨.analysis, .site 132⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _67, "null reference produced") -> [success: bb40, unwind unreachable];"###⟩,
    ⟨.analysis, .site 133⟩]⟩

def pin52661Entry : Entry :=
  ⟨52661, [
    ⟨.analysis, .site 134⟩,
    ⟨.analysis, .other .library r###"_7 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _8) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .library r###"_10 = <std::ops::Range<usize> as Iterator>::next(copy _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb7, 1: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 135⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _19) -> [0: bb10, 1: bb11, otherwise: bb5];"###⟩,
    ⟨.analysis, .site 136⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .site 137⟩,
    ⟨.analysis, .other .library r###"_21 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _22) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb13;"###⟩,
    ⟨.analysis, .other .library r###"_24 = <std::ops::Range<usize> as Iterator>::next(copy _25) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _26) -> [0: bb16, 1: bb15, otherwise: bb5];"###⟩,
    ⟨.analysis, .site 138⟩,
    ⟨.analysis, .other .jump r###"goto -> bb32;"###⟩,
    ⟨.analysis, .site 139⟩,
    ⟨.analysis, .site 140⟩,
    ⟨.analysis, .site 141⟩,
    ⟨.analysis, .site 142⟩,
    ⟨.analysis, .other .jump r###"goto -> bb13;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _37) -> [0: bb23, 1: bb24, otherwise: bb5];"###⟩,
    ⟨.analysis, .site 143⟩,
    ⟨.analysis, .site 144⟩,
    ⟨.analysis, .site 145⟩,
    ⟨.analysis, .other .jump r###"goto -> bb32;"###⟩,
    ⟨.analysis, .site 146⟩,
    ⟨.analysis, .site 147⟩,
    ⟨.analysis, .site 148⟩,
    ⟨.analysis, .site 149⟩,
    ⟨.analysis, .other .jump r###"goto -> bb32;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin52922Entry : Entry :=
  ⟨52922, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin52975Entry : Entry :=
  ⟨52975, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53033Entry : Entry :=
  ⟨53033, [
    ⟨.analysis, .site 150⟩,
    ⟨.analysis, .other .library r###"_4 = <std::string::String as Clone>::clone(copy _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_10 = <std::option::Option<std::string::String> as Clone>::clone(copy _11) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53573Entry : Entry :=
  ⟨53573, [
    ⟨.analysis, .other .library r###"_4 = <impl Into<String> as Into<std::string::String>>::into(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53596Entry : Entry :=
  ⟨53596, [
    ⟨.analysis, .site 151⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53612Entry : Entry :=
  ⟨53612, [
    ⟨.analysis, .site 152⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53628Entry : Entry :=
  ⟨53628, [
    ⟨.analysis, .other .library r###"_4 = <impl Into<String> as Into<std::string::String>>::into(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop((_1.4: std::option::Option<std::string::String>)) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53651Entry : Entry :=
  ⟨53651, [
    ⟨.analysis, .other .library r###"_2 = std::option::Option::<std::string::String>::is_none(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb5, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .library r###"_5 = <str as ToOwned>::to_owned(move _6) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop((_1.4: std::option::Option<std::string::String>)) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53696Entry : Entry :=
  ⟨53696, [
    ⟨.analysis, .site 153⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53713Entry : Entry :=
  ⟨53713, [
    ⟨.analysis, .site 154⟩,
    ⟨.analysis, .site 155⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53732Entry : Entry :=
  ⟨53732, [
    ⟨.analysis, .site 156⟩,
    ⟨.analysis, .site 157⟩,
    ⟨.analysis, .other .library r###"_5 = <Result<Expr, FrontendError> as Try>::branch(move _6) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 158⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _9) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _13) -> [1: bb8, 0: bb17, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .library r###"_23 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _36) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_19 = Arguments::<'_>::new::<24, 1>(move _24, copy _25) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_18 = format(move _19) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_17 = must_use::<std::string::String>(move _18) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_28 = char::methods::<impl char>::len_utf8(copy _15) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_29.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _14, move _28) -> [success: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .site 159⟩,
    ⟨.analysis, .site 160⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .site 161⟩,
    ⟨.analysis, .other .library r###"_30 = <Result<(), FrontendError> as Try>::branch(move _31) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _33) -> [0: bb20, 1: bb21, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_3) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _34) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_3) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53936Entry : Entry :=
  ⟨53936, [
    ⟨.analysis, .other .library r###"_4 = core::str::<impl str>::char_indices(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = <CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53957Entry : Entry :=
  ⟨53957, [
    ⟨.analysis, .other .library r###"_3 = <Vec<(usize, char)> as Deref>::deref(move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_2 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _3, move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = std::option::Option::<&(usize, char)>::copied(move _2) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin53984Entry : Entry :=
  ⟨53984, [
    ⟨.analysis, .other .library r###"_4 = <Vec<(usize, char)> as Deref>::deref(move _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_8.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, copy _2) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _4, move _6) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = std::option::Option::<&(usize, char)>::copied(move _3) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin54020Entry : Entry :=
  ⟨54020, [
    ⟨.analysis, .site 162⟩,
    ⟨.analysis, .other .library r###"_3 = std::option::Option::<(usize, char)>::is_some(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb5, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_5.1: bool), "attempt to compute `{} + {}`, which would overflow", copy ((*_1).2: usize), const 1_usize) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin54060Entry : Entry :=
  ⟨54060, [
    ⟨.analysis, .site 163⟩,
    ⟨.analysis, .site 164⟩,
    ⟨.analysis, .other .library r###"_4 = core::str::<impl str>::len(copy _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = std::option::Option::<usize>::unwrap_or(move _2, move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin54090Entry : Entry :=
  ⟨54090, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin54102Entry : Entry :=
  ⟨54102, [
    ⟨.analysis, .site 165⟩,
    ⟨.analysis, .other .library r###"_6 = Box::<[Expr; 1]>::new_uninit() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 166⟩,
    ⟨.analysis, .other .library r###"_7 = <Result<Expr, FrontendError> as Try>::branch(move _8) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb6, 1: bb7, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _46, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[ast::Expr; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _43) -> [success: bb40, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _10) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_6) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb10;"###⟩,
    ⟨.analysis, .site 167⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _15) -> [1: bb13, 0: bb12, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (((_13 as Some).0: (usize, char)).1: char)) -> [124: bb14, otherwise: bb12];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb23, otherwise: bb16];"###⟩,
    ⟨.analysis, .site 168⟩,
    ⟨.analysis, .site 169⟩,
    ⟨.analysis, .other .library r###"_19 = <Result<Expr, FrontendError> as Try>::branch(move _20) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _21) -> [0: bb20, 1: bb21, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .library r###"_17 = Vec::<Expr>::push(move _18, copy _23) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _22) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_27 = <Vec<Expr> as Deref>::deref(move _28) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_26 = core::slice::<impl [Expr]>::last(copy _27) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .site 170⟩,
    ⟨.analysis, .other .library r###"_24 = std::option::Option::<usize>::unwrap_or(move _25, copy _2) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_30 = Vec::<Expr>::len(move _31) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _29) -> [0: bb32, otherwise: bb29];"###⟩,
    ⟨.analysis, .other .library r###"_33 = Vec::<Expr>::pop(move _34) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_32 = std::option::Option::<Expr>::expect(move _33, move _35) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb35;"###⟩,
    ⟨.analysis, .site 171⟩,
    ⟨.analysis, .site 172⟩,
    ⟨.analysis, .other .jump r###"goto -> bb35;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _40) -> [0: bb36, otherwise: bb39];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb38;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb38;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _52, "null pointer dereference occurred") -> [success: bb41, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = std::boxed::box_assume_init_into_vec_unsafe::<Expr, 1>(move _5) -> [return: bb9, unwind unreachable];"###⟩]⟩

def pin54401Entry : Entry :=
  ⟨54401, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin54411Entry : Entry :=
  ⟨54411, [
    ⟨.analysis, .site 173⟩,
    ⟨.analysis, .other .library r###"_4 = Vec::<Expr>::new() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .site 174⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [1: bb5, 0: bb16, otherwise: bb12];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _8) -> [41: bb7, 124: bb7, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb9, otherwise: bb16];"###⟩,
    ⟨.analysis, .site 175⟩,
    ⟨.analysis, .other .library r###"_12 = <Result<Expr, FrontendError> as Try>::branch(move _13) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _14) -> [0: bb13, 1: bb14, otherwise: bb12];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_10 = Vec::<Expr>::push(move _11, copy _16) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _15) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_20 = <Vec<Expr> as Deref>::deref(move _21) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_19 = core::slice::<impl [Expr]>::last(copy _20) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .site 176⟩,
    ⟨.analysis, .other .library r###"_17 = std::option::Option::<usize>::unwrap_or(move _18, copy _2) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_22 = Vec::<Expr>::len(move _23) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _22) -> [0: bb24, 1: bb23, otherwise: bb22];"###⟩,
    ⟨.analysis, .site 177⟩,
    ⟨.analysis, .other .library r###"_28 = Vec::<Expr>::pop(move _29) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .site 178⟩,
    ⟨.analysis, .site 179⟩,
    ⟨.analysis, .other .jump r###"goto -> bb31;"###⟩,
    ⟨.analysis, .other .library r###"_27 = std::option::Option::<Expr>::expect(move _28, move _30) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb31;"###⟩,
    ⟨.analysis, .site 180⟩,
    ⟨.analysis, .other .jump r###"goto -> bb31;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _35) -> [0: bb32, otherwise: bb35];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb34;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb34;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb32, unwind unreachable];"###⟩]⟩

def pin54647Entry : Entry :=
  ⟨54647, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin54657Entry : Entry :=
  ⟨54657, [
    ⟨.analysis, .site 181⟩,
    ⟨.analysis, .other .library r###"_3 = <Result<Expr, FrontendError> as Try>::branch(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [0: bb4, 1: bb5, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 182⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _6) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _13) -> [1: bb7, 0: bb8, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _10) -> [42: bb13, 43: bb12, 63: bb11, 123: bb10, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb61;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb61;"###⟩,
    ⟨.analysis, .site 183⟩,
    ⟨.analysis, .site 184⟩,
    ⟨.analysis, .site 185⟩,
    ⟨.analysis, .site 186⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_21.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _9, const 1_usize) -> [success: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb24;"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_25.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _9, const 1_usize) -> [success: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb24;"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_29.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _9, const 1_usize) -> [success: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb24;"###⟩,
    ⟨.analysis, .other .library r###"_30 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as Try>::branch(move _31) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _32) -> [0: bb22, 1: bb23, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb24;"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _33) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨.analysis, .site 187⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _38) -> [1: bb26, 0: bb36, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (((_36 as Some).0: (usize, char)).1: char)) -> [63: bb27, 43: bb27, otherwise: bb36];"###⟩,
    ⟨.analysis, .other .library r###"_49 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _86) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_45 = Arguments::<'_>::new::<58, 1>(move _50, copy _51) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_44 = format(move _45) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_43 = must_use::<std::string::String>(move _44) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_54.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _39, const 1_usize) -> [success: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .site 188⟩,
    ⟨.analysis, .site 189⟩,
    ⟨.analysis, .site 190⟩,
    ⟨.analysis, .other .jump r###"goto -> bb61;"###⟩,
    ⟨.analysis, .site 191⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _58) -> [1: bb39, 0: bb38, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb41;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (((_56 as Some).0: (usize, char)).1: char)) -> [42: bb40, 43: bb40, 63: bb40, 123: bb40, otherwise: bb38];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb41;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _55) -> [0: bb53, otherwise: bb42];"###⟩,
    ⟨.analysis, .site 192⟩,
    ⟨.analysis, .other .library r###"_61 = std::option::Option::<(usize, char)>::expect(move _62, move _64) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_72 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _87) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_68 = Arguments::<'_>::new::<47, 1>(move _73, copy _74) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_67 = format(move _68) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_66 = must_use::<std::string::String>(move _67) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_77 = char::methods::<impl char>::len_utf8(copy _60) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_78.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _59, move _77) -> [success: bb50, unwind unreachable];"###⟩,
    ⟨.analysis, .site 193⟩,
    ⟨.analysis, .site 194⟩,
    ⟨.analysis, .other .jump r###"goto -> bb61;"###⟩,
    ⟨.analysis, .site 195⟩,
    ⟨.analysis, .site 196⟩,
    ⟨.analysis, .other .library r###"_84 = Box::<Expr>::new(move _85) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨.analysis, .site 197⟩,
    ⟨.analysis, .other .jump r###"goto -> bb59;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb59;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _88) -> [0: bb58, otherwise: bb60];"###⟩]⟩

def pin55151Entry : Entry :=
  ⟨55151, [
    ⟨.analysis, .site 198⟩,
    ⟨.analysis, .other .library r###"_3 = std::option::Option::<(usize, char)>::expect(move _4, move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 199⟩,
    ⟨.analysis, .other .library r###"_9 = <Result<std::option::Option<usize>, FrontendError> as Try>::branch(move _10) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _11) -> [0: bb6, 1: bb7, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 200⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _12) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = <Result<usize, FrontendError> as Try>::branch(move _8) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _17) -> [0: bb10, 1: bb11, otherwise: bb5];"###⟩,
    ⟨.analysis, .site 201⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _18) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _23) -> [0: bb14, 1: bb13, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (((_21 as Some).0: (usize, char)).1: char)) -> [125: bb17, 44: bb16, otherwise: bb15];"###⟩,
    ⟨.analysis, .other .library r###"_48 = core::str::<impl str>::len(copy _119) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_39 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _120) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .site 202⟩,
    ⟨.analysis, .other .jump r###"goto -> bb34;"###⟩,
    ⟨.analysis, .site 203⟩,
    ⟨.analysis, .other .library r###"_25 = <Result<std::option::Option<usize>, FrontendError> as Try>::branch(move _26) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _27) -> [0: bb21, 1: bb22, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb34;"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _28) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_35 = Arguments::<'_>::new::<30, 1>(move _40, copy _41) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_34 = format(move _35) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_33 = must_use::<std::string::String>(move _34) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_44 = char::methods::<impl char>::len_utf8(copy _31) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_45.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _30, move _44) -> [success: bb28, unwind unreachable];"###⟩,
    ⟨.analysis, .site 204⟩,
    ⟨.analysis, .site 205⟩,
    ⟨.analysis, .other .jump r###"goto -> bb77;"###⟩,
    ⟨.analysis, .site 206⟩,
    ⟨.analysis, .site 207⟩,
    ⟨.analysis, .other .jump r###"goto -> bb77;"###⟩,
    ⟨.analysis, .site 208⟩,
    ⟨.analysis, .site 209⟩,
    ⟨.analysis, .other .library r###"_51 = <Result<(usize, char), FrontendError> as Try>::branch(move _52) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _56) -> [0: bb38, 1: bb39, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _59) -> [0: bb49, otherwise: bb40];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _57) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_67 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _122) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_63 = Arguments::<'_>::new::<23, 1>(move _68, copy _69) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_62 = format(move _63) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_61 = must_use::<std::string::String>(move _62) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_72 = char::methods::<impl char>::len_utf8(copy _50) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_73.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, move _72) -> [success: bb46, unwind unreachable];"###⟩,
    ⟨.analysis, .site 210⟩,
    ⟨.analysis, .site 211⟩,
    ⟨.analysis, .other .jump r###"goto -> bb77;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _74) -> [1: bb51, 0: bb50, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _98) -> [0: bb75, otherwise: bb66];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _76) -> [0: bb56, otherwise: bb52];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_80.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb53, unwind unreachable];"###⟩,
    ⟨.analysis, .site 212⟩,
    ⟨.analysis, .site 213⟩,
    ⟨.analysis, .other .jump r###"goto -> bb77;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _81) -> [0: bb75, otherwise: bb57];"###⟩,
    ⟨.analysis, .other .library r###"_91 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _126) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_92 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _127) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_86 = Arguments::<'_>::new::<59, 2>(move _93, copy _94) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_85 = format(move _86) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_84 = must_use::<std::string::String>(move _85) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_97.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb63, unwind unreachable];"###⟩,
    ⟨.analysis, .site 214⟩,
    ⟨.analysis, .site 215⟩,
    ⟨.analysis, .other .jump r###"goto -> bb77;"###⟩,
    ⟨.analysis, .other .library r###"_108 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _129) -> [return: bb67, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_109 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _130) -> [return: bb68, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_103 = Arguments::<'_>::new::<59, 2>(move _110, copy _111) -> [return: bb69, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_102 = format(move _103) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_101 = must_use::<std::string::String>(move _102) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_114.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb72, unwind unreachable];"###⟩,
    ⟨.analysis, .site 216⟩,
    ⟨.analysis, .site 217⟩,
    ⟨.analysis, .other .jump r###"goto -> bb77;"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_118.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb76, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb77;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin55812Entry : Entry :=
  ⟨55812, [
    ⟨.analysis, .site 218⟩,
    ⟨.analysis, .site 219⟩,
    ⟨.analysis, .site 220⟩,
    ⟨.analysis, .site 221⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin55859Entry : Entry :=
  ⟨55859, [
    ⟨.analysis, .other .library r###"_4 = core::str::<impl str>::len(copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 222⟩,
    ⟨.analysis, .site 223⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin55894Entry : Entry :=
  ⟨55894, [
    ⟨.analysis, .site 224⟩,
    ⟨.analysis, .other .jump r###"goto -> bb2;"###⟩,
    ⟨.analysis, .site 225⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [1: bb4, 0: bb14, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .library r###"_12 = char::methods::<impl char>::to_digit(copy _10, const 10_u32) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _13) -> [1: bb6, 0: bb14, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .library r###"_17 = core::num::<impl usize>::checked_mul(move _18, const 10_usize) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .site 226⟩,
    ⟨.analysis, .site 227⟩,
    ⟨.analysis, .other .library r###"_14 = <Result<usize, FrontendError> as Try>::branch(move _15) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _25) -> [0: bb12, 1: bb13, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 228⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<std::option::Option<usize>, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _26) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_29 = core::bool::<impl bool>::then_some::<usize>(move _30, move _31) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb16;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin56047Entry : Entry :=
  ⟨56047, [
    ⟨.analysis, .other .library r###"_0 = core::num::<impl usize>::checked_add(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin56067Entry : Entry :=
  ⟨56067, [
    ⟨.analysis, .other .library r###"_7 = char::methods::<impl char>::len_utf8(move _8) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_9.1: bool), "attempt to compute `{} + {}`, which would overflow", move _6, move _7) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 229⟩,
    ⟨.analysis, .site 230⟩,
    ⟨.analysis, .site 231⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin56131Entry : Entry :=
  ⟨56131, [
    ⟨.analysis, .site 232⟩,
    ⟨.analysis, .site 233⟩,
    ⟨.analysis, .other .library r###"_4 = <Result<(usize, char), FrontendError> as Try>::branch(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_12 = char::methods::<impl char>::len_utf8(copy _3) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _9) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _2, move _12) -> [success: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _3) -> [40: bb17, 91: bb16, 46: bb15, 92: bb14, 94: bb13, 36: bb12, 42: bb11, 43: bb11, 63: bb11, 123: bb11, 41: bb10, otherwise: bb9];"###⟩,
    ⟨.analysis, .site 234⟩,
    ⟨.analysis, .site 235⟩,
    ⟨.analysis, .other .library r###"_80 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _89) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨.analysis, .site 236⟩,
    ⟨.analysis, .site 237⟩,
    ⟨.analysis, .site 238⟩,
    ⟨.analysis, .site 239⟩,
    ⟨.analysis, .site 240⟩,
    ⟨.analysis, .site 241⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _17) -> [1: bb20, 0: bb19, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (((_15 as Some).0: (usize, char)).1: char)) -> [63: bb21, otherwise: bb19];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _14) -> [0: bb30, otherwise: bb23];"###⟩,
    ⟨.analysis, .site 242⟩,
    ⟨.analysis, .other .library r###"_19 = std::option::Option::<(usize, char)>::expect(move _20, move _22) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_27.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _18, const 1_usize) -> [success: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .site 243⟩,
    ⟨.analysis, .site 244⟩,
    ⟨.analysis, .site 245⟩,
    ⟨.analysis, .other .jump r###"goto -> bb71;"###⟩,
    ⟨.analysis, .site 246⟩,
    ⟨.analysis, .other .library r###"_29 = <Result<Expr, FrontendError> as Try>::branch(move _30) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _31) -> [0: bb33, 1: bb34, otherwise: bb4];"###⟩,
    ⟨.analysis, .site 247⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _32) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨.analysis, .site 248⟩,
    ⟨.analysis, .site 249⟩,
    ⟨.analysis, .other .jump r###"goto -> bb70;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _40) -> [1: bb39, 0: bb40, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _41) -> [0: bb50, otherwise: bb41];"###⟩,
    ⟨.analysis, .other .library r###"_36 = core::str::<impl str>::len(copy _92) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_49 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _93) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_45 = Arguments::<'_>::new::<23, 1>(move _50, copy _51) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_44 = format(move _45) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_43 = must_use::<std::string::String>(move _44) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_54 = char::methods::<impl char>::len_utf8(copy _38) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_55.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _37, move _54) -> [success: bb47, unwind unreachable];"###⟩,
    ⟨.analysis, .site 250⟩,
    ⟨.analysis, .site 251⟩,
    ⟨.analysis, .other .jump r###"goto -> bb70;"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_60.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _37, const 1_usize) -> [success: bb51, unwind unreachable];"###⟩,
    ⟨.analysis, .site 252⟩,
    ⟨.analysis, .site 253⟩,
    ⟨.analysis, .other .jump r###"goto -> bb71;"###⟩,
    ⟨.analysis, .site 254⟩,
    ⟨.analysis, .site 255⟩,
    ⟨.analysis, .other .jump r###"goto -> bb71;"###⟩,
    ⟨.analysis, .site 256⟩,
    ⟨.analysis, .other .jump r###"goto -> bb71;"###⟩,
    ⟨.analysis, .site 257⟩,
    ⟨.analysis, .other .jump r###"goto -> bb71;"###⟩,
    ⟨.analysis, .other .library r###"_76 = Arguments::<'_>::new::<37, 1>(move _81, copy _82) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_75 = format(move _76) -> [return: bb63, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_74 = must_use::<std::string::String>(move _75) -> [return: bb64, unwind unreachable];"###⟩,
    ⟨.analysis, .site 258⟩,
    ⟨.analysis, .site 259⟩,
    ⟨.analysis, .other .jump r###"goto -> bb71;"###⟩,
    ⟨.analysis, .site 260⟩,
    ⟨.analysis, .other .jump r###"goto -> bb71;"###⟩,
    ⟨.analysis, .site 261⟩,
    ⟨.analysis, .other .drop r###"drop(_28) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin56668Entry : Entry :=
  ⟨56668, [
    ⟨.analysis, .other .library r###"_3 = core::str::<impl str>::len(copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = core::str::<impl str>::len(copy _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 262⟩,
    ⟨.analysis, .site 263⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin56705Entry : Entry :=
  ⟨56705, [
    ⟨.analysis, .other .library r###"_6 = <Vec<(usize, char)> as Deref>::deref(move _7) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_8 = core::num::<impl usize>::saturating_sub(move _9, const 1_usize) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_5 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _6, move _8) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .site 264⟩,
    ⟨.analysis, .other .library r###"_3 = std::option::Option::<usize>::unwrap_or(move _4, const 0_usize) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .site 265⟩,
    ⟨.analysis, .site 266⟩,
    ⟨.analysis, .site 267⟩,
    ⟨.analysis, .other .jump r###"goto -> bb63;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _16) -> [1: bb10, 0: bb11, otherwise: bb64];"###⟩,
    ⟨.analysis, .other .library r###"_19 = char::methods::<impl char>::len_utf8(copy _14) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_12 = core::str::<impl str>::len(copy _60) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_20.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _13, move _19) -> [success: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .site 268⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _14) -> [100: bb21, 68: bb20, 119: bb19, 87: bb18, 115: bb17, 83: bb16, otherwise: bb15];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb31;"###⟩,
    ⟨.analysis, .site 269⟩,
    ⟨.analysis, .site 270⟩,
    ⟨.analysis, .site 271⟩,
    ⟨.analysis, .site 272⟩,
    ⟨.analysis, .site 273⟩,
    ⟨.analysis, .site 274⟩,
    ⟨.analysis, .other .jump r###"goto -> bb31;"###⟩,
    ⟨.analysis, .site 275⟩,
    ⟨.analysis, .other .drop r###"drop(_25) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb31;"###⟩,
    ⟨.analysis, .site 276⟩,
    ⟨.analysis, .other .drop r###"drop(_30) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb31;"###⟩,
    ⟨.analysis, .site 277⟩,
    ⟨.analysis, .other .drop r###"drop(_35) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _37) -> [1: bb32, 0: bb34, otherwise: bb64];"###⟩,
    ⟨.analysis, .site 278⟩,
    ⟨.analysis, .other .jump r###"goto -> bb63;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _14) -> [110: bb48, 114: bb47, 116: bb46, 48: bb45, 98: bb44, 65: bb43, 122: bb42, 90: bb41, 71: bb40, 92: bb39, 46: bb39, 43: bb39, 42: bb39, 63: bb39, 40: bb39, 41: bb39, 91: bb39, 93: bb39, 123: bb39, 125: bb39, 124: bb39, 94: bb39, 36: bb39, 45: bb39, 47: bb39, otherwise: bb36];"###⟩,
    ⟨.analysis, .other .library r###"_55 = core::fmt::rt::Argument::<'_>::new_display::<char>(copy _64) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _42) -> [0: bb35, otherwise: bb38];"###⟩,
    ⟨.analysis, .site 279⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _43) -> [0: bb35, otherwise: bb37];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb62;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _2) -> [0: bb54, otherwise: bb35];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _2) -> [0: bb54, otherwise: bb35];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _2) -> [0: bb54, otherwise: bb35];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _2) -> [0: bb54, otherwise: bb35];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _2) -> [0: bb51, otherwise: bb50];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb62;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb62;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb62;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb62;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb63;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb62;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _2) -> [0: bb52, otherwise: bb35];"###⟩,
    ⟨.analysis, .site 280⟩,
    ⟨.analysis, .other .jump r###"goto -> bb63;"###⟩,
    ⟨.analysis, .site 281⟩,
    ⟨.analysis, .other .jump r###"goto -> bb63;"###⟩,
    ⟨.analysis, .other .library r###"_51 = Arguments::<'_>::new::<29, 1>(move _56, copy _57) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_50 = format(move _51) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_49 = must_use::<std::string::String>(move _50) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨.analysis, .site 282⟩,
    ⟨.analysis, .site 283⟩,
    ⟨.analysis, .other .jump r###"goto -> bb63;"###⟩,
    ⟨.analysis, .site 284⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩]⟩

def pin57145Entry : Entry :=
  ⟨57145, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin57159Entry : Entry :=
  ⟨57159, [
    ⟨.analysis, .site 285⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb10, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [0: bb10, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .library r###"_17 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _23) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_13 = Arguments::<'_>::new::<63, 1>(move _18, copy _19) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_12 = format(move _13) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_11 = must_use::<std::string::String>(move _12) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .site 286⟩,
    ⟨.analysis, .site 287⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .site 288⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin57271Entry : Entry :=
  ⟨57271, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin57282Entry : Entry :=
  ⟨57282, [
    ⟨.analysis, .site 289⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [1: bb3, 0: bb2, otherwise: bb30];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (((_5 as Some).0: (usize, char)).1: char)) -> [94: bb4, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb8, otherwise: bb6];"###⟩,
    ⟨.analysis, .site 290⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .site 291⟩,
    ⟨.analysis, .other .jump r###"goto -> bb11;"###⟩,
    ⟨.analysis, .site 292⟩,
    ⟨.analysis, .site 293⟩,
    ⟨.analysis, .site 294⟩,
    ⟨.analysis, .other .jump r###"goto -> bb75;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _18) -> [1: bb16, 0: bb17, otherwise: bb30];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _19) -> [0: bb27, otherwise: bb18];"###⟩,
    ⟨.analysis, .other .library r###"_13 = core::str::<impl str>::len(copy _95) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _20) -> [0: bb27, otherwise: bb19];"###⟩,
    ⟨.analysis, .site 295⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _23) -> [0: bb22, otherwise: bb21];"###⟩,
    ⟨.analysis, .site 296⟩,
    ⟨.analysis, .site 297⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_33.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _14, const 1_usize) -> [success: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .site 298⟩,
    ⟨.analysis, .site 299⟩,
    ⟨.analysis, .other .jump r###"goto -> bb75;"###⟩,
    ⟨.analysis, .site 300⟩,
    ⟨.analysis, .other .library r###"_35 = <Result<ClassAtom, FrontendError> as Try>::branch(move _36) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _38) -> [0: bb31, 1: bb32, otherwise: bb30];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 301⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _39) -> [return: bb75, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _44) -> [1: bb35, 0: bb34, otherwise: bb30];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb37;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (((_42 as Some).0: (usize, char)).1: char)) -> [45: bb36, otherwise: bb34];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb37;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _41) -> [0: bb69, otherwise: bb38];"###⟩,
    ⟨.analysis, .site 302⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _48) -> [0: bb42, 1: bb41, otherwise: bb30];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb43;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy (((_46 as Some).0: (usize, char)).1: char)) -> [93: bb42, otherwise: bb40];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb43;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _45) -> [0: bb44, otherwise: bb69];"###⟩,
    ⟨.analysis, .site 303⟩,
    ⟨.analysis, .other .library r###"_50 = std::option::Option::<(usize, char)>::expect(move _51, move _52) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨.analysis, .site 304⟩,
    ⟨.analysis, .other .library r###"_54 = <Result<ClassAtom, FrontendError> as Try>::branch(move _55) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _56) -> [0: bb49, 1: bb50, otherwise: bb30];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _66) -> [1: bb52, 0: bb51, otherwise: bb30];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _57) -> [return: bb74, unwind unreachable];"###⟩,
    ⟨.analysis, .site 305⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _65) -> [1: bb53, 0: bb51, otherwise: bb30];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _72) -> [0: bb57, otherwise: bb56];"###⟩,
    ⟨.analysis, .site 306⟩,
    ⟨.analysis, .other .jump r###"goto -> bb73;"###⟩,
    ⟨.analysis, .other .library r###"_81 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _98) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨.analysis, .site 307⟩,
    ⟨.analysis, .other .library r###"_82 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _99) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_76 = Arguments::<'_>::new::<31, 2>(move _83, copy _84) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_75 = format(move _76) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_74 = must_use::<std::string::String>(move _75) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨.analysis, .site 308⟩,
    ⟨.analysis, .site 309⟩,
    ⟨.analysis, .other .jump r###"goto -> bb73;"###⟩,
    ⟨.analysis, .site 310⟩,
    ⟨.analysis, .other .drop r###"drop(_9) -> [return: bb67, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_91) -> [return: bb68, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_53) -> [return: bb72, unwind unreachable];"###⟩,
    ⟨.analysis, .site 311⟩,
    ⟨.analysis, .other .drop r###"drop(_9) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb72;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_34) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_53) -> [return: bb74, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_34) -> [return: bb75, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_9) -> [return: bb76, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin57855Entry : Entry :=
  ⟨57855, [
    ⟨.analysis, .site 312⟩,
    ⟨.analysis, .site 313⟩,
    ⟨.analysis, .other .library r###"_6 = <Result<(usize, char), FrontendError> as Try>::branch(move _7) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _11) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_16 = char::methods::<impl char>::len_utf8(copy _5) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _12) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_17.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _4, move _16) -> [success: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .site 314⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _18) -> [0: bb13, otherwise: bb10];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _3) -> [0: bb11, otherwise: bb13];"###⟩,
    ⟨.analysis, .site 315⟩,
    ⟨.analysis, .other .jump r###"goto -> bb32;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _20) -> [0: bb15, otherwise: bb14];"###⟩,
    ⟨.analysis, .site 316⟩,
    ⟨.analysis, .site 317⟩,
    ⟨.analysis, .other .library r###"_22 = <Result<Expr, FrontendError> as Try>::branch(move _23) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _24) -> [0: bb18, 1: bb19, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _27) -> [1: bb22, 2: bb21, otherwise: bb20];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _25) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_36 = Arguments::<'_>::from_str_nonconst(const "internal error: entered unreachable code: escape only returns literal or charset") -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb31;"###⟩,
    ⟨.analysis, .site 318⟩,
    ⟨.analysis, .other .jump r###"goto -> bb31;"###⟩,
    ⟨.analysis, .other .panic r###"_35 = panic_fmt(move _36) -> unwind unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_38 = <Result<Expr, FrontendError> as Try>::branch(move _39) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _41) -> [0: bb27, 1: bb28, otherwise: bb4];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_37) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _42) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .site 319⟩,
    ⟨.analysis, .other .jump r###"goto -> bb32;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _46) -> [2: bb32, otherwise: bb33];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop((_21.0: ast::ExprKind)) -> [return: bb32, unwind unreachable];"###⟩]⟩

def pin58128Entry : Entry :=
  ⟨58128, [
    ⟨.analysis, .other .library r###"_4 = core::str::<impl str>::len(copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 320⟩,
    ⟨.analysis, .site 321⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin58163Entry : Entry :=
  ⟨58163, [
    ⟨.analysis, .site 322⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin58181Entry : Entry :=
  ⟨58181, [
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [3: bb3, 6: bb2, 7: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .site 323⟩,
    ⟨.analysis, .other .jump r###"goto -> bb25;"###⟩,
    ⟨.analysis, .other .library r###"_8 = <Vec<Expr> as Deref>::deref(copy _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = core::slice::<impl [Expr]>::iter(copy _8) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_6 = <std::slice::Iter<'_, Expr> as Iterator>::enumerate(move _7) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_5 = <Enumerate<std::slice::Iter<'_, Expr>> as IntoIterator>::into_iter(move _6) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .library r###"_10 = <Enumerate<std::slice::Iter<'_, Expr>> as Iterator>::next(copy _11) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb12, 1: bb11, otherwise: bb10];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _16) -> [6: bb15, 7: bb14, otherwise: bb13];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb25;"###⟩,
    ⟨.analysis, .site 324⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_20.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _13, const 1_usize) -> [success: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _17) -> [0: bb16, otherwise: bb8];"###⟩,
    ⟨.analysis, .site 325⟩,
    ⟨.analysis, .other .library r###"_21 = Vec::<Expr>::len(copy _4) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _18) -> [0: bb19, otherwise: bb8];"###⟩,
    ⟨.analysis, .site 326⟩,
    ⟨.analysis, .other .jump r###"goto -> bb25;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb25;"###⟩,
    ⟨.analysis, .other .library r###"_26 = <Result<(), FrontendError> as Try>::branch(move _27) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _28) -> [0: bb8, 1: bb24, otherwise: bb10];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _29) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin58374Entry : Entry :=
  ⟨58374, [
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [3: bb4, 4: bb3, 5: bb2, 6: bb5, 7: bb5, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb17;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _26, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _23) -> [success: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .site 327⟩,
    ⟨.analysis, .other .jump r###"goto -> bb17;"###⟩,
    ⟨.analysis, .other .library r###"_7 = <&Vec<Expr> as IntoIterator>::into_iter(move _8) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .library r###"_10 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _11) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb13, 1: bb12, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 328⟩,
    ⟨.analysis, .other .jump r###"goto -> bb17;"###⟩,
    ⟨.analysis, .other .library r###"_14 = <Result<(), FrontendError> as Try>::branch(move _15) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _16) -> [0: bb9, 1: bb16, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _17) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _31, "null reference produced") -> [success: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .site 329⟩]⟩

def pin64098Entry : Entry :=
  ⟨64098, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin64521Entry : Entry :=
  ⟨64521, [
    ⟨.analysis, .other .library r###"_5 = <std::string::String as Deref>::deref(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = core::str::<impl str>::chars(copy _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = <Chars<'_> as Iterator>::count(move _4) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = <impl Into<String> as Into<std::string::String>>::into(copy _2) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin65289Entry : Entry :=
  ⟨65289, [
    ⟨.analysis, .other .library r###"_1 = <u128 as Default>::default() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_2 = <u128 as Default>::default() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = <u128 as Default>::default() -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = <u128 as Default>::default() -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_5 = <u128 as Default>::default() -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_6 = <u128 as Default>::default() -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = <u128 as Default>::default() -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin65743Entry : Entry :=
  ⟨65743, [
    ⟨.analysis, .other .guard r###"assert(!move (_8.1: bool), "attempt to compute `{} + {}`, which would overflow", move _6, move _7) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_10.1: bool), "attempt to compute `{} + {}`, which would overflow", move _5, move _9) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_12.1: bool), "attempt to compute `{} + {}`, which would overflow", move _4, move _11) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_14.1: bool), "attempt to compute `{} + {}`, which would overflow", move _3, move _13) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_16.1: bool), "attempt to compute `{} + {}`, which would overflow", move _2, move _15) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin66940Entry : Entry :=
  ⟨66940, [
    ⟨.analysis, .other .library r###"_2 = <std::string::String as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin67787Entry : Entry :=
  ⟨67787, [
    ⟨.analysis, .other .library r###"_4 = <std::string::String as Clone>::clone(copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_6 = <std::string::String as Clone>::clone(copy _7) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 330⟩,
    ⟨.analysis, .site 331⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72094Entry : Entry :=
  ⟨72094, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72104Entry : Entry :=
  ⟨72104, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72113Entry : Entry :=
  ⟨72113, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72123Entry : Entry :=
  ⟨72123, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin33070Entry : Entry :=
  ⟨33070, [
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .codec r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Alphabet", const 1_u32, const "unicode") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .codec r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Alphabet", const 0_u32, const "ascii") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin35225Entry : Entry :=
  ⟨35225, [
    ⟨.analysis, .other .guard r###"assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", move _12, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_14.1: bool), "attempt to compute `{} + {}`, which would overflow", move _11, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_15.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, const 1_usize) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_16.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_17.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_18.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, const 1_usize) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .codec r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "Config", move _6) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _19) -> [0: bb10, 1: bb11, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 332⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _20) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_22 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _23) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _26) -> [0: bb14, 1: bb15, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .codec r###"_29 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _30, const "max_product_states", copy _31) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _27) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_28 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _29) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _32) -> [0: bb18, 1: bb19, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .codec r###"_35 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u64>(copy _36, const "timeout_ms", copy _37) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _33) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_34 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _35) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _38) -> [0: bb22, 1: bb23, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .codec r###"_41 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _42, const "max_repeat", copy _43) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _39) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_40 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _41) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _44) -> [0: bb26, 1: bb27, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .codec r###"_47 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<bool>(copy _48, const "dot_matches_newline", copy _49) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _45) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_46 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _47) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _50) -> [0: bb30, 1: bb31, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .codec r###"_53 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<i32>(copy _54, const "ci_exit_code", copy _55) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _51) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_52 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _53) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _56) -> [0: bb34, 1: bb35, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .codec r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _58) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _57) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_3) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin32523Entry : Entry :=
  ⟨32523, [
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .library r###"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin4681Entry : Entry :=
  ⟨4681, [
    ⟨.analysis, .site 333⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin4693Entry : Entry :=
  ⟨4693, [
    ⟨.analysis, .site 334⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin4715Entry : Entry :=
  ⟨4715, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin5218Entry : Entry :=
  ⟨5218, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin5232Entry : Entry :=
  ⟨5232, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7007Entry : Entry :=
  ⟨7007, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7137Entry : Entry :=
  ⟨7137, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7145Entry : Entry :=
  ⟨7145, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7159Entry : Entry :=
  ⟨7159, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7173Entry : Entry :=
  ⟨7173, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7452Entry : Entry :=
  ⟨7452, [
    ⟨.analysis, .other .library r###"_3 = core::str::<impl str>::chars(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_2 = <Chars<'_> as Iterator>::rev(move _3) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Rev<Chars<'_>> as Iterator>::collect::<std::string::String>(move _2) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin7475Entry : Entry :=
  ⟨7475, [
    ⟨.analysis, .other .library r###"_2 = std::option::Option::<std::string::String>::as_mut(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [1: bb2, 0: bb6, otherwise: bb7];"###⟩,
    ⟨.analysis, .other .library r###"_7 = <std::string::String as Deref>::deref(move _8) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .site 335⟩,
    ⟨.analysis, .other .drop r###"drop((*_5)) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb6;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩]⟩

def pin23196Entry : Entry :=
  ⟨23196, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23204Entry : Entry :=
  ⟨23204, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23218Entry : Entry :=
  ⟨23218, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23264Entry : Entry :=
  ⟨23264, [
    ⟨.analysis, .site 336⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23318Entry : Entry :=
  ⟨23318, [
    ⟨.analysis, .site 337⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23336Entry : Entry :=
  ⟨23336, [
    ⟨.analysis, .site 338⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23352Entry : Entry :=
  ⟨23352, [
    ⟨.analysis, .other .library r###"_1 = Vec::<Reg>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23366Entry : Entry :=
  ⟨23366, [
    ⟨.analysis, .site 339⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .site 340⟩,
    ⟨.analysis, .other .library r###"_7 = Box::<[Reg; 1]>::new_uninit() -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _15, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _12) -> [success: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _9) -> [0: bb10, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_1) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _21, "null pointer dereference occurred") -> [success: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_6 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 1>(copy _7) -> [return: bb8, unwind unreachable];"###⟩]⟩

def pin23471Entry : Entry :=
  ⟨23471, [
    ⟨.analysis, .other .library r###"_0 = Vec::<Reg>::is_empty(move _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23486Entry : Entry :=
  ⟨23486, [
    ⟨.analysis, .other .library r###"_4 = <Vec<Reg> as Deref>::deref(move _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = core::slice::<impl [Reg]>::iter(copy _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 341⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23566Entry : Entry :=
  ⟨23566, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_13 = <Rc<RawForm> as Clone>::clone(copy _11) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_10 = <Rc<Vec<RawForm>> as Clone>::clone(copy _9) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = <Rc<RawForm> as Clone>::clone(copy _5) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .site 342⟩,
    ⟨.analysis, .other .jump r###"goto -> bb13;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb13;"###⟩,
    ⟨.analysis, .other .library r###"_8 = <Rc<RawForm> as Clone>::clone(copy _6) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb13;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb13;"###⟩,
    ⟨.analysis, .site 343⟩,
    ⟨.analysis, .other .jump r###"goto -> bb13;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23666Entry : Entry :=
  ⟨23666, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin23675Entry : Entry :=
  ⟨23675, [
    ⟨.analysis, .site 344⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _7) -> [0: bb8, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_1) -> [return: bb8, unwind unreachable];"###⟩]⟩

def pin23738Entry : Entry :=
  ⟨23738, [
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [0: bb4, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .library r###"_8 = Rc::<RawForm>::new(move _9) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .other .library r###"_10 = Rc::<RawForm>::new(move _11) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _14) -> [0: bb8, otherwise: bb10];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _15) -> [0: bb9, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_1) -> [return: bb9, unwind unreachable];"###⟩]⟩

def pin23825Entry : Entry :=
  ⟨23825, [
    ⟨.analysis, .other .library r###"_3 = Vec::<RawForm>::len(move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_2 = Vec::<RawForm>::with_capacity(move _3) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_5 = <Vec<RawForm> as IntoIterator>::into_iter(copy _1) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .library r###"_7 = <std::vec::IntoIter<RawForm> as Iterator>::next(copy _8) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb8, 1: bb7, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb10, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_6) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb11;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb11;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _11) -> [0: bb12, otherwise: bb13];"###⟩,
    ⟨.analysis, .other .library r###"_13 = Vec::<RawForm>::push(move _14, move _15) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _22) -> [0: bb14, otherwise: bb23];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .library r###"_16 = Vec::<RawForm>::len(move _17) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _16) -> [0: bb19, 1: bb18, otherwise: bb17];"###⟩,
    ⟨.analysis, .other .library r###"_20 = Rc::<Vec<RawForm>>::new(move _21) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_18 = Vec::<RawForm>::pop(move _19) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb25;"###⟩,
    ⟨.analysis, .other .library r###"_0 = std::option::Option::<RawForm>::unwrap(move _18) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb25;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_10) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _23) -> [0: bb22, otherwise: bb24];"###⟩]⟩

def pin23990Entry : Entry :=
  ⟨23990, [
    ⟨.analysis, .site 345⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb4, 1: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .library r###"_7 = Rc::<RawForm>::new(copy _6) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .site 346⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _9) -> [0: bb10, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_1) -> [return: bb10, unwind unreachable];"###⟩]⟩

def pin24065Entry : Entry :=
  ⟨24065, [
    ⟨.analysis, .other .library r###"_2 = HashSet::<usize>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = HashSet::<(usize, Reg)>::new() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = HashSet::<Reg>::new() -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .site 347⟩,
    ⟨.analysis, .site 348⟩,
    ⟨.analysis, .other .drop r###"drop(_7) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_12 = <HashSet<Reg> as IntoIterator>::into_iter(move _13) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_11 = <std::collections::hash_set::IntoIter<Reg> as Iterator>::collect::<Vec<Reg>>(move _12) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_15 = <Vec<Reg> as DerefMut>::deref_mut(move _16) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .site 349⟩,
    ⟨.analysis, .other .drop r###"drop(_3) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin24158Entry : Entry :=
  ⟨24158, [
    ⟨.analysis, .site 350⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [1: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _5) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .library r###"_0 = HashSet::<usize>::insert(copy _3, copy _1) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .site 351⟩,
    ⟨.analysis, .site 352⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin24213Entry : Entry :=
  ⟨24213, [
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [0: bb59, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 353⟩,
    ⟨.analysis, .other .library r###"_35 = Rc::<Vec<RawForm>>::as_ptr(copy _32) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_24 = Rc::<RawForm>::as_ptr(copy _20) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .site 354⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _11) -> [1: bb8, otherwise: bb7];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb12, otherwise: bb10];"###⟩,
    ⟨.analysis, .site 355⟩,
    ⟨.analysis, .other .jump r###"goto -> bb16;"###⟩,
    ⟨.analysis, .site 356⟩,
    ⟨.analysis, .site 357⟩,
    ⟨.analysis, .site 358⟩,
    ⟨.analysis, .other .jump r###"goto -> bb16;"###⟩,
    ⟨.analysis, .site 359⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _17) -> [0: bb19, otherwise: bb18];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _14) -> [0: bb21, otherwise: bb22];"###⟩,
    ⟨.analysis, .site 360⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _63) -> [0: bb23, otherwise: bb60];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb59;"###⟩,
    ⟨.analysis, .site 361⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _22) -> [0: bb28, otherwise: bb26];"###⟩,
    ⟨.analysis, .other .library r###"_26 = <Rc<RawForm> as Deref>::deref(copy _20) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .site 362⟩,
    ⟨.analysis, .other .library r###"_29 = Rc::<RawForm>::as_ptr(copy _21) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .site 363⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _27) -> [0: bb59, otherwise: bb31];"###⟩,
    ⟨.analysis, .other .library r###"_31 = <Rc<RawForm> as Deref>::deref(copy _21) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .site 364⟩,
    ⟨.analysis, .site 365⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _33) -> [0: bb59, otherwise: bb35];"###⟩,
    ⟨.analysis, .other .library r###"_39 = <Rc<Vec<RawForm>> as Deref>::deref(copy _32) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_38 = <Vec<RawForm> as Deref>::deref(copy _39) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_37 = core::slice::<impl [RawForm]>::iter(copy _38) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_36 = <std::slice::Iter<'_, RawForm> as IntoIterator>::into_iter(move _37) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb40;"###⟩,
    ⟨.analysis, .other .library r###"_41 = <std::slice::Iter<'_, RawForm> as Iterator>::next(copy _42) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _43) -> [0: bb59, 1: bb42, otherwise: bb1];"###⟩,
    ⟨.analysis, .site 366⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _51) -> [1: bb45, otherwise: bb44];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb46;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb46;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _49) -> [0: bb48, otherwise: bb47];"###⟩,
    ⟨.analysis, .site 367⟩,
    ⟨.analysis, .other .library r###"_53 = Box::<[Reg; 2]>::new_uninit() -> [return: bb49, unwind unreachable];"###⟩,
    ⟨.analysis, .site 368⟩,
    ⟨.analysis, .site 369⟩,
    ⟨.analysis, .other .guard r###"assert(copy _69, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _66) -> [success: bb61, unwind unreachable];"###⟩,
    ⟨.analysis, .site 370⟩,
    ⟨.analysis, .other .library r###"_58 = Rc::<RawForm>::as_ptr(copy _46) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨.analysis, .site 371⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _56) -> [0: bb58, otherwise: bb56];"###⟩,
    ⟨.analysis, .other .library r###"_61 = <Rc<RawForm> as Deref>::deref(copy _46) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨.analysis, .site 372⟩,
    ⟨.analysis, .other .drop r###"drop(_48) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_8) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _75, "null pointer dereference occurred") -> [success: bb62, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_52 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _53) -> [return: bb52, unwind unreachable];"###⟩]⟩

def pin24622Entry : Entry :=
  ⟨24622, [
    ⟨.analysis, .site 373⟩,
    ⟨.analysis, .site 374⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [1: bb3, 0: bb5, otherwise: bb8];"###⟩,
    ⟨.analysis, .site 375⟩,
    ⟨.analysis, .other .drop r###"drop(_7) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_7) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .site 376⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _13) -> [0: bb13, 1: bb13, 2: bb12, 3: bb10, 4: bb11, 5: bb9, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 377⟩,
    ⟨.analysis, .other .library r###"_25 = Vec::<Reg>::is_empty(copy _24) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_21 = <Vec<Reg> as Deref>::deref(copy _17) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .site 378⟩,
    ⟨.analysis, .site 379⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _15) -> [0: bb17, otherwise: bb15];"###⟩,
    ⟨.analysis, .site 380⟩,
    ⟨.analysis, .site 381⟩,
    ⟨.analysis, .site 382⟩,
    ⟨.analysis, .other .library r###"_20 = core::slice::<impl [Reg]>::iter(copy _21) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .site 383⟩,
    ⟨.analysis, .site 384⟩,
    ⟨.analysis, .site 385⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _25) -> [0: bb24, otherwise: bb23];"###⟩,
    ⟨.analysis, .site 386⟩,
    ⟨.analysis, .other .library r###"_26 = <Vec<Reg> as std::ops::Index<usize>>::index(copy _24, const 0_usize) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_29 = Vec::<Reg>::len(copy _24) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _28) -> [0: bb28, otherwise: bb27];"###⟩,
    ⟨.analysis, .site 387⟩,
    ⟨.analysis, .other .library r###"_31 = <Vec<Reg> as std::ops::Index<std::ops::RangeFrom<usize>>>::index(copy _24, move _32) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .site 388⟩,
    ⟨.analysis, .site 389⟩,
    ⟨.analysis, .site 390⟩,
    ⟨.analysis, .site 391⟩,
    ⟨.analysis, .site 392⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _36) -> [0: bb38, otherwise: bb35];"###⟩,
    ⟨.analysis, .site 393⟩,
    ⟨.analysis, .site 394⟩,
    ⟨.analysis, .other .jump r###"goto -> bb38;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_27) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨.analysis, .site 395⟩,
    ⟨.analysis, .site 396⟩,
    ⟨.analysis, .site 397⟩,
    ⟨.analysis, .site 398⟩,
    ⟨.analysis, .other .drop r###"drop(_43) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb45;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin24906Entry : Entry :=
  ⟨24906, [
    ⟨.analysis, .site 399⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin24927Entry : Entry :=
  ⟨24927, [
    ⟨.analysis, .other .library r###"_9 = <Vec<Reg> as Deref>::deref(move _10) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_8 = core::slice::<impl [Reg]>::iter(copy _9) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 400⟩,
    ⟨.analysis, .site 401⟩,
    ⟨.analysis, .site 402⟩,
    ⟨.analysis, .site 403⟩,
    ⟨.analysis, .other .drop r###"drop(_5) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin24979Entry : Entry :=
  ⟨24979, [
    ⟨.analysis, .site 404⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin26962Entry : Entry :=
  ⟨26962, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin26976Entry : Entry :=
  ⟨26976, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin27078Entry : Entry :=
  ⟨27078, [
    ⟨.analysis, .site 405⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin27095Entry : Entry :=
  ⟨27095, [
    ⟨.analysis, .other .library r###"_2 = HashMap::<LinearForm, usize>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 406⟩,
    ⟨.analysis, .site 407⟩,
    ⟨.analysis, .other .library r###"_9 = Box::<[LinearForm; 1]>::new_uninit() -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _15, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[antimirov::LinearForm; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _12) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _21, "null pointer dereference occurred") -> [success: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_8 = std::boxed::box_assume_init_into_vec_unsafe::<LinearForm, 1>(copy _9) -> [return: bb5, unwind unreachable];"###⟩]⟩

def pin27172Entry : Entry :=
  ⟨27172, [
    ⟨.analysis, .site 408⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [1: bb2, 0: bb3, otherwise: bb13];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb11;"###⟩,
    ⟨.analysis, .other .library r###"_10 = Vec::<LinearForm>::len(move _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb11;"###⟩,
    ⟨.analysis, .other .library r###"_12 = Vec::<LinearForm>::len(move _13) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .site 409⟩,
    ⟨.analysis, .other .library r###"_14 = Vec::<LinearForm>::push(move _15, move _16) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .site 410⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩]⟩

def pin27274Entry : Entry :=
  ⟨27274, [
    ⟨.analysis, .other .clock r###"_4 = Instant::now() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_5 = Duration::from_millis(move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 411⟩,
    ⟨.analysis, .site 412⟩,
    ⟨.analysis, .site 413⟩,
    ⟨.analysis, .other .library r###"_10 = HashMap::<(Reg, char), RawForm>::new() -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_11 = HashMap::<(usize, char), usize>::new() -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_15 = core::str::<impl str>::chars(copy _2) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_14 = <Chars<'_> as IntoIterator>::into_iter(move _15) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb10;"###⟩,
    ⟨.analysis, .other .library r###"_17 = <Chars<'_> as Iterator>::next(copy _18) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _19) -> [0: bb37, 1: bb13, otherwise: bb12];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .clock r###"_23 = Instant::elapsed(move _24) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_21 = <Duration as PartialOrd>::ge(move _22, move _25) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _21) -> [0: bb20, otherwise: bb16];"###⟩,
    ⟨.analysis, .other .library r###"_29 = Vec::<LinearForm>::len(move _30) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_34 = Instant::elapsed(move _35) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_32 = Duration::as_millis(move _33) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb51;"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_36.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _13, const 1_usize) -> [success: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_38 = HashMap::<(usize, char), usize>::get::<(usize, char)>(move _39, copy _40) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _43) -> [0: bb23, 1: bb24, otherwise: bb12];"###⟩,
    ⟨.analysis, .other .library r###"_46 = <Vec<LinearForm> as std::ops::Index<usize>>::index(move _47, move _48) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb34;"###⟩,
    ⟨.analysis, .site 414⟩,
    ⟨.analysis, .site 415⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _53) -> [0: bb28, 1: bb29, otherwise: bb12];"###⟩,
    ⟨.analysis, .other .library r###"_62 = Vec::<LinearForm>::len(move _63) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_55 = HashMap::<(usize, char), usize>::insert(move _56, move _57, copy _54) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb34;"###⟩,
    ⟨.analysis, .other .clock r###"_67 = Instant::elapsed(move _68) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_65 = Duration::as_millis(move _66) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb51;"###⟩,
    ⟨.analysis, .other .library r###"_71 = <Vec<LinearForm> as std::ops::Index<usize>>::index(move _72, move _73) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨.analysis, .site 416⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _70) -> [0: bb10, otherwise: bb37];"###⟩,
    ⟨.analysis, .other .clock r###"_76 = Instant::elapsed(move _77) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_74 = Duration::as_millis(move _75) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_78 = <Vec<LinearForm> as std::ops::Index<usize>>::index(move _79, move _80) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨.analysis, .site 417⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _81) -> [0: bb46, otherwise: bb42];"###⟩,
    ⟨.analysis, .other .library r###"_84 = <str as ToOwned>::to_owned(copy _2) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_86 = <str as ToOwned>::to_owned(move _87) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_88 = Vec::<LinearForm>::len(move _89) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb48;"###⟩,
    ⟨.analysis, .other .library r###"_94 = Vec::<LinearForm>::len(move _95) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb48;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_11) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_10) -> [return: bb50, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_7) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_11) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_10) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_7) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin28014Entry : Entry :=
  ⟨28014, [
    ⟨.analysis, .site 418⟩,
    ⟨.analysis, .site 419⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin28116Entry : Entry :=
  ⟨28116, [
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb9, 1: bb8, 2: bb7, 3: bb6, 4: bb5, 5: bb4, 6: bb3, 7: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _36, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _33) -> [success: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_19 = <Vec<Expr> as Deref>::deref(copy _15) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_14 = <Vec<Expr> as Deref>::deref(copy _9) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .site 420⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .other .library r###"_13 = core::slice::<impl [Expr]>::iter(copy _14) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_12 = <std::slice::Iter<'_, Expr> as Iterator>::rev(move _13) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .site 421⟩,
    ⟨.analysis, .site 422⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .other .library r###"_18 = core::slice::<impl [Expr]>::iter(copy _19) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .site 423⟩,
    ⟨.analysis, .site 424⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .other .library r###"_23 = Box::<Expr>::new(move _24) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb22;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _41, "null reference produced") -> [success: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .site 425⟩]⟩

def pin28328Entry : Entry :=
  ⟨28328, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb9, 1: bb8, 2: bb7, 3: bb6, 4: bb5, 5: bb4, 6: bb3, 7: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .site 426⟩,
    ⟨.analysis, .site 427⟩,
    ⟨.analysis, .site 428⟩,
    ⟨.analysis, .site 429⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .library r###"_16 = <std::option::Option<usize> as Clone>::clone(copy _13) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin28916Entry : Entry :=
  ⟨28916, [
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin28950Entry : Entry :=
  ⟨28950, [
    ⟨.analysis, .other .library r###"_3 = <u32 as Hash>::hash::<__H>(copy _4, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <u32 as Hash>::hash::<__H>(copy _5, copy _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29254Entry : Entry :=
  ⟨29254, [
    ⟨.analysis, .site 430⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin29272Entry : Entry :=
  ⟨29272, [
    ⟨.analysis, .site 431⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin36294Entry : Entry :=
  ⟨36294, [
    ⟨.analysis, .site 432⟩,
    ⟨.analysis, .site 433⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [1: bb3, 0: bb5, otherwise: bb7];"###⟩,
    ⟨.analysis, .site 434⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb50, unwind unreachable];"###⟩,
    ⟨.analysis, .site 435⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _13) -> [0: bb12, 1: bb12, 2: bb11, 3: bb10, 4: bb9, 5: bb8, otherwise: bb7];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_45 = Box::<[Reg; 2]>::new_uninit() -> [return: bb42, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_40 = <Vec<Reg> as Deref>::deref(copy _36) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_17 = Vec::<Reg>::is_empty(copy _16) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .site 436⟩,
    ⟨.analysis, .site 437⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _15) -> [0: bb15, otherwise: bb14];"###⟩,
    ⟨.analysis, .site 438⟩,
    ⟨.analysis, .site 439⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _17) -> [0: bb18, otherwise: bb17];"###⟩,
    ⟨.analysis, .site 440⟩,
    ⟨.analysis, .other .library r###"_18 = <Vec<Reg> as std::ops::Index<usize>>::index(copy _16, const 0_usize) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_21 = Vec::<Reg>::len(copy _16) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _20) -> [0: bb22, otherwise: bb21];"###⟩,
    ⟨.analysis, .site 441⟩,
    ⟨.analysis, .other .library r###"_23 = <Vec<Reg> as std::ops::Index<std::ops::RangeFrom<usize>>>::index(copy _16, move _24) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .site 442⟩,
    ⟨.analysis, .site 443⟩,
    ⟨.analysis, .other .library r###"_27 = Box::<[Reg; 2]>::new_uninit() -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .site 444⟩,
    ⟨.analysis, .site 445⟩,
    ⟨.analysis, .other .guard r###"assert(copy _69, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _66) -> [success: bb53, unwind unreachable];"###⟩,
    ⟨.analysis, .site 446⟩,
    ⟨.analysis, .site 447⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _31) -> [0: bb36, otherwise: bb32];"###⟩,
    ⟨.analysis, .other .library r###"_33 = Box::<[Reg; 2]>::new_uninit() -> [return: bb33, unwind unreachable];"###⟩,
    ⟨.analysis, .site 448⟩,
    ⟨.analysis, .other .guard r###"assert(copy _64, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _61) -> [success: bb52, unwind unreachable];"###⟩,
    ⟨.analysis, .site 449⟩,
    ⟨.analysis, .other .jump r###"goto -> bb37;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_19) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_39 = core::slice::<impl [Reg]>::iter(copy _40) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨.analysis, .site 450⟩,
    ⟨.analysis, .site 451⟩,
    ⟨.analysis, .site 452⟩,
    ⟨.analysis, .site 453⟩,
    ⟨.analysis, .site 454⟩,
    ⟨.analysis, .other .guard r###"assert(copy _59, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _56) -> [success: bb51, unwind unreachable];"###⟩,
    ⟨.analysis, .site 455⟩,
    ⟨.analysis, .site 456⟩,
    ⟨.analysis, .site 457⟩,
    ⟨.analysis, .other .drop r###"drop(_48) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb50;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _87, "null pointer dereference occurred") -> [success: bb56, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _81, "null pointer dereference occurred") -> [success: bb55, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _75, "null pointer dereference occurred") -> [success: bb54, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_26 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _27) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_32 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _33) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_44 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _45) -> [return: bb45, unwind unreachable];"###⟩]⟩

def pin36702Entry : Entry :=
  ⟨36702, [
    ⟨.analysis, .site 458⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin38625Entry : Entry :=
  ⟨38625, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin38633Entry : Entry :=
  ⟨38633, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin38648Entry : Entry :=
  ⟨38648, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin38750Entry : Entry :=
  ⟨38750, [
    ⟨.analysis, .site 459⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin38767Entry : Entry :=
  ⟨38767, [
    ⟨.analysis, .other .library r###"_2 = HashMap::<Reg, usize>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 460⟩,
    ⟨.analysis, .site 461⟩,
    ⟨.analysis, .other .library r###"_9 = Box::<[Reg; 1]>::new_uninit() -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _15, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _12) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _21, "null pointer dereference occurred") -> [success: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_8 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 1>(copy _9) -> [return: bb5, unwind unreachable];"###⟩]⟩

def pin38844Entry : Entry :=
  ⟨38844, [
    ⟨.analysis, .site 462⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [1: bb2, 0: bb3, otherwise: bb13];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb11;"###⟩,
    ⟨.analysis, .other .library r###"_10 = Vec::<Reg>::len(move _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb11;"###⟩,
    ⟨.analysis, .other .library r###"_12 = Vec::<Reg>::len(move _13) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .site 463⟩,
    ⟨.analysis, .other .library r###"_14 = Vec::<Reg>::push(move _15, move _16) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .site 464⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩]⟩

def pin38946Entry : Entry :=
  ⟨38946, [
    ⟨.analysis, .other .clock r###"_4 = Instant::now() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_5 = Duration::from_millis(move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 465⟩,
    ⟨.analysis, .site 466⟩,
    ⟨.analysis, .other .library r###"_9 = HashMap::<(usize, char), usize>::new() -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_10 = HashMap::<(Reg, char), Reg>::new() -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_14 = core::str::<impl str>::chars(copy _2) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_13 = <Chars<'_> as IntoIterator>::into_iter(move _14) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .library r###"_16 = <Chars<'_> as Iterator>::next(copy _17) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _18) -> [0: bb39, 1: bb12, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .clock r###"_22 = Instant::elapsed(move _23) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_20 = <Duration as PartialOrd>::ge(move _21, move _24) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _20) -> [0: bb19, otherwise: bb15];"###⟩,
    ⟨.analysis, .other .library r###"_28 = Vec::<Reg>::len(move _29) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_33 = Instant::elapsed(move _34) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_31 = Duration::as_millis(move _32) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb53;"###⟩,
    ⟨.analysis, .other .guard r###"assert(!move (_35.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _12, const 1_usize) -> [success: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_37 = HashMap::<(usize, char), usize>::get::<(usize, char)>(move _38, copy _39) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _42) -> [0: bb22, 1: bb23, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .library r###"_45 = <Vec<Reg> as std::ops::Index<usize>>::index(move _46, move _47) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb33;"###⟩,
    ⟨.analysis, .site 467⟩,
    ⟨.analysis, .site 468⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _52) -> [0: bb27, 1: bb28, otherwise: bb11];"###⟩,
    ⟨.analysis, .other .library r###"_61 = Vec::<Reg>::len(move _62) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_54 = HashMap::<(usize, char), usize>::insert(move _55, move _56, copy _53) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb33;"###⟩,
    ⟨.analysis, .other .clock r###"_66 = Instant::elapsed(move _67) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_64 = Duration::as_millis(move _65) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb53;"###⟩,
    ⟨.analysis, .other .library r###"_71 = <Vec<Reg> as std::ops::Index<usize>>::index(move _72, move _73) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨.analysis, .site 469⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _74) -> [0: bb37, otherwise: bb36];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb38;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb38;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _69) -> [0: bb9, otherwise: bb39];"###⟩,
    ⟨.analysis, .other .clock r###"_77 = Instant::elapsed(move _78) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨.analysis, .other .clock r###"_75 = Duration::as_millis(move _76) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_79 = <Vec<Reg> as std::ops::Index<usize>>::index(move _80, move _81) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨.analysis, .site 470⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _82) -> [0: bb48, otherwise: bb44];"###⟩,
    ⟨.analysis, .other .library r###"_85 = <str as ToOwned>::to_owned(copy _2) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_87 = <str as ToOwned>::to_owned(move _88) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_89 = Vec::<Reg>::len(move _90) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb50;"###⟩,
    ⟨.analysis, .other .library r###"_95 = Vec::<Reg>::len(move _96) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb50;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_10) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_9) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_7) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_10) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_9) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_7) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin46677Entry : Entry :=
  ⟨46677, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin46685Entry : Entry :=
  ⟨46685, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin46699Entry : Entry :=
  ⟨46699, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin50493Entry : Entry :=
  ⟨50493, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin50501Entry : Entry :=
  ⟨50501, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin50515Entry : Entry :=
  ⟨50515, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin50974Entry : Entry :=
  ⟨50974, [
    ⟨.analysis, .site 471⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin51037Entry : Entry :=
  ⟨51037, [
    ⟨.analysis, .other .library r###"_2 = <Vec<usize> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 472⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin51289Entry : Entry :=
  ⟨51289, [
    ⟨.analysis, .site 473⟩,
    ⟨.analysis, .other .library r###"_4 = Vec::<State>::len(move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .site 474⟩,
    ⟨.analysis, .other .library r###"_9 = <Vec<State> as Deref>::deref(move _10) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_8 = core::slice::<impl [State]>::iter(copy _9) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = <std::slice::Iter<'_, State> as Iterator>::enumerate(move _8) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_6 = <Enumerate<std::slice::Iter<'_, State>> as IntoIterator>::into_iter(move _7) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .library r###"_12 = <Enumerate<std::slice::Iter<'_, State>> as Iterator>::next(copy _13) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _14) -> [0: bb12, 1: bb11, otherwise: bb10];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_17 = <&Vec<usize> as IntoIterator>::into_iter(move _18) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb14;"###⟩,
    ⟨.analysis, .other .library r###"_20 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _21) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _22) -> [0: bb17, 1: bb16, otherwise: bb10];"###⟩,
    ⟨.analysis, .other .library r###"_26 = <Vec<State> as IndexMut<usize>>::index_mut(move _27, copy _23) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_28 = <&Vec<Transition> as IntoIterator>::into_iter(move _29) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_24 = Vec::<usize>::push(move _25, copy _15) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .library r###"_31 = <std::slice::Iter<'_, Transition> as Iterator>::next(copy _32) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _33) -> [0: bb8, 1: bb22, otherwise: bb10];"###⟩,
    ⟨.analysis, .other .library r###"_37 = <Vec<State> as IndexMut<usize>>::index_mut(move _38, move _39) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .site 475⟩,
    ⟨.analysis, .other .library r###"_35 = Vec::<Transition>::push(move _36, move _40) -> [return: bb20, unwind unreachable];"###⟩]⟩

def pin58594Entry : Entry :=
  ⟨58594, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin58602Entry : Entry :=
  ⟨58602, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin58616Entry : Entry :=
  ⟨58616, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin69602Entry : Entry :=
  ⟨69602, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 476⟩,
    ⟨.analysis, .site 477⟩,
    ⟨.analysis, .site 478⟩,
    ⟨.analysis, .site 479⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin69824Entry : Entry :=
  ⟨69824, [
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _11) -> [2: bb4, 3: bb5, 4: bb6, 5: bb7, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb12;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _7) -> [2: bb11, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [3: bb10, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _9) -> [4: bb9, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _10) -> [5: bb8, otherwise: bb3];"###⟩,
    ⟨.analysis, .site 480⟩,
    ⟨.analysis, .site 481⟩,
    ⟨.analysis, .site 482⟩,
    ⟨.analysis, .site 483⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin69976Entry : Entry :=
  ⟨69976, [
    ⟨.analysis, .other .library r###"_3 = <isize as Hash>::hash::<__H>(copy _4, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb6];"###⟩,
    ⟨.analysis, .site 484⟩,
    ⟨.analysis, .site 485⟩,
    ⟨.analysis, .site 486⟩,
    ⟨.analysis, .site 487⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin70037Entry : Entry :=
  ⟨70037, [
    ⟨.analysis, .other .library r###"_2 = DefaultHasher::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 488⟩,
    ⟨.analysis, .other .library r###"_0 = <DefaultHasher as Hasher>::finish(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin70067Entry : Entry :=
  ⟨70067, [
    ⟨.analysis, .other .library r###"_2 = <Rc<(RegKind, u64)> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin70110Entry : Entry :=
  ⟨70110, [
    ⟨.analysis, .other .library r###"_5 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = <u64 as Hash>::hash::<H>(move _4, copy _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin70134Entry : Entry :=
  ⟨70134, [
    ⟨.analysis, .other .library r###"_5 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_8 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _9) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb4, otherwise: bb3];"###⟩,
    ⟨.analysis, .other .library r###"_11 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _12) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .other .library r###"_14 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _15) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.analysis, .site 489⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin70195Entry : Entry :=
  ⟨70195, [
    ⟨.analysis, .other .library r###"_2 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin70212Entry : Entry :=
  ⟨70212, [
    ⟨.analysis, .site 490⟩,
    ⟨.analysis, .other .library r###"_4 = Rc::<(RegKind, u64)>::new(move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin70239Entry : Entry :=
  ⟨70239, [
    ⟨.analysis, .site 491⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin70253Entry : Entry :=
  ⟨70253, [
    ⟨.analysis, .site 492⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin70267Entry : Entry :=
  ⟨70267, [
    ⟨.analysis, .site 493⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .site 494⟩,
    ⟨.analysis, .site 495⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _6) -> [0: bb5, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_1) -> [return: bb5, unwind unreachable];"###⟩]⟩

def pin70311Entry : Entry :=
  ⟨70311, [
    ⟨.analysis, .site 496⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _4) -> [0: bb4, 1: bb4, 5: bb3, otherwise: bb2];"###⟩,
    ⟨.analysis, .site 497⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .site 498⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _7) -> [0: bb6, otherwise: bb7];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_1) -> [return: bb6, unwind unreachable];"###⟩]⟩

def pin70363Entry : Entry :=
  ⟨70363, [
    ⟨.analysis, .other .library r###"_2 = Vec::<Reg>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = <Vec<Reg> as IntoIterator>::into_iter(copy _1) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .library r###"_6 = <std::vec::IntoIter<Reg> as Iterator>::next(copy _7) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [0: bb7, 1: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 499⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb11, 1: bb15, 3: bb10, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .library r###"_5 = Vec::<Reg>::push(move _18, move _19) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_17 = <Vec<Reg> as Deref>::deref(copy _13) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .site 500⟩,
    ⟨.analysis, .other .library r###"_16 = core::slice::<impl [Reg]>::iter(copy _17) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .site 501⟩,
    ⟨.analysis, .site 502⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _26) -> [0: bb16, otherwise: bb29];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .library r###"_20 = Vec::<Reg>::len(move _21) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _20) -> [0: bb21, 1: bb20, otherwise: bb19];"###⟩,
    ⟨.analysis, .site 503⟩,
    ⟨.analysis, .other .library r###"_22 = Vec::<Reg>::pop(move _23) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .site 504⟩,
    ⟨.analysis, .other .library r###"_0 = std::option::Option::<Reg>::unwrap(move _22) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb28;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_9) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb28;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_9) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _27) -> [0: bb23, otherwise: bb30];"###⟩]⟩

def pin70558Entry : Entry :=
  ⟨70558, [
    ⟨.analysis, .other .library r###"_2 = Vec::<Reg>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = <Vec<Reg> as IntoIterator>::into_iter(copy _1) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .library r###"_6 = <std::vec::IntoIter<Reg> as Iterator>::next(copy _7) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [0: bb7, 1: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 505⟩,
    ⟨.analysis, .other .drop r###"drop(_4) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [0: bb14, 4: bb10, otherwise: bb9];"###⟩,
    ⟨.analysis, .other .library r###"_5 = Vec::<Reg>::push(move _18, move _19) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_17 = <Vec<Reg> as Deref>::deref(copy _13) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_16 = core::slice::<impl [Reg]>::iter(copy _17) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.analysis, .site 506⟩,
    ⟨.analysis, .site 507⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _44) -> [0: bb15, otherwise: bb35];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .library r###"_21 = Vec::<Reg>::len(move _22) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_20 = HashSet::<Reg>::with_capacity(move _21) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_23 = <Vec<Reg> as IntoIterator>::into_iter(move _24) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb20;"###⟩,
    ⟨.analysis, .other .library r###"_26 = <std::vec::IntoIter<Reg> as Iterator>::next(copy _27) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _28) -> [0: bb23, 1: bb22, otherwise: bb5];"###⟩,
    ⟨.analysis, .site 508⟩,
    ⟨.analysis, .other .drop r###"drop(_25) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_33 = <HashSet<Reg> as IntoIterator>::into_iter(move _34) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_32 = <std::collections::hash_set::IntoIter<Reg> as Iterator>::collect::<Vec<Reg>>(move _33) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_36 = <Vec<Reg> as DerefMut>::deref_mut(move _37) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .site 509⟩,
    ⟨.analysis, .other .library r###"_38 = Vec::<Reg>::len(move _39) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _38) -> [0: bb32, 1: bb31, otherwise: bb30];"###⟩,
    ⟨.analysis, .site 510⟩,
    ⟨.analysis, .other .library r###"_40 = Vec::<Reg>::pop(move _41) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨.analysis, .site 511⟩,
    ⟨.analysis, .other .library r###"_0 = std::option::Option::<Reg>::unwrap(move _40) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_9) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_32) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _45) -> [0: bb34, otherwise: bb36];"###⟩]⟩

def pin70814Entry : Entry :=
  ⟨70814, [
    ⟨.analysis, .other .library r###"_4 = Box::<[Reg; 2]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _10, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _7) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .site 512⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _16, "null pointer dereference occurred") -> [success: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _4) -> [return: bb2, unwind unreachable];"###⟩]⟩

def pin70871Entry : Entry :=
  ⟨70871, [
    ⟨.analysis, .site 513⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb6, 1: bb5, 2: bb6, 3: bb4, 4: bb3, 5: bb5, otherwise: bb2];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_11 = <Vec<Reg> as Deref>::deref(copy _8) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_7 = <Vec<Reg> as Deref>::deref(copy _4) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb11;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb11;"###⟩,
    ⟨.analysis, .other .library r###"_6 = core::slice::<impl [Reg]>::iter(copy _7) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.analysis, .site 514⟩,
    ⟨.analysis, .other .library r###"_10 = core::slice::<impl [Reg]>::iter(copy _11) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .site 515⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin71088Entry : Entry :=
  ⟨71088, [
    ⟨.analysis, .site 516⟩,
    ⟨.analysis, .site 517⟩,
    ⟨.analysis, .site 518⟩,
    ⟨.analysis, .site 519⟩,
    ⟨.analysis, .other .library r###"_8 = <u8 as Ord>::cmp(move _9, copy _11) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _13) -> [0: bb7, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb54;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _21) -> [0: bb9, 1: bb10, 2: bb11, 3: bb12, 4: bb13, 5: bb14, otherwise: bb31];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb54;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _15) -> [0: bb19, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _16) -> [1: bb19, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _17) -> [2: bb18, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _18) -> [3: bb17, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _19) -> [4: bb16, otherwise: bb8];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _20) -> [5: bb15, otherwise: bb8];"###⟩,
    ⟨.analysis, .site 520⟩,
    ⟨.analysis, .other .jump r###"goto -> bb36;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb36;"###⟩,
    ⟨.analysis, .site 521⟩,
    ⟨.analysis, .other .jump r###"goto -> bb54;"###⟩,
    ⟨.analysis, .site 522⟩,
    ⟨.analysis, .other .library r###"_26 = <usize as Ord>::cmp(move _27, copy _29) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _31) -> [0: bb24, otherwise: bb23];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb54;"###⟩,
    ⟨.analysis, .other .library r###"_34 = core::slice::<impl [Interval]>::iter(copy _24) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_35 = core::slice::<impl [Interval]>::iter(copy _25) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_33 = <std::slice::Iter<'_, Interval> as Iterator>::zip::<std::slice::Iter<'_, Interval>>(move _34, move _35) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_32 = <Zip<std::slice::Iter<'_, Interval>, std::slice::Iter<'_, Interval>> as IntoIterator>::into_iter(move _33) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb29;"###⟩,
    ⟨.analysis, .other .library r###"_37 = <Zip<std::slice::Iter<'_, Interval>, std::slice::Iter<'_, Interval>> as Iterator>::next(copy _38) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _39) -> [0: bb33, 1: bb32, otherwise: bb31];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .library r###"_42 = <(u32, u32) as Ord>::cmp(move _43, copy _47) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb54;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _51) -> [0: bb29, otherwise: bb35];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb54;"###⟩,
    ⟨.analysis, .other .library r###"_56 = Vec::<Reg>::len(move _57) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_59 = Vec::<Reg>::len(move _60) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_54 = <usize as Ord>::cmp(move _55, copy _58) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _61) -> [0: bb41, otherwise: bb40];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb54;"###⟩,
    ⟨.analysis, .other .library r###"_65 = <Vec<Reg> as Deref>::deref(move _66) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_64 = core::slice::<impl [Reg]>::iter(copy _65) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_68 = <Vec<Reg> as Deref>::deref(move _69) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_67 = core::slice::<impl [Reg]>::iter(copy _68) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_63 = <std::slice::Iter<'_, Reg> as Iterator>::zip::<std::slice::Iter<'_, Reg>>(move _64, move _67) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_62 = <Zip<std::slice::Iter<'_, Reg>, std::slice::Iter<'_, Reg>> as IntoIterator>::into_iter(move _63) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb48;"###⟩,
    ⟨.analysis, .other .library r###"_71 = <Zip<std::slice::Iter<'_, Reg>, std::slice::Iter<'_, Reg>> as Iterator>::next(copy _72) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _73) -> [0: bb51, 1: bb50, otherwise: bb31];"###⟩,
    ⟨.analysis, .site 523⟩,
    ⟨.analysis, .other .jump r###"goto -> bb54;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _77) -> [0: bb48, otherwise: bb53];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb54;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin71535Entry : Entry :=
  ⟨71535, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin71584Entry : Entry :=
  ⟨71584, [
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, 6: bb7, 7: bb7, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _34, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _31) -> [success: bb26, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_16 = Vec::<Expr>::is_empty(copy _15) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_10 = Vec::<Expr>::is_empty(copy _9) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.analysis, .site 524⟩,
    ⟨.analysis, .site 525⟩,
    ⟨.analysis, .site 526⟩,
    ⟨.analysis, .site 527⟩,
    ⟨.analysis, .site 528⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _10) -> [0: bb12, otherwise: bb11];"###⟩,
    ⟨.analysis, .site 529⟩,
    ⟨.analysis, .other .library r###"_14 = <Vec<Expr> as Deref>::deref(copy _9) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_13 = core::slice::<impl [Expr]>::iter(copy _14) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .site 530⟩,
    ⟨.analysis, .site 531⟩,
    ⟨.analysis, .site 532⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _16) -> [0: bb19, otherwise: bb18];"###⟩,
    ⟨.analysis, .site 533⟩,
    ⟨.analysis, .other .library r###"_20 = <Vec<Expr> as Deref>::deref(copy _15) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_19 = core::slice::<impl [Expr]>::iter(copy _20) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .site 534⟩,
    ⟨.analysis, .site 535⟩,
    ⟨.analysis, .site 536⟩,
    ⟨.analysis, .site 537⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _39, "null reference produced") -> [success: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .site 538⟩]⟩

def pin71781Entry : Entry :=
  ⟨71781, [
    ⟨.analysis, .other .library r###"_5 = core::num::<impl usize>::saturating_add(copy _2, const 1_usize) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = Vec::<Reg>::with_capacity(move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_6 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _7) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .library r###"_9 = <std::ops::Range<usize> as Iterator>::next(copy _10) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _11) -> [0: bb8, 1: bb7, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 539⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _16) -> [0: bb11, 1: bb10, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .library r###"_12 = Vec::<Reg>::push(move _13, move _14) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_23 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _24) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.analysis, .site 540⟩,
    ⟨.analysis, .other .library r###"_17 = Vec::<Reg>::push(move _18, move _19) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.analysis, .site 541⟩,
    ⟨.analysis, .other .jump r###"goto -> bb15;"###⟩,
    ⟨.analysis, .other .library r###"_26 = <std::ops::Range<usize> as Iterator>::next(copy _27) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _28) -> [0: bb18, 1: bb17, otherwise: bb6];"###⟩,
    ⟨.analysis, .other .library r###"_33 = Box::<[Reg; 2]>::new_uninit() -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.analysis, .site 542⟩,
    ⟨.analysis, .site 543⟩,
    ⟨.analysis, .site 544⟩,
    ⟨.analysis, .other .guard r###"assert(copy _44, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _41) -> [success: bb27, unwind unreachable];"###⟩,
    ⟨.analysis, .site 545⟩,
    ⟨.analysis, .other .library r###"_29 = Vec::<Reg>::push(move _30, move _31) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(copy _38) -> [0: bb25, otherwise: bb26];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .drop r###"drop(_1) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.analysis, .other .guard r###"assert(copy _50, "null pointer dereference occurred") -> [success: bb28, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_32 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _33) -> [return: bb22, unwind unreachable];"###⟩]⟩

def pin72189Entry : Entry :=
  ⟨72189, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72199Entry : Entry :=
  ⟨72199, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72208Entry : Entry :=
  ⟨72208, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72218Entry : Entry :=
  ⟨72218, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72227Entry : Entry :=
  ⟨72227, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72237Entry : Entry :=
  ⟨72237, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72246Entry : Entry :=
  ⟨72246, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72256Entry : Entry :=
  ⟨72256, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72265Entry : Entry :=
  ⟨72265, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72275Entry : Entry :=
  ⟨72275, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72436Entry : Entry :=
  ⟨72436, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72446Entry : Entry :=
  ⟨72446, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72455Entry : Entry :=
  ⟨72455, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72465Entry : Entry :=
  ⟨72465, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72474Entry : Entry :=
  ⟨72474, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72484Entry : Entry :=
  ⟨72484, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72493Entry : Entry :=
  ⟨72493, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72503Entry : Entry :=
  ⟨72503, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72512Entry : Entry :=
  ⟨72512, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pin72522Entry : Entry :=
  ⟨72522, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def pinEntries : List Entry := [
  pin4705Entry,
  pin5461Entry,
  pin5613Entry,
  pin5678Entry,
  pin5910Entry,
  pin6470Entry,
  pin6485Entry,
  pin6499Entry,
  pin6509Entry,
  pin6526Entry,
  pin6592Entry,
  pin6609Entry,
  pin7015Entry,
  pin7030Entry,
  pin7080Entry,
  pin7247Entry,
  pin7265Entry,
  pin7275Entry,
  pin7285Entry,
  pin8599Entry,
  pin8614Entry,
  pin8629Entry,
  pin8672Entry,
  pin8703Entry,
  pin9032Entry,
  pin9137Entry,
  pin14671Entry,
  pin14879Entry,
  pin14890Entry,
  pin14909Entry,
  pin14920Entry,
  pin15145Entry,
  pin15156Entry,
  pin15354Entry,
  pin15365Entry,
  pin15872Entry,
  pin16017Entry,
  pin16153Entry,
  pin16448Entry,
  pin27708Entry,
  pin27974Entry,
  pin27985Entry,
  pin28317Entry,
  pin28851Entry,
  pin29140Entry,
  pin29194Entry,
  pin29407Entry,
  pin29421Entry,
  pin29484Entry,
  pin29550Entry,
  pin29690Entry,
  pin29704Entry,
  pin29716Entry,
  pin29807Entry,
  pin29880Entry,
  pin29936Entry,
  pin29951Entry,
  pin30018Entry,
  pin30035Entry,
  pin30293Entry,
  pin30460Entry,
  pin30663Entry,
  pin30701Entry,
  pin30736Entry,
  pin30805Entry,
  pin30820Entry,
  pin32566Entry,
  pin32577Entry,
  pin32594Entry,
  pin32615Entry,
  pin32659Entry,
  pin32675Entry,
  pin32727Entry,
  pin32840Entry,
  pin32853Entry,
  pin32873Entry,
  pin33014Entry,
  pin33034Entry,
  pin33053Entry,
  pin33110Entry,
  pin33139Entry,
  pin33160Entry,
  pin33173Entry,
  pin33195Entry,
  pin33368Entry,
  pin33385Entry,
  pin33405Entry,
  pin33477Entry,
  pin33493Entry,
  pin33609Entry,
  pin34030Entry,
  pin34043Entry,
  pin34063Entry,
  pin34474Entry,
  pin35166Entry,
  pin35186Entry,
  pin35584Entry,
  pin35792Entry,
  pin36070Entry,
  pin36151Entry,
  pin36176Entry,
  pin36201Entry,
  pin36280Entry,
  pin51103Entry,
  pin51253Entry,
  pin51490Entry,
  pin51507Entry,
  pin51675Entry,
  pin51730Entry,
  pin51832Entry,
  pin51939Entry,
  pin52158Entry,
  pin52178Entry,
  pin52208Entry,
  pin52233Entry,
  pin52286Entry,
  pin52317Entry,
  pin52661Entry,
  pin52922Entry,
  pin52975Entry,
  pin53033Entry,
  pin53573Entry,
  pin53596Entry,
  pin53612Entry,
  pin53628Entry,
  pin53651Entry,
  pin53696Entry,
  pin53713Entry,
  pin53732Entry,
  pin53936Entry,
  pin53957Entry,
  pin53984Entry,
  pin54020Entry,
  pin54060Entry,
  pin54090Entry,
  pin54102Entry,
  pin54401Entry,
  pin54411Entry,
  pin54647Entry,
  pin54657Entry,
  pin55151Entry,
  pin55812Entry,
  pin55859Entry,
  pin55894Entry,
  pin56047Entry,
  pin56067Entry,
  pin56131Entry,
  pin56668Entry,
  pin56705Entry,
  pin57145Entry,
  pin57159Entry,
  pin57271Entry,
  pin57282Entry,
  pin57855Entry,
  pin58128Entry,
  pin58163Entry,
  pin58181Entry,
  pin58374Entry,
  pin64098Entry,
  pin64521Entry,
  pin65289Entry,
  pin65743Entry,
  pin66940Entry,
  pin67787Entry,
  pin72094Entry,
  pin72104Entry,
  pin72113Entry,
  pin72123Entry,
  pin33070Entry,
  pin35225Entry,
  pin32523Entry,
  pin4681Entry,
  pin4693Entry,
  pin4715Entry,
  pin5218Entry,
  pin5232Entry,
  pin7007Entry,
  pin7137Entry,
  pin7145Entry,
  pin7159Entry,
  pin7173Entry,
  pin7452Entry,
  pin7475Entry,
  pin23196Entry,
  pin23204Entry,
  pin23218Entry,
  pin23264Entry,
  pin23318Entry,
  pin23336Entry,
  pin23352Entry,
  pin23366Entry,
  pin23471Entry,
  pin23486Entry,
  pin23566Entry,
  pin23666Entry,
  pin23675Entry,
  pin23738Entry,
  pin23825Entry,
  pin23990Entry,
  pin24065Entry,
  pin24158Entry,
  pin24213Entry,
  pin24622Entry,
  pin24906Entry,
  pin24927Entry,
  pin24979Entry,
  pin26962Entry,
  pin26976Entry,
  pin27078Entry,
  pin27095Entry,
  pin27172Entry,
  pin27274Entry,
  pin28014Entry,
  pin28116Entry,
  pin28328Entry,
  pin28916Entry,
  pin28950Entry,
  pin29254Entry,
  pin29272Entry,
  pin36294Entry,
  pin36702Entry,
  pin38625Entry,
  pin38633Entry,
  pin38648Entry,
  pin38750Entry,
  pin38767Entry,
  pin38844Entry,
  pin38946Entry,
  pin46677Entry,
  pin46685Entry,
  pin46699Entry,
  pin50493Entry,
  pin50501Entry,
  pin50515Entry,
  pin50974Entry,
  pin51037Entry,
  pin51289Entry,
  pin58594Entry,
  pin58602Entry,
  pin58616Entry,
  pin69602Entry,
  pin69824Entry,
  pin69976Entry,
  pin70037Entry,
  pin70067Entry,
  pin70110Entry,
  pin70134Entry,
  pin70195Entry,
  pin70212Entry,
  pin70239Entry,
  pin70253Entry,
  pin70267Entry,
  pin70311Entry,
  pin70363Entry,
  pin70558Entry,
  pin70814Entry,
  pin70871Entry,
  pin71088Entry,
  pin71535Entry,
  pin71584Entry,
  pin71781Entry,
  pin72189Entry,
  pin72199Entry,
  pin72208Entry,
  pin72218Entry,
  pin72227Entry,
  pin72237Entry,
  pin72246Entry,
  pin72256Entry,
  pin72265Entry,
  pin72275Entry,
  pin72436Entry,
  pin72446Entry,
  pin72455Entry,
  pin72465Entry,
  pin72474Entry,
  pin72484Entry,
  pin72493Entry,
  pin72503Entry,
  pin72512Entry,
  pin72522Entry]

def cli7230Entry : Entry :=
  ⟨7230, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli8406Entry : Entry :=
  ⟨8406, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb4;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli16620Entry : Entry :=
  ⟨16620, [
    ⟨.analysis, .other .library r###"_6 = Option::<PathBuf>::as_deref(move _7) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .site 546⟩,
    ⟨.analysis, .site 547⟩,
    ⟨.analysis, .other .library r###"_3 = <Result<Config, (u8, std::string::String)> as Try>::branch(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [0: bb6, 1: bb7, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩,
    ⟨.analysis, .site 548⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _9) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨.analysis, .site 549⟩,
    ⟨.analysis, .site 550⟩,
    ⟨.analysis, .other .library r###"_14 = <Result<Config, (u8, std::string::String)> as Try>::branch(move _15) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _18) -> [0: bb12, 1: bb13, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _21) -> [0: bb23, otherwise: bb14];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _19) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨.analysis, .site 551⟩,
    ⟨.analysis, .site 552⟩,
    ⟨.analysis, .other .library r###"_23 = <Result<std::string::String, (u8, std::string::String)> as Try>::branch(move _24) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _27) -> [0: bb18, 1: bb19, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .library r###"_35 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _213) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _28) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_31 = Arguments::<'_>::new::<4, 1>(move _36, copy _37) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.analysis, .other .io r###"_30 = std::io::_print(move _31) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_22) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _48) -> [1: bb32, 0: bb24, otherwise: bb5];"###⟩,
    ⟨.otherCommand, .other .branch r###"switchInt(move _38) -> [0: bb26, otherwise: bb25];"###⟩,
    ⟨.otherCommand, .other .jump r###"goto -> bb137;"###⟩,
    ⟨.otherCommand, .other .library r###"_39 = Option::<DrawKindArg>::is_some(move _40) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .branch r###"switchInt(move _39) -> [0: bb30, otherwise: bb28];"###⟩,
    ⟨.otherCommand, .other .library r###"_42 = <str as ToOwned>::to_owned(move _43) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .jump r###"goto -> bb137;"###⟩,
    ⟨.otherCommand, .other .library r###"_45 = <str as ToOwned>::to_owned(move _46) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .jump r###"goto -> bb137;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _51) -> [5: bb34, otherwise: bb33];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb35;"###⟩,
    ⟨.otherCommand, .other .jump r###"goto -> bb35;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _49) -> [0: bb40, otherwise: bb36];"###⟩,
    ⟨.otherCommand, .other .library r###"_57 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _215) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .library r###"_53 = Arguments::<'_>::new::<2, 1>(move _58, copy _59) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .io r###"_52 = std::io::_print(move _53) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .jump r###"goto -> bb137;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _60) -> [6: bb42, otherwise: bb41];"###⟩,
    ⟨.analysis, .site 553⟩,
    ⟨.otherCommand, .other .library r###"_64 = <std::string::String as Deref>::deref(copy _62) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨.otherCommand, .outside (.cli 18113) r###"_0 = run_draw(move _63, copy _64, copy _65, copy _66) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨.analysis, .site 554⟩,
    ⟨.analysis, .site 555⟩,
    ⟨.analysis, .site 556⟩,
    ⟨.analysis, .site 557⟩,
    ⟨.analysis, .site 558⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _79) -> [0: bb64, 1: bb63, 2: bb62, 3: bb61, 4: bb60, 5: bb50, 6: bb59, 7: bb58, 8: bb57, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _78) -> [0: bb56, 1: bb55, 2: bb54, 3: bb53, 4: bb52, 5: bb51, otherwise: bb5];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb65;"###⟩,
    ⟨.analysis, .site 559⟩,
    ⟨.analysis, .site 560⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _103) -> [0: bb73, 1: bb72, 2: bb71, 3: bb70, 4: bb69, 5: bb68, 6: bb68, otherwise: bb5];"###⟩,
    ⟨.otherCommand, .other .panic r###"_130 = panic(const "internal error: entered unreachable code") -> unwind unreachable;"###⟩,
    ⟨.otherCommand, .other .library r###"_127 = <std::string::String as Deref>::deref(copy _124) -> [return: bb81, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .library r###"_121 = <std::string::String as Deref>::deref(copy _118) -> [return: bb79, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .library r###"_115 = <std::string::String as Deref>::deref(copy _112) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_109 = <std::string::String as Deref>::deref(copy _107) -> [return: bb75, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .library r###"_105 = <std::string::String as Deref>::deref(copy _104) -> [return: bb74, unwind unreachable];"###⟩,
    ⟨.otherCommand, .outside (.pin 11186) r###"_102 = analyze_empty_with_backend(copy _105, copy _106, copy _97) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_110 = <std::string::String as Deref>::deref(copy _108) -> [return: bb76, unwind unreachable];"###⟩,
    ⟨.analysis, .site 561⟩,
    ⟨.otherCommand, .other .library r###"_116 = <std::string::String as Deref>::deref(copy _113) -> [return: bb78, unwind unreachable];"###⟩,
    ⟨.otherCommand, .outside (.pin 10718) r###"_102 = analyze_binary_with_backend(move _114, copy _115, copy _116, copy _117, copy _97) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .library r###"_122 = <std::string::String as Deref>::deref(copy _119) -> [return: bb80, unwind unreachable];"###⟩,
    ⟨.otherCommand, .outside (.pin 10718) r###"_102 = analyze_binary_with_backend(move _120, copy _121, copy _122, copy _123, copy _97) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨.otherCommand, .other .library r###"_128 = <std::string::String as Deref>::deref(copy _125) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨.otherCommand, .outside (.pin 10718) r###"_102 = analyze_binary_with_backend(move _126, copy _127, copy _128, copy _129, copy _97) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨.publication, .site 562⟩,
    ⟨.publication, .other .library r###"_100 = <Result<regexrel::Report, (u8, std::string::String)> as Try>::branch(move _101) -> [return: bb85, unwind unreachable];"###⟩,
    ⟨.publication, .other .branch r###"switchInt(move _131) -> [0: bb86, 1: bb87, otherwise: bb5];"###⟩,
    ⟨.publication, .other .branch r###"switchInt(move _134) -> [0: bb109, otherwise: bb88];"###⟩,
    ⟨.publication, .other .library r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _132) -> [return: bb136, unwind unreachable];"###⟩,
    ⟨.publication, .other .clock r###"_137 = Instant::now() -> [return: bb89, unwind unreachable];"###⟩,
    ⟨.publication, .other .codec r###"_141 = serde_json::to_string_pretty::<regexrel::Report>(copy _142) -> [return: bb90, unwind unreachable];"###⟩,
    ⟨.publication, .site 563⟩,
    ⟨.publication, .other .library r###"_139 = <Result<std::string::String, (u8, std::string::String)> as Try>::branch(move _140) -> [return: bb92, unwind unreachable];"###⟩,
    ⟨.publication, .other .branch r###"switchInt(move _143) -> [0: bb93, 1: bb94, otherwise: bb5];"###⟩,
    ⟨.publication, .other .clock r###"_148 = Instant::elapsed(move _149) -> [return: bb95, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _144) -> [return: bb135, unwind unreachable];"###⟩,
    ⟨.publication, .other .clock r###"_146 = Duration::as_millis(move _147) -> [return: bb96, unwind unreachable];"###⟩,
    ⟨.publication, .site 564⟩,
    ⟨.publication, .outside (.cli 18819) r###"_153 = patch_json_number(copy _154, move _155, copy _135, move _156) -> [return: bb98, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_152 = <Result<(), (u8, std::string::String)> as Try>::branch(move _153) -> [return: bb99, unwind unreachable];"###⟩,
    ⟨.publication, .other .branch r###"switchInt(move _157) -> [0: bb100, 1: bb101, otherwise: bb5];"###⟩,
    ⟨.publication, .outside (.cli 18819) r###"_160 = patch_json_number(copy _161, move _162, copy _136, move _163) -> [return: bb102, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _158) -> [return: bb134, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_159 = <Result<(), (u8, std::string::String)> as Try>::branch(move _160) -> [return: bb103, unwind unreachable];"###⟩,
    ⟨.publication, .other .branch r###"switchInt(move _164) -> [0: bb104, 1: bb105, otherwise: bb5];"###⟩,
    ⟨.publication, .other .library r###"_171 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _216) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _165) -> [return: bb134, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_167 = Arguments::<'_>::new::<4, 1>(move _172, copy _173) -> [return: bb107, unwind unreachable];"###⟩,
    ⟨.publication, .other .io r###"_166 = std::io::_print(move _167) -> [return: bb108, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_138) -> [return: bb127, unwind unreachable];"###⟩,
    ⟨.publication, .other .clock r###"_174 = Instant::now() -> [return: bb110, unwind unreachable];"###⟩,
    ⟨.publication, .outside (.cli 19536) r###"_175 = render_text(copy _176, move _177) -> [return: bb111, unwind unreachable];"###⟩,
    ⟨.publication, .other .clock r###"_180 = Instant::elapsed(move _181) -> [return: bb112, unwind unreachable];"###⟩,
    ⟨.publication, .other .clock r###"_178 = Duration::as_millis(move _179) -> [return: bb113, unwind unreachable];"###⟩,
    ⟨.publication, .site 565⟩,
    ⟨.publication, .other .library r###"_185 = <std::string::String as Deref>::deref(move _186) -> [return: bb115, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_184 = core::str::<impl str>::rfind::<&str>(copy _185, const TIMING_PLACEHOLDER) -> [return: bb116, unwind unreachable];"###⟩,
    ⟨.publication, .other .branch r###"switchInt(move _187) -> [1: bb117, 0: bb123, otherwise: bb5];"###⟩,
    ⟨.publication, .outside (.cli 19058) r###"_189 = render_timing_line(copy _190) -> [return: bb118, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_195 = core::str::<impl str>::len(move _196) -> [return: bb119, unwind unreachable];"###⟩,
    ⟨.publication, .other .guard r###"assert(!move (_197.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _188, move _195) -> [success: bb120, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_198 = <std::string::String as Deref>::deref(copy _199) -> [return: bb121, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_191 = std::string::String::replace_range::<std::ops::Range<usize>>(move _192, move _193, copy _198) -> [return: bb122, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_189) -> [return: bb123, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_205 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _217) -> [return: bb124, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_201 = Arguments::<'_>::new::<2, 1>(move _206, copy _207) -> [return: bb125, unwind unreachable];"###⟩,
    ⟨.publication, .other .io r###"_200 = std::io::_print(move _201) -> [return: bb126, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_175) -> [return: bb127, unwind unreachable];"###⟩,
    ⟨.publication, .outside (.cli 20787) r###"_208 = policy_fails(move _209, move _210) -> [return: bb128, unwind unreachable];"###⟩,
    ⟨.publication, .other .branch r###"switchInt(move _208) -> [0: bb130, otherwise: bb129];"###⟩,
    ⟨.publication, .other .jump r###"goto -> bb131;"###⟩,
    ⟨.publication, .other .jump r###"goto -> bb131;"###⟩,
    ⟨.publication, .other .drop r###"drop(_99) -> [return: bb132, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_94) -> [return: bb133, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_1) -> [return: bb138, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_138) -> [return: bb135, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_99) -> [return: bb136, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_94) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_1) -> [return: bb138, unwind unreachable];"###⟩,
    ⟨.publication, .other .exit r###"return;"###⟩]⟩

def cli17783Entry : Entry :=
  ⟨17783, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17794Entry : Entry :=
  ⟨17794, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17805Entry : Entry :=
  ⟨17805, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17816Entry : Entry :=
  ⟨17816, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17827Entry : Entry :=
  ⟨17827, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17838Entry : Entry :=
  ⟨17838, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17849Entry : Entry :=
  ⟨17849, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17860Entry : Entry :=
  ⟨17860, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17871Entry : Entry :=
  ⟨17871, [
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17882Entry : Entry :=
  ⟨17882, [
    ⟨.analysis, .site 566⟩,
    ⟨.analysis, .other .library r###"_5 = Arguments::<'_>::new::<24, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = format(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17939Entry : Entry :=
  ⟨17939, [
    ⟨.analysis, .site 567⟩,
    ⟨.analysis, .other .library r###"_5 = Arguments::<'_>::new::<24, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = format(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli17996Entry : Entry :=
  ⟨17996, [
    ⟨.analysis, .other .library r###"_9 = core::fmt::rt::Argument::<'_>::new_display::<toml::ser::Error>(copy _12) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_5 = Arguments::<'_>::new::<49, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_4 = format(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .library r###"_3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .drop r###"drop(_2) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩]⟩

def cli18055Entry : Entry :=
  ⟨18055, [
    ⟨.publication, .other .library r###"_9 = core::fmt::rt::Argument::<'_>::new_display::<serde_json::Error>(copy _12) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_5 = Arguments::<'_>::new::<40, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_4 = format(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_2) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.publication, .other .exit r###"return;"###⟩]⟩

def cli18639Entry : Entry :=
  ⟨18639, [
    ⟨.analysis, .other .branch r###"switchInt(move _2) -> [1: bb1, 0: bb2, otherwise: bb9];"###⟩,
    ⟨.analysis, .site 568⟩,
    ⟨.analysis, .other .io r###"_4 = Path::new::<str>(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.analysis, .other .io r###"_6 = Path::is_file(copy _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨.analysis, .site 569⟩,
    ⟨.analysis, .site 570⟩,
    ⟨.analysis, .other .jump r###"goto -> bb8;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩]⟩

def cli18704Entry : Entry :=
  ⟨18704, [
    ⟨.analysis, .other .branch r###"switchInt(move _3) -> [1: bb1, 0: bb3, otherwise: bb14];"###⟩,
    ⟨.analysis, .site 571⟩,
    ⟨.analysis, .other .jump r###"goto -> bb3;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _6) -> [1: bb4, 0: bb5, otherwise: bb14];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb5;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _8) -> [1: bb6, 0: bb7, otherwise: bb14];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb7;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _10) -> [1: bb8, 0: bb9, otherwise: bb14];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb9;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _12) -> [1: bb10, 0: bb11, otherwise: bb14];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb11;"###⟩,
    ⟨.analysis, .other .branch r###"switchInt(move _14) -> [1: bb12, 0: bb13, otherwise: bb14];"###⟩,
    ⟨.analysis, .other .jump r###"goto -> bb13;"###⟩,
    ⟨.analysis, .other .exit r###"return;"###⟩,
    ⟨.analysis, .other .unreachable r###"unreachable;"###⟩]⟩

def cli19168Entry : Entry :=
  ⟨19168, [
    ⟨.publication, .other .branch r###"switchInt(move _2) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨.publication, .other .unreachable r###"unreachable;"###⟩,
    ⟨.publication, .other .io r###"_43 = args() -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.publication, .other .branch r###"switchInt(move _10) -> [0: bb5, 1: bb4, otherwise: bb1];"###⟩,
    ⟨.publication, .other .jump r###"goto -> bb6;"###⟩,
    ⟨.publication, .other .jump r###"goto -> bb6;"###⟩,
    ⟨.publication, .other .library r###"_15 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _56) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_16 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _57) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_17 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _58) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_18 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _59) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_6 = Arguments::<'_>::new::<37, 4>(move _19, copy _20) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_5 = format(move _6) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_4 = must_use::<std::string::String>(move _5) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.publication, .other .branch r###"switchInt(move _21) -> [1: bb14, 0: bb22, otherwise: bb1];"###⟩,
    ⟨.publication, .other .library r###"_33 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _60) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_29 = Arguments::<'_>::new::<10, 1>(move _34, copy _35) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_28 = format(move _29) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_27 = must_use::<std::string::String>(move _28) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_25 = <std::string::String as Deref>::deref(copy _26) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_23 = std::string::String::push_str(move _24, copy _25) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_27) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_22) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop((_3.1: std::string::String)) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨.publication, .site 572⟩,
    ⟨.publication, .site 573⟩,
    ⟨.publication, .other .library r###"_39 = <Vec<std::string::String> as Deref>::deref(move _40) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_38 = std::slice::<impl [std::string::String]>::join::<&str>(copy _39, move _44) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_41) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_52 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _61) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_53 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _62) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_47 = Arguments::<'_>::new::<68, 2>(move _54, copy _55) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_46 = format(move _47) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_45 = must_use::<std::string::String>(move _46) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_38) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_37) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨.publication, .other .exit r###"return;"###⟩]⟩

def cli19482Entry : Entry :=
  ⟨19482, [
    ⟨.publication, .other .library r###"_8 = core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>(copy _11) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_4 = Arguments::<'_>::new::<2, 1>(move _9, copy _10) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_3 = format(move _4) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.publication, .other .library r###"_0 = must_use::<std::string::String>(move _3) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.publication, .other .drop r###"drop(_2) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.publication, .other .exit r###"return;"###⟩]⟩

def cli16388Entry : Entry :=
  ⟨16388, [
    ⟨.argv, .other .io r###"_2 = args() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨.argv, .other .library r###"_1 = <std::env::Args as Iterator>::collect::<Vec<std::string::String>>(move _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨.argv, .other .library r###"_4 = <Vec<std::string::String> as Deref>::deref(copy _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨.argv, .outside (.cli 15689) r###"_3 = rewrite_draw_option(copy _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨.argv, .other .library r###"_8 = <Vec<std::string::String> as Deref>::deref(copy _9) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨.argv, .outside (.cli 15191) r###"_7 = expand_benchmark_file(copy _8) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨.argv, .other .branch r###"switchInt(move _11) -> [0: bb8, 1: bb9, otherwise: bb7];"###⟩,
    ⟨.argv, .other .unreachable r###"unreachable;"###⟩,
    ⟨.argv, .other .branch r###"switchInt(move _10) -> [0: bb10, 1: bb11, otherwise: bb7];"###⟩,
    ⟨.argv, .other .library r###"_20 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _37) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨.argv, .other .library r###"_6 = <Cli as Parser>::parse_from::<&Vec<std::string::String>, &std::string::String>(move _13) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨.argv, .other .library r###"_6 = <Cli as Parser>::parse_from::<Vec<std::string::String>, std::string::String>(copy _12) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨.argv, .other .library r###"_16 = Arguments::<'_>::new::<4, 1>(move _21, copy _22) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨.argv, .other .io r###"_15 = std::io::_eprint(move _16) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨.argv, .other .library r###"_0 = <ExitCode as From<u8>>::from(const INPUT_ERROR_EXIT) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨.argv, .site 574⟩,
    ⟨.argv, .other .branch r###"switchInt(move _25) -> [0: bb18, 1: bb17, otherwise: bb7];"###⟩,
    ⟨.argv, .other .library r###"_34 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _38) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨.argv, .other .library r###"_0 = <ExitCode as From<u8>>::from(copy _26) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.argv, .other .library r###"_30 = Arguments::<'_>::new::<4, 1>(move _35, copy _36) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨.argv, .other .io r###"_29 = std::io::_eprint(move _30) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨.argv, .other .library r###"_0 = <ExitCode as From<u8>>::from(copy _27) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨.argv, .other .drop r###"drop(_28) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨.argv, .other .drop r###"drop(_3) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨.argv, .other .drop r###"drop(_1) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨.argv, .other .branch r###"switchInt(move _40) -> [1: bb29, 0: bb29, otherwise: bb7];"###⟩,
    ⟨.argv, .other .drop r###"drop(_14) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨.argv, .other .drop r###"drop(_3) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨.argv, .other .drop r###"drop(_1) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨.argv, .other .exit r###"return;"###⟩,
    ⟨.argv, .other .branch r###"switchInt(move _39) -> [0: bb15, 1: bb15, otherwise: bb7];"###⟩]⟩

def cliEntries : List Entry := [
  cli7230Entry,
  cli8406Entry,
  cli16620Entry,
  cli17783Entry,
  cli17794Entry,
  cli17805Entry,
  cli17816Entry,
  cli17827Entry,
  cli17838Entry,
  cli17849Entry,
  cli17860Entry,
  cli17871Entry,
  cli17882Entry,
  cli17939Entry,
  cli17996Entry,
  cli18055Entry,
  cli18639Entry,
  cli18704Entry,
  cli19168Entry,
  cli19482Entry,
  cli16388Entry]

def UnitId.entries : UnitId → List Entry
  | .pin => pinEntries
  | .cli => cliEntries

def allRows : List Row := (pinEntries ++ cliEntries).flatMap Entry.rows

def slot (d : Row) : Option Nat :=
  match d.op with
  | .site i => some i
  | _ => none

def UnitId.check (u : UnitId) : Bool := paired (Entry.check u) 0 u.bodies u.entries

/-- A certificate for a concatenation follows from certificates for its two
parts, since block numbering restarts at zero inside each body. -/
private theorem combine {u : UnitId} {left right : List Body} {a b : List Entry}
    (l : paired (Entry.check u) 0 left a = true)
    (r : paired (Entry.check u) 0 right b = true) :
    paired (Entry.check u) 0 (left ++ right) (a ++ b) = true := by
  have shift : ∀ (xs : List Body) (ys : List Entry) (i j : Nat),
      paired (Entry.check u) i xs ys = paired (Entry.check u) j xs ys := by
    intro xs
    induction xs with
    | nil => intro ys i j; cases ys <;> rfl
    | cons x xs ih =>
      intro ys i j
      cases ys with
      | nil => rfl
      | cons y ys =>
        simp only [paired]
        rw [ih ys (i+1) (j+1)]
        rfl
  induction left generalizing a with
  | nil => cases a with
    | nil => exact r
    | cons => contradiction
  | cons x xs ih =>
    cases a with
    | nil => contradiction
    | cons y ys =>
      simp only [paired, Bool.and_eq_true] at l
      simp only [List.cons_append, paired, Bool.and_eq_true]
      refine ⟨l.1, ?_⟩
      rw [shift _ _ _ 0]
      exact ih (by rw [shift _ _ _ 1]; exact l.2)

private def slice (u : UnitId) (i n : Nat) : Bool :=
  paired (Entry.check u) 0 ((u.bodies.drop i).take n) ((u.entries.drop i).take n)

private theorem join {u : UnitId} {i m n : Nat}
    (l : slice u i m = true) (r : slice u (i + m) n = true) :
    slice u i (m + n) = true := by
  unfold slice at *
  simp only [← List.drop_drop] at r
  have h := combine l r
  rw [List.take_add, List.take_add]
  exact h

private theorem pinRange0 : slice .pin 0 30 = true := by decide +kernel
private theorem pinRange30 : slice .pin 30 22 = true := by decide +kernel
private theorem pinRange52 : slice .pin 52 20 = true := by decide +kernel
private theorem pinRange72 : slice .pin 72 17 = true := by decide +kernel
private theorem pinRange89 : slice .pin 89 4 = true := by decide +kernel
private theorem pinRange93 : slice .pin 93 14 = true := by decide +kernel
private theorem pinRange107 : slice .pin 107 18 = true := by decide +kernel
private theorem pinRange125 : slice .pin 125 14 = true := by decide +kernel
private theorem pinRange139 : slice .pin 139 7 = true := by decide +kernel
private theorem pinRange146 : slice .pin 146 6 = true := by decide +kernel
private theorem pinRange152 : slice .pin 152 8 = true := by decide +kernel
private theorem pinRange160 : slice .pin 160 35 = true := by decide +kernel
private theorem pinRange195 : slice .pin 195 7 = true := by decide +kernel
private theorem pinRange202 : slice .pin 202 12 = true := by decide +kernel
private theorem pinRange214 : slice .pin 214 14 = true := by decide +kernel
private theorem pinRange228 : slice .pin 228 26 = true := by decide +kernel
private theorem pinRange254 : slice .pin 254 7 = true := by decide +kernel
private theorem pinRange261 : slice .pin 261 20 = true := by decide +kernel
private theorem cliRange0 : slice .cli 0 14 = true := by decide +kernel
private theorem cliRange14 : slice .cli 14 7 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem certificate : ∀ u : UnitId, u.check = true := by
  intro u
  cases u with
  | pin =>
    have h : slice .pin 0 281 = true :=
      (join (n := 135) (join (n := 57) (join (n := 37) (join (n := 22) pinRange0 pinRange30) (join (n := 17) pinRange52 pinRange72)) (join (n := 39) (join (n := 14) pinRange89 pinRange93) (join (n := 21) pinRange107 (join (n := 7) pinRange125 pinRange139)))) (join (n := 79) (join (n := 42) (join (n := 8) pinRange146 pinRange152) (join (n := 7) pinRange160 pinRange195)) (join (n := 53) (join (n := 14) pinRange202 pinRange214) (join (n := 27) pinRange228 (join (n := 20) pinRange254 pinRange261)))))
    exact h
  | cli =>
    have h : slice .cli 0 21 = true :=
      (join (n := 7) cliRange0 cliRange14)
    exact h

/- All first-party sites occur exactly once in body and block order. -/
set_option maxHeartbeats 3000000 in
theorem numbering : allRows.filterMap slot = List.range Calls.sites.length := by decide +kernel

theorem complete (u : UnitId) : u.entries.length = u.bodies.length :=
  (paired_length (test := Entry.check u) (start := 0) (xs := u.bodies) (ys := u.entries)
    (certificate u)).symm

theorem classified {u : UnitId} {i : Nat} {b : Body} (body : u.bodies[i]? = some b) :
    ∃ e, u.entries[i]? = some e ∧ Entry.BoundTo u b e := by
  obtain ⟨e, atE, checked⟩ := paired_at (test := Entry.check u) (start := 0)
    (ys := u.entries) (certificate u) body
  exact ⟨e, atE, Entry.checked checked⟩

theorem covered {f : Files} {p} (admitPin : load f = some p)
    {u : UnitId} {i pc : Nat} {b : Body} {op : Block}
    (body : u.bodies[i]? = some b) (code : b.blocks[pc]? = some op) :
    ∃ (text : String) (e : Entry) (d : Row), u.bytes f = text.toUTF8 ∧
      Bound b (Artifact.rows text) ∧ u.entries[i]? = some e ∧ e.line = b.first ∧
      e.rows[pc]? = some d ∧ d.BoundTo (u.ref b.first) pc op := by
  obtain ⟨e, eq, start, _, checked⟩ := classified body
  obtain ⟨d, row, bound⟩ := checked pc op code
  obtain ⟨text, raw, admitted⟩ := u.bound admitPin
  exact ⟨text, e, d, raw, admitted b (List.mem_of_getElem? body), eq, start, row, bound⟩

end RegexRel.SourceMatch.BuiltinPin.Coverage
