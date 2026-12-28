module

public import RegexRel.SourceMatch.Trust.NativeClassReplay14

/-! The decoded raw operands are normalized before union. Every accepted
union preserves this invariant, including its byte-backed readback. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassNormal14

open NativeClassScan14 (InputCell Edge edge decode)
open NativeClassWalk14 (scan Returned)
open NativeClassJournal14 (Op typed)
open NativeClassReplay14 (Caller Ready Image execute fits)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Ref read)
open RegexSourceLanguage (ClassItem Policy)
open MirPaid14 (Meter)
open MirPaidClassUnion14 (State)
open MirNormalization14 (project)

def Normal (x : Op) : Prop := ClassUnionStorage.ready (x.incoming.map project)

theorem decoded {p : Policy} {input : String} {first : Bool} {i k : Nat}
    {item : ClassItem} {cls : CharClass} (parser : ClassAdmission12.Image rows)
    (charset : CharsetMatch.Image mir) (a : Address) (owner : Nat)
    (ok : ClassExec12.interpret parser.code.range p input first i k item = .ok cls) :
    ∃ x, decode a owner p input first i k cls item = some x ∧ Normal x := by
  cases item with
  | unit u =>
    obtain ⟨words,lowered,_,valid⟩ := NativeClassLower14.unit parser charset a owner ok
    exact ⟨.unit u words, by simp [decode,lowered], valid⟩
  | range l r =>
    obtain ⟨lo,hi,bounds,_⟩ := NativeClassLower14.range parser a owner ok
    exact ⟨.range l r lo hi (NativeClassLower14.leftSpan input i l)
      (NativeClassLower14.rightSpan input i k l),
      by simp [decode,bounds.leftMeaning,bounds.rightMeaning],by
        change ClassUnionStorage.ready [MirNormalization14.project (MirCharsetConstruct14.endpoints lo hi)]
        rw [MirCharsetConstruct14.endpoints_project]
        exact ClassUnionStorage.singleton_ready bounds.order (RustCharsetPrimitives.u32_fits hi)⟩

def normalEdge : Edge → Prop
  | .stop _ => True
  | .call x _ => Normal x

variable {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
  (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
  (charset : CharsetMatch.Image mir) (a : Address) (r : Ref) (start : Nat)

include charset in
theorem next (owner : Nat) (seen : Bool) (cell : InputCell) :
    normalEdge (edge i route esc a r start owner seen cell) := by
  cases sc : read cell r with
  | none => simp [edge,sc,normalEdge]
  | some s =>
    cases hc : MirClassHead14.head i cell r seen with
    | none => simp [edge,sc,hc,normalEdge]
    | some h =>
      simp only [edge,sc,hc,Id.run]
      split
      · trivial
      · cases MirClassCursor14.take h.cell r <;> trivial
      · cases it : MirClassItem14.item i route esc h.cell r seen with
        | none => trivial
        | some t =>
          dsimp only
          cases ok : ClassExec12.interpret i.code.range s.config s.input (!seen) s.pos t.next t.item with
          | error hit => trivial
          | ok cls =>
            obtain ⟨x,hx,size⟩ := decoded i charset a owner ok
            simp only [hx,normalEdge]
            exact size
      · trivial

include charset in
theorem scanned (fuel owner : Nat) (seen : Bool) (cell : InputCell) :
    ∀ x, ∀ (_mem : x ∈ (scan i route esc a r start fuel owner seen cell).ops), Normal x := by
  induction fuel generalizing owner seen cell with
  | zero => simp [scan]
  | succ n ih =>
    have good := next i route esc charset a r start owner seen cell
    rw [scan]
    cases e : edge i route esc a r start owner seen cell with
    | stop stop => simp
    | call x cell' =>
      rw [e] at good
      intro y mem
      rcases List.mem_cons.mp mem with same | rest
      · subst y
        exact good
      · exact ih (owner+19) true cell' y rest


theorem series {mir : String} (code : ClassCompilation.Image mir) (m : Meter) (cursor owner : Nat)
    {xs : List Op} {old out : State}
    (initial : ClassUnionStorage.ready old.view.rows)
    (good : ∀ x, ∀ (_mem : x ∈ xs), Normal x)
    (success : (typed m cursor code.program owner xs old).output = .ok (some out)) :
    ClassUnionStorage.ready out.view.rows := by
  induction xs generalizing old owner with
  | nil =>
    cases success
    exact initial
  | cons x xs ih =>
    have operand := good x (by simp)
    obtain ⟨_,width,layout⟩ := ClassUnionStorage.union_width initial operand
    have width' : old.words.length + x.incoming.length < 2^64 := by
      simpa only [State.view, List.length_map] using width
    have layout' : 8 * (MirPaidClassUnion14.request x.item old x.incoming).slots < 2^63 := by
      simpa only [MirPaidClassUnion14.request, ClassAllocation.Request.slots, State.view,
        List.length_map] using layout
    by_cases admits : MirPaidClassUnion14.peak x.item old x.incoming ≤ m.bytes
    · obtain ⟨next,step,rows⟩ :=
        MirPaidClassUnion14.admitted_exact m code cursor (owner+16) old x.item x.incoming width' layout' admits
      have nextNormal : ClassUnionStorage.ready next.view.rows := by
        rw [rows]
        exact ClassUnionStorage.union_ready initial operand
      rw [typed,step] at success
      change (typed m cursor code.program (owner+19) xs next).output = .ok (some out) at success
      exact ih (owner+19) nextNormal (fun y mem => good y (List.mem_cons_of_mem _ mem)) success
    · rw [typed, MirPaidClassUnion14.denied _ _ _ _ _ _ _ layout' (Nat.lt_of_not_ge admits)] at success
      contradiction

theorem ready (im : Image raw manifest) (a : Address) (r : Ref) (start fuel owner : Nat)
    (seen : Bool) (cell : InputCell) (m : Meter) (c : Caller)
    (ready : Ready c) (space : fits im a r start fuel owner seen cell c)
    {out : Returned}
    (ran : (execute im a r start fuel owner seen cell m c).output = .ok (some out))
    {v : State}
    (physical : NativeClassCost14.physical out.machine.heap.bytes out.machine.heap.owners out.machine.owner = some v) :
    ClassUnionStorage.ready v.view.rows := by
  obtain ⟨ordered,_⟩ := NativeClassWalk14.factor im.parser im.sets.norm.classes.sh.esc.cls
    im.esc a r start im.sets m im.native.member.code.program fuel owner seen ⟨[],0⟩ cell
  obtain ⟨boot,booted,_,agreement⟩ := NativeClassSeries14.enter (u := c.u) im.native m start owner
    ready.frame ready.slots ready.heap ready.fence ordered space
  rw [execute,booted] at ran
  dsimp only at ran
  rw [NativeClassWalk14.interleave] at ran
  rcases agreement with ⟨paid,w,value,done⟩ | ⟨_,_,_,_,_,_,_,_,_,_,stop,_⟩
  · rw [done.actual] at ran
    cases ran
    have projected := done.valid.read
    have same := Option.some.inj (physical.symm.trans projected)
    rw [same]
    exact series im.native.member.code m start owner (old := ⟨[],0⟩) ClassUnionStorage.ready_empty
      (scanned im.parser im.sets.norm.classes.sh.esc.cls im.esc im.sets a r start fuel owner seen cell)
      (by rw [done.model])
  · rw [stop] at ran
    contradiction

end RegexRel.SourceMatch.Trust.NativeClassNormal14
