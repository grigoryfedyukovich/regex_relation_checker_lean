module

public import RegexRel.SourceMatch.Trust.NativeClassReplay14

/-! A sufficient extent computed from the input length and the incoming
high-water mark alone. The decoder is used in the proof, never in the
address test. Exceeding the bound leaves the path-sensitive case open. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassBound14

open NativeClassScan14 (InputCell Edge edge decode)
open NativeClassWalk14 (scan Scan)
open NativeClassSpace14 (bound extra)
open NativeClassJournal14 (Op)
open NativeClassReplay14 (Caller Ready Image afterOpen sufficient)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Ref read)
open RegexSourceLanguage (ClassItem Policy)
open NativeClassStep14 (Member)

def small (x : Op) : Prop := x.incoming.length ≤ 2^32

theorem scratch (x : Op) (ok : small x) : extra x ≤ 16*2^32 := by
  cases x with
  | range => simp [extra]
  | unit u words =>
    change words.length ≤ 2^32 at ok
    have size := ClassUnionStorage.push_capacity_bound words.length
    cases u <;> simp only [extra,NativeClassRequests14.itemCapacity,ClassUnionBudget.operandCapacity]
    all_goals try split
    all_goals omega

def extent (limit n fuel : Nat) :=
  limit + fuel*(192+16*2^32+8*(n+fuel*2^32))

theorem reserve (limit n fuel : Nat) (xs : List Op) (count : xs.length ≤ fuel)
    (sizes : ∀ x, ∀ (_mem : x ∈ xs), small x) : bound limit n xs ≤ extent limit n fuel := by
  induction xs generalizing limit n fuel with
  | nil => simp [bound,extent]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at count
    | succ fuel =>
      have h := sizes x (by simp)
      have price := scratch x h
      unfold small at h
      rw [bound]
      refine (ih _ _ fuel (by simpa using count) (fun z hz => sizes z (List.mem_cons_of_mem _ hz))).trans ?_
      unfold extent
      rw [Nat.succ_mul fuel (2^32),Nat.succ_mul fuel]
      have bigger := Nat.mul_le_mul_left fuel (show
        192+16*2^32+8*(n+x.incoming.length+fuel*2^32) ≤
        192+16*2^32+8*(n+(fuel*2^32+2^32)) by omega)
      omega

theorem decoded {p : Policy} {input : String} {first : Bool} {i k : Nat}
    {item : ClassItem} {cls : CharClass} (parser : ClassAdmission12.Image rows)
    (charset : CharsetMatch.Image mir) (a : Address) (owner : Nat)
    (ok : ClassExec12.interpret parser.code.range p input first i k item = .ok cls) :
    ∃ x, decode a owner p input first i k cls item = some x ∧ small x := by
  cases item with
  | unit u =>
    obtain ⟨words,lowered,_,valid⟩ := NativeClassLower14.unit parser charset a owner ok
    refine ⟨.unit u words,by simp [decode,lowered],?_⟩
    change words.length ≤ 2^32
    simpa only [List.length_map] using MatchRelA3Charset.normalized_interval_count _ valid.1 valid.2
  | range l r =>
    obtain ⟨lo,hi,bounds,_⟩ := NativeClassLower14.range parser a owner ok
    exact ⟨.range l r lo hi (NativeClassLower14.leftSpan input i l)
      (NativeClassLower14.rightSpan input i k l),
      by simp [decode,bounds.leftMeaning,bounds.rightMeaning],by change 1 ≤ 2^32; omega⟩

def finiteEdge : Edge → Prop
  | .stop _ => True
  | .call x _ => small x

variable {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
  (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
  (charset : CharsetMatch.Image mir) (a : Address) (r : Ref) (start : Nat)

include charset in
theorem next (owner : Nat) (seen : Bool) (cell : InputCell) :
    finiteEdge (edge i route esc a r start owner seen cell) := by
  cases sc : read cell r with
  | none => simp [edge,sc,finiteEdge]
  | some s =>
    cases hc : MirClassHead14.head i cell r seen with
    | none => simp [edge,sc,hc,finiteEdge]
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
            simp only [hx,finiteEdge]
            exact size
      · trivial

include charset in
theorem scanned (fuel owner : Nat) (seen : Bool) (cell : InputCell) :
    (scan i route esc a r start fuel owner seen cell).ops.length ≤ fuel ∧
      ∀ x, ∀ (_mem : x ∈ (scan i route esc a r start fuel owner seen cell).ops), small x := by
  induction fuel generalizing owner seen cell with
  | zero => simp [scan]
  | succ n ih =>
    have good := next i route esc charset a r start owner seen cell
    rw [scan]
    cases e : edge i route esc a r start owner seen cell with
    | stop stop => simp
    | call x cell' =>
      rw [e] at good
      obtain ⟨number,sizes⟩ := ih (owner+19) true cell'
      refine ⟨by simpa [Scan.cons] using number,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with same | rest
      · subst y
        exact good
      · exact sizes y rest

def fitsInput (r : Ref) (cell : InputCell) (c : Caller) :=
  ∀ s, read cell r = some s → extent (c.limit+32) 0 (s.input.toList.length+1) < 2^63

theorem enough (im : Image raw manifest) (owner : Nat) (cell : InputCell) (c : Caller)
    (space : fitsInput r cell c) : sufficient im a r start owner cell c := by
  intro s rc head _
  obtain ⟨count,sizes⟩ := scanned im.parser im.sets.norm.classes.sh.esc.cls im.esc im.sets
    a r start (s.input.toList.length+1) owner false head.cell
  exact (reserve (c.limit+32) 0 _ _ count sizes).trans_lt (space s rc)

theorem replay (im : Image raw manifest) (m : MirPaid14.Meter) (owner : Nat)
    (cell : InputCell) (c : Caller) (ready : Ready c) (space : fitsInput r cell c) :
    afterOpen im m a r start owner cell c =
      MirPaidClassWalk14.afterOpen m im.parser im.sets.norm.classes.sh.esc.cls im.esc
        im.native.member.code.program a r start owner cell := by
  exact NativeClassReplay14.afterOpen_eq im a r start owner cell m c ready
    (enough a r start im owner cell c space)

end RegexRel.SourceMatch.Trust.NativeClassBound14
