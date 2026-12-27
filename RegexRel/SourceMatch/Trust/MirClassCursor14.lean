module

public import RegexRel.SourceMatch.Trust.MirEscapeCursor14
public import RegexRel.SourceMatch.Trust.ClassCursorBridge13

/-! Mutable parser receiver operations for the class scanner. Peek and
peek_n use a real shared child loan and the typed local callee, then
recover the original exclusive parser. Token dispatch consumes the
actual bumped scalar and, on the backslash branch, calls the same
typed escape prefix on the returned receiver. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirClassCursor14

open MirBorrow14 (Cell Ref read active reborrowShared release push handle)
open MirCursor14 (Cursor Value)
open MirCursorModel14 (Related updated advance)
open RegexSourceLanguage (ClassToken)
open RustParserStream (Entry)
open ClassCode12 (boolBranch)
open ClassExec12 (optionTag)

structure Observed (cfg : Type) where
  cell : Cell (Cursor cfg)
  item : Option Entry

def inspected (c : Cell (Cursor cfg)) : Cell (Cursor cfg) :=
  {c with next := c.next+1}

/-- The observed Option is returned by the actual typed callee. No
independent entry or position is passed into the caller. -/
def inspect (c : Cell (Cursor cfg)) (r : Ref)
    (callee : Cell (Cursor cfg) → Ref → Option (Value cfg)) : Option (Observed cfg) := do
  guard (r.loan.kind = .exclusive)
  let (child,locked) ← reborrowShared c r
  let .optionalEntry item ← callee locked child | none
  let parent ← release locked child
  return ⟨parent,item⟩

theorem inspect_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (callee : Cell (Cursor cfg) → Ref → Option (Value cfg)) (item : Option Entry)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (returned : callee (push c .shared) (handle c .shared) = some (.optionalEntry item)) :
    inspect c r callee = some ⟨inspected c,item⟩ := by
  have issued : active c r = true := by
    unfold MirBorrow14.read at live
    split at live <;> [assumption; contradiction]
  have content : c.contents = some s := by simpa [MirBorrow14.read,issued] using live
  unfold inspect
  simp [exclusive,reborrowShared,issued,content,returned,MirBorrow14.child_release,inspected]

theorem read_inspected (c : Cell (Cursor cfg)) (r : Ref) :
    read (inspected c) r = read c r := rfl

def peek (c : Cell (Cursor cfg)) (r : Ref) : Option (Observed cfg) :=
  inspect c r (fun child h => MirCursor14.peekBody child (MirCursor14.peekArgs h))

theorem peek_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s) :
    peek c r = some ⟨inspected c,RustParserStream.peek s.input s.pos⟩ := by
  have content : c.contents = some s := by
    unfold MirBorrow14.read at live
    split at live <;> [exact live; contradiction]
  have child : read (push c .shared) (handle c .shared) = some s :=
    (MirBorrow14.read_new c .shared).trans content
  exact inspect_exact c r s _ _ live exclusive
    (MirCursorModel14.peek_model _ _ s child rfl related)

def ahead (c : Cell (Cursor cfg)) (r : Ref) (distance : Nat) : Option (Observed cfg) :=
  inspect c r (fun child h => MirCursor14.aheadBody child (MirCursor14.aheadArgs h distance))

theorem ahead_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg) (distance : Nat)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.pos+distance < 2^64) :
    ahead c r distance = some ⟨inspected c,RustParserStream.peekN s.input s.pos distance⟩ := by
  have content : c.contents = some s := by
    unfold MirBorrow14.read at live
    split at live <;> [exact live; contradiction]
  have child : read (push c .shared) (handle c .shared) = some s :=
    (MirBorrow14.read_new c .shared).trans content
  have returned := MirCursorModel14.ahead_model _ _ s distance child rfl related
  rw [ite_eq_left width] at returned
  exact inspect_exact c r s _ _ live exclusive returned

/-- A successful first peek bounds the position; the captured range
probe's distance 1 cannot overflow the 64-bit scalar cursor. -/
theorem look_width (s : Cursor cfg) (e : Entry)
    (found : RustParserStream.peek s.input s.pos = some e)
    (width : s.input.utf8ByteSize < 2^64) : s.pos+1 < 2^64 := by
  have count := (RustParserStream.bump_success s.input s.pos e found).2.1
  exact Nat.lt_of_le_of_lt count
    (Nat.lt_of_le_of_lt (MatchRelB2MirSafety.scalar_count_input s.input) width)

structure Taken (cfg : Type) where
  cell : Cell (Cursor cfg)
  item : Entry
  next : Nat

def take (c : Cell (Cursor cfg)) (r : Ref) : Option (Taken cfg) := do
  let result ← MirBump14.body c (MirBump14.parentArgs r)
  let e ← result.item
  let after ← read result.cell r
  return ⟨result.cell,e,after.pos⟩

theorem take_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) :
    take c r = (RustParserStream.peek s.input s.pos).map (fun e => ⟨updated c s,e,s.pos+1⟩) := by
  unfold take
  rw [MirCursorModel14.bump_model c r s live exclusive related
    (Nat.lt_of_le_of_lt (MatchRelB2MirSafety.scalar_count_input s.input) width)]
  cases found : RustParserStream.peek s.input s.pos with
  | none => simp [RustParserStream.bump,found,Bind.bind,Option.bind]
  | some e =>
    simp [RustParserStream.bump,found,Bind.bind,Option.bind,MirCursorModel14.read_updated c r s live,advance]

structure TokenResult (cfg : Type) where
  cell : Cell (Cursor cfg)
  item : ClassToken
  next : Nat

def token {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (c : Cell (Cursor cfg)) (r : Ref)
    (seen : Bool) : Option (TokenResult cfg) := do
  guard (route.program.tokenBump = 1)
  let taken ← take c r
  match ClassExec12.atomEdge i.code.atom seen taken.item.character with
  | 11 => return ⟨taken.cell,.raw ']',taken.next⟩
  | 14 =>
    let out ← MirEscapeCursor14.run esc.code.val taken.cell r
    let ch ← out.receipt.item
    return ⟨out.cell,.escaped ch,out.receipt.next⟩
  | 15 => return ⟨taken.cell,.raw taken.item.character,taken.next⟩
  | _ => none

def tokenCell (c : Cell (Cursor cfg)) (s : Cursor cfg) (tok : ClassToken) (next : Nat) : Cell (Cursor cfg) :=
  {c with next := c.next+(match tok with | .raw _ => 1 | .escaped _ => 2),
          contents := some {s with pos := next}}

theorem token_exact {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (c : Cell (Cursor cfg)) (r : Ref)
    (s : Cursor cfg) (seen : Bool) (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) :
    token i route esc c r seen =
      (ClassLoop.token ClassLoop.atomControl s.input seen s.pos).map
        (fun (tok,j) => ⟨tokenCell c s tok j,tok,j⟩) := by
  unfold token
  rw [take_exact c r s live exclusive related width,route.expected,i.canonical,← ClassExec12.token_exact]
  unfold ClassExec12.token
  cases found : RustParserStream.peek s.input s.pos with
  | none => rfl
  | some e =>
    have after : (advance s).pos = s.pos+1 := by simp [advance,RustParserStream.bump,found]
    have escape := MirEscapeCursor14.reached esc route.cursor (updated c s) r (advance s) s.pos e
      (MirCursorModel14.read_updated c r s live) exclusive (MirCursorModel14.advance_related s related)
      width after found
    simp only [Option.map_some,Bind.bind,Option.bind_some] at *
    change (match ClassExec12.atomEdge ClassCode12.Atom.canonical seen e.character with
      | 11 => _
      | 14 => _
      | 15 => _
      | _ => _) = _
    rw [escape]
    generalize edge : ClassExec12.atomEdge ClassCode12.Atom.canonical seen e.character = n
    by_cases a : n = 11
    · rw [a]
      simp [tokenCell,updated,advance,RustParserStream.bump,found]
    by_cases b : n = 14
    · rw [b]
      unfold RustParserStream.peekN
      cases second : RustParserStream.peek s.input (s.pos+1) with
      | none => simp [advance,second,RustParserStream.bump,found,Option.bind]
      | some e2 =>
        simp [tokenCell,updated,advance,RustParserStream.bump,found,second,Nat.add_assoc]
    by_cases d : n = 15
    · rw [d]
      simp [tokenCell,updated,advance,RustParserStream.bump,found]
    split <;> simp_all


structure Decision (cfg : Type) where
  cell : Cell (Cursor cfg)
  chosen : Bool

def probeNeeds (code : ClassCode12.Probe) (here : Option Entry) : Bool :=
  let mark := code.peek.target (optionTag here)
  let mark := if mark = 35 then
      match here with | some e => code.dash.target e.character.toNat | none => 30
    else mark
  boolBranch code.aheadEntry (mark == 36) == 38

def probeExtend (code : ClassCode12.Probe) (next : Option Entry) : Bool :=
  let stop := code.ahead.target (optionTag next)
  let stop := if stop = 41 then
      match next with | some e => code.endChar.target e.character.toNat | none => 30
    else stop
  boolBranch code.extend (stop == 42) == 44

def look {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (c : Cell (Cursor cfg)) (r : Ref) : Option (Decision cfg) := do
  let here ← peek c r
  if probeNeeds i.code.probe here.item then
    let next ← ahead here.cell r route.program.rangeDistance
    return ⟨next.cell,probeExtend i.code.probe next.item⟩
  else return ⟨here.cell,false⟩

theorem probe_exact (s : String) (pos : Nat) :
    (if probeNeeds ClassCode12.Probe.canonical (RustParserStream.peek s pos) then
      probeExtend ClassCode12.Probe.canonical (RustParserStream.peekN s pos 1)
    else false) = ClassLoop.look ClassLoop.rangeControl s pos := by
  rw [← ClassExec12.look_exact]
  simp [ClassExec12.look,probeNeeds,probeExtend]; rfl

theorem look_exact {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 ∧ look i route c r =
      some ⟨{c with next := c.next+n},ClassLoop.look ClassLoop.rangeControl s.input s.pos⟩ := by
  unfold look
  rw [peek_exact c r s live exclusive related,route.expected,i.canonical,← probe_exact]
  simp only [Bind.bind,Option.bind_some]
  cases found : RustParserStream.peek s.input s.pos with
  | none => exact ⟨1,by decide,by decide,rfl⟩
  | some e =>
    by_cases branch : probeNeeds ClassCode12.Probe.canonical (some e) = true
    · have next := ahead_exact (inspected c) r s 1
        ((read_inspected c r).trans live) exclusive related (look_width s e found width)
      refine ⟨2,by decide,by decide,?_⟩
      change (if probeNeeds ClassCode12.Probe.canonical (some e) then
        (ahead (inspected c) r 1).bind (fun next =>
          some (⟨next.cell,probeExtend ClassCode12.Probe.canonical next.item⟩ : Decision cfg))
        else some ⟨inspected c,false⟩) = _
      rw [branch,next]
      rfl
    · refine ⟨1,by decide,by decide,?_⟩
      simp [show ClassAdmission12.Code.canonical.probe = ClassCode12.Probe.canonical from rfl,branch,inspected]

theorem read_tokenCell (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg) (tok : ClassToken) (next : Nat)
    (live : read c r = some s) :
    read (tokenCell c s tok next) r = some {s with pos := next} := by
  have issued : active c r = true := by
    unfold MirBorrow14.read at live
    split at live <;> [assumption; contradiction]
  rw [MirBorrow14.read,show active (tokenCell c s tok next) r = active c r from rfl,issued]
  rfl

theorem probe_has_dash (s : String) (pos : Nat)
    (chosen : ClassLoop.look ClassLoop.rangeControl s pos = true) :
    ∃ e, RustParserStream.peek s pos = some e ∧ e.character = '-' := by
  rw [ClassLoop.look_exact,MatchRelB2MirClass.ClassPlan.rangeLook] at chosen
  cases found : RustParserStream.peek s pos with
  | none => simp [found] at chosen
  | some e =>
    refine ⟨e,rfl,?_⟩
    cases second : RustParserStream.peekN s pos 1 with
    | none => simp [found,second] at chosen
    | some next =>
      simp only [found,second] at chosen
      change (e.character == '-' && next.character != ']') = true at chosen
      have both : e.character = '-' ∧ next.character ≠ ']' := by simpa using chosen
      exact both.1

end RegexRel.SourceMatch.Trust.MirClassCursor14
