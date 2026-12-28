module

public import RegexRel.SourceMatch.Trust.NativeCoexistPosition14
public import RegexRel.SourceMatch.Trust.NativeQuantRunClassSpan14

/-! The cursor kept by each annotated checkpoint is readable through
the same exclusive parser reference. Its scalar index is bounded by
the input and advances past the cursor that entered the class scan. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistPosition14

open NativeClassScan14 (InputCell)
open NativeClassReplay14 (Caller)
open NativeClassJournal14 (Op)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MirBorrow14 (Ref read)
open RegexSourceLanguage (Policy)
open RustParserStream (peek Entry)
open MatchRelB2MirEndpoint (Address)
open MirPaid14 (Meter)

def Progress (r : Ref) (s : Cursor Policy) (cell : InputCell) : Prop :=
  ∃ pos, read cell r = some {s with pos} ∧ s.pos < pos ∧ pos ≤ s.entries.length

theorem Progress.after {r s cell} (p : Progress r s cell) {idx : Nat} (before : idx ≤ s.pos) :
    Progress r {s with pos := idx} cell := by
  obtain ⟨pos,read,advanced,bound⟩ := p
  exact ⟨pos,read,before.trans_lt advanced,bound⟩

theorem next_read {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    {a r start owner seen cell s op next}
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (called : NativeClassScan14.edge i route esc a r start owner seen cell = .call op next) :
    Progress r s next := by
  unfold NativeClassScan14.edge at called
  simp only [live,MirClassHead14.head_exact i cell r s seen live exclusive related,Id.run,Pure.pure] at called
  have liveHead : read (MirClassCursor14.inspected cell) r = some s :=
    (MirClassCursor14.read_inspected cell r).trans live
  cases found : peek s.input s.pos with
  | none => simp [found,ClassLoop.head,ClassLoop.control,NativeClassScan14.missing] at called
  | some e =>
    rw [found,ClassLoop.head_present] at called
    by_cases closing : (seen && e.character == ']') = true
    · simp only [closing,ite_true] at called
      cases taken : MirClassCursor14.take (MirClassCursor14.inspected cell) r <;> simp [taken] at called
    · simp only [closing] at called
      obtain ⟨delta,item⟩ := MirClassItem14.item_exact i route esc (MirClassCursor14.inspected cell) r s seen
        liveHead exclusive related width
      rw [item] at called
      cases parsed : ClassLoop.item ClassLoop.control s.input seen s.pos with
      | none => simp [parsed] at called
      | some pair =>
        obtain ⟨token,k⟩ := pair
        simp only [parsed,Option.map_some] at called
        cases meaning : ClassExec12.interpret i.code.range s.config s.input (!seen) s.pos k token with
        | error fault => simp [meaning] at called
        | ok cls =>
          simp only [meaning] at called
          cases decoded : NativeClassScan14.decode a owner s.config s.input (!seen) s.pos k cls token with
          | none => simp [decoded] at called
          | some x =>
            simp only [decoded] at called
            cases called
            rw [ClassLoop.item_exact,MatchRelB2MirClassRefine.item_exact] at parsed
            obtain ⟨advance,bound⟩ := RustParserClass.item_progress s.input s.pos k token parsed
            have total : s.entries.length = s.input.toList.length := by
              rw [show s.entries = RustParserStream.charIndices s.input from related,MirPaid14.cursor_collect_count]
            exact ⟨k,MirClassItem14.read_final _ r s delta k liveHead,advance,total.symm ▸ bound⟩

private theorem scan_members {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    {a r start fuel owner seen cell s}
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) :
    ∀ entry ∈ (scan i route esc a r start fuel owner seen cell).terms, Progress r s entry.2 := by
  induction fuel generalizing owner seen cell s with
  | zero =>
    intro pair member
    simp [scan] at member
  | succ n ih =>
    intro pair member
    rw [scan] at member
    cases called : NativeClassScan14.edge i route esc a r start owner seen cell with
    | stop stop => simp [called] at member
    | call op next =>
      rw [called] at member
      have valid := next_read i route esc live exclusive related width called
      rcases List.mem_cons.mp member with hit | tail
      · cases hit
        exact valid
      · obtain ⟨pos,ready,advanced,bound⟩ := valid
        exact (ih ready related width pair tail).after (Nat.le_of_lt advanced)

private theorem closed_read {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    {a r start fuel owner seen cell s last stop}
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (closed : (scan i route esc a r start fuel owner seen cell).exit = some (.ok (last,stop))) :
    Progress r s last := by
  have raw : (NativeClassWalk14.scan i route esc a r start fuel owner seen cell).exit = some (.ok (last,stop)) :=
    (congrArg NativeClassWalk14.Scan.exit (erase_scan i route esc a r start fuel owner seen cell)).symm.trans closed
  have forward := NativeQuantRunClassSpan14.scan_progress i route esc live exclusive related width raw
  obtain ⟨_,_,ready,e,peeked,_⟩ := NativeClassSpan14.closing i route esc live exclusive related width raw
  have before := (List.getElem?_eq_some_iff.mp peeked).1
  have length := congrArg List.length (show s.entries = RustParserStream.charIndices s.input from related)
  exact ⟨stop,ready,forward,by omega⟩

private theorem member_live {m cursor c ts w reached}
    (ran : (members m cursor c ts w).live = some reached) :
    reached.phase = .member ∧ ∃ term, (term,reached.cursor) ∈ ts := by
  induction ts generalizing w with
  | nil => cases ran
  | cons pair tail ih =>
    obtain ⟨term,cell⟩ := pair
    cases output : (NativeClassStep14.advance m cursor c.cap c.f w term c.kept).output with
    | error halt =>
      have found : (NativeClassRefusalCapture14.member c w term).map
          (fun snap => ⟨snap,cell,Phase.member⟩) = some reached := by
        simpa only [members,bind,attach,output] using ran
      obtain ⟨snap,_,same⟩ := Option.map_eq_some_iff.mp found
      cases same
      exact ⟨rfl,term,by simp⟩
    | ok value =>
      cases value with
      | none =>
        simp only [members,bind,attach,output] at ran
        cases ran
      | some next =>
        have rest : (members m cursor c tail next).live = some reached := by
          simpa only [members,bind,attach,output] using ran
        obtain ⟨phase,term,member⟩ := ih rest
        exact ⟨phase,term,List.mem_cons_of_mem _ member⟩

private theorem finish_cell {m c s start invert out reached}
    (ran : (finish m c s start invert out).live = some reached) :
    ∃ stop, out.exit = some (.ok (reached.cursor,stop)) ∧ reached.phase = .publication := by
  unfold finish at ran
  dsimp only at ran
  cases found : out.exit with
  | none => simp [found,plain] at ran
  | some edge =>
    cases edge with
    | error diagnostic => simp [found,plain] at ran
    | ok pair =>
      obtain ⟨last,stop⟩ := pair
      simp only [found,attach] at ran
      obtain ⟨snap,_,same⟩ := Option.map_eq_some_iff.mp ran
      cases same
      exact ⟨stop,rfl,rfl⟩

theorem walk_read {raw manifest} {im : NativeClassReplay14.Image raw manifest}
    {m a r start fuel owner cell c s invert reached}
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (ran : (bind (replay im a r start fuel owner cell m c) (finish m c s start invert)).live = some reached) :
    Progress r s reached.cursor := by
  unfold replay at ran
  cases boot : NativeClassBoot14.run c.cap c.f c.s c.u.bytes c.u.owners (NativeSuffix14.nextIndex c.limit) with
  | none => simp [boot,bind,plain,MirPaid14.lift,Journal.Receipt.pure] at ran
  | some initialized =>
    let plan := scan im.parser im.sets.norm.classes.sh.esc.cls im.esc a r start fuel owner false cell
    let ranMembers := members m start c plan.terms (NativeClassSeries14.initial c.limit initialized c.locals)
    rw [boot] at ran
    change (bind (bind ranMembers (fun w => plain (NativeClassWalk14.finish plan.exit w)))
      (finish m c s start invert)).live = some reached at ran
    cases outcome : ranMembers.receipt.output with
    | error h =>
      have got : ranMembers.live = some reached := by
        simpa only [bind,Located.erase,NativeClassRefusalCapture14.bind,outcome] using ran
      obtain ⟨_,term,present⟩ := member_live got
      exact scan_members im.parser im.sets.norm.classes.sh.esc.cls im.esc live exclusive related width _ present
    | ok value =>
      cases value with
      | none =>
        simp only [bind,Located.erase,NativeClassRefusalCapture14.bind,outcome,MirPaid14.lift,
          Journal.Receipt.pure,Journal.Receipt.prepend] at ran
        cases ran
      | some w =>
        have didFinish : (finish m c s start invert ⟨w,plan.exit⟩).live = some reached := by
          simpa only [bind,Located.erase,NativeClassRefusalCapture14.bind,outcome,plain,NativeClassWalk14.finish,
            MirPaid14.pure,Journal.Receipt.pure,Journal.Receipt.prepend] using ran
        obtain ⟨stop,closed,_⟩ := finish_cell didFinish
        exact closed_read im.parser im.sets.norm.classes.sh.esc.cls im.esc live exclusive related width closed

theorem parser_read {raw manifest} {im : NativeClassReplay14.Image raw manifest}
    {m a r start owner cell c s reached}
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (pos : s.pos = start+1)
    (ran : (parser im m a r start owner cell c).live = some reached) :
    Progress r s reached.cursor := by
  have route := MirClassHead14.negate_exact im.parser im.sets.norm.classes.sh.esc.cls cell r s start
    live exclusive related width pos
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · let head := MirClassCursor14.inspected cell
    have readHead : read head r = some s := (MirClassCursor14.read_inspected cell r).trans live
    have got : (bind (replay im a r start (s.input.toList.length+1) owner head m c)
        (finish m c s start false)).live = some reached := by
      simpa [parser,bind,plain,Located.erase,live,route,inv,head,readHead,MirPaid14.lift,
        NativeClassRefusalCapture14.bind,Journal.Receipt.pure,Journal.Receipt.prepend] using ran
    exact walk_read readHead exclusive related width got
  · let head := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have readHead : read head r = some after := MirClassItem14.read_final cell r s 2 (start+2) live
    have chosen : MirClassHead14.negate im.parser im.sets.norm.classes.sh.esc.cls cell r =
        some ⟨head,true⟩ := by rw [route]; simp only [inv,ite_true]; rfl
    have got : (bind (replay im a r start (s.input.toList.length+1) owner head m c)
        (finish m c after start true)).live = some reached := by
      simpa [parser,bind,plain,Located.erase,live,chosen,readHead,MirPaid14.lift,
        NativeClassRefusalCapture14.bind,Journal.Receipt.pure,Journal.Receipt.prepend] using ran
    exact (walk_read readHead exclusive related width got).after (by change s.pos ≤ start+2; omega)

theorem atom_read {raw manifest} {im : NativeAtomClass14.Image raw manifest}
    {m a r owner cell c s reached}
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (ran : (atom im m a r owner cell c).live = some reached) :
    Progress r {s with pos := s.pos+1} reached.cursor := by
  obtain ⟨dispatch,after,_⟩ := NativeAtomClass14.routed im r cell s live exclusive related width atOpen bracket
  have got : (parser im.cls.parser m a r s.pos owner (MirCursorModel14.updated cell s) c).live = some reached := by
    simpa [atom,bind,plain,Located.erase,dispatch,MirPaid14.lift,NativeClassRefusalCapture14.bind,
      Journal.Receipt.pure,Journal.Receipt.prepend] using ran
  exact parser_read after exclusive related width rfl got

end RegexRel.SourceMatch.Trust.NativeCoexistPosition14
