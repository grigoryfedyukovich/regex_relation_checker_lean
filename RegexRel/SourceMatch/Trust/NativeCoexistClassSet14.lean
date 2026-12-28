module

public import RegexRel.SourceMatch.Trust.NativeCoexistClassFacts14

/-! A successful native class delivers an owned, readable set. Its
normalization follows from the executed members and the alphabet
operation used by the pinned publication. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassSet14

open ClassUnionStorage (ready ready_empty union_ready)
open NativeClassScan14 (InputCell)
open NativeClassReplay14 (Caller Ready Image)
open NativeClassJournal14 (Op)
open MirNormalization14 (project)
open MirBorrow14 (Ref read)
open MirPaid14 (Meter)
open MatchRelB2MirEndpoint (Address)
open RustParserStream (Entry peek)

private theorem decoded {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (sets : CharsetMatch.Image mir) {a owner p s first j k item cls x}
    (interpret : ClassExec12.interpret i.code.range p s first j k item = .ok cls)
    (ran : NativeClassScan14.decode a owner p s first j k cls item = some x) :
    ready (x.incoming.map project) := by
  cases item with
  | unit u =>
    obtain ⟨words,lowered,_,regular⟩ := NativeClassLower14.unit i sets a owner interpret
    have same : NativeClassStep14.Member.unit u words = x := by
      simpa [NativeClassScan14.decode,lowered] using ran
    cases same
    exact regular
  | range l r =>
    obtain ⟨lo,hi,bounds,_⟩ := NativeClassLower14.range i a owner interpret
    have same : NativeClassStep14.Member.range l r lo hi
        (NativeClassLower14.leftSpan s j l) (NativeClassLower14.rightSpan s j k l) = x := by
      simpa [NativeClassScan14.decode,bounds.leftMeaning,bounds.rightMeaning] using ran
    cases same
    have max := RustCharsetPrimitives.u32_fits hi
    have ordered := bounds.order
    simpa [NativeClassStep14.Member.incoming,MirCharsetConstruct14.endpoints,MirNormalization14.project,MirInterval14.scalarWord,
      ready,RustCharsetNormalize.Bounded,RustIntervals.Normalized,RustIntervals.WellFormed] using
      (show (lo.val ≤ hi.val ∧ hi.val ≤ RustCharsetPrimitives.u32Max) ∧ lo.val ≤ hi.val from
        ⟨⟨ordered,max⟩,ordered⟩)

private theorem admitted_member {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    (sets : CharsetMatch.Image mir) {a r start owner seen cell x next}
    (ran : NativeClassScan14.edge i route esc a r start owner seen cell = .call x next) :
    ready (x.incoming.map project) := by
  unfold NativeClassScan14.edge at ran
  cases live : read cell r with
  | none => simp [live] at ran
  | some s =>
    cases found : MirClassHead14.head i cell r seen with
    | none => simp [live,found] at ran
    | some current =>
      simp only [live,found,Id.run,Pure.pure] at ran
      split at ran
      · contradiction
      · cases taken : MirClassCursor14.take current.cell r <;> simp [taken] at ran
      · cases got : MirClassItem14.item i route esc current.cell r seen with
        | none => simp [got] at ran
        | some item =>
          simp only [got] at ran
          cases meaning : ClassExec12.interpret i.code.range s.config s.input (!seen) s.pos item.next item.item with
          | error hit => simp [meaning] at ran
          | ok cls =>
            simp only [meaning] at ran
            cases lowering : NativeClassScan14.decode a owner s.config s.input (!seen) s.pos item.next cls item.item with
            | none => simp [lowering] at ran
            | some op =>
              simp only [lowering] at ran
              cases ran
              exact decoded i sets meaning lowering
      · contradiction

theorem scanned {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    (sets : CharsetMatch.Image mir) {a r start fuel owner seen cell} :
    ∀ op (_member : op ∈ (NativeClassWalk14.scan i route esc a r start fuel owner seen cell).ops),
      ready (op.incoming.map project) := by
  induction fuel generalizing owner seen cell with
  | zero => simp [NativeClassWalk14.scan]
  | succ n ih =>
    rw [NativeClassWalk14.scan]
    cases ran : NativeClassScan14.edge i route esc a r start owner seen cell with
    | stop finish => simp
    | call x next =>
      intro op member
      rcases List.mem_cons.mp member with same | tail
      · cases same
        exact admitted_member i route esc sets ran
      · exact ih op tail

private theorem united {mir : String} (code : ClassCompilation.Image mir)
    {m cursor owner old next} {x : Op} (before : ready (old.words.map project))
    (incoming : ready (x.incoming.map project))
    (ran : (MirPaidClassUnion14.step m code.program cursor owner old x.item x.incoming).output =
      .ok (some next)) : ready (next.words.map project) := by
  unfold MirPaidClassUnion14.step at ran
  split at ran
  · cases ran
  · rename_i width
    have fits : old.words.length+x.incoming.length < 2^64 := by
      change ¬2^63 ≤ 8*(old.words.length+x.incoming.length) at width
      omega
    obtain ⟨out,called,_,_,_,projection,_⟩ :=
      MirClassFold14.step_exact code owner old.words x.item x.incoming fits
    rw [called,Journal.issue] at ran
    split at ran
    · contradiction
    · have same := NativeCoexistUnion14.lift_output (x := some (MirPaidClassUnion14.after x.item old x.incoming out))
          (by simpa [MirPaid14.lift,Journal.Receipt.pure,Journal.Receipt.prepend] using ran)
      cases same
      change ready (out.value.map project)
      rw [projection]
      exact union_ready before incoming

theorem folded {mir : String} (code : ClassCompilation.Image mir)
    {m cursor owner ops old next}
    (before : ready (old.words.map project))
    (operands : ∀ op ∈ ops, ready (op.incoming.map project))
    (ran : (NativeClassJournal14.typed m cursor code.program owner ops old).output = .ok (some next)) :
    ready (next.words.map project) := by
  induction ops generalizing old owner with
  | nil => cases ran; exact before
  | cons x xs ih =>
    unfold NativeClassJournal14.typed at ran
    obtain ⟨middle,first,rest⟩ := NativeClassOutcome14.normal ran
    exact ih (united code before (operands x (by simp)) first)
      (fun op mem => operands op (List.mem_cons_of_mem _ mem)) rest

private theorem replayed {im : Image raw manifest} {a r start fuel owner seen cell m c out v}
    (readyState : Ready c) (fits : NativeClassReplay14.fits im a r start fuel owner seen cell c)
    (ran : (NativeClassReplay14.execute im a r start fuel owner seen cell m c).output = .ok (some out))
    (live : NativeClassExit14.Live c (NativeClassReplay14.plan im a r start fuel owner seen cell).ops out.machine v) :
    ready (v.words.map project) := by
  obtain ⟨order,_⟩ := NativeClassWalk14.factor im.parser im.sets.norm.classes.sh.esc.cls im.esc a r start im.sets
    m im.native.member.code.program fuel owner seen ⟨[],0⟩ cell
  obtain ⟨boot,started,entered,agrees⟩ := NativeClassSeries14.enter (u := c.u) im.native m start owner
    readyState.frame readyState.slots readyState.heap readyState.fence order fits
  rw [NativeClassReplay14.execute,started] at ran
  dsimp only at ran
  rw [NativeClassWalk14.interleave] at ran
  rcases agrees with ⟨paid,w,typed,done⟩ | ⟨_,_,_,_,_,_,_,_,_,_,failed,_⟩
  · rw [done.actual] at ran
    cases ran
    have same := Option.some.inj (live.valid.read.symm.trans done.valid.read)
    cases same
    exact folded im.native.member.code (old := ⟨[],0⟩) ready_empty (scanned im.parser im.sets.norm.classes.sh.esc.cls im.esc im.sets)
      (congrArg Journal.Receipt.output done.model)
  · rw [failed] at ran
    contradiction

theorem owned {im : NativeAtomClass14.Image raw manifest} {m addr receiver owner cell c s last stop d}
    (readyState : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (slots : NativeClassTail14.vacant c) (live : read cell receiver = some s)
    (exclusive : receiver.loan.kind = .exclusive) (related : MirCursorModel14.Related s)
    (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m addr receiver owner cell c).output = .ok (some (.ok last stop d))) :
    NativeClassEntry14.Owned d.out.state.owners d.result ∧
    ∃ words, NativeNormalize14.read d.out.state.bytes d.out.state.owners d.result = some words ∧
      ready (words.map project) := by
  obtain ⟨reached,_,_⟩ := (NativeClassCensus14.atom readyState exactly slots live exclusive
    related width atOpen bracket space).2 _ ran
  obtain ⟨head,out,v,room,executed,history,_,_,_,_,post⟩ := reached
  have raw := replayed readyState (NativeClassReserve14.fit _ _ _ _ _ _ _ _ _ room) executed history
  have normalized : ready (NativeAlphabetGrowthEntry14.value
      (!ClassLoop.negated ClassLoop.control s.input s.pos) s.config.alphabet v.words) := by
    unfold NativeAlphabetGrowthEntry14.value
    split
    · obtain ⟨bounded,normal,_⟩ := RustCharsetAlphabet.clipped_contract s.config.alphabet _ raw.1 raw.2
      exact ⟨bounded,normal⟩
    · obtain ⟨bounded,normal,_⟩ := RustCharsetAlphabet.complement_contract s.config.alphabet _ raw.1 raw.2
      exact ⟨bounded,normal⟩
  have projected := post.read
  rw [NativeDomainOwners14.State.read_words] at projected
  obtain ⟨words,actual,equals⟩ := Option.map_eq_some_iff.mp projected
  exact ⟨post.owned,words,actual,equals.symm ▸ normalized⟩

end RegexRel.SourceMatch.Trust.NativeCoexistClassSet14
