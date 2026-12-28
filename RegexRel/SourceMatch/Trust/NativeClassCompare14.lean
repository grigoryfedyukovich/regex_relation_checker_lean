module

public import RegexRel.SourceMatch.Trust.NativeClassPath14

/-! Full receipt equality, including the halt path. The successful value
comes from reading the actual published owner after the raw class drop. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassCompare14

open NativeClassGates14 (gates enough)
open NativeClassDeliver14 (Delivered Post)
open NativeClassReplay14 (Caller)
open NativeClassExit14 (Live)
open NativeClassWalk14 (Physical)
open NativeClassJournal14 (Op)
open NativeAlphabetGrowthEntry14 (value)
open MirPaid14 (Meter Exec)
open MirPaidClassUnion14 (State)
open MirPaidClassPublish14 (Published)
open MirPaidClassPositiveAgreement14 (publicationTrace)
open MirNormalization14 (project)
open ParserClassTimeline (Cut)

def observe (d : Delivered) : Exec (List Interval) := MirPaid14.lift (d.out.state.read d.result)
def typed (r : Published) : Exec (List Interval) := MirPaid14.pure (r.value.map project)

theorem through (m : Meter) (xs : List Cut) (x : α) (y : β) (next : α → Exec β)
    (eq : next x = MirPaid14.pure y) :
    MirPaid14.bind (gates m xs x) next = gates m xs y := by
  simpa only [List.append_nil] using NativeClassGates14.append m xs [] x y next eq

theorem reference (m : Meter) (code : ClassCompilation.Image mir)
    (cursor owner : Nat) (mode : Alphabet) (clip : Bool) (v : State) (width : v.words.length < 2^64) :
    ∃ published : Published, published.value.map project = value clip mode v.words ∧
      published.domainDead.contents = none ∧ published.resultDead.contents = none ∧
      published.accumulatorDead.contents = none ∧
      MirPaidClassPublish14.run m code.program cursor owner mode (!clip) v =
        gates m (publicationTrace cursor mode v (value clip mode v.words)) published := by
  have trace : ∃ published : Published, published.value.map project = value clip mode v.words ∧
      published.domainDead.contents = none ∧ published.resultDead.contents = none ∧
      published.accumulatorDead.contents = none ∧
      MirPaidAgreement14.Agrees m (MirPaidClassPublish14.run m code.program cursor owner mode (!clip) v)
        ⟨publicationTrace cursor mode v (value clip mode v.words),some published⟩ := by
    cases clip
    · exact MirPaidClassNegativeAgreement14.negative_run m code.program cursor owner mode v
        (by rw [code.expected]; rfl)
    · exact MirPaidClassPositiveAgreement14.positive_run m code.program cursor owner mode v width
        (by rw [code.expected]; rfl)
  obtain ⟨p,result,domain,output,raw,agree⟩ := trace
  refine ⟨p,result,domain,output,raw,NativeClassPath14.recover
    (NativeClassPath14.run_ok m cursor code.program owner mode (!clip) v)
    (NativeClassPath14.gates_ok m _ p) ?_⟩
  rw [gates,Journal.erase_walk]
  exact agree

variable {c : Caller} {ops : List Op} {w : Physical} {v : State} {start close : Nat}
  {mode : Alphabet} {clip : Bool}

theorem width (live : Live c ops w v) : v.words.length < 2^64 := by
  obtain ⟨r,words,reg,loaded⟩ := live.valid.loop.heap.live w.owner (by simp)
  have bound := NativeSet14.width loaded
  have same : NativeNormalize14.read w.heap.bytes w.heap.owners w.owner = some words := by
    simp [NativeNormalize14.read,reg,loaded]
  have eq := Option.some.inj ((NativeClassExit14.contents live).1.symm.trans same)
  rw [eq]
  omega

theorem agrees (m : Meter) (code : ClassCompilation.Image mir) (cursor owner : Nat)
    (live : Live c ops w v) (locals : NativeClassReturn14.Locals c.cap c.f w.stack w.owner)
    (endpoint : close+1 < 2^64) (room : enough w v mode clip) :
    MirPaid14.bind (NativeClassGates14.run m cursor c w start close mode clip) observe =
      MirPaid14.bind (MirPaidClassPublish14.run m code.program cursor owner mode (!clip) v) typed := by
  obtain ⟨d,post,ran⟩ := NativeClassPaid14.exact (start := start) m cursor live locals endpoint room
  obtain ⟨published,result,_,_,_,model⟩ := reference m code cursor owner mode clip v (width live)
  rw [ran,model]
  exact (through m _ d (value clip mode v.words) observe (by rw [observe,post.read]; rfl)).trans
    (through m _ published (value clip mode v.words) typed (by rw [typed,result])).symm

theorem returned (m : Meter) (cursor : Nat)
    (live : Live c ops w v) (locals : NativeClassReturn14.Locals c.cap c.f w.stack w.owner)
    (endpoint : close+1 < 2^64) (room : enough w v mode clip) {d : Delivered}
    (success : (NativeClassGates14.run m cursor c w start close mode clip).output = .ok (some d)) :
    Post c w start close clip mode v.words d ∧
      (NativeClassGates14.run m cursor c w start close mode clip).admitted =
        publicationTrace cursor mode v (value clip mode v.words) := by
  obtain ⟨actual,post,ran⟩ := NativeClassPaid14.exact (start := start) m cursor live locals endpoint room
  rw [ran,gates] at success ⊢
  cases found : (publicationTrace cursor mode v (value clip mode v.words)).find? m.fails with
  | none =>
    rw [Journal.admitted _ _ _ found] at success ⊢
    cases success
    exact ⟨post,by simp [Journal.Receipt.prepend,MirPaid14.pure,Journal.Receipt.pure]⟩
  | some op =>
    rw [Journal.stopped _ _ _ op found] at success
    contradiction

theorem denied (m : Meter) (cursor : Nat)
    (live : Live c ops w v) (locals : NativeClassReturn14.Locals c.cap c.f w.stack w.owner)
    (endpoint : close+1 < 2^64) (room : enough w v mode clip) {op : Cut}
    (first : (publicationTrace cursor mode v (value clip mode v.words)).find? m.fails = some op) :
    NativeClassGates14.run m cursor c w start close mode clip =
      ⟨(publicationTrace cursor mode v (value clip mode v.words)).takeWhile (fun x => !m.fails x),
        .error ⟨op,Journal.context op :: m.parents⟩⟩ := by
  obtain ⟨_,_,ran⟩ := NativeClassPaid14.exact (start := start) m cursor live locals endpoint room
  rw [ran,gates,Journal.stopped _ _ _ op first]

end RegexRel.SourceMatch.Trust.NativeClassCompare14
