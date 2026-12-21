module

public import RegexRel.RelationEvidence.Wire

/-!
A decision-only entry point for the byte checker. Reparse the trusted
request and rebuild the graph before verifying the file. The certificate
supplies neither the language nor a proof of minimality. Both are derived
from the complete checked prefix up to its unique terminal record.
A resource-stop file may be valid evidence without certifying a decision.
-/
@[expose] public section
namespace RegexRel.RelationEvidence.Decisions

open RegexSourceLanguage (PatternLanguage Policy)
open RegexScalarCodec (QueryInput Operand)
open RegexAbsenceCertificate (Prepared prepare)
open RegexWitnessCertificate (TagMeaning)
open RustNfaArena (Resources)
open RelationModel (Request Fit Complete)
open RustSearchOrder (Shortlex shortlex_length)
open RustSearchMachine (Query)
open RustSearchFound (RelationTag)
open RustSearchDriver (Report)
open RustSearchExpand (ObservationSupply)
open RustSearchWitness (encode decode encode_decode_witness)
open RustNfaBackend (project replayTag)

abbrev Word := List Scalar

inductive Claim where
  | found (word : Word) (direction : RelationTag)
  | exhausted
  deriving DecidableEq

def Claim.verdict (q : Request) : Claim → Bool
  | .found .. => q.onWitness
  | .exhausted => !q.onWitness

def Claim.phase : Claim → Phase
  | .found w d => .found w (some d)
  | .exhausted => .exhausted

def classify : Phase → Option Claim
  | .found w (some tag) => some (.found w tag)
  | .exhausted => some .exhausted
  | _ => none

theorem classify_iff {phase : Phase} {a : Claim} :
    classify phase = some a ↔ phase = a.phase := by
  cases a <;> cases phase <;> simp [classify,Claim.phase] <;> split <;> simp_all

structure Source where
  context : Context
  resources : Resources
  cap : Nat
  deadline : Nat
  clock : ObservationSupply

def Source.input (s : Source) (b : Prepared) := inputFor b s.cap s.deadline s.clock

/-- No externally supplied graph, witness tag or byte count. Check the
policy premises used by the original-text parser theorem at runtime. -/
def readDecision (s : Source) (file : ByteArray) : Option Claim := do
  if 1 ≤ s.context.policy.wordMax ∧ s.context.policy.maxRepeat ≤ s.context.policy.wordMax then
    let parsed ← (RelationModel.parse s.context.policy s.context.request).toOption
    let graph ← prepare s.resources parsed
    let result ← Wire.readFile s.context (s.input graph) file
    classify (terminal (s.input graph) result).phase
  else none

def checkClaim (s : Source) (file : ByteArray) (a : Claim) : Bool :=
  decide (readDecision s file = some a)

/-- A valid byte file may still have a timeout or capacity terminal. -/
structure Session (s : Source) (file : ByteArray) where
  parsed : QueryInput
  graph : Prepared
  result : Report graph.query
  wide : 1 ≤ s.context.policy.wordMax
  repeats : s.context.policy.maxRepeat ≤ s.context.policy.wordMax
  read : RelationModel.parse s.context.policy s.context.request = .ok parsed
  built : prepare s.resources parsed = some graph
  accepted : Wire.readFile s.context (s.input graph) file = some result

variable {s : Source} {file : ByteArray} {a : Claim} {w v : Word} {d : RelationTag}

def Session.phase (e : Session s file) := (terminal (s.input e.graph) e.result).phase

theorem Session.returned (e : Session s file) :
    readDecision s file = classify e.phase := by
  simp [readDecision,Except.toOption,e.wide,e.repeats,e.read,e.built,e.accepted,Session.phase]

theorem read_iff :
    readDecision s file = some a ↔ ∃ e : Session s file, e.phase = a.phase := by
  constructor
  · intro h
    unfold readDecision at h
    split at h
    · rename_i good
      obtain ⟨x,read,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,built,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r,accepted,last⟩ := Option.bind_eq_some_iff.mp h
      have parse : RelationModel.parse s.context.policy s.context.request = .ok x := by
        cases k : RelationModel.parse s.context.policy s.context.request <;> simp [k,Except.toOption] at read
        exact congrArg Except.ok read
      exact ⟨⟨x,b,r,good.1,good.2,parse,built,accepted⟩,classify_iff.mp last⟩
    · contradiction
  · rintro ⟨e,h⟩
    rw [e.returned,classify_iff,h]

theorem Session.trace (e : Session s file) :
    ∃ rows, check (s.input e.graph) rows = some e.result := by
  obtain ⟨_,rows,_,_,valid⟩ := Wire.file_exact.mp e.accepted
  exact ⟨rows,valid⟩

theorem Session.ran (e : Session s file) :
    RustSearchDriver.run e.graph.profile s.cap s.deadline s.clock = some e.result := by
  obtain ⟨_,valid⟩ := e.trace
  exact (check_sound valid).2.1

theorem Session.complete (e : Session s file) :
    Complete s.context.policy s.context.request e.graph s.cap s.deadline s.clock
      (project e.graph.profile e.result) := by
  have success : RelationModel.release s.context.policy s.resources s.context.request
      s.cap s.deadline s.clock = .ok (project e.graph.profile e.result) :=
    RelationModel.release_ok_iff.mpr
      ⟨e.parsed,e.graph,e.read,e.built,by simp [RelationModel.evaluate,e.ran]⟩
  obtain ⟨x,b,parsed,prepared,corr⟩ := RelationModel.release_complete e.wide e.repeats success
  have same := Except.ok.inj (parsed.symm.trans e.read)
  subst x
  have equal := Option.some.inj (prepared.symm.trans e.built)
  subst b
  exact corr

/-- Interpret the wire direction directly over languages of the source
strings. In particular, equivalence is minimized across both directions. -/
def language (p : Policy) (t : String) : Set Word := PatternLanguage p t.toList

def Direction (p : Policy) (q : Request) (word : Word) (tag : RelationTag) : Prop :=
  match q, tag with
  | .empty x, .accepted => word ∈ language p x
  | .pair .inclusion l r, .leftOnly
  | .pair .equivalence l r, .leftOnly => word ∈ language p l ∧ word ∉ language p r
  | .pair .equivalence l r, .rightOnly => word ∉ language p l ∧ word ∈ language p r
  | .pair .overlap l r, .overlap => word ∈ language p l ∧ word ∈ language p r
  | _, _ => False

theorem direction_iff {p : Policy} {q : Request} {x : QueryInput}
    (wide : 1 ≤ p.wordMax) (repeats : p.maxRepeat ≤ p.wordMax)
    (read : RelationModel.parse p q = .ok x) (word : Word) (tag : RelationTag) :
    TagMeaning x word tag ↔ Direction p q word tag := by
  have meaning := fun t a h =>
    (RustParserSound.parse_sound_and_admissible p t a wide repeats h).2.2.2
  cases q with
  | empty t =>
    cases h : RustParserAnchors.checkedWhole p t with
    | error => simp [RelationModel.parse,h] at read
    | ok first =>
      simp [RelationModel.parse,h] at read
      subst x
      cases tag <;> simp [TagMeaning,Operand.ast,Direction,language,meaning _ _ h]; rfl
  | pair k l r =>
    cases h : RustParserAnchors.checkedWhole p l with
    | error => simp [RelationModel.parse,h] at read
    | ok first =>
      cases j : RustParserAnchors.checkedWhole p r with
      | error => simp [RelationModel.parse,h,j] at read
      | ok second =>
        simp [RelationModel.parse,h,j] at read
        subst x
        cases k <;> cases tag <;>
          simp [TagMeaning,Operand.ast,Direction,language,meaning _ _ h,meaning _ _ j] <;> rfl

def Least (target : Set Word) (word : Word) : Prop :=
  word ∈ target ∧ ∀ other ∈ target, Shortlex word other

def Meaning (p : Policy) (q : Request) : Claim → Prop
  | .found word tag => Least (Request.target p q) word ∧ Direction p q word tag
  | .exhausted => Request.target p q = ∅

def Session.fits (e : Session s file) := Fit e.graph.profile s.cap s.deadline s.clock

theorem Session.definitive (e : Session s file) :
    RustSearchResources.Definitive e.result ↔ e.fits := by
  obtain ⟨_,valid⟩ := e.trace
  exact decisive_iff valid

theorem found_projection {q : Query} (i : Input q) (result : Report q) (word : Word)
    (tag : RelationTag) :
    (terminal i result).phase = .found word (some tag) ↔
      (project i.profile result).witness.map decode = some word ∧
      (project i.profile result).relation = some tag := by
  cases h : result.reason with
  | found v =>
    simp [terminal,snapshot,project,h,(encode_decode_witness v).1]
  | _ => simp [terminal,snapshot,project,h]

theorem Session.found_iff (e : Session s file) :
    e.phase = .found w (some d) ↔ e.fits ∧ Meaning s.context.policy s.context.request (.found w d) := by
  rw [Session.phase,found_projection]
  change (project e.graph.profile e.result).witness.map decode = some w ∧
    (project e.graph.profile e.result).relation = some d ↔ _
  rw [RelationModel.certificate_iff e.complete e.built, direction_iff e.wide e.repeats e.read]
  exact and_congr_right fun _ => and_assoc.symm


theorem Session.target (e : Session s file) :
    RustSearchFound.witnessLanguage e.graph.query e.graph.profile =
      Request.target s.context.policy s.context.request :=
  (RegexAbsenceCertificate.prepare_exact _ _ _ e.built).1.trans
    (RelationModel.parse_meaning e.wide e.repeats e.read).2.1

theorem Session.exhausted_iff (e : Session s file) :
    e.phase = .exhausted ↔ e.fits ∧ Meaning s.context.policy s.context.request .exhausted := by
  obtain ⟨_,verified⟩ := e.trace
  constructor
  · intro phase
    have h : e.result.reason = .exhausted := by
      cases stop : e.result.reason <;> simp [Session.phase,terminal,snapshot,stop] at phase ⊢
    refine ⟨e.definitive.mp (by simp [RustSearchResources.Definitive,h]),?_⟩
    exact e.target.symm.trans (closed_negative verified h)
  · rintro ⟨fit,empty⟩
    have actual := e.definitive.mpr fit
    cases h : e.result.reason with
    | found word =>
      have mem := (found_least verified h).1
      change word ∈ RustSearchFound.witnessLanguage e.graph.query e.graph.profile at mem
      rw [e.target,show Request.target s.context.policy s.context.request = ∅ from empty] at mem
      exact False.elim mem
    | exhausted => simp [Session.phase,terminal,snapshot,h]
    | _ => simp [RustSearchResources.Definitive,h] at actual

theorem Session.exact (e : Session s file) :
    readDecision s file = some a ↔ e.fits ∧ Meaning s.context.policy s.context.request a := by
  rw [e.returned,classify_iff]
  cases a with
  | found => exact e.found_iff
  | exhausted => exact e.exhausted_iff

/-- No valid decision is lost to a missing direction. The only valid
files without a decision are the resource stops. -/
theorem Session.decides (e : Session s file) : (readDecision s file).isSome = true ↔ e.fits := by
  constructor
  · intro h
    obtain ⟨a,returned⟩ := Option.isSome_iff_exists.mp h
    exact (e.exact.mp returned).1
  · intro fit
    have decisive := e.definitive.mpr fit
    cases h : e.result.reason with
    | found word =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,tag,present,_⟩ :=
        RelationModel.canonical_witness_correct _ _ _ e.built _ _ _ _ _ e.ran h
      have replay : replayTag e.graph.query e.graph.profile word = some tag := by
        simpa [project,h] using present
      rw [e.returned]
      change (classify (terminal (s.input e.graph) e.result).phase).isSome = true
      simp [terminal,snapshot,h,Source.input,inputFor,replay,classify]
    | exhausted => rw [e.returned]; simp [Session.phase,terminal,snapshot,h,classify]
    | _ => simp [RustSearchResources.Definitive,h] at decisive

theorem Session.undecided (e : Session s file) :
    readDecision s file = none ↔ ¬ e.fits := by
  rw [← e.decides]
  cases readDecision s file <;> simp

theorem check_iff :
    checkClaim s file a = true ↔
      ∃ e : Session s file, e.fits ∧ Meaning s.context.policy s.context.request a := by
  rw [checkClaim,decide_eq_true_eq]
  constructor
  · intro ok
    obtain ⟨e,_⟩ := read_iff.mp ok
    exact ⟨e,e.exact.mp ok⟩
  · rintro ⟨e,h⟩
    exact e.exact.mpr h

theorem sound (accepted : readDecision s file = some a) :
    Meaning s.context.policy s.context.request a := by
  obtain ⟨e,_⟩ := read_iff.mp accepted
  exact (e.exact.mp accepted).2

theorem checked_verdict (accepted : readDecision s file = some a) :
    a.verdict s.context.request = true ↔ Request.holds s.context.policy s.context.request := by
  obtain ⟨e,phase⟩ := read_iff.mp accepted
  have fits := (e.exact.mp accepted).1
  have yes := e.complete.yes
  have pol := (RelationModel.prepared_found_polarity _ _ _ e.built).trans
    (RelationModel.parsed_polarity e.read)
  have showVerdict : (project e.graph.profile e.result).verdict = some (a.verdict s.context.request) := by
    cases a <;> cases h : e.result.reason <;>
      simp [Session.phase,terminal,snapshot,Claim.phase,Claim.verdict,project,h,pol] at phase ⊢
  rw [showVerdict,Option.some.injEq] at yes
  exact yes.trans (and_iff_right fits)

theorem Session.no_resource_claim (e : Session s file) (missing : ¬ e.fits) (a : Claim) :
    checkClaim s file a = false := by
  simp [checkClaim,e.undecided.mpr missing]

/-! A decision file decomposes into a checked prefix, a final head row
and a unique terminal. Every prefix row describes a nonterminal cursor. -/

variable {q : Query} {i : Input q} {current last : Cursor q}
  {rows : List Row} {result : Report q}

inductive Path (i : Input q) : Cursor q → List Row → Cursor q → Prop
  | here (c : Cursor q) : Path i c [] c
  | step {c n z : Cursor q} {rest : List Row}
      (advance : next i c = some (.inr n)) (later : Path i n rest z) :
      Path i c (recordStep i c :: rest) z

theorem step_not_terminal (i : Input q) (c : Cursor q) :
    classify (recordStep i c).phase = none := by
  cases c <;> rfl

theorem Path.only_steps (p : Path i current rows last) :
    ∀ row ∈ rows, classify row.phase = none := by
  induction p with
  | here => simp
  | step _ _ ih =>
    intro row mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact step_not_terminal _ _
    · exact ih _ h

theorem Path.replay (p : Path i current rows last)
    (halt : next i last = some (.inl result)) :
    verify i (rows ++ [recordStep i last,terminal i result]) current = some result := by
  induction p with
  | here => simp [verify,halt]
  | step move _ ih => simp [verify,move,ih halt]

theorem verify_prefix (ok : verify i rows current = some result) :
    ∃ steps last, rows = steps ++ [recordStep i last,terminal i result] ∧
      Path i current steps last ∧ next i last = some (.inl result) := by
  induction rows generalizing current with
  | nil => cases ok
  | cons row rest ih =>
    rw [verify] at ok
    split at ok
    · rename_i aligned
      subst row
      cases move : next i current with
      | none => simp [move] at ok
      | some action =>
        cases action with
        | inl r =>
          simp only [move] at ok
          split at ok
          · rename_i ending
            cases ok
            subst rest
            exact ⟨[],current,rfl,.here _,move⟩
          · contradiction
        | inr n =>
          obtain ⟨steps,last,eq,path,halt⟩ := ih (by simpa [move] using ok)
          subst rest
          exact ⟨_ ,last,rfl,.step move path,halt⟩
    · contradiction

open SourceRelation.Checked (headSpec)
open RustSearchInit (State)

theorem decisive_head (halt : next i current = some (.inl result))
    (decisive : RustSearchResources.Definitive result) :
    ∃ fuel before, current = .head fuel before ∧
      headSpec i.deadline i.clock fuel before = some (.halt result) := by
  cases current with
  | head fuel before =>
    simp only [next,Bind.bind,Option.bind_eq_some_iff] at halt
    obtain ⟨action,seen,stop⟩ := halt
    cases action with
    | halt report =>
      cases stop
      exact ⟨_,_,rfl,seen⟩
    | expand parent state =>
      cases fuel with
      | zero => cases stop
      | succ gas =>
        simp only [Option.bind_eq_some_iff,Option.some.injEq,pure] at stop
        obtain ⟨_,_,_,_,impossible⟩ := stop
        cases impossible
  | edges fuel parent letters before =>
    cases letters with
    | nil => cases halt
    | cons c rest =>
      simp only [next] at halt
      split at halt
      · cases halt
        exact False.elim decisive
      · obtain ⟨action,_,stop⟩ := Option.bind_eq_some_iff.mp halt
        cases action <;> cases stop
        exact False.elim decisive

/-- The ordered path accounts for exactly the records consumed and the
actual file bytes. It ends at a FIFO head, never inside a representative
iterator, including when the witness is epsilon. -/
theorem Session.prefix (e : Session s file) (decision : e.fits) :
    let i := s.input e.graph
    ∃ start steps fuel before,
      first i = some start ∧ Path i start steps (.head fuel before) ∧
      headSpec i.deadline i.clock fuel before = some (.halt e.result) ∧
      file.data.toList = Wire.encode (expected s.context i).header
        (steps ++ [recordStep i (.head fuel before),terminal i e.result]) ∧
      steps.length + 2 ≤ s.context.limits.records ∧ file.size ≤ s.context.limits.bytes := by
  obtain ⟨bytes,xs,count,encoded,accepted⟩ := Wire.file_exact.mp e.accepted
  have pos := (check_sound accepted).1
  simp only [check,pos,↓reduceIte] at accepted
  obtain ⟨start,init,verified⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨steps,last,rows,path,stop⟩ := verify_prefix verified
  obtain ⟨fuel,before,rfl,halt⟩ := decisive_head stop (e.definitive.mpr decision)
  subst xs
  exact ⟨start,steps,fuel,before,init,path,halt,encoded,by simpa using count,bytes⟩

open RustSearchStorage (queuePop nodeAt)
open RustSearchMachine (queryBad)
open RustSearchWitness (reconstruct)
open SourceRelation.Search (sourceReconstruct source_reconstruct_exact)

variable {deadline fuel : Nat} {clock : ObservationSupply} {before : State q}

/-- A terminal head exposes either an unpolled empty FIFO or the exact
polled ID, node and reconstructed word. A found result cannot be obtained
from an expansion row or from a later node still in the FIFO. -/
theorem head_decision
    (ended : headSpec deadline clock fuel before = some (.halt result))
    (decisive : RustSearchResources.Definitive result) :
    (result.reason = .exhausted ∧ before.store.queue = [] ∧ result.after = before) ∨
      ∃ id node word, result.reason = .found word ∧
        before.store.queue = id :: result.after.store.queue ∧
        clock before.observations < deadline ∧
        result.after.observations = before.observations + 1 ∧
        nodeAt result.after.store id = some node ∧ queryBad q node.key = some true ∧
        reconstruct result.after.store id = some word := by
  cases popped : before.store.queue with
  | nil =>
    simp [headSpec,queuePop,popped] at ended
    subst result
    exact Or.inl ⟨rfl,rfl,rfl⟩
  | cons id rest =>
    cases fuel with
    | zero => simp [headSpec,queuePop,popped] at ended
    | succ gas =>
      simp only [headSpec,queuePop,popped] at ended
      split at ended
      · cases ended
        exact False.elim decisive
      · rename_i timely
        obtain ⟨node,atId,step⟩ := Option.bind_eq_some_iff.mp ended
        obtain ⟨yes,matched,step⟩ := Option.bind_eq_some_iff.mp step
        cases yes with
        | false => cases step
        | true =>
          simp only [↓reduceIte] at step
          obtain ⟨word,read,stop⟩ := Option.bind_eq_some_iff.mp step
          cases stop
          rw [source_reconstruct_exact] at read
          exact Or.inr ⟨id,node,word,rfl,rfl,Nat.lt_of_not_ge timely,rfl,atId,matched,read⟩

theorem Session.last_head (e : Session s file) (fit : e.fits) :
    ∃ gas state, headSpec s.deadline s.clock gas state = some (.halt e.result) := by
  obtain ⟨_,_,gas,state,_,_,last,_⟩ := e.prefix fit
  exact ⟨gas,state,last⟩

theorem Session.found_head (e : Session s file) (accepted : readDecision s file = some (.found w d)) :
    ∃ id node index,
      s.clock index < s.deadline ∧ e.result.after.observations = index + 1 ∧
      nodeAt e.result.after.store id = some node ∧ queryBad e.graph.query node.key = some true ∧
      reconstruct e.result.after.store id = some w := by
  have fit := (e.exact.mp accepted).1
  have phase := classify_iff.mp (e.returned.symm.trans accepted)
  have found : e.result.reason = .found w := by
    cases h : e.result.reason <;>
      simp [Session.phase,terminal,snapshot,h,Claim.phase] at phase ⊢
    exact phase.1
  obtain ⟨_,state,last⟩ := e.last_head fit
  rcases head_decision last (e.definitive.mpr fit) with
    ⟨neg,_⟩ | ⟨id,node,word,eq,_,time,index,atId,matchKey,read⟩
  · rw [neg] at found; contradiction
  · have same := RustSearchDriver.Stop.found.inj (eq.symm.trans found)
    subst word
    exact ⟨id,node,state.observations,time,index,atId,matchKey,read⟩

theorem Session.exhausted_head (e : Session s file) (accepted : readDecision s file = some .exhausted) :
    e.result.after.store.queue = [] ∧
    (project e.graph.profile e.result).witness = none ∧
    (project e.graph.profile e.result).relation = none ∧
    ∀ word, replayTag e.graph.query e.graph.profile word = none := by
  have fit := (e.exact.mp accepted).1
  have phase := classify_iff.mp (e.returned.symm.trans accepted)
  have h : e.result.reason = .exhausted := by
    cases k : e.result.reason <;> simp [Session.phase,terminal,snapshot,k,Claim.phase] at phase ⊢
  obtain ⟨_,_,last⟩ := e.last_head fit
  rcases head_decision last (e.definitive.mpr fit) with
    ⟨_,empty,eq⟩ | ⟨_,_,_,found,_⟩
  · refine ⟨by rw [eq,empty],by simp [project,h],by simp [project,h],?_⟩
    intro word
    have absent : Request.target s.context.policy s.context.request = ∅ := sound accepted
    cases k : replayTag e.graph.query e.graph.profile word with
    | none => rfl
    | some tag =>
      have member := (RelationModel.replay_acceptance_iff _ _ _ e.built word).mp (by simp [k])
      rw [(RelationModel.parse_meaning e.wide e.repeats e.read).2.1,absent] at member
      exact False.elim member
  · rw [h] at found; contradiction


/-! Decision consequences independent of the representation of the
search arena. Here “earlier” is strictly earlier in scalar shortlex. -/

def Earlier (first second : Word) := Shortlex first second ∧ first ≠ second

theorem Earlier.asymm (lt : Earlier v w) (reverse : Shortlex w v) : False := by
  have same : RustSearchOrder.scalars v = RustSearchOrder.scalars w :=
    WordOrder.antisymm lt.1 reverse
  exact lt.2 (List.map_injective_iff.mpr (fun _ _ h => Subtype.ext h) same)

theorem least_iff {target : Set Word} :
    Least target w ↔ w ∈ target ∧ ∀ v, Earlier v w → v ∉ target := by
  constructor
  · exact fun ⟨mem,minimum⟩ => ⟨mem,fun _ lt other => lt.asymm (minimum _ other)⟩
  · rintro ⟨mem,none⟩
    refine ⟨mem,fun v other => ?_⟩
    rcases WordOrder.total (RustSearchOrder.scalars w) (RustSearchOrder.scalars v) with le | rev
    · exact le
    · by_cases eq : v = w
      · subst v; exact WordOrder.refl _
      · exact False.elim (none v ⟨rev,eq⟩ other)

theorem reject_later (earlier : v ∈ Request.target s.context.policy s.context.request)
    (lt : Earlier v w) (tag : RelationTag) (bytes : ByteArray) :
    checkClaim s bytes (.found w tag) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,proof⟩ := check_iff.mp ok
  exact lt.asymm (proof.1.2 _ earlier)

theorem reject_longer (shorter : v ∈ Request.target s.context.policy s.context.request)
    (lt : v.length < w.length) (tag : RelationTag) (bytes : ByteArray) :
    checkClaim s bytes (.found w tag) = false := by
  apply reject_later shorter
  refine ⟨Or.inl (by simpa [RustSearchOrder.scalars] using lt),?_⟩
  exact fun eq => Nat.ne_of_lt lt (congrArg List.length eq)

theorem reject_exhaustion (member : w ∈ Request.target s.context.policy s.context.request)
    (bytes : ByteArray) : checkClaim s bytes .exhausted = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,empty⟩ := check_iff.mp ok
  rw [show Request.target s.context.policy s.context.request = ∅ from empty] at member
  exact member

theorem reject_direction (wrong : ¬ Direction s.context.policy s.context.request w d)
    (bytes : ByteArray) : checkClaim s bytes (.found w d) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,proof⟩ := check_iff.mp ok
  exact wrong proof.2

theorem direction_unique {p : Policy} {request : Request} {other : RelationTag}
    (left : Direction p request w d) (right : Direction p request w other) : d = other := by
  cases request with
  | empty => cases d <;> cases other <;> simp_all [Direction]
  | pair k l r => cases k <;> cases d <;> cases other <;> simp_all [Direction]

theorem meaning_unique {p : Policy} {request : Request} {x y : Claim}
    (one : Meaning p request x) (two : Meaning p request y) : x = y := by
  cases x with
  | found u t =>
    obtain ⟨⟨member,least⟩,dir⟩ := one
    cases y with
    | found z d =>
      obtain ⟨⟨other,minimal⟩,tag⟩ := two
      have same := RelationModel.unique_minimum member other least minimal
      subst z
      rw [direction_unique dir tag]
    | exhausted =>
      rw [show Request.target p request = ∅ from two] at member
      exact False.elim member
  | exhausted =>
    cases y with
    | found z d =>
      have member := two.1.1
      rw [show Request.target p request = ∅ from one] at member
      exact False.elim member
    | exhausted => rfl

/-- Different graph budgets, clocks, record limits and files cannot
change a certified decision on the same text under the same policy. -/
theorem agreement {t : Source} {other : ByteArray} {b : Claim}
    (same : s.context.request = t.context.request) (policy : s.context.policy = t.context.policy)
    (one : readDecision s file = some a) (two : readDecision t other = some b) : a = b := by
  have left := sound one
  rw [same,policy] at left
  exact meaning_unique left (sound two)

theorem Session.bytes_unique {other : ByteArray} (e : Session s file) (f : Session s other) :
    file.data.toList = other.data.toList := by
  obtain ⟨x,b,r,_,_,parsed,built,accepted⟩ := f
  have same := Except.ok.inj (parsed.symm.trans e.read)
  subst x
  have equal := Option.some.inj (built.symm.trans e.built)
  subst b
  have left := e.accepted
  rw [Wire.readFile] at left accepted
  split at left
  · split at accepted
    · exact (Wire.unique_bytes left accepted).1
    · contradiction
  · contradiction

theorem Session.reject_edit (e : Session s file) {other : ByteArray}
    (changed : file.data.toList ≠ other.data.toList) : readDecision s other = none := by
  cases h : readDecision s other with
  | none => rfl
  | some claim =>
    obtain ⟨f,_⟩ := read_iff.mp h
    exact False.elim (changed (e.bytes_unique f))

theorem decision_iff (valid : (readDecision s file).isSome = true) (claim : Claim) :
    readDecision s file = some claim ↔ Meaning s.context.policy s.context.request claim := by
  obtain ⟨answer,returned⟩ := Option.isSome_iff_exists.mp valid
  obtain ⟨e,_⟩ := read_iff.mp returned
  exact e.exact.trans (and_iff_right (e.decides.mp valid))

theorem epsilon_iff (valid : (readDecision s file).isSome = true) (tag : RelationTag) :
    readDecision s file = some (.found [] tag) ↔
      [] ∈ Request.target s.context.policy s.context.request ∧
      Direction s.context.policy s.context.request [] tag := by
  rw [decision_iff valid]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,fun _ _ => WordOrder.nil_le _⟩,h.2⟩⟩

theorem Session.epsilon_encoded (e : Session s file)
    (accepted : readDecision s file = some (.found [] d)) :
    (project e.graph.profile e.result).witness = some "" ∧
    (project e.graph.profile e.result).relation = some d := by
  have phase := classify_iff.mp (e.returned.symm.trans accepted)
  have found : e.result.reason = .found [] := by
    cases h : e.result.reason <;>
      simp [Session.phase,terminal,snapshot,h,Claim.phase] at phase ⊢
    exact phase.1
  refine ⟨?_,(found_projection _ _ _ _).mp phase |>.2⟩
  rw [project,found]
  rfl


/-! The four public statements specialize both terminal forms. The
hypothesis asks only whether the executable checker returned a decision.
In each case the rejected earlier words quantify over the full original
languages, including words never placed in the search arena. -/
variable {text l r : String}

theorem empty_iff (request : s.context.request = .empty text)
    (valid : (readDecision s file).isSome = true) :
    let L := language s.context.policy text
    (readDecision s file = some (.found w d) ↔
      d = .accepted ∧ w ∈ L ∧ ∀ v, Earlier v w → v ∉ L) ∧
    (readDecision s file = some .exhausted ↔ L = ∅) := by
  dsimp only
  rw [decision_iff valid,decision_iff valid,request]
  refine ⟨?_,Iff.rfl⟩
  rw [Meaning,least_iff]
  constructor
  · rintro ⟨yes,dir⟩
    refine ⟨?_,yes⟩
    cases d <;> simp [Direction] at dir ⊢
  · rintro ⟨rfl,mem,rest⟩
    exact ⟨⟨mem,rest⟩,mem⟩

theorem inclusion_closed (L R : Set Word) :
    L \ R = ∅ ↔ L ⊆ R := by
  constructor
  · intro closed w left
    by_contra right
    have mem : w ∈ L \ R := ⟨left,right⟩
    rw [closed] at mem
    exact mem
  · intro sub
    apply Set.eq_empty_of_forall_notMem
    exact fun _ h => h.2 (sub h.1)

theorem includes_iff (request : s.context.request = .pair .inclusion l r)
    (valid : (readDecision s file).isSome = true) :
    let L := language s.context.policy l
    let R := language s.context.policy r
    (readDecision s file = some (.found w d) ↔ d = .leftOnly ∧ w ∈ L ∧ w ∉ R ∧
      ∀ v, Earlier v w → v ∈ L → v ∈ R) ∧
    (readDecision s file = some .exhausted ↔ L ⊆ R) := by
  dsimp only
  rw [decision_iff valid,decision_iff valid,request]
  refine ⟨?_,inclusion_closed _ _⟩
  rw [Meaning,least_iff]
  constructor
  · rintro ⟨⟨mem,earlier⟩,dir⟩
    refine ⟨?_,mem.1,mem.2,?_⟩
    · cases d <;> simp [Direction] at dir ⊢
    · intro v lt left
      by_contra outside
      exact earlier v lt ⟨left,outside⟩
  · rintro ⟨rfl,left,right,earlier⟩
    exact ⟨⟨⟨left,right⟩,fun v lt mem => mem.2 (earlier v lt mem.1)⟩,left,right⟩

theorem overlap_iff (request : s.context.request = .pair .overlap l r)
    (valid : (readDecision s file).isSome = true) :
    let L := language s.context.policy l
    let R := language s.context.policy r
    (readDecision s file = some (.found w d) ↔ d = .overlap ∧ w ∈ L ∧ w ∈ R ∧
      ∀ v, Earlier v w → v ∈ L → v ∉ R) ∧
    (readDecision s file = some .exhausted ↔ ∀ v, v ∈ L → v ∉ R) := by
  dsimp only
  rw [decision_iff valid,decision_iff valid,request]
  constructor
  · rw [Meaning,least_iff]
    constructor
    · rintro ⟨⟨mem,earlier⟩,dir⟩
      refine ⟨?_,mem.1,mem.2,fun v lt left right => earlier v lt ⟨left,right⟩⟩
      cases d <;> simp [Direction] at dir ⊢
    · rintro ⟨rfl,left,right,earlier⟩
      exact ⟨⟨⟨left,right⟩,fun v lt mem => earlier v lt mem.1 mem.2⟩,left,right⟩
  · rw [Meaning]
    constructor
    · intro closed v left right
      have mem : v ∈ Request.target s.context.policy (.pair .overlap l r) := ⟨left,right⟩
      rw [closed] at mem
      exact mem
    · intro disjoint
      exact Set.eq_empty_of_forall_notMem (fun v h => disjoint v h.1 h.2)

theorem agree_at (L R : Set Word) (v : Word) :
    v ∉ (L \ R) ∪ (R \ L) ↔ (v ∈ L ↔ v ∈ R) := by
  constructor
  · intro same
    constructor
    · intro h; by_contra missing; exact same (Or.inl ⟨h,missing⟩)
    · intro h; by_contra missing; exact same (Or.inr ⟨h,missing⟩)
  · rintro same (⟨left,missing⟩ | ⟨right,missing⟩)
    · exact missing (same.mp left)
    · exact missing (same.mpr right)

theorem equivalent_closed (L R : Set Word) :
    (L \ R) ∪ (R \ L) = ∅ ↔ L = R := by
  constructor
  · intro closed
    exact Set.ext fun v => (agree_at L R v).mp (by rw [closed]; exact id)
  · intro eq
    exact Set.eq_empty_of_forall_notMem (fun v => (agree_at L R v).mpr (by rw [eq]))

theorem equivalent_iff (request : s.context.request = .pair .equivalence l r)
    (valid : (readDecision s file).isSome = true) :
    let L := language s.context.policy l
    let R := language s.context.policy r
    (readDecision s file = some (.found w d) ↔
      ((d = .leftOnly ∧ w ∈ L ∧ w ∉ R) ∨ (d = .rightOnly ∧ w ∉ L ∧ w ∈ R)) ∧
      ∀ v, Earlier v w → (v ∈ L ↔ v ∈ R)) ∧
    (readDecision s file = some .exhausted ↔ L = R) := by
  dsimp only
  rw [decision_iff valid,decision_iff valid,request]
  refine ⟨?_,equivalent_closed _ _⟩
  rw [Meaning,least_iff]
  constructor
  · rintro ⟨⟨_,earlier⟩,dir⟩
    refine ⟨?_,fun v lt => (agree_at _ _ v).mp (earlier v lt)⟩
    cases d <;> simp [Direction] at dir ⊢ <;> exact dir
  · rintro ⟨(⟨rfl,left,right⟩ | ⟨rfl,left,right⟩),agree⟩
    · exact ⟨⟨Or.inl ⟨left,right⟩,fun v lt => (agree_at _ _ v).mpr (agree v lt)⟩,left,right⟩
    · exact ⟨⟨Or.inr ⟨right,left⟩,fun v lt => (agree_at _ _ v).mpr (agree v lt)⟩,left,right⟩


/-! Representative coverage of the actual certified arena. The two
cut arguments share the same checked root and ordered trace. -/
open RustSearchMachine (Key Valid semanticBad dead)
open RustSearchStorage (Node)
open RustSearchOrder (ArenaOrder MinimumKeys GeneratedBefore)
open RustSearchCoverage (NextLayer ExpandedBefore)
open RustSearchFound (FoundCut RejectedBefore observed_found_cut through_found_depth)
open RustSearchExhausted (ExhaustedCut InRegion region_closed region_rejects observe_exhaustion)
open RustSearchResources (fanout outgoing_bound)
open RustSearchInit (rootStore)

theorem root_rebuilt {key : Key q} {id : Nat}
    (read : reconstruct (rootStore key) id = some w) : w = [] := by
  have bound := RustSearchCoverage.reconstructed_allocated _ id _ read
  have zero : id = 0 := by simpa [rootStore] using bound
  subst id
  simpa [reconstruct,rootStore,RustSearchWitness.walk,nodeAt] using read.symm

theorem Session.cuts (e : Session s file) :
    (∀ w, e.result.reason = .found w →
      Nonempty (FoundCut e.graph.profile s.cap e.result.after w)) ∧
    (e.result.reason = .exhausted →
      ∃ initial, ExhaustedCut e.graph.profile s.cap initial e.result.after) := by
  obtain ⟨_,verified⟩ := e.trace
  have pos : 0 < s.cap := (check_sound verified).1
  obtain ⟨actual,initial,ran,_,⟨key,seed⟩,trace⟩ :=
    RustSearchDriver.run_with_trace e.graph.profile s.cap s.deadline (fanout e.graph.query)
      (s.cap * fanout e.graph.query) s.clock pos le_rfl (outgoing_bound e.graph.query)
  have matchReport := Option.some.inj (ran.symm.trans e.ran)
  subst actual
  have root (id : Nat) (word : Word) (rebuilt : reconstruct initial.store id = some word) :
      word = [] := root_rebuilt (seed ▸ rebuilt)
  have order : ArenaOrder initial.store := by
    intro i j x y _ first second
    rw [root i x first,root j y second]
    exact WordOrder.refl _
  have layer : NextLayer initial.store 0 := by
    intro _ _ id word rebuilt
    rw [root id word rebuilt]
    exact Nat.zero_le _
  have expanded : ExpandedBefore e.graph.profile initial.store 0 :=
    fun _ _ _ impossible => False.elim (Nat.not_lt_zero _ impossible)
  have rejected : RejectedBefore e.graph.profile initial.store 0 :=
    fun _ _ impossible => False.elim (Nat.not_lt_zero _ impossible)
  constructor
  · intro word found
    have origin : GeneratedBefore initial.store 0 := by
      intro id node parent letter read incoming
      rw [seed] at read
      have bounds := (List.getElem?_eq_some_iff.mp read).1
      have zero : id = 0 := by simpa [rootStore] using bounds
      subst id
      have eq : (⟨key,none⟩ : Node e.graph.query) = node := by simpa [nodeAt,rootStore] using read
      subst node
      contradiction
    have minimal : MinimumKeys e.graph.profile initial.store := by
      intro id _ value _ rebuilt _ _ _
      rw [root id value rebuilt]
      exact WordOrder.nil_le _
    exact observed_found_cut trace found order layer origin minimal expanded rejected
  · intro exhausted
    have depth : RustSearchCoverage.DepthOrdered initial.store :=
      fun i j a b le x y => shortlex_length (order i j a b le x y)
    exact ⟨initial,observe_exhaustion trace exhausted depth layer expanded rejected⟩

/-- All nondead alternatives through the returned depth have already
been represented, including competitors with the opposite tag. -/
theorem Session.found_coverage (e : Session s file)
    (accepted : readDecision s file = some (.found w d)) :
    Nonempty (FoundCut e.graph.profile s.cap e.result.after w) ∧
    ∀ alternative key, alternative.length ≤ w.length →
      RustSearchWitness.execute e.graph.query e.graph.profile alternative = some key →
      key ≠ dead e.graph.query → key ∈ e.result.after.store.visited := by
  have phase := classify_iff.mp (e.returned.symm.trans accepted)
  have h : e.result.reason = .found w := by
    cases k : e.result.reason <;> simp [Session.phase,terminal,snapshot,k,Claim.phase] at phase ⊢
    exact phase.1
  obtain ⟨cut⟩ := e.cuts.1 w h
  exact ⟨⟨cut⟩,through_found_depth cut⟩

/-- Exhaustion closes the certified region under *every scalar*, even
those omitted by representative compression. Every valid key there
rejects the relation's witness predicate. -/
theorem Session.exhausted_coverage (e : Session s file)
    (accepted : readDecision s file = some .exhausted) :
    (∃ initial, ExhaustedCut e.graph.profile s.cap initial e.result.after) ∧
    (∀ key, Valid e.graph.query key → InRegion e.result.after key →
      semanticBad e.graph.query e.graph.profile (RustSearchMachine.meaning e.graph.query key) = false) ∧
    (∀ key, InRegion e.result.after key → ∀ c nextKey,
      RustSearchMachine.step e.graph.query e.graph.profile key c = some nextKey →
      InRegion e.result.after nextKey) := by
  have phase := classify_iff.mp (e.returned.symm.trans accepted)
  have h : e.result.reason = .exhausted := by
    cases k : e.result.reason <;> simp [Session.phase,terminal,snapshot,k,Claim.phase] at phase ⊢
  obtain ⟨initial,cut⟩ := e.cuts.2 h
  exact ⟨⟨initial,cut⟩,fun _ => region_rejects cut,
    fun _ inside c _ advanced => region_closed cut inside c advanced⟩


/-- A decision is certified exactly on the bounded emitted bytes, with
the resource conditions and original-language claim both satisfied.
The emitter occurs only in this characterization, never in the checker. -/
theorem bytes_iff :
    readDecision s file = some a ↔
      1 ≤ s.context.policy.wordMax ∧ s.context.policy.maxRepeat ≤ s.context.policy.wordMax ∧
      ∃ parsed graph rows,
        RelationModel.parse s.context.policy s.context.request = .ok parsed ∧
        prepare s.resources parsed = some graph ∧
        emit (s.input graph) = some rows ∧
        file.data.toList = Wire.encode (expected s.context (s.input graph)).header rows ∧
        file.size ≤ s.context.limits.bytes ∧ rows.length ≤ s.context.limits.records ∧
        Fit graph.profile s.cap s.deadline s.clock ∧ Meaning s.context.policy s.context.request a := by
  constructor
  · intro accepted
    obtain ⟨e,_⟩ := read_iff.mp accepted
    obtain ⟨bytes,records,fit,encoded,checked⟩ := Wire.file_exact.mp e.accepted
    exact ⟨e.wide,e.repeats,e.parsed,e.graph,records,e.read,e.built,(check_sound checked).2.2,
      encoded,bytes,fit,e.exact.mp accepted⟩
  · rintro ⟨wide,repeats,x,b,records,read,built,emitted,encoded,bytes,count,fit,claim⟩
    obtain ⟨r,ran,_⟩ := (RelationModel.run_definitive_iff_fit _ _ _ _).mpr fit
    have positive : 0 < s.cap := by
      by_contra h
      have zero : s.cap = 0 := by omega
      simp [zero] at ran
    have accepted : Wire.readFile s.context (s.input b) file = some r :=
      Wire.file_exact.mpr ⟨bytes,records,count,encoded,accepted_iff.mpr ⟨positive,ran,emitted⟩⟩
    let e : Session s file := ⟨x,b,r,wide,repeats,read,built,accepted⟩
    exact e.exact.mpr ⟨fit,claim⟩

end RegexRel.RelationEvidence.Decisions
