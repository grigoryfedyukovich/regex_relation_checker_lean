module

public import RegexRel.SourceMatch.Trust.OnlineGrammar

/-! Closing a bracket. The output push loop takes a count and checks one
request before incrementing its index. Neither the publication timeline
nor a completed class receipt is an input to the execution. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlinePublication

open OnlineCuts (Ledger Scope Plan Site issue inspect succeed)
open LiveBudget (View step follow)
open NestedParserStorage (ceiling exceeds classLeaf)
open ClassUnionStorage (Buffer pushCapacity)
open ClassPublicationTimeline (Cut Stage domainSlots pushSlots cuts firstDenial)
open RustParserRecursive (Parsed)
open ParserSites (Result)

def request (s : Scope) (i capacity : Nat) (stage : Stage) (slots : Nat)
    (next : Unit → Ledger α) : Ledger α :=
  issue s (.classPublish stage capacity) i (8 * slots) next

def pushes (s : Scope) (i raw domain : Nat) (next : Unit → Ledger α) :
    Nat → Nat → Ledger α
  | _, 0 => next ()
  | index, left + 1 =>
    request s i raw (.push index) (raw + domain + pushSlots index) fun _ =>
      pushes s i raw domain next (index + 1) left

def publish (s : Scope) (alphabet : Alphabet) (i raw count : Nat)
    (next : Unit → Ledger α) : Ledger α :=
  let domain := domainSlots alphabet
  request s i raw .copyDomain (raw + domain) fun _ =>
  request s i raw .sortDomain (raw + domain) fun _ =>
  request s i raw .reserveDomain (raw + 2 * domain) fun _ =>
  request s i raw .releaseInput (raw + domain) fun _ =>
  pushes s i raw domain (fun _ =>
    let built := pushCapacity count
    request s i raw .releaseDomain (raw + built) fun _ =>
    request s i raw .moveToExpr (raw + built) fun _ =>
    request s i raw .releaseAccumulator built next) 0 count

def raised (s : Scope) (c : Cut) := s.held + c.bytes

theorem pushes_exact (s : Scope) (i raw domain : Nat) (next : Unit → Ledger α)
    (index count : Nat) :
    inspect (pushes s i raw domain next index count) =
      follow s.room ((List.range' index count).map (fun j =>
        s.held + 8 * (raw + domain + pushSlots j))) (inspect (next ())) := by
  induction count generalizing index with
  | zero => rfl
  | succ n ih =>
    rw [pushes,request,OnlineCuts.issue_exact,ih,List.range'_succ]
    rfl

theorem publish_exact (s : Scope) (alphabet : Alphabet) (i : Nat) (raw : Buffer)
    (rows : List Interval) (next : Unit → Ledger α) :
    inspect (publish s alphabet i raw.capacity rows.length next) =
      follow s.room ((cuts alphabet raw rows).map (raised s)) (inspect (next ())) := by
  simp only [publish,request,OnlineCuts.issue_exact,pushes_exact,cuts,List.map_append,
    List.map_map,List.range_eq_range',LiveBudget.followed]
  rfl

/-- Once a closing cut overflows the signed bound, a reference sentinel
after that cut has no observable effect under any ambient reservation. -/
theorem ignores_suffix (s : Scope) (trace : List Cut) (hit : Cut)
    (stopped : firstDenial (ceiling-1) trace = some hit) (one two : View α) :
    follow s.room (trace.map (raised s)) one = follow s.room (trace.map (raised s)) two := by
  obtain ⟨pre,post,h,_,too⟩ := ClassPublicationTimeline.first_denial_exact.mp stopped
  have bad : exceeds s.room (raised s hit) = true := by
    by_contra h
    have bound := (NestedParserStorage.exceeds_false.mp (Bool.eq_false_iff.mpr h)).2
    unfold raised at bound
    omega
  rw [h,List.map_append,LiveBudget.followed,LiveBudget.followed]
  congr 1
  simp only [List.map_cons,follow,List.foldr_cons,step,bad,ite_true]

def payment (out : Except ClassPublicationTimeline.Refusal (Result (Buffer × Nat)))
    (parsed : Result Parsed) : Nat × Bool :=
  match out,parsed with
  | .ok (.ok (label,stop)), .ok ⟨.charSet expected _,next⟩ =>
    (label.bytes, label.rows == expected.val && stop == next)
  | .ok (.error _), .error _ => (0,true)
  | _, _ => (0,false)

def handoff (i : Nat) (out : Result (Buffer × Nat)) (value : Unit → Result Parsed) : Plan Parsed :=
  fun s =>
    let parsed := value ()
    let (bytes,valid) := payment (.ok out) parsed
    issue s .classEnd i (if valid then bytes else ceiling) fun _ =>
      succeed (parsed.map fun tree => (tree,bytes))

def finish (alphabet : Alphabet) (i : Nat) (raw : Buffer)
    (output : Result (List Interval × Nat)) (value : Unit → Result Parsed) : Plan Parsed :=
  fun s =>
    match output with
    | .error e => handoff i (.error e) value s
    | .ok (rows,stop) => publish s alphabet i raw.capacity rows.length fun _ =>
      handoff i (.ok (ClassPublicationStorage.published rows,stop)) value s

def closing (alphabet : Alphabet) (u : ClassUnionBudget.Checked)
    (output : Result (List Interval × Nat)) : ClassPublicationTimeline.Receipt :=
  match output with
  | .error e => ⟨u,[],.ok (.error e)⟩
  | .ok (rows,stop) =>
    let trace := cuts alphabet u.meter.retained rows
    ⟨u,trace,match firstDenial (ceiling-1) trace with
    | some cut => .error (.closing cut)
    | none => .ok (.ok (ClassPublicationStorage.published rows,stop))⟩

def charged (s : Scope) (u : ClassUnionBudget.Checked) :=
  u.meter.accepted.map (fun f => s.held + f.liveBytes)

def lastView (s : Scope)
    (out : Except ClassPublicationTimeline.Refusal (Result (Buffer × Nat))) (v : Result Parsed) :=
  let (n,ok) := payment out v
  step s.room (s.held + (if ok then n else ceiling))
    ([], .ok (v.map fun x => (x,n)))

theorem handoff_exact (s : Scope) (i : Nat) (out : Result (Buffer × Nat))
    (value : Unit → Result Parsed) :
    inspect (handoff i out value s) = lastView s (.ok out) (value ()) := by
  unfold handoff lastView
  dsimp only
  rw [OnlineCuts.issue_exact]
  rfl

theorem charge_exact (s : Scope) (r : ClassPublicationTimeline.Receipt) (v : Result Parsed) :
    let m := classLeaf r v
    follow s.room (m.hold s.held).cuts ([],.ok m.output) =
      follow s.room ((NestedParserStorage.classCosts r).map (s.held + ·))
        (lastView s r.output v) := by
  let pay := payment r.output v
  have eq : classLeaf r v = ⟨v.map (fun x => (x,pay.1)),
      NestedParserStorage.classCosts r ++ [if pay.2 then pay.1 else ceiling]⟩ := by rfl
  rw [eq]
  simp only [SourceMatch.Resource.FrontendLifetime.Grammar.Meter.hold,List.map_append,
    LiveBudget.followed]
  rfl

theorem finish_exact (s : Scope) (alphabet : Alphabet) (i : Nat) (u : ClassUnionBudget.Checked)
    (output : Result (List Interval × Nat)) (value : Unit → Result Parsed) :
    let m := classLeaf (closing alphabet u output) (value ())
    follow s.room (charged s u)
      (inspect (finish alphabet i u.meter.retained output value s)) =
      follow s.room (m.hold s.held).cuts ([],.ok m.output) := by
  dsimp only
  rw [charge_exact]
  rcases output with e|⟨rows,stop⟩
  · rw [finish,handoff_exact]
    simp only [closing,NestedParserStorage.classCosts,charged,List.map_nil,List.append_nil,
      List.map_map,Function.comp_def]
  · rw [finish,publish_exact,handoff_exact]
    unfold closing
    dsimp only
    cases h : firstDenial (ceiling - 1) (cuts alphabet u.meter.retained rows) with
    | none =>
      simp only [NestedParserStorage.classCosts,charged,List.map_append,List.map_map,
        Function.comp_def,LiveBudget.followed]
      rfl
    | some cut =>
      simp only [NestedParserStorage.classCosts,charged,List.map_append,List.map_map,
        Function.comp_def,LiveBudget.followed]
      exact congrArg (follow s.room _) (ignores_suffix s _ _ h _ _)

end RegexRel.SourceMatch.Trust.OnlinePublication
