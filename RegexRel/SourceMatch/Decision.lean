module

public import RegexRel.SourceMatch.Refusal
public import RegexRel.SourceMatch.NestingParser

/-! Search after Fix 04's deterministic frontend. The fallback for a failed
graph compilation is unreachable on the stated scope. The clock supplied
to search starts at zero relative to the end of construction. -/
@[expose] public section
namespace RegexRel.SourceMatch.Guarded
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax unsigned_bound)
open RustParserRecursive (Parsed)
open RegexScalarCodec (QueryInput Operand)
open RegexAbsenceCertificate (Prepared compileOperand)
open RelationModel (Request)
open RustNfaBackend (BackendReport)
open RustSearchExpand (ObservationSupply)

variable {cfg : NativeConfig} {x : Request} {q : QueryInput} {s : Sizes}

theorem parse_ok {t : String} {a : Parsed} (h : parse cfg t = .ok a) :
    ParserSites.parse cfg.policy t = .ok a := by
  rw [parse_guarded] at h
  split at h
  · contradiction
  · exact (Parse.run_ok ..).mp h

theorem read_model (h : read cfg x = .ok q) : RelationModel.parse cfg.policy x = .ok q := by
  have old := fun {t : String} {a : Parsed} (g : parse cfg t = .ok a) =>
    (ParserSites.parse_ok ..).mp (parse_ok g)
  cases x with
  | empty t =>
    cases a : parse cfg t with
    | error => simp [read,a] at h
    | ok =>
      simp [read,a] at h
      simp [RelationModel.parse,old a,h]
  | pair k l r =>
    cases a : parse cfg l with
    | error => simp [read,a] at h
    | ok =>
      cases b : parse cfg r with
      | error => simp [read,a,b] at h
      | ok =>
        simp [read,a,b] at h
        simp [RelationModel.parse,old a,old b,h]

theorem sizes_iff (cfg : NativeConfig) (q : QueryInput) :
    (∃ s, sizes cfg q = .ok s) ↔
      ∀ a ∈ q.operands, ∃ n, Size.required a.ast cfg.cap.toNat = .ok n := by
  cases q with
  | single a =>
    cases n : Size.required a.ast cfg.cap.toNat <;> simp [sizes,QueryInput.operands,n]
  | paired k a b =>
    cases n : Size.required a.ast cfg.cap.toNat <;>
      cases m : Size.required b.ast cfg.cap.toNat <;> simp [sizes,QueryInput.operands,n,m]

theorem sizes_ok (h : sizes cfg q = .ok s) :
    ∀ a ∈ q.operands, ∃ n, Size.required a.ast cfg.cap.toNat = .ok n :=
  (sizes_iff cfg q).mp ⟨s,h⟩

theorem compiles {t : String} {a : Parsed} (small : cfg.cap.toNat ≤ 2^20)
    (parsed : parse cfg t = .ok a) (checked : ∃ n, Size.required a.expr cfg.cap.toNat = .ok n) :
    ∃ g, compileOperand (Size.arena cfg.cap.toNat) a.expr = some g := by
  obtain ⟨n, hn⟩ := checked
  let rs := Size.arena cfg.cap.toNat
  have fits := MatchRelG3RawNfa.native_room rs cfg t rfl (parse_ok parsed)
    (Size.space (tree := a) hn small).1
  obtain ⟨accepted,space⟩ := (MatchArena.preflight ..).mp fits
  obtain ⟨g,built,_⟩ := RustNfaBackend.compile_admitted rs a.expr accepted space
  refine ⟨g, ?_⟩
  unfold compileOperand
  rw [ite_eq_left ⟨(RustPublicInput.check_direct_ast_exact rs a.expr).mpr accepted,space⟩]
  exact built

theorem prepared (small : cfg.cap.toNat ≤ 2^20) (h : read cfg x = .ok q)
    (checked : sizes cfg q = .ok s) :
    ∃ b, RegexAbsenceCertificate.prepare (Size.arena cfg.cap.toNat) q = some b := by
  have fits := sizes_ok checked
  cases x with
  | empty t =>
    cases a : parse cfg t with
    | error => simp [read,a] at h
    | ok p =>
      simp [read,a] at h
      subst q
      obtain ⟨g,built⟩ := compiles small a (fits (.source t p.expr) (by simp [QueryInput.operands]))
      simp [RegexAbsenceCertificate.prepare,Operand.ast,built]
  | pair k l r =>
    cases a : parse cfg l with
    | error => simp [read,a] at h
    | ok p =>
      cases b : parse cfg r with
      | error => simp [read,a,b] at h
      | ok u =>
        simp [read,a,b] at h
        subst q
        obtain ⟨g,left⟩ := compiles small a (fits (.source l p.expr) (by simp [QueryInput.operands]))
        obtain ⟨j,right⟩ := compiles small b (fits (.source r u.expr) (by simp [QueryInput.operands]))
        simp [RegexAbsenceCertificate.prepare,Operand.ast,left,right]

theorem read_depth (h : read cfg x = .ok q) :
    ∀ a ∈ q.operands, Size.countDepth a.ast ≤ 388 := by
  have depth := fun {t : String} {a : Parsed} (g : parse cfg t = .ok a) =>
    (Size.count_depth_le a.expr).trans (show Size.astDepth a.expr ≤ 388 from
      Nesting.guarded_ast_depth cfg t a g)
  cases x with
  | empty t =>
    cases a : parse cfg t with
    | error => simp [read,a] at h
    | ok p =>
      simp [read,a] at h
      subst q
      simpa only [QueryInput.operands,List.mem_singleton,forall_eq,Operand.ast] using depth a
  | pair k l r =>
    cases a : parse cfg l with
    | error => simp [read,a] at h
    | ok p =>
      cases b : parse cfg r with
      | error => simp [read,a,b] at h
      | ok u =>
        simp [read,a,b] at h
        subst q
        intro operand hm
        simp [QueryInput.operands] at hm
        rcases hm with rfl|rfl
        · exact depth a
        · exact depth b

def Admitted (cfg : NativeConfig) (q : QueryInput) (ms : Nat) : Prop :=
  (∀ a ∈ q.operands, RustNfaCompile.stateCost wordMax a.ast ≤ cfg.cap.toNat) ∧
    ms < cfg.deadline.toNat

theorem admitted_iff (h : read cfg x = .ok q) (ms : Nat) :
    Admitted cfg q ms ↔ (∃ s, sizes cfg q = .ok s) ∧ ms < cfg.deadline.toNat := by
  simp only [Admitted, sizes_iff, Size.required_iff (unsigned_bound cfg.cap)]
  exact and_congr_left fun _ =>
    ⟨fun fit a mem => ⟨read_depth h a mem,fit a mem⟩,fun fit a mem => (fit a mem).2⟩

def Fit' (cfg : NativeConfig) (q : QueryInput) (ms : Nat) (clock : ObservationSupply) : Prop :=
  ∃ b, RegexAbsenceCertificate.prepare (Size.arena cfg.cap.toNat) q = some b ∧
    RelationModel.Fit b.profile cfg.cap.toNat (cfg.deadline.toNat - ms) clock

def execute (cfg : NativeConfig) (x : Request) (ms : Nat) (clock : ObservationSupply) :
    Option (Except Issue BackendReport) :=
  match prepare cfg x ms with
  | .error e => some (.error e)
  | .ok p => (RegexAbsenceCertificate.prepare (Size.arena cfg.cap.toNat) p.query).map fun b =>
    .ok (RelationModel.evaluate b p.worker.cap.toNat p.worker.deadline.toNat clock)

def answer (cfg : NativeConfig) (x : Request) (ms : Nat) (clock : ObservationSupply) :
    Option BackendReport :=
  match execute cfg x ms clock with
  | some (.ok o) => some o
  | some (.error (.build r)) => some (reportOf r).reply
  | _ => none

theorem decision (scope : Scope.Canonical cfg (texts x)) (readOk : read cfg x = .ok q)
    (ms : Nat) (clock : ObservationSupply) :
    ∃ reply, answer cfg x ms clock = some reply ∧
      (reply.verdict = some true ↔ Admitted cfg q ms ∧ Fit' cfg q ms clock ∧ Request.holds cfg.policy x) ∧
      (reply.verdict = some false ↔ Admitted cfg q ms ∧ Fit' cfg q ms clock ∧ ¬ Request.holds cfg.policy x) ∧
      (reply.verdict = none ↔ ¬ (Admitted cfg q ms ∧ Fit' cfg q ms clock)) := by
  have denied := fun (r : Refusal) (e : prepare cfg x ms = .error (.build r)) =>
    show answer cfg x ms clock = some (reportOf r).reply by rw [answer,execute,e]
  cases count : sizes cfg q with
  | error r =>
    have no : ¬ Admitted cfg q ms := by simp [admitted_iff readOk, count]
    exact ⟨_, denied r (by simp [prepare,readOk,count]), by
      simp [no, (refusal_report r).2.2.1]⟩
  | ok counts =>
    cases worker : remaining cfg ms with
    | none =>
      have no : ¬ Admitted cfg q ms := fun h =>
        (Nat.not_lt.mpr ((remaining_none ..).mp worker)) h.2
      let r : Refusal := ⟨if counts.right.isSome then .right else .regex,.timeout,counts⟩
      exact ⟨_, denied r (by simp [prepare,readOk,count,worker,r]), by
        simp [no, (refusal_report r).2.2.1]⟩
    | some w =>
      obtain ⟨before,deadline,cap,_⟩ := remaining_some worker
      have yes := (admitted_iff readOk ms).mpr ⟨⟨counts,count⟩,before⟩
      obtain ⟨b,built⟩ := prepared scope.cap.2 readOk count
      let out := RelationModel.evaluate b cfg.cap.toNat (cfg.deadline.toNat - ms) clock
      have old := read_model readOk
      have ran : RelationModel.release cfg.policy (Size.arena cfg.cap.toNat) x
          cfg.cap.toNat (cfg.deadline.toNat - ms) clock = .ok out :=
        RelationModel.release_ok_iff.mpr ⟨q,b,old,built,rfl⟩
      have wide : 1 ≤ cfg.policy.wordMax := by change 1 ≤ wordMax; decide
      obtain ⟨q',b',parse',built',all⟩ := RelationModel.release_complete wide cfg.repeat_fits ran
      rw [old] at parse'
      cases parse'
      rw [built] at built'
      cases built'
      refine ⟨out, ?_, ?_⟩
      · simp [answer,execute,prepare,readOk,count,worker,built,cap,deadline,out]
      · simpa [yes,Fit',built] using And.intro all.yes (And.intro all.no all.unknown)

end RegexRel.SourceMatch.Guarded
