module

public import RegexRel.SourceRelation.Checked.PeakResident
public import RegexRel.SourceRelation.Checked.PeakCommand

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax)
open RustParserRecursive (Parsed)
open RustNfaCompile (stateCost edgeCost)
open RustSearchMachine (stateCount)
open RegexAbsenceCertificate (Prepared compileOperand prepare)
open RegexScalarCodec (QueryInput Operand)
open RelationModel (Request)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {cfg : NativeConfig} {q : QueryInput} {x : Request} {ms cap : Nat}
  {b : Prepared} {pin : Canonical.Capture}


open Relation42 (Certificate Caller Time Decision)
open BuilderDispatch (Memory)
open RustNfaBackend (BackendReport)
open FrontendStorage (resident)
open SourceMatch.Resource
open OutputStorage (fees)

variable {m : Memory} {c : Certificate pin} {r : Guarded.Ready} {seen : Observed.Run b}
    {t : Time} {reply : BackendReport}

/-- A request retains the input text throughout. ServiceWorker and
publication overlap conservatively, as in JoinedBlocks.heapNeed. -/
def relationBound (p : Resource.LiveStorage.Policy) (bytes l r cap : Nat) : Nat :=
  max (frontReserve bytes l r)
    (serviceWorker p fees bytes (l + r) cap + publicationReserve p fees cap)

theorem relationBound_width {bytes l r cap : Nat} (input : bytes ≤ 2 * 2^20)
    (left : l ≤ 2^20) (right : r ≤ 2^20) (small : cap ≤ 2^20) :
    relationBound NativeStorage.policy bytes l r cap < 2^61 := by
  have w : l + r ≤ 2 * 2^20 := by omega
  have front := frontReserve_width input left right
  have service := serviceWorker_width (f := fees) le_rfl input w small
  have publishing := publication_width small
  unfold relationBound
  omega

namespace Live

inductive Phase where
  | parse | build | search | delivery
  deriving Repr, DecidableEq

structure Moment where
  phase : Phase
  live : Nat
  deriving Repr, DecidableEq

/-- The search entries charge each checked row separately. At the
delivery boundary allow the complete native worker lease to overlap the
frame, report and editing workspace. The caller's input is not freed. -/
def timeline (cfg : NativeConfig) (x : Request) (o : Observation) : List Moment :=
  let keep := inputBytes x
  let cap := cfg.cap.toNat
  let hold := resident o.query o.built
  let issued := SearchBlocks.reserve fees o.query o.built.query cap
  (relationParserMoments x o.operands).map (fun n => ⟨.parse, keep + n⟩) ++
    (buildMoments o.query).map (fun n => ⟨.build, keep + n⟩) ++
    (walkMoments o.built cap o.seen).map (fun n => ⟨.search, keep + (hold + n)⟩) ++
    [⟨.delivery,keep + (issued + outputCharge cfg fees o.built)⟩]

def moments (c : Certificate pin) (m : Memory) (caller : Caller)
    (cfg : NativeConfig) (x : Request) (t : Time) : List Moment :=
  ((observe c m caller cfg x t).map (timeline cfg x)).getD []

end Live

theorem resident_service (bytes l r : Nat) :
    residentBound bytes l r = cliRetainedBound bytes (l + r) := by
  simp only [residentBound,cliRetainedBound,graphBytes_eq,Nat.mul_add]
  omega

theorem delivery_le (scope : Scope.Canonical cfg (Guarded.texts x))
    (storage : Storage cfg x t r b seen) (run : Decision c cfg x t r b seen reply) :
    SearchBlocks.reserve fees r.query b.query cfg.cap.toNat + outputCharge cfg fees b ≤
      serviceWorker NativeStorage.policy fees (inputBytes x)
        (leftStates r.query + rightStates r.query) cfg.cap.toNat +
          publicationReserve NativeStorage.policy fees cfg.cap.toNat := by
  have width := (prepared_search_counts run.built).1.trans (Nat.mul_le_mul_left 2 scope.cap.2)
  have settled : resident r.query b ≤
      cliRetainedBound (inputBytes x) (leftStates r.query + rightStates r.query) := by
    rw [← resident_service]
    exact storage.retained
  exact Nat.add_le_add (cli_worker_reserve_le (by decide : 0 < fees.alignment) run.built settled
    storage.widths.le) (outputCharge_le cfg fees b width scope.cap.2)

theorem timeline_le (scope : Scope.Canonical cfg (Guarded.texts x))
    (clock : t.valid = true) {ops : Relation42.OperandResult}
    (parsed : Relation42.read c.frontend.live cfg x = some ops)
    (run : Decision c cfg x t r b seen reply) (out : Relation42.Outcome)
    (moment : Live.Moment) (visit : moment ∈ Live.timeline cfg x ⟨ops,r.query,b,seen,out⟩) :
    moment.live ≤ inputBytes x + relationBound NativeStorage.policy (inputBytes x)
      (leftStates r.query) (rightStates r.query) cfg.cap.toNat := by
  have storage := decision_storage scope clock run
  obtain ⟨read,sized,time⟩ := Guarded.prepare_ok run.admitted
  have adm := (Guarded.admitted_iff read t.buildMillis).mpr
    ⟨⟨_,sized⟩,(Guarded.remaining_some time).1⟩
  simp only [Live.timeline,List.mem_append,List.mem_map,List.mem_singleton] at visit
  rcases visit with ((⟨n,h,rfl⟩ | ⟨n,h,rfl⟩) | ⟨n,h,rfl⟩) | rfl
  · exact Nat.add_le_add_left (le_max_of_le_left (le_max_of_le_left
      (read_parser_moments_le _ parsed scope (input_contains x) n h))) _
  · exact Nat.add_le_add_left (le_max_of_le_left (le_max_of_le_right
      (buildMoments_le scope read adm n h))) _
  · have charge := Nat.add_le_add storage.retained (decided_walk scope clock run n h)
    have worker := charge.trans (resident_search_le_serviceWorker NativeStorage.policy fees
      (inputBytes x) (leftStates r.query) (rightStates r.query) cfg.cap.toNat)
    exact Nat.add_le_add_left (le_max_of_le_right (worker.trans (Nat.le_add_right _ _))) _
  · exact Nat.add_le_add_left (le_max_of_le_right (delivery_le scope storage run)) _

theorem timeline_length (cfg : NativeConfig) (x : Request) (o : Live.Observation) :
    (Live.timeline cfg x o).length = (relationParserMoments x o.operands).length +
      (buildMoments o.query).length + (walkMoments o.built cfg.cap.toNat o.seen).length + 1 := by
  simp only [Live.timeline,List.length_append,List.length_map,List.length_singleton]

end RegexRel.SourceRelation.Checked.Peak
