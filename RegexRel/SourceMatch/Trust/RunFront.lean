module
public import RegexRel.SourceMatch.Trust.RunPlan
public import RegexRel.SourceMatch.Trust.RunDecision

/-! Stage 04 treats a failed size check as a typed stopping event. At the
command boundary the same observation is a normal UNKNOWN, with no arena
charges. Allocation denials still abort the surrounding computation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Match42
open MatchRelG3RawNfa (NativeConfig)
open LiveBuild (Plan Receipt Built)
open MatchRelA4Unsupported (FrontendError)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {files : PublicPin.Files}

inductive Front where
  | syntaxResult (e : FrontendError)
  | sizeResult (cause : Size.Refusal)
  | ready (count : Nat) (built : Built)

def Front.ofValue (result : Live.Constructed) : Front :=
  match result.1 with
  | .error e => .syntaxResult e
  | .ok (n,built) => .ready n built

def sizeFault : LiveBuild.Event → Option Size.Refusal
  | .size _ (.error fault) => some fault
  | _ => none

def frontDeny (fails : LiveBuild.Event → Bool) (e : LiveBuild.Event) : Bool :=
  (sizeFault e).isNone && fails e

def frontPlan : Plan LiveBuild.Event Live.Constructed → Plan LiveBuild.Event Front
  | .done out => .done (out.map Front.ofValue)
  | .issue e next => .issue e fun u =>
    match sizeFault e with
    | some cause => .done (some (.sizeResult cause))
    | none => frontPlan (next u)

def recover (r : Receipt LiveBuild.Event Live.Constructed) : Receipt LiveBuild.Event Front :=
  match r.output with
  | .error (.denied e) =>
    match sizeFault e with
    | some cause => ⟨r.paid ++ [e],.ok (.sizeResult cause)⟩
    | none => ⟨r.paid,.error (.denied e)⟩
  | .error .invalidDomain => ⟨r.paid,.error .invalidDomain⟩
  | .ok value => ⟨r.paid,.ok (Front.ofValue value)⟩

theorem recover_prepend (r : Receipt LiveBuild.Event Live.Constructed) (paid : List LiveBuild.Event) :
    recover (r.prepend paid) = (recover r).prepend paid := by
  rcases r with ⟨es,(e|_)|v⟩
  · simp [recover,Receipt.prepend]
    split <;> rfl
  · rfl
  · rfl

theorem recover_exact (p : Plan LiveBuild.Event Live.Constructed) (limits : ParserAllocation.Site → Nat)
    (bytes : Nat) (policy : CompilerRefusal.Policy) :
    let fails := LiveBuild.Event.denied limits bytes policy
    recover (p.run fails) = (frontPlan p).run (frontDeny fails) := by
  dsimp only
  induction p with
  | done x => cases x <;> rfl
  | issue e next ih =>
    cases size : sizeFault e with
    | some reason =>
      have fail : LiveBuild.Event.denied limits bytes policy e = true := by
        cases e <;> try contradiction
        rename_i count
        cases count <;> first | rfl | contradiction
      simp [Plan.run,frontPlan,frontDeny,size,fail,recover,Receipt.prepend]
    | none =>
      cases h : LiveBuild.Event.denied limits bytes policy e with
      | true => simp [Plan.run,frontPlan,frontDeny,size,h,recover]
      | false => simp [Plan.run,frontPlan,frontDeny,size,h,recover_prepend,ih]

def front (c : Live.Certificate files) (limits : ParserAllocation.Site → Nat) (bytes : Nat)
    (policy : CompilerRefusal.Policy) (cfg : NativeConfig) (text : String) : Receipt LiveBuild.Event Front :=
  recover (Live.prepare c limits bytes policy cfg text)

def frontSpec (c : Live.Certificate files) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) : Plan LiveBuild.Event Front :=
  frontPlan (Live.referencePlan c.parser c.guards bytes cfg text width)

theorem front_exact (c : Live.Certificate files) (limits : ParserAllocation.Site → Nat)
    (bytes : Nat) (policy : CompilerRefusal.Policy) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    front c limits bytes policy cfg text =
      (frontSpec c bytes cfg text width).run (frontDeny (LiveBuild.Event.denied limits bytes policy)) := by
  rw [front,Live.prepare,Live.forward_exact _ _ _ _ _ _ _ width,frontSpec,recover_exact]

def Admitted (cfg : NativeConfig) (text : String) : Front → Prop
  | .syntaxResult e => Guarded.parse cfg text = .error e
  | .sizeResult cause => ∃ tree, Guarded.parse cfg text = .ok tree ∧
      Size.required tree.expr cfg.cap.toNat = .error cause
  | .ready n built => Guarded.parse cfg text = .ok built.tree ∧
      Size.required built.tree.expr cfg.cap.toNat = .ok n ∧
      Build.run (ArenaPlan.reserve built.tree) built.tree = some built.graph

def Before (c : Live.Certificate files) (limits : ParserAllocation.Site → Nat) (bytes : Nat)
    (policy : CompilerRefusal.Policy) (cfg : NativeConfig) (text : String)
    (paid : List LiveBuild.Event) : LiveBuild.Event → Prop
  | .parse cut => ∃ prefixCuts f,
      (Live.enter c.parser limits bytes cfg text).journal = ⟨prefixCuts,.error f⟩ ∧
      f.cut = cut ∧ paid = prefixCuts.map LiveBuild.Event.parse
  | .build tree cut => Guarded.parse cfg text = .ok tree ∧
      (∃ n, Size.required tree.expr cfg.cap.toNat = .ok n) ∧
      cut.attempt.Valid ∧ cut.attempt.blocked policy = some (cut.reason policy) ∧
      paid.foldl (LiveBuild.Event.applyOwners policy) [] = cut.owners policy tree
  | _ => False

theorem front_cases (c : Live.Certificate files) (limits : ParserAllocation.Site → Nat) (bytes : Nat)
    (policy : CompilerRefusal.Policy) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) :
    let actual := front c limits bytes policy cfg text
    match actual.output with
    | .error (.denied cut) => Before c limits bytes policy cfg text actual.paid cut
    | .error .invalidDomain => False
    | .ok value => Admitted cfg text value := by
  have h := Live.live_owners c.parser c.guards limits bytes policy cfg text width
  unfold Live.Accounted at h
  rw [c.guards.parse_eq] at h
  unfold front Live.prepare
  cases run : Live.forward c.parser c.guards limits bytes policy cfg text with
  | mk paid out =>
    rw [run] at h
    cases out with
    | ok v =>
      rcases v with ⟨e|⟨n,b⟩,d,a⟩ <;> exact h
    | error f =>
      cases f with
      | invalidDomain => exact h
      | denied cut =>
        cases cut with
        | parse => exact h
        | tree | openArena => exact False.elim h
        | build => exact h
        | size _ count =>
          cases count with
          | ok => exact False.elim h
          | error reason =>
            obtain ⟨tree,parsed,capEq,sized,_⟩ := h
            rw [capEq] at sized
            exact ⟨tree,parsed,sized⟩

end RegexRel.SourceMatch.Trust.Match42
