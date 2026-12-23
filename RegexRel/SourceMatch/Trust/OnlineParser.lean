module

public import RegexRel.SourceMatch.Trust.ClassLivePublicationRun

/-! A preflight from the original text, with the caller's resident bytes.
The cursor is initialized only in the admitted continuation. No completed
meter or unobserved list of future requests is needed to stop. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineParser

open OnlineCuts
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter indexBytes)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open NestedParserStorage (Certificate measure ceiling denial)
open LiveBudget (follow)
variable {files : PublicPin.Files}

abbrev Answer := ParserSites.Result (Parsed × Nat)

def sourcePlan (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) : Plan Parsed :=
  let im := ParserClassAllocation.classImage c.base
  observe .collect 0 (2 * indexBytes text) fun _ =>
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
    let bracket := ClassLivePublicationRun.classPlan im cfg.policy s
    let g := layer cfg.policy text bracket (6 * (text.toList.length + 1))
    hold (.cursor (indexBytes text)) (after (g.alt 0) fun t bytes =>
      charge .finish t.next bytes fun _ => ParserSites.complete text t >>= ParserSites.anchor)

def plan (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) : Plan Parsed :=
  let im := ParserClassAllocation.classImage c.base
  observe .collect 0 (2 * indexBytes text) fun _ =>
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
    let bracket := ClassLivePublicationRun.classPlan im cfg.policy s
    let g := cursorLayer im.base.base cfg.policy s bracket (6 * (s.state.entries.length + 1))
    hold (.cursor (indexBytes text)) (after (g.alt 0) fun t bytes =>
      charge .finish t.next bytes fun _ =>
        OnlineCursorSteps.complete im.base.base.norm.classes.sh.esc.cls.cursor s t >>= ParserSites.anchor)

theorem plan_exact (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) : plan c cfg text width = sourcePlan c cfg text width := by
  let im := ParserClassAllocation.classImage c.base
  let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
  have same : s.state.input = text := by unfold s; rw [ClassRoute.boot_exact]; rfl
  unfold plan sourcePlan
  change observe .collect 0 (2 * indexBytes text) (fun _ =>
    hold (.cursor (indexBytes text))
      (after ((cursorLayer im.base.base cfg.policy s (ClassLivePublicationRun.classPlan im cfg.policy s)
        (6 * (s.state.entries.length + 1))).alt 0) (fun t bytes =>
          charge .finish t.next bytes fun _ =>
            OnlineCursorSteps.complete im.base.base.norm.classes.sh.esc.cls.cursor s t >>= ParserSites.anchor))) = _
  simp only [cursor_layer_eq,OnlineCursorSteps.collected_length,OnlineCursorSteps.complete_exact,same]
  rfl

def run (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) : Ledger Answer :=
  plan c cfg text width ⟨room,held,[]⟩

theorem models (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) :
    Models (plan c cfg text width) (measure c cfg text width) := by
  let im := ParserClassAllocation.classImage c.base
  let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
  have same : s.state.input = text := by unfold s; rw [ClassRoute.boot_exact]; rfl
  have spec := ClassLivePublicationRun.represents im cfg.policy s
  rw [same] at spec
  rw [plan_exact]
  unfold sourcePlan NestedParserStorage.measure
  dsimp only
  apply observe_exact
  apply hold_exact (.cursor (indexBytes text))
  exact after_exact ((layer_exact im cfg.policy text s _ spec _).2.2.2 0)
    (fun _ _ => charge_exact _ _ _ _)

theorem projection (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    let m := measure c cfg text width
    inspect (run c cfg text width room held) = follow room (m.hold held).cuts ([],.ok m.output) :=
  models c cfg text width ⟨room,held,[]⟩

theorem admitted (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat)
    (ok : denial room ((measure c cfg text width).hold held).cuts = none) :
    let ledger := run c cfg text width room held
    let m := measure c cfg text width
    ledger.paid.map Request.bytes = (m.hold held).cuts ∧ ledger.result = .ok m.output := by
  have h := projection c cfg text width room held
  dsimp only at h ⊢
  rw [LiveBudget.accepted _ _ _ (NestedParserStorage.admitted.mp ok),List.append_nil] at h
  have pair := Prod.mk.inj h
  refine ⟨pair.1,?_⟩
  have out := pair.2
  cases read : (run c cfg text width room held).result with
  | error e => rw [read] at out; contradiction
  | ok x =>
    rw [read] at out
    exact congrArg Except.ok (Except.ok.inj out)

/-- The same reached request and its live scope survive every replacement
of the parser's consumer. The ledger contains only the paid prefix. -/
theorem first_stop (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) {n : Nat}
    (stopped : denial room ((measure c cfg text width).hold held).cuts = some n) :
    let ledger := run c cfg text width room held
    ∃ denied suffix, ledger.result = .error denied ∧ denied.bytes = n ∧
      ((measure c cfg text width).hold held).cuts = ledger.paid.map Request.bytes ++ n :: suffix ∧
      (∀ paid ∈ ledger.paid, paid.bytes ≤ room ∧ paid.bytes < ceiling) ∧
      (room < denied.bytes ∨ ceiling ≤ denied.bytes) ∧
      ∀ (consume : Answer → Ledger α), chain ledger consume = ⟨ledger.paid,.error denied⟩ := by
  obtain ⟨pre,rest,split,paid,short⟩ := NestedParserStorage.first_denial.mp stopped
  have h := projection c cfg text width room held
  dsimp only at h ⊢
  rw [split,LiveBudget.refused _ _ _ _ _ paid short] at h
  have ⟨prior,failed⟩ := Prod.mk.inj h
  cases read : (run c cfg text width room held).result with
  | ok value => rw [read] at failed; contradiction
  | error d =>
    rw [read] at failed
    have value : d.bytes = n := Except.error.inj failed
    refine ⟨d,rest,rfl,value,by rw [prior,split],?_,by rw [value]; exact short,?_⟩
    · intro r mem
      exact paid _ (prior ▸ List.mem_map_of_mem mem)
    · intro consume
      rw [chain,read]

theorem declined_iff (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) (n : Nat) :
    (∃ d, (run c cfg text width room held).result = .error d ∧ d.bytes = n) ↔
      denial room ((measure c cfg text width).hold held).cuts = some n := by
  constructor
  · rintro ⟨d,failed,rfl⟩
    cases h : denial room ((measure c cfg text width).hold held).cuts with
    | none =>
      rw [(admitted c cfg text width room held h).2] at failed
      contradiction
    | some x =>
      obtain ⟨actual,_,seen,value,_⟩ := first_stop (α := Unit) c cfg text width room held h
      rw [failed] at seen
      cases Except.error.inj seen
      rw [value]
  · intro h
    obtain ⟨d,_,failed,value,_⟩ := first_stop (α := Unit) c cfg text width room held h
    exact ⟨d,failed,value⟩

end RegexRel.SourceMatch.Trust.OnlineParser
