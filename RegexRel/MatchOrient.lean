module

public import RegexRel.MatchReport
public import RegexRel.RustPublicParsedMatch
public import RegexRel.RustParsedMatchRouteContract
public import RegexRel.RegexConfig
public import RegexRel.RustNfaMatch
public import RegexRel.RustPublicDirectAstDispatch
public import RegexRel.MatchConfig

@[expose] public section

namespace RegexRel.MatchOrient

open MatchReport

def flipText (s : String) : String := String.ofList s.toList.reverse

theorem flip_chars (s : String) : (flipText s).toList = s.toList.reverse := by
  simp [flipText]

theorem flip_twice (s : String) : flipText (flipText s) = s := by
  apply String.toList_injective
  rw [flip_chars,flip_chars,List.reverse_reverse]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem flip_append (s t : String) : flipText (s ++ t) = flipText t ++ flipText s := by
  apply String.toList_injective
  simp [flip_chars]

theorem flip_length (s : String) : (flipText s).length = s.length := by
  rw [← String.length_toList,flip_chars,List.length_reverse,String.length_toList]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustPublicParsedMatch (sourceWord)

theorem flip_word (s : String) : sourceWord (flipText s) = (sourceWord s).reverse := by
  simp [sourceWord,flip_chars]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def restore (r : RawResult) : RawResult := {r with witness := r.witness.map flipText}

theorem restore_some (r : RawResult) (s : String) :
    (restore r).witness = some s ↔ r.witness = some (flipText s) := by
  constructor
  · intro h
    obtain ⟨t,e,k⟩ := Option.map_eq_some_iff.mp h
    rw [← k,flip_twice,e]
  · intro h
    simp [restore,h,flip_twice]

theorem restore_none (r : RawResult) : (restore r).witness = none ↔ r.witness = none := by
  simp [restore]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem restore_twice (r : RawResult) : restore (restore r) = r := by
  cases h : r.witness <;> simp [restore,h,flip_twice] <;> exact (by cases r; simp_all)

theorem restore_inj (r t : RawResult) : restore r = restore t ↔ r = t :=
  ⟨fun h => by simpa only [restore_twice] using congrArg restore h,congrArg restore⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem faithful_restore (r : RawResult) (s : String) :
    Faithful s (restore r) ↔ Faithful (flipText s) r := by
  unfold Faithful
  rw [restore_some]
  rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem restore_forward (s : String) (r : RawResult) (h : Forward (flipText s) r) :
    Forward s (restore r) := by
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  split
  · exact (restore_some ..).mpr (forward_faithful h (by assumption))
  · exact (restore_none ..).mpr (h.2.2.1.trans (ite_eq_right (by assumption)))

theorem forward_iff (s : String) (r : RawResult) :
    Forward s (restore r) ↔ Forward (flipText s) r := by
  refine ⟨fun h => ?_,restore_forward s r⟩
  have a := restore_forward (flipText s) (restore r) (by rw [flip_twice]; exact h)
  rwa [restore_twice] at a

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem strict_restore (p : Parameters) (s : String) (r : RawResult) (a : Bool)
    (ms : Nat) (x : Record) :
    strictCheck p s (restore r) a ms = some x ↔
      validate a ms (fromOutcome p s (restore r)) = some x ∧ Faithful (flipText s) r := by
  rw [strict_iff,faithful_restore]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

abbrev Mode := RustOrientation.Orientation

def backwards : Mode → Bool
  | .reversed => true
  | _ => false

def send (m : Mode) (s : String) := if backwards m then flipText s else s

theorem changed_input (m : Mode) (s : String) :
    send m s ≠ s ↔ m = .reversed ∧ s.toList.reverse ≠ s.toList := by
  cases m <;> simp [send,backwards,← String.toList_inj,flip_chars]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem send_back (m : Mode) (s : String) : send m (send m s) = s := by
  unfold send
  split <;> simp [flip_twice]

theorem send_inj (m : Mode) (s t : String) : send m s = send m t ↔ s = t :=
  ⟨fun h => by simpa only [send_back] using congrArg (send m) h,congrArg (send m)⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def receive (m : Mode) (r : RawResult) := if backwards m then restore r else r

theorem receive_payload (m : Mode) (r : RawResult) :
    receive m r = {r with witness := r.witness.map (send m)} := by
  obtain ⟨k,v,q,a,b,c,d⟩ := r
  cases m <;> cases v <;> rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem received (m : Mode) (r : RawResult) (s : String) :
    (receive m r).witness = some s ↔ r.witness = some (send m s) := by
  cases m with
  | forward | auto => rfl
  | reversed => exact restore_some r s

theorem received_missing (m : Mode) (r : RawResult) :
    (receive m r).witness = none ↔ r.witness = none := by
  rw [receive_payload]
  simp

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem preserved (m : Mode) (r : RawResult) :
    let x := receive m r
    x.code = r.code ∧ x.relation = r.relation ∧ x.visited = r.visited ∧
    x.generated = r.generated ∧ x.analysis = r.analysis ∧ x.extraction = r.extraction := by
  rw [receive_payload]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem faithful (m : Mode) (s : String) (r : RawResult) :
    Faithful s (receive m r) ↔ Faithful (send m s) r := by
  rw [Faithful,Faithful,(preserved m r).1,received]

theorem canonical (m : Mode) (s : String) (r : RawResult) :
    Forward s (receive m r) ↔ Forward (send m s) r := by
  cases m with
  | forward | auto => rfl
  | reversed => exact forward_iff s r

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem substituted (m : Mode) (s t : String) (r : RawResult)
    (h : r.witness = some t) (k : r.code = .found) :
    ¬ Faithful s (receive m r) ↔ t ≠ send m s := by
  rw [faithful]
  simp [Faithful,h,k]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem recovered (m : Mode) (r : RawResult) (s : String) :
    chosen (receive m r) = some ⟨s,"in_language",s.length⟩ ↔
      r.code = .found ∧ r.witness = some (send m s) := by
  rw [← witness_spec,chosen_exact,(preserved m r).1,received]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def compose (outer inner : Mode) : Mode :=
  if backwards outer = backwards inner then .forward else .reversed

theorem composed_send (a b : Mode) (s : String) :
    send b (send a s) = send (compose a b) s := by
  cases a <;> cases b <;> simp [send,compose,backwards,flip_twice]

theorem composed_receive (a b : Mode) (r : RawResult) :
    receive a (receive b r) = receive (compose a b) r := by
  cases a <;> cases b <;> simp [receive,compose,backwards,restore_twice]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def enter (ms : List Mode) (s : String) := ms.foldl (fun t m => send m t) s
def leave (ms : List Mode) (r : RawResult) := ms.foldr receive r

theorem stacked (ms : List Mode) (r : RawResult) (s : String) :
    Forward s (leave ms r) ↔ Forward (enter ms s) r := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    change Forward s (receive m (leave ms r)) ↔ Forward (enter ms (send m s)) r
    rw [canonical,ih]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustPublicRoutes (Backend Engine)
open RustPublicMembership (Implementation implementation)

def inner : RegexConfig.InnerBackend → Engine
  | .automata => .automata
  | .minimized => .minimized
  | .derivatives => .derivative
  | .antimirov => .antimirov
  | .antichain => .antichain
  | .hkc => .hkc

def select (b : RegexConfig.Backend) (i : RegexConfig.InnerBackend) : Backend :=
  match b with
  | .automata => .native .automata
  | .reversal => .native .reversal
  | .minimized => .native .minimized
  | .derivatives => .native .derivative
  | .antimirov => .native .antimirov
  | .antichain => .native .antichain
  | .hkc => .native .hkc
  | .portfolio => .native .portfolio
  | .abstraction => .abstraction (inner i)

def worker : RegexConfig.Backend → Implementation
  | .derivatives => .derivative
  | .antimirov => .antimirov
  | _ => .nfa

theorem selection (b : RegexConfig.Backend) (i : RegexConfig.InnerBackend) :
    implementation (select b i) = worker b := by cases b <;> rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustParsedMatchRouteContract
open RustPublicRoutes (chooseCall)

theorem route (b : RegexConfig.Backend) (i : RegexConfig.InnerBackend) (m : Mode)
    (d : RustOrientation.Direction) :
    chooseCall d ⟨.matchHelper,.parsedText,.membership,select b i,m⟩ = matchCall (worker b) := by
  rw [parsed_match_dispatch_uses_its_selected_implementation,selection]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem nfa_iff (b : RegexConfig.Backend) :
    worker b = .nfa ↔ b ≠ .derivatives ∧ b ≠ .antimirov := by cases b <;> decide

theorem residual_iff (b : RegexConfig.Backend) :
    (worker b = .derivative ↔ b = .derivatives) ∧
    (worker b = .antimirov ↔ b = .antimirov) := by cases b <;> decide

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def mode : RegexConfig.Orientation → Mode
  | .forward => .forward
  | .reversed => .reversed
  | .auto => .auto

def label (b : RegexConfig.Backend) : Mode → String
  | .forward => if b = .reversal then "auto" else "forward"
  | .auto => "auto"
  | .reversed => "reversed"

theorem auto_label (b : RegexConfig.Backend) (m : Mode) :
    label b m = "auto" ↔ m = .auto ∨ (m = .forward ∧ b = .reversal) := by
  cases m <;> cases b <;> decide

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem direction_label (b : RegexConfig.Backend) (m : Mode) :
    label b m = "reversed" ↔ backwards m = true := by
  cases m <;> cases b <;> decide

theorem auto_forward {b : RegexConfig.Backend} {m : Mode} (h : label b m = "auto")
    (s : String) (r : RawResult) : send m s = s ∧ receive m r = r := by
  rcases (auto_label ..).mp h with rfl|⟨rfl,_⟩ <;> exact ⟨rfl,rfl⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def standard := "shortest_codepoint_length_then_lowest_scalar_value"
def specific := "shortest_codepoint_length_then_orientation_specific_tie_break"

def reverseOrder (b : RegexConfig.Backend) := if b = .automata then standard else specific

def advertised (b : RegexConfig.Backend) : Mode → String
  | .forward => standard
  | .reversed => reverseOrder b
  | .auto => if standard = reverseOrder b then standard else specific

theorem specific_iff (b : RegexConfig.Backend) (m : Mode) :
    advertised b m = specific ↔ b ≠ .automata ∧ m ≠ .forward := by
  have k : standard ≠ specific := by decide
  cases m <;> by_cases h : b = .automata <;> simp [advertised,reverseOrder,k,h]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem label_order_inj (b : RegexConfig.Backend) (m n : Mode) :
    (label b m = label b n ∧ advertised b m = advertised b n) ↔ m = n := by
  by_cases h : b = .reversal
  · subst b; cases m <;> cases n <;> decide
  · cases m <;> cases n <;> simp [label,h]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def nameOfBackend : RegexConfig.Backend → String
  | .automata => "in_process_automata"
  | .reversal => "reversal"
  | .minimized => "minimized_dfa"
  | .derivatives => "brzozowski_derivatives"
  | .antimirov => "antimirov"
  | .antichain => "antichain"
  | .hkc => "hkc"
  | .portfolio => "portfolio"
  | .abstraction => "abstraction"

def metadata (b : RegexConfig.Backend) (m : Mode) :=
  (nameOfBackend b,label b m,advertised b m)

theorem identified (a b : RegexConfig.Backend) (m n : Mode) :
    metadata a m = metadata b n ↔ a = b ∧ m = n := by
  have inj : nameOfBackend a = nameOfBackend b → a = b := by cases a <;> cases b <;> decide
  constructor
  · intro e
    obtain ⟨k,h⟩ := Prod.mk.inj e
    have p := inj k
    subst b
    exact ⟨rfl,(label_order_inj ..).mp (Prod.mk.inj h)⟩
  · rintro ⟨rfl,rfl⟩; rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def nextSelection {α : Type} (m : Mode) (reached : Bool) (prior : Option α) :=
  if reached && decide (m = .auto) then none else prior

theorem clears {α : Type} (m : Mode) (reached : Bool) (prior : Option α) :
    nextSelection m reached prior = none ↔ prior = none ∨ (reached = true ∧ m = .auto) := by
  cases m <;> cases reached <;> simp [nextSelection]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem stale {α : Type} (reached : Bool) (prior : Option α) (v : α) :
    nextSelection .auto reached prior = some v ↔ reached = false ∧ prior = some v := by
  cases reached <;> simp [nextSelection]

theorem fresh {α : Type} (m : Mode) (reached : Bool) :
    nextSelection (α := α) m reached none = none :=
  (clears ..).mpr (.inl rfl)

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def emit (s : String) (c : Code) (v g ms : Nat) : RawResult :=
  ⟨c,if c = .found then some s else none,if c = .found then some "in_language" else none,
    v,g,ms,0⟩

theorem canonical_form (s : String) (r : RawResult) :
    Forward s r ↔ r.code ≠ .unsupported ∧
      emit s r.code r.visited r.generated r.analysis = r := by
  obtain ⟨c,w,q,v,g,a,e⟩ := r
  simp only [Forward,emit,RawResult.mk.injEq]
  grind

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem receive_emit (m : Mode) (s : String) (c : Code) (v g a : Nat) :
    receive m (emit (send m s) c v g a) = emit s c v g a := by
  rw [receive_payload]
  unfold emit
  split <;> simp [send_back]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem evidence_iff {m : Mode} {s : String} {r : RawResult}
    (h : Forward (send m s) r) :
    (chosen (receive m r) = some ⟨s,"in_language",s.length⟩ ↔ claim r.code = some true) ∧
    (chosen (receive m r) = none ↔ claim r.code ≠ some true) := by
  rw [recovered,chosen_none,(preserved m r).1,received_missing,(claim_cases _).1,h.2.2.1]
  cases r.code <;> simp [claim]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustPublicParsedMatch (sourceWord)

def Correct (L : Language Scalar) (s : String) (r : RawResult) : Prop :=
  Forward s r ∧ ∀ a, claim r.code = some a → (a = true ↔ sourceWord s ∈ L)

theorem transport {L K : Language Scalar} {s : String} {m : Mode} {r : RawResult}
    (equiv : sourceWord (send m s) ∈ K ↔ sourceWord s ∈ L) :
    Correct L s (receive m r) ↔ Correct K (send m s) r := by
  unfold Correct
  rw [canonical,(preserved m r).1]
  simp only [equiv]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustPublicParsedMatch (sourceWord)

theorem polarities (L : Language Scalar) (s : String) (r : RawResult) :
    Correct L s r ↔ Forward s r ∧ (r.code = .found → sourceWord s ∈ L) ∧
      (r.code = .exhausted → sourceWord s ∉ L) := by
  unfold Correct
  simp only [Bool.forall_bool, (claim_cases _).1, (claim_cases _).2.1]
  simp [and_comm]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem consistent {s : String} {L : Language Scalar} {r t : RawResult} {a b : Bool}
    (h : Correct L s r) (k : Correct L s t)
    (x : claim r.code = some a) (y : claim t.code = some b) : a = b := by
  have e := (h.2 a x).trans (k.2 b y).symm
  cases a <;> cases b <;> simp_all

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustPublicParsedMatch (sourceWord)

theorem strict_result {s : String} {L : Language Scalar} {r : RawResult} {a : Bool}
    (h : Correct L s r) (indep : a = true ↔ sourceWord s ∈ L) (p : Parameters) (v : Nat) :
    strictCheck p s r a v = some (afterCheck p s r v) := by
  rw [strict_forward h.1,validate_iff]
  refine ⟨fun b e => ?_,rfl⟩
  have eq := indep.trans (h.2 b e).symm
  cases a <;> cases b <;> simp_all

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem reject_iff {s : String} {r : RawResult} (h : Forward s r)
    (a : Bool) (p : Parameters) (v : Nat) :
    strictCheck p s r a v = none ↔ claim r.code = some (!a) := by
  rw [strict_forward h]
  have k := validation_domain p s r a v
  rw [← Option.not_isSome_iff_eq_none,k]
  cases r.code <;> cases a <;> simp [agrees,claim]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustPublicParsedMatch (sourceWord)

theorem send_length (m : Mode) (s : String) : (sourceWord (send m s)).length = s.length := by
  rw [sourceWord,List.length_map,String.length_toList]
  unfold send
  split
  · exact flip_length _
  · rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

abbrev Limits := RustDerivativeSearch.Limits
def Enough (l : Limits) (s : String) :=
  s.length + 1 ≤ l.maxStates ∧ ∀ i < s.length, l.clock i < l.deadline

theorem enough_send (m : Mode) (s : String) (l : Limits) :
    Enough l (send m s) ↔ Enough l s := by
  have k : (send m s).length = s.length := by unfold send; split <;> simp [flip_length]
  rw [Enough,Enough,k]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def decision (a : Bool) : Code := if a then .found else .exhausted

def nfaCode : RustNfaMatch.Stop → Code
  | .decided a => decision a
  | .timeout => .timeout
  | .stateLimit _ => .limit

theorem nfa_claim (k : RustNfaMatch.Stop) (a : Bool) :
    claim (nfaCode k) = some a ↔ k = .decided a := by
  cases k with
  | decided b => cases b <;> cases a <;> decide
  | timeout | stateLimit => simp [nfaCode,claim]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def nfaRaw (s : String) (ms : Nat) (r : RustNfaMatch.Report) :=
  emit s (nfaCode r.stop) r.position.seen.card r.transitions ms

theorem nfa_fields (s : String) (ms : Nat) (r : RustNfaMatch.Report) :
    Forward s (nfaRaw s ms r) ∧
    (nfaRaw s ms r).visited = r.position.seen.card ∧
    (nfaRaw s ms r).generated = r.transitions ∧ (nfaRaw s ms r).analysis = ms := by
  refine ⟨⟨?_,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  change nfaCode r.stop ≠ .unsupported
  cases r.stop with
  | decided a => cases a <;> decide
  | _ => exact fun h => nomatch h

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustSearchMachine (Side)
open RustPublicParsedMatch (sourceWord)

def scan {g : Nfa} (side : Side g) (l : Limits) (s : String) :=
  RustNfaMatch.run g side.capacity l.maxStates l.deadline l.clock (sourceWord s)

theorem scan_total {g : Nfa} (side : Side g) (l : Limits) (s : String) :
    ∃ r, scan side l s = some r :=
  RustNfaMatch.run_total side.wellFormed side.reserved

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustSearchMachine (Side eNfa)

theorem scan_correct {g : Nfa} {side : Side g} {l : Limits} {s : String}
    {r : RustNfaMatch.Report} (h : scan side l s = some r) (ms : Nat) :
    Correct (eNfa g side).accepts s (nfaRaw s ms r) := by
  refine ⟨(nfa_fields ..).1,fun a k => ?_⟩
  have spec := RustNfaMatch.match_input_contract side.wellFormed side.reserved h
  exact (spec.2.2.2.2.2 a ((nfa_claim ..).mp k)).1

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustSearchMachine (Side)

def Bounded (s : String) (r : RawResult) :=
  r.visited ≤ s.length + 1 ∧ r.generated ≤ s.length

theorem scan_bounds {g : Nfa} {side : Side g} {l : Limits} {s : String}
    {r : RustNfaMatch.Report} (h : scan side l s = some r) (ms : Nat) :
    Bounded s (nfaRaw s ms r) ∧ (0 < l.maxStates → (nfaRaw s ms r).visited ≤ l.maxStates) := by
  have spec := RustNfaMatch.match_input_contract side.wellFormed side.reserved h
  have len : (RustPublicParsedMatch.sourceWord s).length = s.length := send_length .forward s
  refine ⟨⟨?_,?_⟩,spec.2.2.1⟩
  · rw [← len]; exact spec.2.1
  · rw [← len]; exact spec.2.2.2.2.1

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustSearchMachine (Side)
open RustPublicParsedMatch (sourceWord)

theorem scan_complete {g : Nfa} (side : Side g) {l : Limits} {s : String}
    (ok : Enough l s) :
    ∃ r a, scan side l s = some r ∧ r.stop = .decided a := by
  have len : (sourceWord s).length = s.length := send_length .forward s
  exact RustNfaMatch.scalar_length_bound side.wellFormed side.reserved
    (by rw [len]; exact ok.1) (by rw [len]; exact ok.2)

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustPublicAutomata (Sides)
open RustSearchMachine (Side)
open RustReverseSearch (reversedNfa)

def graph (g : Nfa) (m : Mode) := if backwards m then reversedNfa g else g

def pick {g : Nfa} (sides : Sides g) : (m : Mode) → Side (graph g m)
  | .reversed => sides.reversed
  | .forward | .auto => sides.forward

theorem pick_adequate {g : Nfa} (sides : Sides g) (m : Mode) :
    RustNfaArena.NfaWF (pick sides m).resources (graph g m) ∧
      (graph g m).states.length ≤ (pick sides m).capacity :=
  ⟨(pick sides m).wellFormed,(pick sides m).reserved⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustPublicAutomata (Sides language)
open RustSearchMachine (eNfa)
open RustPublicParsedMatch (sourceWord)

theorem graph_language {g : Nfa} (sides : Sides g) (m : Mode) (s : String) :
    sourceWord (send m s) ∈ (eNfa (graph g m) (pick sides m)).accepts ↔
    sourceWord s ∈ language sides := by
  cases m with
  | forward | auto => rfl
  | reversed =>
    change sourceWord (flipText s) ∈ (eNfa _ sides.reversed).accepts ↔ _
    rw [flip_word,RustReverseSearch.nfa_reversal_exact g sides.forward sides.reversed,
      List.reverse_reverse]
    rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def Guarantee (L : Language Scalar) (l : Limits) (s : String) (ms : Nat) (r : RawResult) :=
  Correct L s r ∧ Bounded s r ∧ r.analysis = ms ∧ (Enough l s → ∃ a, claim r.code = some a)

theorem reorient {L K : Language Scalar} {s : String} {m : Mode} {r : RawResult} {l : Limits} {ms : Nat}
    (equiv : RustPublicParsedMatch.sourceWord (send m s) ∈ K ↔ RustPublicParsedMatch.sourceWord s ∈ L) :
    Guarantee L l s ms (receive m r) ↔ Guarantee K l (send m s) ms r := by
  have len : (send m s).length = s.length := by unfold send; split <;> simp [flip_length]
  obtain ⟨hc,_,hv,hg,ha,_⟩ := preserved m r
  rw [Guarantee,Guarantee,transport equiv,Bounded,Bounded,hv,hg,ha,hc,len,enough_send]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustSearchMachine (Side eNfa)

theorem scan_guarantee {g : Nfa} {side : Side g} {l : Limits} {s : String}
    {r : RustNfaMatch.Report} (h : scan side l s = some r) (ms : Nat) :
    Guarantee (eNfa g side).accepts l s ms (nfaRaw s ms r) := by
  refine ⟨scan_correct h ms,(scan_bounds h ms).1,rfl,fun ok => ?_⟩
  obtain ⟨t,a,k,q⟩ := scan_complete side ok
  obtain rfl := Option.some.inj (k.symm.trans h)
  exact ⟨a,(nfa_claim ..).mpr q⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustPublicAutomata (Sides language)

def automaton {g : Nfa} (sides : Sides g) (m : Mode) (l : Limits) (s : String) (ms : Nat) :=
  (scan (pick sides m) l (send m s)).map (fun r => receive m (nfaRaw (send m s) ms r))

theorem automaton_contract {g : Nfa} (sides : Sides g) (m : Mode) (l : Limits)
    (s : String) (ms : Nat) :
    ∃ r, automaton sides m l s ms = some r ∧ Guarantee (language sides) l s ms r := by
  obtain ⟨r,h⟩ := scan_total (pick sides m) l (send m s)
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨r,h,rfl⟩,
    (reorient (graph_language sides m s)).mpr (scan_guarantee h ms)⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustPublicAutomata (Sides)

theorem automaton_cap {g : Nfa} {sides : Sides g} {m : Mode} {l : Limits}
    {s : String} {ms : Nat} {r : RawResult}
    (h : automaton sides m l s ms = some r) (positive : 0 < l.maxStates) :
    r.visited ≤ l.maxStates := by
  obtain ⟨t,k,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [(preserved ..).2.2.1]
  exact (scan_bounds k ms).2 positive

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch

theorem intern_bound {K : Type} [DecidableEq K] {xs ys : List K} {k : K} {cap i : Nat}
    (within : xs.length ≤ cap) (ok : intern xs k cap = some (i,ys)) : ys.length ≤ cap := by
  unfold intern at ok
  split at ok
  · cases ok; exact within
  · split at ok
    · contradiction
    · cases ok; simp; omega

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch

theorem advance_bound {K : Type} [DecidableEq K] {m : Model K} {s t : State K}
    {cap : Nat} {c : Scalar} (within : s.states.length ≤ cap) (h : advance m cap s c = some t) :
    t.states.length ≤ cap := by
  unfold advance at h
  split at h
  · cases h; exact within
  · obtain ⟨k,_,e⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨i,ys⟩,hit,f⟩ := Option.bind_eq_some_iff.mp e
    cases f
    exact intern_bound within hit

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch

theorem walk_safe {K : Type} [DecidableEq K] (m : Model K) (l : Limits) (w : List Scalar)
    (s : State K) (k : K) (ok : Good m s) (atK : keyAt s s.current = some k) :
    let r := walk m l w s
    r.stop ≠ .invalidStorage ∧ r.after.generated ≤ s.generated + w.length ∧
    (s.states.length ≤ l.maxStates → r.after.states.length ≤ l.maxStates) := by
  induction w generalizing s k with
  | nil => simp [walk,finish,atK]
  | cons c cs ih =>
    dsimp only
    rw [walk]
    split
    · simp
    · let charged : State K := {s with generated := s.generated + 1}
      have step := advances m l.maxStates charged k c ok atK
      dsimp only
      split
      next => simp
      next t moved =>
        obtain ⟨good,here,_,count⟩ := step.2 t moved
        have eq : t.generated = s.generated + 1 := count
        have bound : s.states.length ≤ l.maxStates → t.states.length ≤ l.maxStates :=
          fun h => advance_bound (s := charged) h moved
        rw [here]
        simp only [List.length_cons]
        split
        · simp only [finish,here]
          exact ⟨by simp,by simp only [eq]; omega,bound⟩
        · obtain ⟨safe,g,b⟩ := ih t _ good here
          exact ⟨safe,by omega,fun h => b (bound h)⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch

theorem run_safe {K : Type} [DecidableEq K] (m : Model K) (l : Limits) (k : K) (w : List Scalar) :
    let r := run m l k w
    r.stop ≠ .invalidStorage ∧ r.after.generated ≤ w.length ∧
    (0 < l.maxStates → r.after.states.length ≤ l.maxStates) := by
  have h := walk_safe m l w (seed k) k (start_good m k) rfl
  exact ⟨h.1,by simpa only [run,seed,Nat.zero_add] using h.2.1,h.2.2⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch

theorem distinct_cost {K : Type} [DecidableEq K] (m : Model K) (l : Limits) (k : K)
    (w : List Scalar) :
    let r := run m l k w
    r.after.states.length ≤ r.after.generated + 1 := by
  obtain ⟨n,_,h,e⟩ := (interner_match_correct m l k w).2.2.1
  dsimp only
  rw [h,e]
  apply (scalar_cap_bound m k (w.take n)).trans
  rw [List.length_take]
  omega

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch

def residualCode : Stop → Code
  | .decided a => decision a
  | .timeout => .timeout
  | .stateLimit => .limit
  | .invalidStorage => .unsupported

theorem residual_claim (k : Stop) (a : Bool) :
    (claim (residualCode k) = some a ↔ k = .decided a) ∧
    (residualCode k = .unsupported ↔ k = .invalidStorage) := by
  cases k with
  | decided b => cases b <;> cases a <;> decide
  | timeout | stateLimit | invalidStorage => cases a <;> decide

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch
open RustPublicParsedMatch (sourceWord)

def residualRaw {K : Type} (s : String) (ms : Nat) (r : Report K) :=
  emit s (residualCode r.stop) r.after.states.length r.after.generated ms

def residual {K : Type} [DecidableEq K] (m : Model K) (k : K) (l : Limits)
    (s : String) (ms : Nat) := residualRaw s ms (run m l k (sourceWord s))

theorem residual_bounds {K : Type} [DecidableEq K] (m : Model K) (k : K) (l : Limits)
    (s : String) (ms : Nat) :
    let r := residual m k l s ms
    Bounded s r ∧ (0 < l.maxStates → r.visited ≤ l.maxStates) := by
  obtain ⟨_,a,b⟩ := run_safe m l k (sourceWord s)
  have len : (sourceWord s).length = s.length := send_length .forward s
  rw [len] at a
  exact ⟨⟨(distinct_cost m l k (sourceWord s)).trans (Nat.succ_le_succ a),a⟩,b⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch
open RustPublicParsedMatch (sourceWord)

theorem residual_correct {K : Type} [DecidableEq K] (m : Model K) (k : K) (l : Limits)
    (s : String) (ms : Nat) : Correct (m.language k) s (residual m k l s ms) := by
  have safe := (run_safe m l k (sourceWord s)).1
  refine ⟨⟨fun h => safe ((residual_claim _ true).2.mp h),rfl,rfl,rfl⟩,?_⟩
  intro a h
  exact (interner_match_correct m l k (sourceWord s)).1 a ((residual_claim _ a).1.mp h)

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch
open RustPublicParsedMatch (sourceWord)

theorem residual_complete {K : Type} [DecidableEq K] (m : Model K) (k : K) (l : Limits)
    (s : String) (ms : Nat)
    (fit : (prefixes m k (sourceWord s)).toFinset.card ≤ l.maxStates)
    (timely : ∀ i < s.length, l.clock i < l.deadline) :
    ∃ a, claim (residual m k l s ms).code = some a := by
  have len : (sourceWord s).length = s.length := send_length .forward s
  obtain ⟨a,h⟩ := (interner_match_correct m l k (sourceWord s)).2.2.2 fit (by rwa [len])
  exact ⟨a,(residual_claim _ a).1.mpr h⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch
open RustPublicParsedMatch (sourceWord)

theorem residual_guarantee {K : Type} [DecidableEq K] (m : Model K) (k : K) (l : Limits)
    (s : String) (ms : Nat) : Guarantee (m.language k) l s ms (residual m k l s ms) := by
  refine ⟨residual_correct ..,(residual_bounds ..).1,rfl,fun h => residual_complete m k l s ms ?_ h.2⟩
  have len : (sourceWord s).length = s.length := send_length .forward s
  exact (scalar_cap_bound m k _).trans (by rw [len]; exact h.1)

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch RustResidualAlgebra
open RustAstAdapter (Expr)

def derivative (e : Expr) := residual brzozowski (Reg.fromExpr e)

theorem derivative_ok (e : Expr) (l : Limits) (s : String) (ms : Nat) :
    Guarantee e.denote l s ms (derivative e l s ms) := by
  simpa only [derivative,brzozowski,Reg.fromExpr_correct] using
    residual_guarantee brzozowski (Reg.fromExpr e) l s ms

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustResidualMatch RustResidualAlgebra
open RustAstAdapter (Expr)

def partials (e : Expr) := residual antimirov (RustAntimirovSearch.sourceForm e)

theorem partials_ok (e : Expr) (l : Limits) (s : String) (ms : Nat) :
    Guarantee e.denote l s ms (partials e l s ms) := by
  simpa only [partials,antimirov,RustAntimirovSearch.sourceForm,
    RustAntimirovSearch.initialForm_denote,Reg.fromExpr_correct] using
    residual_guarantee antimirov (RustAntimirovSearch.sourceForm e) l s ms

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustAstAdapter (Expr)
open RustOrientation.SourceReversal
open RustPublicParsedMatch (sourceWord)

def orient (m : Mode) (e : Expr) := if backwards m then reverseExpr e else e

theorem expr_language (e : Expr) (m : Mode) (s : String) :
    sourceWord (send m s) ∈ (orient m e).denote ↔ sourceWord s ∈ e.denote := by
  unfold send orient
  split
  · rw [flip_word,denotes_reverse]
    exact Language.reverse_mem_reverse
  · rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustOrientation (Outcome mapReversed)
open RustPublicParsedMatch (sourceWord)
open RustPublicMembership (residualOutcome)

def abstractResult (s : String) : Code → Outcome
  | .found => .found (sourceWord s)
  | .exhausted => .exhausted
  | .limit => .stateLimit
  | .timeout => .timeout
  | .unsupported => .unsupported

theorem project_stop (s : String) (k : RustResidualMatch.Stop) :
    abstractResult s (residualCode k) = residualOutcome (sourceWord s) k := by
  cases k with
  | decided a => cases a <;> rfl
  | _ => rfl

theorem project_flip (s : String) (c : Code) :
    mapReversed (abstractResult (flipText s) c) = abstractResult s c := by
  cases c <;> simp [abstractResult,mapReversed,flip_word]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustAstAdapter (Expr)
open RustPublicCoherentBinary (CoherentInput)
open RustPublicMembership (Implementation)

def dispatch {g : Nfa} {e : Expr} (a : CoherentInput e g) (impl : Implementation)
    (m : Mode) (l : Limits) (s : String) (ms : Nat) : Option RawResult :=
  match impl with
  | .nfa => automaton a.sides m l s ms
  | .derivative => some (receive m (derivative (orient m e) l (send m s) ms))
  | .antimirov => some (receive m (partials (orient m e) l (send m s) ms))

theorem dispatch_contract {g : Nfa} {e : Expr} (a : CoherentInput e g) (impl : Implementation)
    (m : Mode) (l : Limits) (s : String) (ms : Nat) :
    ∃ r, dispatch a impl m l s ms = some r ∧ Guarantee e.denote l s ms r := by
  cases impl with
  | nfa =>
    rw [← a.sameLanguage]
    exact automaton_contract a.sides m l s ms
  | derivative => exact ⟨_,rfl,(reorient (expr_language e m s)).mpr (derivative_ok ..)⟩
  | antimirov => exact ⟨_,rfl,(reorient (expr_language e m s)).mpr (partials_ok ..)⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustAstAdapter (Expr)
open RustPublicCoherentBinary (CoherentInput)
open RustPublicMembership (Implementation)

theorem dispatch_cap {g : Nfa} {e : Expr} {a : CoherentInput e g} {impl : Implementation}
    {m : Mode} {l : Limits} {s : String} {ms : Nat} {r : RawResult}
    (h : dispatch a impl m l s ms = some r) (pos : 0 < l.maxStates) :
    r.visited ≤ l.maxStates := by
  cases impl with
  | nfa => exact automaton_cap h pos
  | derivative | antimirov =>
    simp only [dispatch,Option.some.injEq] at h
    subst r
    rw [(preserved ..).2.2.1]
    exact (residual_bounds ..).2 pos

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustAstAdapter (Expr)
open RustPublicCoherentBinary (CoherentInput)
open RustPublicMembership (Implementation orientedResidualMatch residualMatch)
open RustPublicParsedMatch (sourceWord)

theorem refines {g : Nfa} {e : Expr} {a : CoherentInput e g} {impl : Implementation}
    {m : Mode} {l : Limits} {s : String} {ms : Nat} {r : RawResult}
    (h : dispatch a impl m l s ms = some r) (res : impl ≠ .nfa) :
    abstractResult s r.code = orientedResidualMatch impl m l e (sourceWord s) := by
  cases impl with
  | nfa => contradiction
  | derivative | antimirov =>
    simp only [dispatch,Option.some.injEq] at h
    subst r
    rw [(preserved ..).1]
    cases m with
    | forward | auto => exact project_stop s _
    | reversed =>
      rw [← project_flip]
      simp only [orientedResidualMatch,residualMatch,← flip_word]
      exact congrArg RustOrientation.mapReversed (project_stop (flipText s) _)

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustAstAdapter (Expr)
open RustPublicCoherentBinary (CoherentInput)
open RustPublicMembership (Implementation)

theorem auto_run {g : Nfa} {e : Expr} (a : CoherentInput e g) (impl : Implementation)
    (l : Limits) (s : String) (ms : Nat) :
    dispatch a impl .auto l s ms = dispatch a impl .forward l s ms := by
  cases impl <;> rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustAstAdapter (Expr)
open RustPublicCoherentBinary (CoherentInput)
open RustPublicParsedMatch (sourceWord)

def replay {g : Nfa} {e : Expr} (a : CoherentInput e g) (s : String) :=
  RustNfaStep.«matches» g a.sides.forward.capacity (sourceWord s)

theorem replay_correct {g : Nfa} {e : Expr} (a : CoherentInput e g) (s : String) :
    ∃ v, replay a s = some v ∧ (v = true ↔ sourceWord s ∈ e.denote) := by
  rw [← a.sameLanguage]
  exact RustNfaStep.matches_correct a.sides.forward.wellFormed _ a.sides.forward.reserved _

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustAstAdapter (Expr)
open RustPublicCoherentBinary (CoherentInput)
open RustPublicMembership (Implementation)

theorem replay_agrees {g : Nfa} {e : Expr} {a : CoherentInput e g} {impl : Implementation}
    {m : Mode} {l : Limits} {s : String} {ms : Nat} {r : RawResult} {v : Bool}
    (h : dispatch a impl m l s ms = some r) (claimMade : claim r.code = some v) :
    replay a s = some v := by
  obtain ⟨_,k,b⟩ := dispatch_contract a impl m l s ms
  obtain rfl := Option.some.inj (h.symm.trans k)
  obtain ⟨w,p,q⟩ := replay_correct a s
  have same := q.trans (b.1.2 v claimMade).symm
  have eq : w = v := by cases w <;> cases v <;> simp_all
  rwa [← eq]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem unanimous {s : String} {L : Language Scalar} {r t : RawResult}
    (h : Correct L s r) (k : Correct L s t)
    (x : ∃ a, claim r.code = some a) (y : ∃ a, claim t.code = some a) :
    r.code = t.code ∧ r.witness = t.witness ∧ r.relation = t.relation := by
  obtain ⟨a,p⟩ := x
  obtain ⟨b,q⟩ := y
  obtain rfl := consistent h k p q
  have eq : r.code = t.code := by
    cases a
    · exact ((claim_cases _).2.1.mp p).trans ((claim_cases _).2.1.mp q).symm
    · exact ((claim_cases _).1.mp p).trans ((claim_cases _).1.mp q).symm
  rw [h.1.2.2.1,k.1.2.2.1,h.1.2.2.2,k.1.2.2.2,eq]
  exact ⟨rfl,rfl,rfl⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustAstAdapter (Expr)
open RustPublicCoherentBinary (CoherentInput)
open RustPublicMembership (Implementation)

theorem cross_backend {g f : Nfa} {e : Expr} {a : CoherentInput e g} {b : CoherentInput e f}
    {i j : Implementation} {m n : Mode} {l k : Limits} {s : String} {u v : Nat}
    {r t : RawResult} (h : dispatch a i m l s u = some r) (p : dispatch b j n k s v = some t)
    (x : Enough l s) (y : Enough k s) :
    r.code = t.code ∧ r.witness = t.witness ∧ r.relation = t.relation := by
  obtain ⟨_,hr,ar⟩ := dispatch_contract a i m l s u
  obtain ⟨_,ht,at'⟩ := dispatch_contract b j n k s v
  obtain rfl := Option.some.inj (h.symm.trans hr)
  obtain rfl := Option.some.inj (p.symm.trans ht)
  exact unanimous ar.1 at'.1 (ar.2.2.2 x) (at'.2.2.2 y)

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def validateWith (p : Parameters) (s : String) (r : RawResult) (v : Nat)
    (test : Unit → Option Bool) (strict : Bool) : Option Record :=
  match claim r.code with
  | none => some (fromOutcome p s r)
  | some _ => test () |>.bind fun a =>
    if strict then strictCheck p s r a v else validate a v (fromOutcome p s r)

theorem no_replay {r : RawResult} (k : claim r.code = none) (p : Parameters)
    (s : String) (v : Nat) (test : Unit → Option Bool) (strict : Bool) :
    validateWith p s r v test strict = some (fromOutcome p s r) ∧
      (afterCheck p s r v).phases.validate = 0 := by
  exact ⟨by simp [validateWith,k],(skipped p s r true v k).2⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem guarded_iff {r : RawResult} {a : Bool} (k : claim r.code = some a)
    (p : Parameters) (s : String) (v : Nat) (test : Unit → Option Bool) (strict : Bool) (x : Record) :
    validateWith p s r v test strict = some x ↔
      test () = some a ∧ (strict = true → Faithful s r) ∧ afterCheck p s r v = x := by
  cases ht : test () with
  | none => simp [validateWith,k,ht]
  | some b =>
    have eq : agrees r.code b ↔ b = a := by simp [agrees,k]
    cases strict <;> simp [validateWith,k,ht,strict_iff,validate_iff,eq]
    tauto

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem strict_same {r : RawResult} {s : String} (h : Forward s r)
    (p : Parameters) (v : Nat) (test : Unit → Option Bool) (strict : Bool) :
    validateWith p s r v test strict = validateWith p s r v test false := by
  cases strict <;> simp [validateWith,strict_forward h]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustNfaArena (Nfa)
open RustAstAdapter (Expr)
open RustPublicCoherentBinary (CoherentInput)
open RustPublicMembership (Implementation)

theorem validate_dispatch {g : Nfa} {e : Expr} {a : CoherentInput e g} {impl : Implementation}
    {m : Mode} {l : Limits} {s : String} {ms : Nat} {r : RawResult}
    (h : dispatch a impl m l s ms = some r) (p : Parameters) (v : Nat) (strict : Bool) :
    validateWith p s r v (fun _ => replay a s) strict = some (afterCheck p s r v) := by
  cases k : claim r.code with
  | none =>
    rw [(no_replay k ..).1]
    simp [afterCheck,k]
  | some b =>
    obtain ⟨_,x,y⟩ := dispatch_contract a impl m l s ms
    obtain rfl := Option.some.inj (h.symm.trans x)
    exact (guarded_iff k ..).mpr ⟨replay_agrees h k,fun _ => forward_faithful y.1.1,rfl⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem witness_exact {s : String} {r : RawResult} (h : Forward s r)
    (p : Parameters) (v : Nat) :
    let x := afterCheck p s r v
    x.witness = (if x.verdict = .yes then some ⟨s,"in_language",s.length⟩ else none) ∧
    x.input = (if x.verdict = .no then some s else none) := by
  dsimp only
  obtain ⟨w,i,k⟩ := kept p s r v
  simp only [w,i,k,(classifies _).1,(classifies _).2.1,chosen,h.2.2.1]
  split <;> simp [witness_spec]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

def reportedSelection {α : Type} (m : Mode) (reached : Bool) (prior : Option α) :=
  if reached then nextSelection m true prior else none

theorem hidden {α : Type} (prior : Option α) (reached : Bool) :
    reportedSelection .auto reached prior = none ∧
    (nextSelection .auto reached prior ≠ none ↔ reached = false ∧ prior ≠ none) := by
  cases reached <;> simp [reportedSelection,nextSelection]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

theorem lower_expected (c : MirLocals.Context) (r : RustNfaMatch.Report) :
    lower (MirLoop.expected c r) = nfaRaw c.subject (c.nanos r.polls / 1000000) r := by
  have h := forward_expected c r
  rw [← ((canonical_form ..).mp h).2]
  have codes : resultCode r.stop = nfaCode r.stop := by
    cases r.stop with
    | decided a => cases a <;> rfl
    | _ => rfl
  exact congrArg (fun k => emit c.subject k r.position.seen.card r.transitions
    (c.nanos r.polls / 1000000)) codes

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchCLI MatchJSON

def limits (q : Request) (clock : Nat → Nat) : Limits := ⟨q.cap,q.deadline,clock⟩

def parameters (q : Request) (g : RustNfaArena.Nfa) (t : Measured) : Parameters :=
  ⟨settings q.policy q.cap q.deadline,g.states.length,t.parsingMs,t.buildMs⟩

theorem sufficient (q : Request) (clock : Nat → Nat) (m : Mode) :
    Enough (limits q clock) (send m q.subject) ↔
      q.subject.length + 1 ≤ q.cap ∧ ∀ i < q.subject.length, clock i < q.deadline :=
  enough_send m q.subject _

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchCLI MatchJSON
open RustNfaArena (Nfa)
open RustAstAdapter (Expr)
open RustPublicCoherentBinary (CoherentInput)

structure Observation where
  labels : String × String × String
  data : Record

def observe {g : Nfa} {e : Expr} (a : CoherentInput e g) (b : RegexConfig.Backend)
    (m : Mode) (q : Request) (clock : Nat → Nat) (ms : Nat) (t : Measured) (strict : Bool) :=
  (dispatch a (worker b) m (limits q clock) q.subject ms).bind fun r =>
    (validateWith (parameters q g t) q.subject r t.validationMs (fun _ => replay a q.subject)
      strict).map (Observation.mk (metadata b m))

def observed (b : RegexConfig.Backend) (m : Mode) (q : Request) (g : Nfa)
    (t : Measured) (r : RawResult) : Observation :=
  ⟨metadata b m,afterCheck (parameters q g t) q.subject r t.validationMs⟩

theorem observe_exact {g : Nfa} {e : Expr} {a : CoherentInput e g} {b : RegexConfig.Backend}
    {m : Mode} {q : Request} {clock : Nat → Nat} {ms : Nat} {r : RawResult}
    (h : dispatch a (worker b) m (limits q clock) q.subject ms = some r)
    (t : Measured) (strict : Bool) :
    observe a b m q clock ms t strict = some (observed b m q g t r) := by
  rw [observe,h,Option.bind_some,validate_dispatch h]
  rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchCLI MatchJSON
open RustNfaArena (Nfa)
open RustAstAdapter (Expr)
open RustPublicCoherentBinary (CoherentInput)

theorem observe_total {g : Nfa} {e : Expr} (a : CoherentInput e g) (b : RegexConfig.Backend)
    (m : Mode) (q : Request) (clock : Nat → Nat) (ms : Nat) (t : Measured) :
    ∃ r, dispatch a (worker b) m (limits q clock) q.subject ms = some r ∧
      Guarantee e.denote (limits q clock) q.subject ms r ∧
      (0 < q.cap → r.visited ≤ q.cap) ∧
      ∀ strict, observe a b m q clock ms t strict = some (observed b m q g t r) := by
  obtain ⟨r,h,k⟩ := dispatch_contract a (worker b) m (limits q clock) q.subject ms
  exact ⟨r,h,k,dispatch_cap h,observe_exact h t⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustPublicParsedMatch (sourceWord)

theorem verdict_sound {L : Language Scalar} {s : String} {r : RawResult}
    (h : Correct L s r) (p : Parameters) (v : Nat) :
    let x := afterCheck p s r v
    (x.verdict = .yes → sourceWord s ∈ L) ∧ (x.verdict = .no → sourceWord s ∉ L) ∧
    (x.verdict = .unknown ↔ r.code = .limit ∨ r.code = .timeout) := by
  dsimp only
  have k := (polarities ..).mp h
  rw [(kept ..).2.2,(classifies _).1,(classifies _).2.1,(classifies _).2.2.1,
    (claim_cases _).2.2]
  exact ⟨k.2.1,k.2.2,by simp [h.1.1]⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open RustPublicParsedMatch (sourceWord)

theorem verdict_complete {L : Language Scalar} {s : String} {r : RawResult}
    {ms : Nat} {l : Limits} (h : Guarantee L l s ms r) (ok : Enough l s)
    (p : Parameters) (v : Nat) :
    let x := afterCheck p s r v
    (x.verdict = .yes ↔ sourceWord s ∈ L) ∧ (x.verdict = .no ↔ sourceWord s ∉ L) := by
  obtain ⟨a,k⟩ := h.2.2.2 ok
  dsimp only
  rw [(kept ..).2.2,(classifies _).1,(classifies _).2.1,← (claim_cases _).1,
    ← (claim_cases _).2.1,k,← h.1.2 a k]
  cases a <;> simp

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchJSON MatchCLI

theorem publishes {s : String} {r : RawResult} (h : Forward s r)
    (p : Parameters) (v u : Nat) (g f : Bool) (ci : CI) :
    ∃ d, asDecision s r.code = some d ∧
      publishRecord g f ci u (afterCheck p s r v) =
        MatchLines.runLines g f ci (.result (.normal (normalized p r v u d))) := by
  obtain ⟨d,k⟩ := Option.isSome_iff_exists.mp ((decision_domain ..).mpr h.1)
  exact ⟨d,k,publish_eq p s r v u d k (forward_faithful h) g f ci⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchCLI MatchJSON
open RustNfaArena (Resources)
open RustParserAnchors (eraseAnchors)
open RustPublicDirectAstDispatch (prepare)

abbrev Result := Sum MatchCLI.Outcome Observation

def analyze (rs : Resources) (b : RegexConfig.Backend) (m : Mode)
    (q : Request) (clock : Nat → Nat) (ms : Nat) (t : Measured) (strict : Bool) : Option Result :=
  match ParserSites.parse q.policy q.pattern with
  | .error e => some (.inl (rejectedBy q t e.report))
  | .ok z => do
    let ⟨_,a⟩ ← RustPublicDirectAstDispatch.prepare rs (eraseAnchors z.expr)
    return .inr (← observe a b m q clock ms t strict)

theorem rejection {q : Request} {e} (h : ParserSites.parse q.policy q.pattern = .error e)
    (rs : Resources) (b : RegexConfig.Backend) (m : Mode)
    (clock : Nat → Nat) (ms : Nat) (t : Measured) (strict : Bool) :
    analyze rs b m q clock ms t strict = some (.inl (rejectedBy q t e.report)) := by
  rw [analyze,h]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchCLI MatchJSON
open RustNfaArena (Resources)
open RustParserAnchors (eraseAnchors)
open RustParserRecursive (Parsed)

theorem admitted {q : Request} {z : Parsed} (h : ParserSites.parse q.policy q.pattern = .ok z)
    (rs : Resources) (b : RegexConfig.Backend) (m : Mode)
    (clock : Nat → Nat) (ms : Nat) (t : Measured) (strict : Bool) :
    (∃ x, analyze rs b m q clock ms t strict = some (.inr x)) ↔
      ∃ g, RustNfaCompile.fromExpr rs (eraseAnchors z.expr) = some g ∧
        ∃ sides, RustPublicAutomata.checkSides rs g = some sides := by
  rw [← RustPublicDirectAstDispatch.prepare_exact]
  unfold analyze
  rw [h]
  cases p : RustPublicDirectAstDispatch.prepare rs (eraseAnchors z.expr) with
  | none => simp [p]
  | some pair =>
    obtain ⟨g,a⟩ := pair
    obtain ⟨_,_,_,_,out⟩ := observe_total a b m q clock ms t
    simp [p,out strict]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchCLI MatchJSON
open RustNfaArena (Resources)

theorem strict_analyze (rs : Resources) (b : RegexConfig.Backend) (m : Mode)
    (q : Request) (clock : Nat → Nat) (ms : Nat) (t : Measured) (strict : Bool) :
    analyze rs b m q clock ms t strict = analyze rs b m q clock ms t false := by
  unfold analyze
  cases ParserSites.parse q.policy q.pattern with
  | error => rfl
  | ok z =>
    cases p : RustPublicDirectAstDispatch.prepare rs (RustParserAnchors.eraseAnchors z.expr) with
    | none => simp [p]
    | some pair =>
      obtain ⟨g,a⟩ := pair
      obtain ⟨_,_,_,_,out⟩ := observe_total a b m q clock ms t
      simp [p,out strict,out false]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchCLI MatchJSON
open RustNfaArena (Resources)
open RustParserAnchors (eraseAnchors)
open RustParserRecursive (Parsed)

theorem analyzed {q : Request} {z : Parsed} (h : ParserSites.parse q.policy q.pattern = .ok z)
    {rs : Resources} {pair}
    (prep : RustPublicDirectAstDispatch.prepare rs (eraseAnchors z.expr) = some pair)
    (b : RegexConfig.Backend) (m : Mode) (clock : Nat → Nat) (ms : Nat) (t : Measured) :
    ∃ r, dispatch pair.2 (worker b) m (limits q clock) q.subject ms = some r ∧
      Guarantee z.expr.denote (limits q clock) q.subject ms r ∧
      (0 < q.cap → r.visited ≤ q.cap) ∧
      ∀ strict, analyze rs b m q clock ms t strict = some (.inr (observed b m q pair.1 t r)) := by
  obtain ⟨g,a⟩ := pair
  obtain ⟨r,d,k,v,o⟩ := observe_total a b m q clock ms t
  have parsed := (ParserSites.parse_ok ..).mp h
  have lang := (RustParserAnchors.checked_whole_contract _ _ _ parsed).2.2
  refine ⟨r,d,?_,v,fun strict => ?_⟩
  · rw [← lang]; exact k
  · simp [analyze,h,prep,o strict]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchCLI MatchJSON
open RustNfaArena (Resources)

theorem origin_labels {rs : Resources} {b : RegexConfig.Backend} {m : Mode}
    {q : Request} {clock : Nat → Nat} {ms : Nat} {t : Measured} {strict : Bool} {x : Observation}
    (h : analyze rs b m q clock ms t strict = some (.inr x)) :
    ∀ a n, x.labels = metadata a n ↔ b = a ∧ m = n := by
  cases parsed : ParserSites.parse q.policy q.pattern with
  | error e => rw [rejection parsed] at h; cases h
  | ok z =>
    cases prep : RustPublicDirectAstDispatch.prepare rs (RustParserAnchors.eraseAnchors z.expr) with
    | none => simp [analyze,parsed,prep] at h
    | some pair =>
      obtain ⟨_,_,_,_,out⟩ := analyzed parsed prep b m clock ms t
      rw [out strict] at h
      cases h
      exact fun a n => identified b a m n

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchCLI MatchJSON
open MatchConfig (Job Checked startup request policy)

def render (j : Job) (c : Checked) (t : Measured) (guardT : Bool) : Result → Option Process
  | .inl err => MatchLines.runLines guardT j.stats (policy c j.rule) err
  | .inr x => publishRecord guardT j.stats (policy c j.rule) t.renderingMs x.data

structure Run where
  backend : RegexConfig.Backend
  orientation : Mode
  clock : Nat → Nat
  ms : Nat
  t : Measured
  strict : Bool
  guardT : Bool

def result (j : Job) (c : Checked) (u : Run) :=
  analyze j.rs u.backend u.orientation (request j c) u.clock u.ms u.t u.strict

def execute (ext : RegexConfig.Error → String) (j : Job) (u : Run) : Option Process :=
  match startup ext j with
  | .error x => some x
  | .ok (c,bytes) =>
    ((result j c u).bind (render j c u.t u.guardT)).map (MatchConfig.attach bytes)

theorem early {ext : RegexConfig.Error → String} {j : Job} {x : Process}
    (h : MatchConfig.Early ext j x) (u : Run) : execute ext j u = some x := by
  rw [execute,(MatchConfig.startup_error ..).mpr h]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchConfig (Job startup)

theorem execute_strict (ext : RegexConfig.Error → String) (j : Job) (u : Run) (v : Bool) :
    execute ext j {u with strict := v} = execute ext j u := by
  unfold execute
  cases startup ext j with
  | error => rfl
  | ok pair =>
    obtain ⟨c,bytes⟩ := pair
    have same : result j c {u with strict := v} = result j c u :=
      (strict_analyze _ _ _ _ _ _ _ v).trans (strict_analyze _ _ _ _ _ _ _ u.strict).symm
    simp only [same]

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchConfig (Job Checked startup request)
open MatchCLI

theorem rejected_process {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (start : startup ext j = .ok (c,bytes)) {e}
    (h : ParserSites.parse (request j c).policy j.pattern = .error e) (u : Run) :
    execute ext j u =
      (MatchLines.runLines u.guardT j.stats (MatchConfig.policy c j.rule)
        (rejectedBy (request j c) u.t e.report)).map (MatchConfig.attach bytes) := by
  rw [execute,start]
  dsimp only
  have k := rejection (q := request j c) h j.rs u.backend u.orientation u.clock u.ms u.t u.strict
  rw [result,k]
  rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchCLI MatchJSON
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)

def Certified (q : Request) (z : Parsed) (u : Run) (x : Observation) :=
  x.labels = metadata u.backend u.orientation ∧
  (x.data.verdict = .yes → sourceWord q.subject ∈ z.expr.denote) ∧
  (x.data.verdict = .no → sourceWord q.subject ∉ z.expr.denote) ∧
  x.data.witness = (if x.data.verdict = .yes then
    some ⟨q.subject,"in_language",q.subject.length⟩ else none) ∧
  x.data.input = (if x.data.verdict = .no then some q.subject else none) ∧
  (Enough (limits q u.clock) q.subject →
    (x.data.verdict = .yes ↔ sourceWord q.subject ∈ z.expr.denote) ∧
    (x.data.verdict = .no ↔ sourceWord q.subject ∉ z.expr.denote))

theorem certify {q : Request} {z : Parsed} {u : Run} {r : RawResult}
    (h : Guarantee z.expr.denote (limits q u.clock) q.subject u.ms r)
    (g : RustNfaArena.Nfa) :
    Certified q z u (observed u.backend u.orientation q g u.t r) := by
  let p := parameters q g u.t
  obtain ⟨yes,no,_⟩ := verdict_sound h.1 p u.t.validationMs
  obtain ⟨w,i⟩ := witness_exact h.1.1 p u.t.validationMs
  exact ⟨rfl,yes,no,w,i,fun ok => verdict_complete h ok p u.t.validationMs⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchConfig (Job Checked request)
open RustParserRecursive (Parsed)

theorem result_certificate {j : Job} {c : Checked} {z : Parsed} {u : Run} {x : Observation}
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    (h : result j c u = some (.inr x)) : Certified (request j c) z u x := by
  let q := request j c
  have ok : ParserSites.parse q.policy q.pattern = .ok z := parsed
  cases prep : RustPublicDirectAstDispatch.prepare j.rs (RustParserAnchors.eraseAnchors z.expr) with
  | none =>
    unfold result at h
    simp [analyze,show ParserSites.parse (request j c).policy (request j c).pattern = .ok z from ok,
      prep] at h
  | some pair =>
    obtain ⟨r,_,guar,_,out⟩ := analyzed ok prep u.backend u.orientation u.clock u.ms u.t
    have eq := Option.some.inj ((out u.strict).symm.trans h)
    cases eq
    exact certify guar pair.1

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchConfig (Job Checked request startup)

theorem normal_process {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (start : startup ext j = .ok (c,bytes)) {u : Run}
    {g : RustNfaArena.Nfa} {r : RawResult} (h : Forward j.subject r)
    (out : result j c u = some (.inr (observed u.backend u.orientation (request j c) g u.t r))) :
    ∃ d, asDecision j.subject r.code = some d ∧
      execute ext j u =
        (MatchLines.runLines u.guardT j.stats (MatchConfig.policy c j.rule) (.result (.normal
          (normalized (parameters (request j c) g u.t) r u.t.validationMs u.t.renderingMs d)))).map
            (MatchConfig.attach bytes) := by
  obtain ⟨d,k,t⟩ := publishes h (parameters (request j c) g u.t) u.t.validationMs
    u.t.renderingMs u.guardT j.stats (MatchConfig.policy c j.rule)
  refine ⟨d,k,?_⟩
  rw [execute,start]
  dsimp only
  rw [out,← t]
  rfl

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchConfig (Job Checked request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)

theorem no_observation {j : Job} {c : Checked} {z : Parsed}
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) (u : Run) :
    result j c u = none ↔
      RustPublicDirectAstDispatch.prepare j.rs (eraseAnchors z.expr) = none := by
  have ok : ParserSites.parse (request j c).policy (request j c).pattern = .ok z := parsed
  cases prep : RustPublicDirectAstDispatch.prepare j.rs (eraseAnchors z.expr) with
  | none => simp [result,analyze,ok,prep]
  | some pair =>
    obtain ⟨_,_,_,_,out⟩ := analyzed ok prep u.backend u.orientation u.clock u.ms u.t
    rw [result,out u.strict]
    simp

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchConfig (Job Checked request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)

theorem observation_unique {j : Job} {c : Checked} {z : Parsed}
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) {pair}
    (prep : RustPublicDirectAstDispatch.prepare j.rs (eraseAnchors z.expr) = some pair)
    (u : Run) :
    let q := request j c
    ∃ r, (∀ r', dispatch pair.2 (worker u.backend) u.orientation (limits q u.clock)
      q.subject u.ms = some r' ↔ r' = r) ∧
      Guarantee z.expr.denote (limits q u.clock) q.subject u.ms r ∧ r.visited ≤ q.cap ∧
      result j c u = some (.inr (observed u.backend u.orientation q pair.1 u.t r)) := by
  have ok : ParserSites.parse (request j c).policy (request j c).pattern = .ok z := parsed
  obtain ⟨r,d,k,cap,out⟩ := analyzed ok prep u.backend u.orientation u.clock u.ms u.t
  exact ⟨r,fun _ => by rw [d,Option.some.injEq,eq_comm],k,cap c.property.2.1,out u.strict⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchConfig (Job Checked request startup)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)

def Delivered (ext : RegexConfig.Error → String) (j : Job) (c : Checked) (bytes : ByteArray)
    (u : Run) (z : Parsed) (g : RustNfaArena.Nfa) : Prop :=
  let q := request j c
  ∃ r, Guarantee z.expr.denote (limits q u.clock) q.subject u.ms r ∧ r.visited ≤ q.cap ∧
    result j c u = some (.inr (observed u.backend u.orientation q g u.t r)) ∧
    Certified q z u (observed u.backend u.orientation q g u.t r) ∧
    ∃ d, asDecision j.subject r.code = some d ∧
      execute ext j u =
        (MatchLines.runLines u.guardT j.stats (MatchConfig.policy c j.rule) (.result (.normal
          (normalized (parameters q g u.t) r u.t.validationMs u.t.renderingMs d)))).map
            (MatchConfig.attach bytes)

theorem deliver {ext : RegexConfig.Error → String} {j : Job} {c : Checked} {bytes : ByteArray}
    (start : startup ext j = .ok (c,bytes)) {z : Parsed}
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) {pair}
    (prep : RustPublicDirectAstDispatch.prepare j.rs (eraseAnchors z.expr) = some pair)
    (u : Run) : Delivered ext j c bytes u z pair.1 := by
  obtain ⟨r,_,h,cap,out⟩ := observation_unique parsed prep u
  exact ⟨r,h,cap,out,result_certificate parsed out,normal_process start h.1.1 out⟩

end RegexRel.MatchOrient

namespace RegexRel.MatchOrient

open MatchReport

open MatchConfig (Job Checked request startup)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)

theorem contract (ext : RegexConfig.Error → String) (j : Job) (u : Run) :
    (∀ strict, execute ext j {u with strict := strict} = execute ext j u) ∧
    (∀ x, MatchConfig.Early ext j x → execute ext j u = some x) ∧
    ∀ (c : Checked) bytes, startup ext j = .ok (c,bytes) →
      let q := request j c
      (∀ e, ParserSites.parse q.policy j.pattern = .error e →
        execute ext j u =
          (MatchLines.runLines u.guardT j.stats (MatchConfig.policy c j.rule)
            (MatchCLI.rejectedBy q u.t e.report)).map (MatchConfig.attach bytes)) ∧
      (∀ z : Parsed, ParserSites.parse q.policy j.pattern = .ok z →
        (result j c u = none ↔
          RustPublicDirectAstDispatch.prepare j.rs (eraseAnchors z.expr) = none) ∧
        (∀ pair, RustPublicDirectAstDispatch.prepare j.rs (eraseAnchors z.expr) = some pair →
          Delivered ext j c bytes u z pair.1) ∧
        ∀ x, result j c u = some (.inr x) →
          Certified q z u x ∧
          ∀ b m, x.labels = metadata b m ↔ u.backend = b ∧ u.orientation = m) := by
  refine ⟨execute_strict ext j u,fun _ h => early h u,?_⟩
  intro c bytes start
  refine ⟨fun _ h => rejected_process start h u,?_⟩
  intro z parsed
  refine ⟨no_observation parsed u,fun _ prep => deliver start parsed prep u,?_⟩
  intro x out
  exact ⟨result_certificate parsed out,origin_labels out⟩

end RegexRel.MatchOrient
