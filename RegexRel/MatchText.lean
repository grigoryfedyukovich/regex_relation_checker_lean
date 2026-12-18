module

public import RegexRel.MatchJSON
public import RegexRel.MatchCLI
public import RegexRel.ParserSites

@[expose] public section

namespace RegexRel.MatchText

open MatchJSON

def locate (p : Text) : Text → Option (Text × Text)
  | [] => none
  | c :: xs =>
    match locate p xs with
    | some (a,t) => some (c::a,t)
    | none => if (c::xs).take p.length = p then some ([],(c::xs).drop p.length) else none

theorem lift_hit {p x a t : Text} (h : locate p x = some (a,t)) (b : Text) :
    locate p (b ++ x) = some (b ++ a,t) := by
  induction b with
  | nil => exact h
  | cons c b ih => rw [List.cons_append,locate,ih]; rfl

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem reconstruct {p x a t : Text} (h : locate p x = some (a,t)) :
    x = a ++ (p ++ t) := by
  induction x generalizing a with
  | nil => contradiction
  | cons c xs ih =>
    rw [locate] at h
    cases e : locate p xs with
    | none =>
      rw [e] at h
      dsimp only at h
      split at h
      · rename_i eq
        cases h
        have iden := List.take_append_drop p.length (c::xs)
        rw [eq] at iden
        exact iden.symm
      · contradiction
    | some pair =>
      obtain ⟨b,y⟩ := pair
      rw [e] at h
      cases h
      exact congrArg (c :: ·) (ih e)

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem at_start (p t : Text) (ne : p ≠ []) :
    ∃ a u, locate p (p ++ t) = some (a,u) := by
  cases p with
  | nil => contradiction
  | cons c p =>
    rw [List.cons_append,locate]
    cases e : locate (c::p) (p ++ t) with
    | some z => exact ⟨c::z.1,z.2,rfl⟩
    | none =>
      have eq : ((c::p) ++ t).take (c::p).length = c::p := by simp
      rw [List.cons_append] at eq
      simp only [eq,↓reduceIte]
      exact ⟨_,_,rfl⟩

theorem anywhere (p b t : Text) (ne : p ≠ []) :
    ∃ a u, locate p (b ++ (p ++ t)) = some (a,u) := by
  obtain ⟨a,u,h⟩ := at_start p t ne
  exact ⟨_,_,lift_hit h b⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def Absent (p x : Text) := ∀ a t : Text, x ≠ a ++ (p ++ t)

theorem miss_iff {p x : Text} (ne : p ≠ []) :
    locate p x = none ↔ Absent p x := by
  constructor
  · rintro h a t rfl
    obtain ⟨_,_,e⟩ := anywhere p a t ne
    rw [h] at e
    contradiction
  · intro h
    cases e : locate p x with
    | none => rfl
    | some z => exact False.elim (h _ _ (reconstruct e))

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem maximal {p x a t : Text} (ne : p ≠ []) (h : locate p x = some (a,t))
    {b u : Text} (e : x = b ++ (p ++ u)) :
    b.length ≤ a.length ∧ b.utf8Encode.size ≤ a.utf8Encode.size := by
  subst x
  obtain ⟨c,v,k⟩ := at_start p u ne
  rw [lift_hit k b] at h
  cases h
  simp [List.utf8Encode_append]

theorem last_suffix {p x a t : Text} (ne : p ≠ []) (h : locate p x = some (a,t))
    {b u : Text} (e : x = b ++ (p ++ u)) : t.length ≤ u.length := by
  have m := (maximal ne h e).1
  have l := congrArg List.length ((reconstruct h).symm.trans e)
  simp only [List.length_append] at l
  omega

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem origin_unique {a b p t u : Text}
    (eq : a ++ (p ++ t) = b ++ (p ++ u)) (n : a.length = b.length) :
    a = b ∧ t = u := by
  have e := congrArg (List.take a.length) eq
  rw [List.take_left,n,List.take_left] at e
  subst b
  exact ⟨rfl,List.append_cancel_left (List.append_cancel_left eq)⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def Last (p x a t : Text) := x = a ++ (p ++ t) ∧
  ∀ b u : Text, x = b ++ (p ++ u) → b.length ≤ a.length

theorem locate_iff {p x a t : Text} (ne : p ≠ []) :
    locate p x = some (a,t) ↔ Last p x a t := by
  constructor
  · intro h
    exact ⟨reconstruct h,fun _ _ e => (maximal ne h e).1⟩
  · rintro ⟨rfl,h⟩
    obtain ⟨b,u,k⟩ := anywhere p a t ne
    have eq := reconstruct k
    obtain ⟨rfl,rfl⟩ := origin_unique eq (Nat.le_antisymm (maximal ne k rfl).1 (h b u eq))
    exact k

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def replaceLast (p r x : Text) :=
  match locate p x with
  | none => x
  | some (a,t) => a ++ (r ++ t)

theorem replace_iff {p r x y : Text} (ne : p ≠ []) :
    replaceLast p r x = y ↔ (Absent p x ∧ x = y) ∨
      ∃ a t, Last p x a t ∧ a ++ (r ++ t) = y := by
  simp only [← miss_iff ne,← locate_iff ne]
  unfold replaceLast
  cases locate p x with
  | none => simp
  | some z => obtain ⟨a,t⟩ := z; simp [and_assoc]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def ByteEdit (p r x y : Text) := ∃ a t : Text, x = a ++ (p ++ t) ∧
  (∀ b u : Text, x = b ++ (p ++ u) → b.utf8Encode.size ≤ a.utf8Encode.size) ∧
  splice x.utf8Encode a.utf8Encode.size p.utf8Encode.size r.utf8Encode = y.utf8Encode

theorem last_edit {p x a t : Text} (ne : p ≠ []) (h : locate p x = some (a,t))
    (r : Text) : ByteEdit p r x (replaceLast p r x) := by
  refine ⟨a,t,reconstruct h,fun _ _ e => (maximal ne h e).2,?_⟩
  rw [replaceLast,h]
  simp only [reconstruct h,List.utf8Encode_append,splice_eq]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem byte_balance {p r x y : Text} (h : ByteEdit p r x y) :
    y.utf8Encode.size + p.utf8Encode.size = x.utf8Encode.size + r.utf8Encode.size := by
  obtain ⟨a,t,rfl,_,e⟩ := h
  rw [← e]
  simp only [List.utf8Encode_append,splice_eq,ByteArray.size_append]
  omega

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem unchanged {p r x : Text} (ne : p ≠ []) (diff : r ≠ p) :
    replaceLast p r x = x ↔ Absent p x := by
  rw [replace_iff ne]
  constructor
  · rintro (h|⟨a,t,⟨rfl,_⟩,e⟩)
    · exact h.1
    · exact False.elim (diff (List.append_cancel_right (List.append_cancel_left e)))
  · exact fun h => Or.inl ⟨h,rfl⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem preserve_prefix {p x : Text} (ne : p ≠ []) (hit : ¬ Absent p x)
    (b r : Text) : replaceLast p r (b ++ x) = b ++ replaceLast p r x := by
  cases e : locate p x with
  | none => exact False.elim (hit ((miss_iff ne).mp e))
  | some z =>
    obtain ⟨a,t⟩ := z
    simp only [replaceLast,lift_hit e b,e,List.append_assoc]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem skip_prefix {p b : Text} (h : clear p b = true) (x : Text) :
    locate p (b ++ x) = (locate p x).map (fun (a,t) => (b ++ a,t)) := by
  induction b with
  | nil => rw [List.nil_append]; cases locate p x <;> rfl
  | cons c b ih =>
    obtain ⟨u,v⟩ := (clear_cons ..).mp h
    have m := no_hit u x
    rw [List.cons_append] at m
    rw [List.cons_append,locate,ih v]
    cases locate p x with
    | none => simp [m]
    | some z => rfl

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem skip_replace {p b : Text} (h : clear p b = true) (r x : Text) :
    replaceLast p r (b ++ x) = b ++ replaceLast p r x := by
  unfold replaceLast
  rw [skip_prefix h]
  cases locate p x with
  | none => rfl
  | some z => simp [List.append_assoc]

theorem clear_absent {p x : Text} (ne : p ≠ []) (h : clear p x = true) : Absent p x := by
  have eq := skip_prefix h []
  rw [List.append_nil] at eq
  exact (miss_iff ne).mp eq

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem exclude_end {p x a t : Text} {c : Char} (ne : p ≠ []) (h : c ∉ p)
    (e : x ++ [c] = a ++ (p ++ t)) :
    ∃ u, t = u ++ [c] ∧ x = a ++ (p ++ u) := by
  have snoc (l : Text) : l = [] ∨ ∃ y d, l = y ++ [d] := by
    simpa only [List.concat_eq_append] using List.eq_nil_or_concat l
  rcases snoc t with rfl | ⟨u,d,rfl⟩
  · obtain ⟨b,d,rfl⟩ := (snoc p).resolve_left ne
    rw [List.append_nil,← List.append_assoc] at e
    have last := congrArg List.getLast? e
    simp at last
    subst d
    simp at h
  · rw [← List.append_assoc p,← List.append_assoc] at e
    have last := congrArg List.getLast? e
    simp at last
    subst d
    exact ⟨u,rfl,List.append_cancel_right e⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem locate_end {p : Text} {c : Char} (ne : p ≠ []) (h : c ∉ p) (x : Text) :
    locate p (x ++ [c]) = (locate p x).map (fun (a,t) => (a,t ++ [c])) := by
  cases k : locate p x with
  | none =>
    apply (miss_iff ne).mpr
    intro b t e
    obtain ⟨u,_,f⟩ := exclude_end ne h e
    exact (miss_iff ne).mp k _ _ f
  | some z =>
    obtain ⟨a,t⟩ := z
    apply (locate_iff ne).mpr
    constructor
    · simp only [reconstruct k,List.append_assoc]
    · intro b u eq
      obtain ⟨v,_,f⟩ := exclude_end ne h eq
      exact (maximal ne k f).1

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem replace_end {p : Text} {c : Char} (ne : p ≠ []) (h : c ∉ p) (r x : Text) :
    replaceLast p r (x ++ [c]) = replaceLast p r x ++ [c] := by
  unfold replaceLast
  rw [locate_end ne h]
  cases locate p x with
  | none => rfl
  | some z => simp [List.append_assoc]

theorem end_absent {p : Text} {c : Char} (ne : p ≠ []) (h : c ∉ p) (x : Text) :
    Absent p (x ++ [c]) ↔ Absent p x := by
  rw [← miss_iff ne,← miss_iff ne,locate_end ne h,Option.map_eq_none_iff]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def slot := lit "__REGEXREL_TIMING_LINE__"
theorem slot_ne : slot ≠ [] := by decide +kernel
theorem no_lf : '\n' ∉ slot := by decide +kernel
theorem no_quote : quote ∉ slot := by decide +kernel

theorem singleton_hit (p : Text) (ne : p ≠ []) : locate p p = some ([],[]) := by
  refine (locate_iff ne).mpr ⟨by simp,?_⟩
  intro b u e
  have n := congrArg List.length e
  simp only [List.length_append,List.length_nil] at n ⊢
  omega

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem stats_locate (b : Text) : locate slot (b ++ (slot ++ ['\n'])) = some (b,['\n']) := by
  have h := lift_hit (singleton_hit slot slot_ne) b
  rw [← List.append_assoc,locate_end slot_ne no_lf,h,List.append_nil]
  rfl

theorem stats_replace (b r : Text) :
    replaceLast slot r (b ++ (slot ++ ['\n'])) = b ++ (r ++ ['\n']) := by
  rw [replaceLast,stats_locate]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def timing (t : Phases) (r : Nat) :=
  lit "timing: parse=" ++ dec t.parse ++ lit " ms, build=" ++ dec t.build ++
  lit " ms, backend=" ++ dec t.backend ++ lit " ms, extract=" ++ dec t.extract ++
  lit " ms, validate=" ++ dec t.validate ++ lit " ms, render=" ++ dec r ++
  lit " ms, total=" ++ dec (sum t r) ++ lit " ms"

theorem timing_ne (t : Phases) (r : Nat) : timing t r ≠ slot := by
  intro eq
  have e := congrArg List.head? eq
  change some 't' = some '_' at e
  contradiction

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def finishText (t : Phases) (r : Nat) := replaceLast slot (timing t r)

theorem finish_iff (t : Phases) (r : Nat) (x : Text) :
    finishText t r x = x ↔ Absent slot x := unchanged slot_ne (timing_ne t r)

theorem finish_edit (t : Phases) (r : Nat) (x : Text) (h : ¬ Absent slot x) :
    ByteEdit slot (timing t r) x (finishText t r x) := by
  cases e : locate slot x with
  | none => exact False.elim (h ((miss_iff slot_ne).mp e))
  | some z => exact last_edit slot_ne e _

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem control_clear : ∀ n : Fin 32, clear slot (slash :: control n.val) = true := by
  decide +kernel

theorem atom_clear {c : Char} (h : c ≠ '_') : clear slot (atom c) = true := by
  unfold atom
  split
  · rename_i k
    exact control_clear ⟨_,k⟩
  · split
    · rename_i k
      rcases k with rfl | rfl <;> decide +kernel
    · apply (clear_cons ..).mpr
      exact ⟨show apart ('_' :: slot.tail) [c] = true by rw [apart,ite_eq_right (Ne.symm h)],rfl⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem escape_prefix {p x t : Text} (e : escape x = escape p ++ t) :
    ∃ u, x = p ++ u ∧ t = escape u := by
  induction p generalizing x with
  | nil => exact ⟨x,rfl,e.symm⟩
  | cons c p ih =>
    cases x with
    | nil =>
      have k := congrArg List.length e
      have l := (escaped_size (c::p)).1
      rw [List.length_append] at k
      change 0 = _ at k
      simp only [List.length_cons] at l
      omega
    | cons d x =>
      rw [escape_cons,escape_cons,List.append_assoc] at e
      obtain ⟨rfl,f⟩ := atom_unique e
      obtain ⟨u,rfl,rfl⟩ := ih f
      exact ⟨u,rfl,rfl⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem escape_slot : escape slot = slot := by decide +kernel

theorem slot_prefix {x : Text} :
    (escape x).take slot.length = slot ↔ x.take slot.length = slot := by
  constructor
  · intro h
    have e := List.take_append_drop slot.length (escape x)
    rw [h] at e
    obtain ⟨u,rfl,_⟩ := escape_prefix (p := slot) (x := x) (e.symm.trans
      (by rw [escape_slot]))
    simp
  · intro h
    have e := List.take_append_drop slot.length x
    rw [h] at e
    conv => lhs; arg 2; rw [← e]
    rw [escape_append,escape_slot,List.take_left]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem escape_miss {x : Text} (h : locate slot x = none) : locate slot (escape x) = none := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    rw [locate] at h
    cases k : locate slot x with
    | some z => rw [k] at h; cases h
    | none =>
      have rest := ih k
      rw [k] at h
      by_cases eq : c = '_'
      · subst c
        have no : ('_'::x).take slot.length ≠ slot := by
          intro bad
          simp [bad] at h
        have blocked := mt slot_prefix.mp no
        change ('_' :: escape x).take slot.length ≠ slot at blocked
        change locate slot ('_' :: escape x) = none
        rw [locate,rest]
        simp [blocked]
      · rw [escape_cons,skip_prefix (atom_clear eq),rest]
        rfl

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem escape_locate (x : Text) :
    locate slot (escape x) = (locate slot x).map (fun (a,t) => (escape a,escape t)) := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    cases h : locate slot x with
    | some z =>
      obtain ⟨a,t⟩ := z
      rw [h] at ih
      change locate slot (escape x) = some (escape a,escape t) at ih
      rw [escape_cons,lift_hit ih,locate,h]
      rfl
    | none =>
      cases e : locate slot (c::x) with
      | none => exact escape_miss e
      | some z =>
        obtain ⟨a,t⟩ := z
        have ha : a = [] := by
          rw [locate,h] at e
          dsimp only at e
          split at e <;> cases e
          rfl
        subst a
        have eq := reconstruct e
        rw [List.nil_append] at eq
        have whole := congrArg escape eq
        rw [escape_append,escape_slot] at whole
        rw [whole]
        apply (locate_iff slot_ne).mpr
        refine ⟨rfl,?_⟩
        intro b u hb
        cases b with
        | nil => exact Nat.le_refl _
        | cons d b =>
          have hc : c = '_' := (List.cons.inj eq).1
          subst c
          have hh := (List.cons.inj (whole.trans hb)).2
          exact False.elim ((miss_iff slot_ne).mp (escape_miss h) _ _ hh)

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem escape_replace (r x : Text) :
    replaceLast slot (escape r) (escape x) = escape (replaceLast slot r x) := by
  unfold replaceLast
  rw [escape_locate]
  cases locate slot x with
  | none => rfl
  | some z => simp [escape_append]

theorem escape_absent (x : Text) : Absent slot (escape x) ↔ Absent slot x := by
  rw [← miss_iff slot_ne,← miss_iff slot_ne,escape_locate,Option.map_eq_none_iff]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem plain_fixed {x : Text} (h : ∀ c ∈ x, plain c) : escape x = x := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    obtain ⟨n,q,s⟩ := h c List.mem_cons_self
    rw [escape_cons,ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    simp [atom,Nat.not_lt.mpr n,q,s]

theorem dec_fixed (n : Nat) : escape (dec n) = dec n := by
  apply plain_fixed
  intro c h
  have d := (digits n).2 c h
  simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] at d
  have low : '0'.toNat ≤ c.toNat := Char.le_def.mp d.1
  have high : c.toNat ≤ '9'.toNat := Char.le_def.mp d.2
  change 48 ≤ c.toNat at low
  change c.toNat ≤ 57 at high
  refine ⟨by omega,?_,?_⟩
  · rintro rfl
    exact absurd low (by decide)
  · rintro rfl
    exact absurd high (by decide)

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem timing_fixed (t : Phases) (r : Nat) : escape (timing t r) = timing t r := by
  simp only [timing,escape_append,dec_fixed]
  rfl

theorem finish_escape (t : Phases) (r : Nat) (x : Text) :
    finishText t r (escape x) = escape (finishText t r x) := by
  unfold finishText
  rw [← escape_replace,timing_fixed]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def display (t : Phases) (r : Nat) (s : String) := String.ofList (finishText t r s.toList)

theorem display_iff (t : Phases) (r : Nat) (s : String) :
    display t r s = s ↔ Absent slot s.toList := by
  rw [← finish_iff t r]
  exact ⟨fun h => by simpa [display] using congrArg String.toList h,
    fun h => by simp [display,h]⟩

theorem finish_quoted (t : Phases) (r : Nat) (s : String) :
    finishText t r (quoted s) = quoted (display t r s) := by
  change replaceLast slot _ ([quote] ++ (escape s.toList ++ [quote])) = _
  rw [skip_replace (show clear slot [quote] = true by decide +kernel),
    replace_end slot_ne no_quote]
  have eq := finish_escape t r s.toList
  unfold finishText at eq
  rw [eq]
  simp only [quoted,display,String.toList_ofList,finishText,List.cons_append,List.nil_append]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem timing_long (t : Phases) (r : Nat) : slot.length < (timing t r).length := by
  have n : slot.length = 24 := by decide
  have a : (lit "timing: parse=").length = 14 := by decide
  have b : (lit " ms, build=").length = 11 := by decide
  simp only [timing,List.length_append]
  omega

theorem longer {x : Text} (h : ¬ Absent slot x) (t : Phases) (r : Nat) :
    x.length < (finishText t r x).length := by
  have eq := (replace_iff (p := slot) (x := x) (r := timing t r) slot_ne).mp rfl
  obtain ⟨a,u,⟨e,_⟩,f⟩ := eq.resolve_left (fun k => h k.1)
  unfold finishText
  rw [← f,e]
  simpa only [List.length_append,Nat.add_lt_add_iff_left,Nat.add_lt_add_iff_right]
    using timing_long t r

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem trailing_slot (b r : Text) :
    replaceLast slot r (b ++ slot) = b ++ r := by
  have h := lift_hit (singleton_hit slot slot_ne) b
  rw [List.append_nil] at h
  simp only [replaceLast,h,List.append_nil]

theorem repeated_slot (a b : Text) (t : Phases) (r : Nat) :
    finishText t r (a ++ slot ++ b ++ slot) = a ++ slot ++ b ++ timing t r ∧
    ¬ Absent slot (finishText t r (a ++ slot ++ b ++ slot)) := by
  unfold finishText
  rw [trailing_slot]
  exact ⟨rfl,fun h => h a (b ++ timing t r) (by simp [List.append_assoc])⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def yesLead := lit "YES\nmatched input: "
def noLead := lit "NO\nreason: input does not belong to the language\ninput: "
def stopLead := lit "UNKNOWN\nreason: "
def rejectLead := lit "UNSUPPORTED\nreason: "

theorem leads : clear slot yesLead = true ∧ clear slot noLead = true ∧
    clear slot stopLead = true ∧ clear slot rejectLead = true := by decide +kernel

def lead : Status → Text
  | .yes => yesLead
  | .no => noLead
  | .unknown => stopLead
  | .unsupported => rejectLead

theorem lead_clear (v : Status) : clear slot (lead v) = true := by
  cases v
  · exact leads.1
  · exact leads.2.1
  · exact leads.2.2.1
  · exact leads.2.2.2

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def reason (limit : Bool) := if limit then lit "analysis reached the configured product-state limit"
  else lit "analysis reached the configured timeout"

theorem reasons (b c : Bool) (x y : Text) :
    reason b ++ ('\n'::x) = reason c ++ ('\n'::y) ↔ b = c ∧ x = y := by
  have d : apart (reason true) (reason false) = true := by decide +kernel
  cases b <;> cases c
  · simp
  · exact iff_of_false (Ne.symm (clash d _ _)) (by simp)
  · exact iff_of_false (clash d _ _) (by simp)
  · simp

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def issueTail (e : Issue) := lit "\ninput: regex\nlocation: bytes " ++ dec e.loc.start ++
  lit ".." ++ dec e.loc.stop ++ lit "\nhint: " ++ lit (hint e.tip)

theorem hint_clear (k : Tip) : clear slot (lit (hint k)) = true := by
  cases k <;> decide +kernel

theorem decimal_clear (n : Nat) : clear slot (dec n) = true := by
  have aux (x : Text) (ok : ∀ c ∈ x, c.isDigit = true) : clear slot x = true := by
    induction x with
    | nil => rfl
    | cons c x ih =>
      have ne : '_' ≠ c := by
        rintro rfl
        exact absurd (ok _ List.mem_cons_self) (by decide)
      apply (clear_cons ..).mpr
      exact ⟨show apart ('_' :: slot.tail) (c::x) = true by rw [apart,ite_eq_right ne],
        ih (fun d h => ok d (List.mem_cons_of_mem _ h))⟩
  exact aux _ (digits n).2

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem tail_clean (e : Issue) : clear slot (issueTail e) = true := by
  exact clear_append (clear_append (clear_append (clear_append (clear_append
    (show clear slot (lit "\ninput: regex\nlocation: bytes ") = true by decide +kernel)
    (decimal_clear e.loc.start)) (show clear slot (lit "..") = true by decide +kernel))
    (decimal_clear e.loc.stop)) (show clear slot (lit "\nhint: ") = true by decide +kernel))
    (hint_clear e.tip)

theorem tail_fixed (e : Issue) (t : Phases) (r : Nat) :
    finishText t r (issueTail e) = issueTail e :=
  (finish_iff ..).mpr (clear_absent slot_ne (tail_clean e))

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

structure Figures where
  counters : Counters
  cap : Nat
  timeout : Nat

def states (g : Figures) :=
  lit "states: left=" ++ dec g.counters.left ++ lit ", right=-, product=" ++
  dec g.counters.visited ++ lit " / " ++ dec g.cap ++ lit "; transitions=" ++
  dec g.counters.generated ++ lit "; timeout=" ++ dec g.timeout ++ lit " ms"

def firstCounts := pair (quantity (lit "states: left=") ',' (by decide) (lit " right=-, product="))
  (quantity [] ' ' (by decide) (lit "/ "))

theorem first_counts (l v : Nat) (rest : Text) :
    firstCounts.read (lit "states: left=" ++ dec l ++ lit ", right=-, product=" ++
      dec v ++ lit " / " ++ rest) = some ((l,v),rest) := by
  have k := firstCounts.inverse (l,v) rest
  simp only [firstCounts,pair,quantity,wrap,numeric,List.append_assoc,List.nil_append,
    List.cons_append] at k ⊢
  exact k

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def lastCounts := pair (quantity [] ';' (by decide) (lit " transitions="))
  (pair (quantity [] ';' (by decide) (lit " timeout="))
        (quantity [] ' ' (by decide) (lit "ms")))

theorem last_counts (k g d : Nat) (rest : Text) :
    lastCounts.read (dec k ++ lit "; transitions=" ++ dec g ++ lit "; timeout=" ++
      dec d ++ lit " ms" ++ rest) = some ((k,g,d),rest) := by
  have e := lastCounts.inverse (k,g,d) rest
  simp only [lastCounts,pair,quantity,wrap,numeric,List.append_assoc,List.nil_append,
    List.cons_append] at e ⊢
  exact e

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def stateForm : Form Figures :=
  via (pair firstCounts lastCounts)
    (fun g => ((g.counters.left,g.counters.visited),g.cap,g.counters.generated,g.timeout))
    (fun ((l,v),k,n,d) => ⟨⟨l,v,n⟩,k,d⟩) (by intro x; rfl)

theorem states_eq (g : Figures) : stateForm.emit g = states g := by
  simp only [stateForm,via,firstCounts,lastCounts,pair,quantity,wrap,numeric,states,
    List.append_assoc,List.nil_append,List.cons_append]
  rfl

theorem states_inverse (g : Figures) (rest : Text) :
    stateForm.read (states g ++ rest) = some (g,rest) := by
  rw [← states_eq,stateForm.inverse]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem states_unique {g h : Figures} {a b : Text}
    (e : states g ++ a = states h ++ b) : g = h ∧ a = b := by
  rw [← states_eq,← states_eq] at e
  exact split_form stateForm e

theorem states_full (g : Figures) (s : Text) :
    parse stateForm s = some g ↔ s = states g := by rw [parse_iff,states_eq]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def phaseFields := pair (quantity (lit "timing: parse=") ' ' (by decide) (lit "ms, build="))
  (pair (quantity [] ' ' (by decide) (lit "ms, backend="))
   (pair (quantity [] ' ' (by decide) (lit "ms, extract="))
    (pair (quantity [] ' ' (by decide) (lit "ms, validate="))
     (pair (quantity [] ' ' (by decide) (lit "ms, render="))
           (quantity [] ' ' (by decide) (lit "ms, total="))))))

def measurements : Form (Phases × Nat) :=
  via phaseFields
    (fun (p,r) => (p.parse,p.build,p.backend,p.extract,p.validate,r))
    (fun (a,b,c,d,e,r) => (⟨a,b,c,d,e⟩,r)) (by intro x; rfl)

theorem measurement_read (p : Phases) (r : Nat) (rest : Text) :
    measurements.read (lit "timing: parse=" ++ dec p.parse ++ lit " ms, build=" ++ dec p.build ++
      lit " ms, backend=" ++ dec p.backend ++ lit " ms, extract=" ++ dec p.extract ++
      lit " ms, validate=" ++ dec p.validate ++ lit " ms, render=" ++ dec r ++
      lit " ms, total=" ++ rest) = some ((p,r),rest) := by
  have h := measurements.inverse (p,r) rest
  simp only [measurements,via,phaseFields,pair,quantity,wrap,numeric,List.append_assoc,
    List.nil_append,List.cons_append] at h ⊢
  exact h

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def timeForm := wrap [] measurements (fun (p,r) => dec (sum p r) ++ lit " ms")

theorem timing_eq (p : Phases) (r : Nat) : timeForm.emit (p,r) = timing p r := by
  simp only [timeForm,measurements,via,phaseFields,pair,quantity,wrap,numeric,timing,
    List.append_assoc,List.nil_append,List.cons_append]
  rfl

theorem timing_full (p : Phases) (r : Nat) (s : Text) :
    parse timeForm s = some (p,r) ↔ s = timing p r := by rw [parse_iff,timing_eq]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def declared (p : Phases) (r n : Nat) := measurements.emit (p,r) ++ (dec n ++ lit " ms")

theorem declared_exact (p q : Phases) (r s n : Nat) :
    parse timeForm (declared p r n) = some (q,s) ↔ p = q ∧ r = s ∧ n = sum p r := by
  rw [parse_iff]
  change measurements.emit (p,r) ++ (dec n ++ lit " ms") =
    measurements.emit (q,s) ++ (dec (sum q s) ++ lit " ms") ↔ _
  constructor
  · intro h
    obtain ⟨e,d⟩ := split_form measurements h
    cases e
    have v := List.append_cancel_right d
    exact ⟨rfl,rfl,unique_form commaNat (by change dec n ++ [','] = _; rw [v]; rfl)⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

abbrev Metrics := Figures × Phases × Nat
def blockForm := pair (wrap [] stateForm (fun _ => ['\n'])) (wrap [] timeForm (fun _ => ['\n']))
def block (m : Metrics) := states m.1 ++ ('\n' :: (timing m.2.1 m.2.2 ++ ['\n']))

theorem block_spec (m : Metrics) : blockForm.emit m = block m := by
  change (stateForm.emit m.1 ++ ['\n']) ++ (timeForm.emit (m.2.1,m.2.2) ++ ['\n']) = _
  rw [states_eq,timing_eq,List.append_assoc]
  rfl

theorem block_read (m : Metrics) (x : Text) :
    parse blockForm x = some m ↔ x = block m := by rw [parse_iff,block_spec]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def Line (xs : Text) := '\n' ∉ xs

theorem line_join {x y : Text} : Line (x ++ y) ↔ Line x ∧ Line y := by
  simp [Line,not_or]

theorem dec_line (n : Nat) : Line (dec n) := by
  intro h
  exact absurd ((digits n).2 _ h) (by decide)

theorem state_line (g : Figures) : Line (states g) := by
  simp only [states,line_join,dec_line,and_true]
  unfold Line
  decide +kernel

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem time_line (p : Phases) (r : Nat) : Line (timing p r) := by
  simp only [timing,line_join,dec_line,and_true]
  unfold Line
  decide +kernel

theorem line_count (m : Metrics) : (block m).count '\n' = 2 := by
  have a : (states m.1).count '\n' = 0 := List.count_eq_zero_of_not_mem (state_line _)
  have b : (timing m.2.1 m.2.2).count '\n' = 0 := List.count_eq_zero_of_not_mem (time_line _ _)
  simp [block,List.count_append,a,b]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem split_line {x y a b : Text} (hx : Line x) (hy : Line y)
    (h : x ++ ('\n'::a) = y ++ ('\n'::b)) : x = y ∧ a = b := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons d y =>
      have e : '\n' = d := (List.cons.inj h).1
      subst d
      exact False.elim (hy List.mem_cons_self)
  | cons c x ih =>
    cases y with
    | nil =>
      have e : c = '\n' := (List.cons.inj h).1
      subst c
      exact False.elim (hx List.mem_cons_self)
    | cons d y =>
      obtain ⟨rfl,e⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := ih (fun k => hx (List.mem_cons_of_mem _ k))
        (fun k => hy (List.mem_cons_of_mem _ k)) e
      exact ⟨rfl,rfl⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem split_last {x y a b : Text} (hx : Line x) (hy : Line y)
    (h : a ++ ('\n'::x) = b ++ ('\n'::y)) : a = b ∧ x = y := by
  have e := congrArg List.reverse h
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,
    List.nil_append] at e
  have u : Line x.reverse := by simpa [Line] using hx
  have v : Line y.reverse := by simpa [Line] using hy
  obtain ⟨p,q⟩ := split_line u v e
  exact ⟨List.reverse_inj.mp q,List.reverse_inj.mp p⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

def withStats (x : Text) (m : Metrics) := x ++ ('\n'::block m)
theorem footer_inj {x y : Text} {m n : Metrics} (h : withStats x m = withStats y n) :
    x = y ∧ m = n := by
  have fmt (a : Text) (z : Metrics) : withStats a z =
      ((a ++ ('\n'::states z.1)) ++ ('\n'::timing z.2.1 z.2.2)) ++ ['\n'] := by
    simp [withStats,block,List.append_assoc]
  rw [fmt,fmt] at h
  obtain ⟨p,_⟩ := split_last (time_line _ _) (time_line _ _) (List.append_cancel_right h)
  have eq := (split_last (state_line _) (state_line _) p).1
  subst y
  have u := List.append_cancel_left (show withStats x m = withStats x n by rw [fmt,fmt,h])
  obtain ⟨v,w⟩ := List.cons.inj u
  exact ⟨rfl,unique_form blockForm (by rw [block_spec,block_spec,w])⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def metrics : Reply → Metrics
  | .normal x => (⟨x.pre.counters,x.pre.settings.cap,x.pre.settings.timeout⟩,
      x.pre.phases,x.renderingMs)
  | .declined e => (⟨zeros,e.config.cap,e.config.timeout⟩,early e.parsingMs,e.renderingMs)

theorem elapsed_metrics (v : Reply) :
    sum (metrics v).2.1 (metrics v).2.2 = elapsed (.result v) := by
  cases v with
  | normal => rfl
  | declined => simp [metrics,early,sum,elapsed]

theorem time_bound (v : Reply) :
    FitsTime (.result v) ↔ Fits128 (metrics v).2.1 (metrics v).2.2 := by
  rw [Fits128,elapsed_metrics,FitsTime]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def verbose (stats : Bool) (v : Reply) := stats || status v == .unknown

theorem forced (stats : Bool) (v : Reply) :
    verbose stats v = true ↔ stats = true ∨
    ∃ x b, v = .normal x ∧ x.pre.d = .unknown b := by
  simp only [verbose,Bool.or_eq_true,beq_iff_eq]
  apply or_congr_right
  cases v with
  | declined e => simp [status]
  | normal x =>
    simp only [status,Reply.normal.injEq]
    constructor
    · cases e : x.pre.d with
      | yes | no => intro h; contradiction
      | unknown b => exact fun _ => ⟨x,b,rfl,e⟩
    · rintro ⟨_,_,rfl,h⟩
      rw [h]; rfl

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def detail : Decision → Text
  | .yes s => quoted s
  | .no s => lit s
  | .unknown b => reason b

def payload : Reply → Text
  | .normal x => detail x.pre.d
  | .declined e => lit e.issue.message ++ issueTail e.issue

def body (v : Reply) := lead (status v) ++ payload v

theorem body_same_status {v w : Reply} (h : status v = status w) :
    body v = body w ↔ payload v = payload w := by
  rw [body,body,h,List.append_cancel_left_eq]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def beforeTiming (stats : Bool) (v : Reply) :=
  let m := metrics v
  if verbose stats v then
    (body v ++ ('\n' :: (states m.1 ++ ['\n']))) ++ (slot ++ ['\n'])
  else body v ++ ['\n']

def render (stats : Bool) (v : Reply) :=
  finishText (metrics v).2.1 (metrics v).2.2 (beforeTiming stats v)

theorem verbose_output {stats : Bool} {v : Reply} (h : verbose stats v = true) :
    render stats v = withStats (body v) (metrics v) := by
  simp only [render,beforeTiming,h,↓reduceIte,finishText,stats_replace]
  simp only [withStats,block,List.append_assoc,List.cons_append,List.nil_append]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def shown (v : Reply) := finishText (metrics v).2.1 (metrics v).2.2 (payload v)

theorem compact_output {stats : Bool} {v : Reply} (h : verbose stats v = false) :
    render stats v = lead (status v) ++ (shown v ++ ['\n']) := by
  simp only [render,beforeTiming,h,Bool.false_eq_true,↓reduceIte,body,shown,finishText,
    replace_end slot_ne no_lf,skip_replace (lead_clear _)]
  rw [List.append_assoc]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def remainder (stats : Bool) (v : Reply) :=
  if verbose stats v then withStats (payload v) (metrics v) else shown v ++ ['\n']

theorem layout_text (stats : Bool) (v : Reply) :
    render stats v = lead (status v) ++ remainder stats v := by
  cases h : verbose stats v with
  | false => rw [compact_output h,remainder,h]; rfl
  | true =>
    rw [verbose_output h,remainder,h]
    simp only [↓reduceIte,withStats,body,List.append_assoc]

theorem render_lf (stats : Bool) (v : Reply) : (render stats v).getLast? = some '\n' := by
  cases h : verbose stats v with
  | false => rw [compact_output h]; simp
  | true =>
    have e : render stats v = ((body v ++ ('\n' :: states (metrics v).1)) ++
        ('\n' :: timing (metrics v).2.1 (metrics v).2.2)) ++ ['\n'] := by
      rw [verbose_output h]
      simp [withStats,block,List.append_assoc]
    rw [e,List.getLast?_append]
    rfl

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def classify : Text → Option Status
  | 'Y'::xs => (cut yesLead.tail xs).map fun _ => .yes
  | 'N'::xs => (cut noLead.tail xs).map fun _ => .no
  | 'U'::'N'::'K'::xs => (cut (stopLead.drop 3) xs).map fun _ => .unknown
  | 'U'::'N'::'S'::xs => (cut (rejectLead.drop 3) xs).map fun _ => .unsupported
  | _ => none

theorem classify_lead (s : Status) (t : Text) : classify (lead s ++ t) = some s := by
  cases s with
  | yes =>
    change (cut yesLead.tail (yesLead.tail ++ t)).map (fun _ => Status.yes) = some .yes
    rw [cut_emit]; rfl
  | no =>
    change (cut noLead.tail (noLead.tail ++ t)).map (fun _ => Status.no) = some .no
    rw [cut_emit]; rfl
  | unknown =>
    change (cut (stopLead.drop 3) (stopLead.drop 3 ++ t)).map (fun _ => Status.unknown) = some .unknown
    rw [cut_emit]; rfl
  | unsupported =>
    change (cut (rejectLead.drop 3) (rejectLead.drop 3 ++ t)).map (fun _ => Status.unsupported) = some .unsupported
    rw [cut_emit]; rfl

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem classify_render (f : Bool) (v : Reply) : classify (render f v) = some (status v) := by
  rw [layout_text,classify_lead]

theorem status_congr {f g : Bool} {v w : Reply} (h : render f v = render g w) :
    status v = status w := by
  have eq := congrArg classify h
  rw [classify_render,classify_render] at eq
  exact Option.some.inj eq

theorem render_eq (f g : Bool) (v w : Reply) :
    render f v = render g w ↔ status v = status w ∧ remainder f v = remainder g w := by
  constructor
  · intro h
    have e := status_congr h
    rw [layout_text,layout_text,e] at h
    exact ⟨e,List.append_cancel_left h⟩
  · rintro ⟨e,r⟩
    rw [layout_text,layout_text,e,r]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem verbose_eq {f g : Bool} {v w : Reply} (a : verbose f v = true)
    (b : verbose g w = true) :
    render f v = render g w ↔ body v = body w ∧ metrics v = metrics w := by
  rw [verbose_output a,verbose_output b]
  exact ⟨footer_inj,fun ⟨u,k⟩ => by rw [u,k]⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem detail_inj {a b : Decision} (e : statusOf a = statusOf b) (h : detail a = detail b) :
    a = b := by
  cases a <;> cases b <;> try contradiction
  · exact congrArg Decision.yes (quoted_injective h)
  · apply congrArg Decision.no
    simpa [lit,detail] using congrArg String.ofList h
  · rename_i u v
    change reason u = reason v at h
    exact congrArg Decision.unknown ((reasons u v [] []).mp (by rw [h])).1

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem normal_eq (x y : Document) :
    render true (.normal x) = render true (.normal y) ↔
    x.pre.d = y.pre.d ∧ metrics (.normal x) = metrics (.normal y) := by
  have iff := verbose_eq (f := true) (g := true) (v := .normal x) (w := .normal y) rfl rfl
  constructor
  · intro h
    have s := status_congr h
    obtain ⟨b,m⟩ := iff.mp h
    exact ⟨detail_inj s ((body_same_status s).mp b),m⟩
  · rintro ⟨d,m⟩
    exact iff.mpr ⟨by simp only [body,status,payload,d],m⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem compact_eq {v w : Reply} (a : verbose false v = false)
    (b : verbose false w = false) :
    render false v = render false w ↔ status v = status w ∧ shown v = shown w := by
  rw [render_eq,remainder,remainder,a,b]
  simp

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem yes_text (x : Document) (s : String) (d : x.pre.d = .yes s) :
    render false (.normal x) = yesLead ++
      (quoted (display x.pre.phases x.renderingMs s) ++ ['\n']) := by
  have a : verbose false (.normal x) = false := by rw [verbose,status,d]; rfl
  rw [compact_output a,shown,payload,status,d,detail,finish_quoted]
  rfl

theorem yes_faithful (x : Document) (s : String) (d : x.pre.d = .yes s) :
    render false (.normal x) = yesLead ++ (quoted s ++ ['\n']) ↔ Absent slot s.toList := by
  rw [yes_text x s d,List.append_cancel_left_eq,List.append_cancel_right_eq,
    ← display_iff x.pre.phases x.renderingMs]
  exact ⟨quoted_injective,congrArg quoted⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem no_text (x : Document) (s : String) (d : x.pre.d = .no s) :
    render false (.normal x) = noLead ++
      (lit (display x.pre.phases x.renderingMs s) ++ ['\n']) := by
  have a : verbose false (.normal x) = false := by rw [verbose,status,d]; rfl
  rw [compact_output a,shown,payload,status,d,detail,lit,display]
  simp only [lit,String.toList_ofList]
  rfl

theorem no_faithful (x : Document) (s : String) (d : x.pre.d = .no s) :
    render false (.normal x) = noLead ++ (lit s ++ ['\n']) ↔ Absent slot s.toList := by
  rw [no_text x s d,List.append_cancel_left_eq,List.append_cancel_right_eq]
  simp only [lit,display,String.toList_ofList,finish_iff]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem stopped (f : Bool) (x : Document) (b : Bool) (d : x.pre.d = .unknown b) :
    render f (.normal x) = withStats (stopLead ++ reason b) (metrics (.normal x)) := by
  have a : verbose f (.normal x) = true := (forced ..).mpr (.inr ⟨x,b,rfl,d⟩)
  rw [verbose_output a,body,status,payload,d]
  rfl

theorem stop_flag (x : Document) (b : Bool) (d : x.pre.d = .unknown b) :
    render true (.normal x) = render false (.normal x) := by
  rw [stopped true x b d,stopped false x b d]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem issue_compact (e : Unsupported) :
    render false (.declined e) = rejectLead ++
      (finishText (early e.parsingMs) e.renderingMs (lit e.issue.message ++ issueTail e.issue)
        ++ ['\n']) := compact_output (v := .declined e) rfl

theorem issue_unchanged (e : Unsupported) :
    render false (.declined e) = body (.declined e) ++ ['\n'] ↔
    Absent slot (lit e.issue.message ++ issueTail e.issue) := by
  rw [issue_compact,body,List.append_assoc]
  change rejectLead ++ _ = rejectLead ++ ((lit e.issue.message ++ issueTail e.issue) ++ _) ↔ _
  rw [List.append_cancel_left_eq,List.append_cancel_right_eq,finish_iff]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def sample (d : Decision) (m : Metrics) : Document :=
  ⟨⟨d,⟨false,m.1.cap,m.1.timeout,0,false⟩,m.1.counters,m.2.1⟩,m.2.2⟩

theorem sample_eq (d e : Decision) (m n : Metrics) :
    render true (.normal (sample d m)) = render true (.normal (sample e n)) ↔
      d = e ∧ m = n := normal_eq ..

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem display_collision (p : Phases) (r : Nat) (h : Absent slot (timing p r)) :
    String.ofList slot ≠ String.ofList (timing p r) ∧
    display p r (String.ofList slot) = display p r (String.ofList (timing p r)) := by
  constructor
  · intro e
    exact timing_ne p r (by simpa using congrArg String.toList e.symm)
  · have u : finishText p r slot = timing p r := trailing_slot [] _
    simp only [display,String.toList_ofList,u,(finish_iff p r _).mpr h]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

theorem timing_clear (p : Phases) (r : Nat) : clear slot (timing p r) = true := by
  unfold timing
  repeat' first | apply clear_append | apply decimal_clear
  all_goals decide +kernel

theorem unconditional_collision (m : Metrics) :
    String.ofList slot ≠ String.ofList (timing m.2.1 m.2.2) ∧
    display m.2.1 m.2.2 (String.ofList slot) =
      display m.2.1 m.2.2 (String.ofList (timing m.2.1 m.2.2)) :=
  display_collision _ _ (clear_absent slot_ne (timing_clear ..))

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem yes_collision (m : Metrics) :
    ∃ a b, a ≠ b ∧
      render false (.normal (sample (.yes a) m)) = render false (.normal (sample (.yes b) m)) ∧
      render true (.normal (sample (.yes a) m)) ≠ render true (.normal (sample (.yes b) m)) := by
  let a := String.ofList slot
  let b := String.ofList (timing m.2.1 m.2.2)
  have ⟨ne,eq⟩ := unconditional_collision m
  refine ⟨a,b,ne,?_,fun h => ne (Decision.yes.inj ((sample_eq ..).mp h).1)⟩
  rw [yes_text _ a rfl,yes_text _ b rfl]
  exact congrArg (fun s => yesLead ++ (quoted s ++ ['\n'])) eq

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem no_collision (m : Metrics) :
    ∃ a b, a ≠ b ∧
      render false (.normal (sample (.no a) m)) = render false (.normal (sample (.no b) m)) ∧
      render true (.normal (sample (.no a) m)) ≠ render true (.normal (sample (.no b) m)) := by
  let a := String.ofList slot
  let b := String.ofList (timing m.2.1 m.2.2)
  have ⟨ne,eq⟩ := unconditional_collision m
  refine ⟨a,b,ne,?_,fun h => ne (Decision.no.inj ((sample_eq ..).mp h).1)⟩
  rw [no_text _ a rfl,no_text _ b rfl]
  exact congrArg (fun s => noLead ++ (lit s ++ ['\n'])) eq

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem no_decoder (m : Metrics) (read : ByteArray → Option String) :
    ¬ ∀ s : String, read (utf (render false (.normal (sample (.yes s) m)))) = some s := by
  intro inv
  obtain ⟨a,b,ne,eq,_⟩ := yes_collision m
  have h := inv a
  rw [eq,inv] at h
  exact ne (Option.some.inj h.symm)

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def guarded (f : Bool) (v : Reply) :=
  if verbose f v then finishText (metrics v).2.1 (metrics v).2.2 (beforeTiming f v)
  else beforeTiming f v

theorem guarded_spec (f : Bool) (v : Reply) :
    guarded f v = if verbose f v then withStats (body v) (metrics v) else body v ++ ['\n'] := by
  cases h : verbose f v with
  | false => simp [guarded,beforeTiming,h]
  | true =>
    rw [guarded,h]
    exact verbose_output h

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem compatible (f : Bool) (v : Reply) :
    render f v = guarded f v ↔ verbose f v = true ∨ Absent slot (payload v) := by
  rw [guarded_spec]
  cases h : verbose f v with
  | true => simp [verbose_output h]
  | false =>
    rw [compact_output h,body,List.append_assoc]
    simp only [Bool.false_eq_true,↓reduceIte,false_or,List.append_cancel_left_eq,
      List.append_cancel_right_eq,shown,finish_iff]

theorem compatible_stats (v : Reply) : render true v = guarded true v :=
  (compatible ..).mpr (.inl rfl)

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem guarded_compact (d : Decision) (m : Metrics)
    (h : statusOf d ≠ .unknown) :
    guarded false (.normal (sample d m)) = (lead (statusOf d) ++ detail d) ++ ['\n'] := by
  have e : verbose false (.normal (sample d m)) = false := by
    change (false || statusOf d == .unknown) = false
    simp [h]
  rw [guarded_spec,e]
  rfl

theorem guarded_injective (d e : Decision) (m n : Metrics)
    (h : statusOf d ≠ .unknown) (k : statusOf e ≠ .unknown)
    (p : guarded false (.normal (sample d m)) = guarded false (.normal (sample e n))) :
    d = e := by
  rw [guarded_compact d m h,guarded_compact e n k] at p
  have eq := List.append_cancel_right p
  have s := congrArg classify eq
  rw [classify_lead,classify_lead] at s
  have se := Option.some.inj s
  rw [se] at eq
  exact detail_inj se (List.append_cancel_left eq)

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def bytes (f : Bool) (v : Reply) := utf (render f v)

theorem valid_report (f : Bool) (v : Reply) :
    readText (bytes f v) = some (render f v) ∧ bytes f v ≠ ByteArray.empty := by
  constructor
  · rw [bytes,utf,String.toByteArray_ofList,text_iff]
  · intro h
    have k := render_lf f v
    rw [(utf_empty _).mp h] at k
    contradiction

theorem byte_eq (f g : Bool) (v w : Reply) :
    bytes f v = bytes g w ↔ render f v = render g w := utf_inj ..

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def verdictOf (b : ByteArray) := (readText b).bind classify

theorem verdict_read (f : Bool) (v : Reply) :
    verdictOf (bytes f v) = some (status v) := by
  rw [verdictOf,(valid_report f v).1,Option.bind_some,classify_render]

theorem bad_encoding (b : ByteArray) (h : ¬ b.IsValidUTF8) : verdictOf b = none := by
  rw [verdictOf,malformed _ h,Option.bind_none]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def send (f : Bool) (c : CI) : Outcome → Process
  | .invalid e => syntaxProcess e
  | .result v => report c (status v) (bytes f v)

theorem streams (f : Bool) (c : CI) (o : Outcome) :
    (send f c o).code = selected c o ∧ (send f c o).err = (deliver c o).err ∧
    ((send f c o).out = ByteArray.empty ↔ ∃ e, o = .invalid e) := by
  cases o with
  | invalid e => exact ⟨rfl,rfl,iff_of_true rfl ⟨e,rfl⟩⟩
  | result v =>
    refine ⟨rfl,rfl,?_⟩
    simp [send,report,(valid_report f v).2]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem failed (f : Bool) (c : CI) (v : Reply) :
    (send f c (.result v)).code ≠ 0 ↔ (c.rule = .no ∧ status v = .no) ∨
      (c.rule = .unknown ∧ (status v = .unknown ∨ status v = .unsupported)) ∨
      (c.rule = .nonYes ∧ status v ≠ .yes) := by
  rw [(streams ..).1,MatchCLI.selected,exit_failure,failure_cases]

theorem syntax_vs_report (f : Bool) (c : CI) (e : SyntaxError) (v : Reply) :
    send f c (.invalid e) ≠ send f c (.result v) := by
  intro h
  exact (valid_report f v).2 (congrArg Process.out h.symm)

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
inductive View where
  | syntaxIssue (e : SyntaxError)
  | answer (s : Status)

def view : Outcome → View
  | .invalid e => .syntaxIssue e
  | .result v => .answer (status v)

def observeText (c : CI) (x : Process) : Option View :=
  if x.err = ByteArray.empty then do
    let s ← verdictOf x.out
    if x.code = exitCode c s then some (.answer s) else none
  else (asSyntax x).map .syntaxIssue

theorem view_inverse (f : Bool) (c : CI) (o : Outcome) :
    observeText c (send f c o) = some (view o) := by
  cases o with
  | invalid e =>
    rw [send,observeText,ite_eq_right (show (syntaxProcess e).err ≠ ByteArray.empty from
      syntax_nonempty e),(process_syntax _ e).mpr rfl]
    rfl
  | result v =>
    simp only [send,observeText,report,↓reduceIte,verdict_read,Option.bind_eq_bind,
      Option.bind_some,view]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem observe_answer (c : CI) (x : Process) (s : Status) :
    observeText c x = some (.answer s) ↔
    x.err = ByteArray.empty ∧ verdictOf x.out = some s ∧ x.code = exitCode c s := by
  constructor
  · intro h
    rw [observeText] at h
    split at h
    · rename_i clean
      obtain ⟨v,k,m⟩ := Option.bind_eq_some_iff.mp h
      split at m
      · rename_i code
        cases m
        exact ⟨clean,k,code⟩
      · contradiction
    · obtain ⟨_,_,m⟩ := Option.map_eq_some_iff.mp h
      contradiction
  · rintro ⟨a,b,e⟩
    simp only [observeText,a,b,e,↓reduceIte,Option.bind_eq_bind,Option.bind_some]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem observe_syntax (c : CI) (x : Process) (e : SyntaxError) :
    observeText c x = some (.syntaxIssue e) ↔ x = syntaxProcess e := by
  constructor
  · intro h
    rw [observeText] at h
    split at h
    · obtain ⟨s,_,k⟩ := Option.bind_eq_some_iff.mp h
      split at k <;> cases k
    · obtain ⟨y,m,k⟩ := Option.map_eq_some_iff.mp h
      cases k
      exact (process_syntax ..).mp m
  · rintro rfl
    exact view_inverse false c (.invalid e)

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def matchesReport (f : Bool) (c : CI) (o : Outcome) (x : Process) :=
  observeText c x = some (view o) ∧
    match o with
    | .invalid _ => True
    | .result v => x.out = bytes f v

theorem exact_process (f : Bool) (c : CI) (o : Outcome) (x : Process) :
    matchesReport f c o x ↔ x = send f c o := by
  constructor
  · rintro ⟨h,t⟩
    cases o with
    | invalid e => exact (observe_syntax c x e).mp h
    | result v =>
      have k := (observe_answer c x _).mp h
      exact (Process.mk.injEq ..).mpr ⟨k.2.2,t,k.1⟩
  · rintro rfl
    refine ⟨view_inverse ..,?_⟩
    cases o
    · rfl
    · trivial

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem extra_data (f : Bool) (c : CI) (v : Reply) (t : Text) (ne : t ≠ []) :
    let x := report c (status v) (utf (render f v ++ t))
    observeText c x = some (.answer (status v)) ∧ ¬ matchesReport f c (.result v) x := by
  refine ⟨(observe_answer ..).mpr ⟨rfl,?_,rfl⟩,?_⟩
  · change verdictOf (utf (render f v ++ t)) = _
    rw [verdictOf,utf,String.toByteArray_ofList,(text_iff ..).mpr rfl,Option.bind_some,
      layout_text,List.append_assoc,classify_lead]
  · intro h
    have eq : utf (render f v ++ t) = utf (render f v) := h.2
    have q := congrArg List.length ((utf_inj ..).mp eq)
    simp at q
    contradiction

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def runText (f : Bool) (c : CI) (o : Outcome) :=
  if elapsed o < 2^128 then some (send f c o) else none

theorem run_text (f : Bool) (c : CI) (o : Outcome) (x : Process) :
    runText f c o = some x ↔ FitsTime o ∧ matchesReport f c o x := by
  rw [runText,FitsTime,exact_process]
  split <;> rename_i h <;>
    simp only [h, true_and, false_and, Option.some.injEq, reduceCtorEq, eq_comm]

theorem same_domain (f : Bool) (c : CI) (o : Outcome) :
    runText f c o = none ↔ MatchCLI.run c o = none := by
  rw [over_limit,runText]
  simp

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def convert (f : Bool) (c : CI) (x : Process) := (inspectProcess c x).map (send f c)

theorem convert_send (f : Bool) (c : CI) (o : Outcome) :
    convert f c (deliver c o) = some (send f c o) := by
  rw [convert,inspect_inverse,Option.map_some]

theorem convert_run (f : Bool) (c : CI) (o : Outcome) :
    runText f c o = (MatchCLI.run c o).bind (convert f c) := by
  by_cases h : elapsed o < 2^128
  · rw [(success _ _ h).1,Option.bind_some,convert_send,runText,ite_eq_left h]
  · have over := Nat.le_of_not_gt h
    rw [(over_limit ..).mpr over,Option.bind_none,runText,ite_eq_right h]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem conversion (f : Bool) (c : CI) (x y : Process) :
    convert f c x = some y ↔ ∃ o, x = deliver c o ∧ matchesReport f c o y := by
  rw [convert,Option.map_eq_some_iff]
  simp only [inspect_iff,exact_process]
  constructor <;> rintro ⟨o,k,e⟩ <;> exact ⟨o,k,e.symm⟩

theorem same_channels {f : Bool} {c : CI} {x y : Process} (h : convert f c x = some y) :
    y.code = x.code ∧ y.err = x.err ∧ (y.out = ByteArray.empty ↔ x.out = ByteArray.empty) := by
  obtain ⟨o,rfl,m⟩ := (conversion ..).mp h
  rw [(exact_process ..).mp m]
  have a := streams f c o
  have b := accurate c o
  refine ⟨a.1.trans b.2.1.symm,a.2.1,?_⟩
  cases o with
  | invalid => exact Iff.rfl
  | result v => simp [send,deliver,response,report,occupied v,(valid_report f v).2]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def internalText (msg : String) (debugArgs : List String) :=
  lit "internal error: " ++ lit msg ++ lit "\nreproduce locally with: " ++
    lit (String.intercalate " " debugArgs) ++ lit "\nno data was uploaded\n"

def internal (msg : String) (debugArgs : List String) : Process :=
  ⟨3,ByteArray.empty,utf (internalText msg debugArgs)⟩

theorem internal_channels (msg : String) (args : List String) :
    (internal msg args).code = 3 ∧ (internal msg args).out = ByteArray.empty ∧
    readText (internal msg args).err = some (internalText msg args) ∧
    (internal msg args).err ≠ ByteArray.empty := by
  refine ⟨rfl,rfl,?_,?_⟩
  · change readText (utf (internalText msg args)) = _
    rw [utf,String.toByteArray_ofList,text_iff]
  · intro e
    have q := (utf_empty _).mp e
    have h := congrArg List.head? q
    change some 'i' = none at h
    contradiction

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem internal_disjoint (msg : String) (args : List String) (f : Bool) (c : CI)
    (o : Outcome) : internal msg args ≠ send f c o := by
  intro h
  cases o with
  | result v => exact (valid_report f v).2 (congrArg Process.out h.symm)
  | invalid e =>
    have eq : (3 : UInt8) = 2 := congrArg Process.code h
    contradiction

theorem internal_rejected (msg : String) (args : List String) (c : CI) :
    observeText c (internal msg args) = none := by
  cases h : observeText c (internal msg args) with
  | none => rfl
  | some v =>
    cases v with
    | syntaxIssue e =>
      exact False.elim (internal_disjoint msg args false c (.invalid e) ((observe_syntax ..).mp h))
    | answer s =>
      exact False.elim ((internal_channels msg args).2.2.2 ((observe_answer ..).mp h).1)

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def complete (args : List String) (f : Bool) (c : CI) :
    Except String (Option Outcome) → Option Process
  | .error msg => some (internal msg args)
  | .ok o => o.bind (runText f c)

theorem complete_failure (args : List String) (f : Bool) (c : CI)
    (r : Except String (Option Outcome)) (x : Process) :
    complete args f c r = some x ∧ observeText c x = none ↔
      ∃ msg, r = .error msg ∧ x = internal msg args := by
  constructor
  · rintro ⟨h,k⟩
    cases r with
    | error msg => exact ⟨msg,rfl,(Option.some.inj h).symm⟩
    | ok o =>
      obtain ⟨v,_,u⟩ := Option.bind_eq_some_iff.mp h
      rw [((run_text ..).mp u).2.1] at k
      contradiction
  · rintro ⟨msg,rfl,rfl⟩
    exact ⟨rfl,internal_rejected ..⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
theorem transport (o : Option Outcome) (f : Bool) (c : CI) :
    o.bind (runText f c) = (o.bind (MatchCLI.run c)).bind (convert f c) := by
  cases o with
  | none => rfl
  | some v => exact convert_run f c v

theorem failure_domain (o : Option Outcome) (f : Bool) (c : CI) :
    o.bind (runText f c) = none ↔ o.bind (MatchCLI.run c) = none := by
  cases o with
  | none => exact Iff.rfl
  | some v => exact same_domain f c v

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
open RustNfaMatch (Report)
def Meaning (ci : CI) (x : Process) (member fits : Prop) :=
  (observeText ci x = some (.answer .yes) ↔ member ∧ fits) ∧
  (observeText ci x = some (.answer .no) ↔ ¬ member ∧ fits) ∧
  (observeText ci x = some (.answer .unknown) ↔ ¬ fits) ∧
  (x.code ≠ 0 ↔ Triggers ci.rule member fits)

theorem transfer (f : Bool) (ci : CI) (x : Document) (s : String) (r : Report)
    (member fits : Prop) (h : Semantics (encode x) s r member fits) :
    Meaning ci (send f ci (.result (.normal x))) member fits := by
  have k := truth_of_bytes _ x s r member fits ((decode_iff ..).mpr rfl) h
  simp only [Meaning,view_inverse,view,status,Option.some.injEq,View.answer.injEq]
  exact ⟨k.1,k.2.1,k.2.2.1,exit_meaning ci (.normal x) member fits k⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
open RustNfaArena (Resources Nfa)
open RustNfaMatch (Report)
open MirLoop (expected)
def Printed (proc : Measured → CI → Option Process) (q : Request) (rs : Resources)
    (dbg : Bool) (clock : Nat → Nat) (g : Nfa) (r : Report) (member fits : Prop) :=
  let c := context q rs dbg clock g
  ∀ m ci f,
    let x := materialize q.policy c m (expected c r)
    let y := send f ci (.result (.normal x))
    let z := (proc m ci).bind (convert f ci)
    (z = none ↔ ¬ within m (expected c r)) ∧
    (within m (expected c r) → z = some y ∧ Meaning ci y member fits ∧
      y.out = bytes f (.normal x) ∧ y.err = ByteArray.empty ∧
      Semantics (encode x) q.subject r member fits)

theorem print_ordinary (text : String) (rs : Resources) (dbg : Bool) (clock : Nat → Nat)
    (q : Request) (g : Nfa) (r : Report) (member fits : Prop)
    (h : Ordinary text rs dbg clock q g r member fits) :
    Printed (evaluate (Outer.interpret text) rs dbg clock q) q rs dbg clock g r member fits := by
  intro m ci f
  let c := context q rs dbg clock g
  let x := materialize q.policy c m (expected c r)
  have out (ok : within m (expected c r)) :
      (evaluate (Outer.interpret text) rs dbg clock q m ci).bind (convert f ci) =
        some (send f ci (.result (.normal x))) := by
    rw [((h m ci).2 ok).1,Option.bind_some,convert_send]
  constructor
  · constructor
    · intro miss ok
      rw [out ok] at miss
      contradiction
    · intro k
      rw [(h m ci).1.mpr k,Option.bind_none]
  · intro ok
    have sem : Semantics (encode x) q.subject r member fits :=
      ((h m ci).2 ok).2.2.2.2.2.2.2
    exact ⟨out ok,transfer f ci x q.subject r member fits sem,rfl,rfl,sem⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
open RustNfaArena (Resources)
open RustPublicParsedMatch (sourceWord)
open RustNfaMatch (prefixStates)
open RegexSourceLanguage (PatternLanguage)
open RustParserRecursive (Parsed)
def Answer (proc : Measured → CI → Option Process) (rs : Resources) (q : Request)
    (dbg : Bool) (ns : Nat → Nat) (y : Parsed) : Prop :=
  ∃ g start keys r, RustNfaCompile.fromExpr rs y.expr = some g ∧
    RustNfaStep.startSubset g rs.stateSlots = some start ∧
    prefixStates g rs.stateSlots (sourceWord q.subject) start = some keys ∧
    Printed proc q rs dbg ns g r (sourceWord q.subject ∈ PatternLanguage q.policy q.pattern.toList)
      (SlicePublic.Fits keys q.subject q.cap q.deadline (MirContract.clock ns))

theorem accepted_output (cs ns a t text : String) (rs : Resources) (q : Request)
    (dbg : Bool) (clock : Nat → Nat) (y : Parsed)
    (h : Accepted cs ns a t text dbg q.policy rs q.pattern q.subject q.cap q.deadline clock y) :
    Answer (evaluate (Outer.interpret text) rs dbg clock q) rs q dbg clock y := by
  obtain ⟨g,start,keys,r,_,build,init,states,post⟩ := h
  refine ⟨g,start,keys,r,build,init,states,print_ordinary text rs dbg clock q g r _ _ ?_⟩
  exact post.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
open RustNfaArena (Resources)
def executeText (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (c : CI) (f : Bool) :=
  (ParserSites.prepareAt engine rs dbg ns q m).bind (runText f c)

theorem execute_convert (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (c : CI) (f : Bool) :
    executeText engine rs dbg ns q m c f =
      (ParserSites.execute engine rs dbg ns q m c).bind (convert f c) ∧
    (executeText engine rs dbg ns q m c f = none ↔
      ParserSites.execute engine rs dbg ns q m c = none) :=
  ⟨transport _ f c,failure_domain _ f c⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
def normalView (c : CI) (y : Process) :=
  ∃ s, observeText c y = some (.answer s) ∧ s ≠ .unsupported

theorem normal_view {f : Bool} {c : CI} {x y : Process} (h : convert f c x = some y) :
    normalView c y ↔ readFailure c x = none := by
  obtain ⟨o,rfl,m⟩ := (conversion ..).mp h
  rw [(exact_process ..).mp m,normalView,view_inverse,readFailure,inspect_inverse,Option.bind_some]
  cases o with
  | invalid e => simp [view,rejectionOf]
  | result r =>
    cases r with
    | declined e => simp [view,status,rejectionOf]
    | normal z =>
      cases e : z.pre.d <;> simp [view,status,rejectionOf,e,statusOf]

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
open RustNfaArena (Resources)
theorem admission (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (c : CI) (f : Bool) (y : Process)
    (h : executeText engine rs dbg ns q m c f = some y) :
    normalView c y ↔ RegexSourceLanguage.TextAdmission q.policy q.pattern.toList := by
  rw [(execute_convert ..).1] at h
  obtain ⟨x,a,b⟩ := Option.bind_eq_some_iff.mp h
  exact (normal_view b).trans (ParserSites.decision _ _ _ _ _ _ _ _ a)

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
open RustNfaArena (Resources)
def BoundText (rows : List ParserSites.Key) (q : Request) (c : CI) (f : Bool) (y : Process) :=
  (normalView c y ↔ RegexSourceLanguage.TextAdmission q.policy q.pattern.toList) ∧
  ∃ x, ParserSites.BoundOutput rows q c x ∧ convert f c x = some y ∧
    y.code = x.code ∧ y.err = x.err ∧ (y.out = ByteArray.empty ↔ x.out = ByteArray.empty)

theorem bound_text (rows : List ParserSites.Key) (pin : rows = ParserSites.keys)
    (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (c : CI) (f : Bool) (y : Process)
    (h : executeText engine rs dbg ns q m c f = some y) : BoundText rows q c f y := by
  refine ⟨admission _ _ _ _ _ _ _ _ _ h,?_⟩
  rw [(execute_convert ..).1] at h
  obtain ⟨x,a,b⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨x,ParserSites.bind_output rows pin q c x ⟨engine,rs,dbg,ns,m,a⟩,b,same_channels b⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
open RustNfaArena (Resources)
def EarlyText (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (w : ParserSites.Fault) :=
  ∀ engine m c f,
    let o := rejectedBy q m w.report
    let x := send f c o
    let run := executeText engine rs dbg ns q m c f
    (run = none ↔ severity w.report = .unsupported ∧ 2^128 ≤ m.parsingMs + m.renderingMs) ∧
    (FitsTime o → run = some x ∧ observeText c x = some (view o) ∧ ¬ normalView c x)

theorem early_text (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (w : ParserSites.Fault) (h : ParserSites.parse q.policy q.pattern = .error w) :
    EarlyText rs dbg ns q w := by
  intro engine m c f
  let o := rejectedBy q m w.report
  constructor
  · exact (execute_convert ..).2.trans (ParserSites.no_early_output engine rs dbg ns q m c w h)
  · intro ok
    have hit : executeText engine rs dbg ns q m c f = some (send f c o) := by
      rw [(execute_convert ..).1,ParserSites.rejected_run _ _ _ _ _ _ _ _ h,
        (success c o ok).1,Option.bind_some,convert_send]
    exact ⟨hit,view_inverse ..,fun v =>
      (ParserSites.refused ..).mpr ⟨w,h⟩ ((admission _ _ _ _ _ _ _ _ _ hit).mp v)⟩

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
def SuccessfulText (text : String) (rs : Resources) (q : Request)
    (dbg : Bool) (ns : Nat → Nat) (y : Parsed) :=
  let engine := Outer.interpret text
  Answer (ParserSites.execute engine rs dbg ns q) rs q dbg ns y ∧
  ∀ m ci f, executeText engine rs dbg ns q m ci f =
    (ParserSites.execute engine rs dbg ns q m ci).bind (convert f ci)

theorem successful_text (cs ns a t text : String) (dbg : Bool) (rs : Resources)
    (q : Request) (clock : Nat → Nat) (y : Parsed)
    (h : ParserSites.Acceptance cs ns a t text dbg rs q clock y) :
    SuccessfulText text rs q dbg clock y := by
  refine ⟨?_,fun m ci f => (execute_convert ..).1⟩
  have eq : ParserSites.execute (Outer.interpret text) rs dbg clock q =
      evaluate (Outer.interpret text) rs dbg clock q := by
    funext m ci
    exact h.2.2.2 _ m ci
  rw [eq]
  exact accepted_output cs ns a t text rs q dbg clock y h.1

end RegexRel.MatchText

namespace RegexRel.MatchText

open MatchJSON

open MatchCLI
open RustNfaArena (Resources)
open AnalysisFiles (extract pinned)
theorem contract (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing) (rows : List ParserSites.Key) (pin : rows = ParserSites.keys)
    (dbg : Bool) (rs : Resources) (q : Request) (clock : Nat → Nat) (room : Admissible rs q) :
    executeText (Outer.interpret text) = executeText tableEngine ∧
    (∀ m ci f y, executeText tableEngine rs dbg clock q m ci f = some y →
      BoundText rows q ci f y) ∧
    (match ParserSites.parse q.policy q.pattern with
    | .error w => ParserSites.Refusal (extract cs ns a t) dbg rs clock q w ∧
        EarlyText rs dbg clock q w
    | .ok z => ParserSites.Acceptance cs ns a t text dbg rs q clock z ∧
        SuccessfulText text rs q dbg clock z) := by
  refine ⟨congrArg executeText (listing_engine text image),?_,?_⟩
  · intro m ci f y h
    exact bound_text rows pin _ _ _ _ _ _ _ _ _ h
  · have proof := (ParserSites.contract cs ns a t text ok image rows pin dbg rs q clock room).2.2
    cases h : ParserSites.parse q.policy q.pattern with
    | error w =>
      rw [h] at proof
      exact ⟨proof,early_text rs dbg clock q w h⟩
    | ok z =>
      rw [h] at proof
      exact ⟨proof,successful_text cs ns a t text dbg rs q clock z proof⟩

end RegexRel.MatchText
