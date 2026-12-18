module

public import RegexRel.RegexConfig
public import RegexRel.MatchCLI
public import RegexRel.MatchReport

@[expose] public section

namespace RegexRel.MatchConfig

open RegexConfig

abbrev Decoded := Except Error (List (String × Value))

structure Files where
  explicit : Option String
  localFile : Bool
  read : String → Decoded

def pathOf (s : Files) : Option String :=
  match s.explicit with
  | some p => some p
  | none => if s.localFile then some "regexrel.toml" else none

theorem selected (s : Files) (p : String) :
    pathOf s = some p ↔ s.explicit = some p ∨
      (s.explicit = none ∧ s.localFile = true ∧ p = "regexrel.toml") := by
  cases s with
  | mk e l r => cases e <;> cases l <;> simp [pathOf, eq_comm]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def input (s : Files) : Decoded :=
  match pathOf s with
  | none => .ok []
  | some p => s.read p

theorem no_path (s : Files) :
    pathOf s = none ↔ s.explicit = none ∧ s.localFile = false := by
  cases s with
  | mk e l r => cases e <;> cases l <;> simp [pathOf]

theorem default_raw (w : Nat) (s : Files) (e : s.explicit = none) (l : s.localFile = false) :
    loadRaw w (input s) = .ok defaults := by
  rw [input,(no_path s).mpr ⟨e,l⟩]
  rfl

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem read_congr (s t : Files) (p : pathOf s = pathOf t)
    (h : ∀ k, pathOf s = some k → s.read k = t.read k) : input s = input t := by
  unfold input
  rw [← p]
  cases a : pathOf s with
  | none => rfl
  | some k => exact h k a

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def effective (w : Nat) (s : Files) (o : Overrides) := resolve w (input s) o

theorem unreadable (w : Nat) (s : Files) (o : Overrides) (k : String) (e : Error)
    (p : pathOf s = some k) (h : s.read k = .error e) :
    effective w s o = .error e := by
  rw [effective,input,p]
  change resolve w (s.read k) o = _
  rw [h]
  rfl

theorem no_fallback (w : Nat) (s : Files) (o : Overrides) (k : String)
    (e : s.explicit = some k) (bad : s.read k = .error .read) :
    effective w s o = .error .read :=
  unreadable w s o k .read ((selected ..).mpr (.inl e)) bad

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def merge (a b : Overrides) : Overrides :=
  ⟨b.alphabet.or a.alphabet, b.maxProductStates.or a.maxProductStates,
   b.timeoutMs.or a.timeoutMs, b.maxRepeat.or a.maxRepeat,
   b.dotMatchesNewline.or a.dotMatchesNewline, b.ciExitCode.or a.ciExitCode⟩

theorem choose {α : Type} (a b : Option α) (x : α) :
    (b.or a).getD x = b.getD (a.getD x) := by cases b <;> rfl

theorem layers (c : Config) (a b : Overrides) :
    applyOverrides c (merge a b) = applyOverrides (applyOverrides c a) b := by
  simp only [applyOverrides,merge,choose]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem masked {α : Type} (a : Option α) (x y : α) :
    a.getD x = a.getD y ↔ (a = none → x = y) := by
  cases a <;> simp

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def Agreement (o : Overrides) (a b : Config) : Prop :=
  (o.alphabet = none → a.alphabet = b.alphabet) ∧
  (o.maxProductStates = none → a.maxProductStates = b.maxProductStates) ∧
  (o.timeoutMs = none → a.timeoutMs = b.timeoutMs) ∧
  (o.maxRepeat = none → a.maxRepeat = b.maxRepeat) ∧
  (o.dotMatchesNewline = none → a.dotMatchesNewline = b.dotMatchesNewline) ∧
  (o.ciExitCode = none → a.ciExitCode = b.ciExitCode)

theorem agreement (o : Overrides) (a b : Config) :
    applyOverrides a o = applyOverrides b o ↔ Agreement o a b := by
  simp only [applyOverrides, Config.mk.injEq, masked, Agreement]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem idempotent (c : Config) (o : Overrides) :
    applyOverrides (applyOverrides c o) o = applyOverrides c o := by
  rw [agreement]
  simp (config := {contextual := true}) [Agreement,applyOverrides]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem resolution_congr (w : Nat) (s t : Files) (o : Overrides) (a b : Config)
    (x : loadRaw w (input s) = .ok a) (y : loadRaw w (input t) = .ok b)
    (h : Agreement o a b) : effective w s o = effective w t o := by
  unfold effective resolve
  rw [x,y]
  change validate (applyOverrides a o) = validate (applyOverrides b o)
  rw [(agreement ..).mpr h]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def allFields (c : Config) : Overrides :=
  ⟨some c.alphabet,some c.maxProductStates,some c.timeoutMs,some c.maxRepeat,
   some c.dotMatchesNewline,some c.ciExitCode⟩

theorem overwrite (w : Nat) (s : Files) (a c : Config) (x : loadRaw w (input s) = .ok a) :
    effective w s (allFields c) = validate c := by
  unfold effective resolve
  rw [x]
  rfl

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def defects (c : Config) : List Error :=
  (if 1 ≤ c.ciExitCode ∧ c.ciExitCode ≤ 255 then [] else [.exitCode]) ++
  (if c.maxProductStates = 0 then [.stateLimit] else []) ++
  (if c.maxRepeat = 0 then [.repeatLimit] else []) ++
  (if c.timeoutMs = 0 then [.timeout] else [])

theorem first_defect (c : Config) :
    validate c = match (defects c).head? with
      | some e => .error e
      | none => .ok c := by
  unfold defects validate
  split_ifs <;> rfl

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem no_defects (c : Config) : defects c = [] ↔ ValidConfig c := by
  rw [← List.head?_eq_none_iff]
  have h := validate_exact c c
  rw [first_defect] at h
  cases e : (defects c).head? <;> rw [e] at h <;> simp_all

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem validation_error (c : Config) (e : Error) :
    validate c = .error e ↔ (defects c).head? = some e := by
  rw [first_defect]
  cases (defects c).head? <;> simp

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem all_defects (c : Config) :
    (defects c).Nodup ∧
    (.exitCode ∈ defects c ↔ ¬ (1 ≤ c.ciExitCode ∧ c.ciExitCode ≤ 255)) ∧
    (.stateLimit ∈ defects c ↔ c.maxProductStates = 0) ∧
    (.repeatLimit ∈ defects c ↔ c.maxRepeat = 0) ∧
    (.timeout ∈ defects c ↔ c.timeoutMs = 0) := by
  unfold defects
  split_ifs <;> simp_all

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem effective_ok (w : Nat) (s : Files) (o : Overrides) (c : Config) :
    effective w s o = .ok c ↔ ∃ a, loadRaw w (input s) = .ok a ∧
      ValidConfig (applyOverrides a o) ∧ c = applyOverrides a o := by
  cases h : loadRaw w (input s) with
  | error e => simp [effective,resolve,h,bind,Except.bind]
  | ok a => simp [effective,resolve,h,bind,Except.bind,validate_exact]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def Refused (w : Nat) (s : Files) (o : Overrides) (e : Error) : Prop :=
  loadRaw w (input s) = .error e ∨ ∃ a, loadRaw w (input s) = .ok a ∧
    (defects (applyOverrides a o)).head? = some e

theorem effective_error (w : Nat) (s : Files) (o : Overrides) (e : Error) :
    effective w s o = .error e ↔ Refused w s o e := by
  cases h : loadRaw w (input s) <;>
    simp [effective,resolve,h,bind,Except.bind,Refused,validation_error]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem exclusive (w : Nat) (s : Files) (o : Overrides) (e : Error) (h : Refused w s o e) :
    (∀ f, Refused w s o f ↔ e = f) ∧ ∀ c, effective w s o ≠ .ok c := by
  have a := (effective_error ..).mpr h
  simp [← effective_error,a]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem repairable (w : Nat) (s : Files) :
    (∃ o c, effective w s o = .ok c) ↔ ∃ a, loadRaw w (input s) = .ok a := by
  constructor
  · rintro ⟨o,c,h⟩
    obtain ⟨a,p,_⟩ := (effective_ok ..).mp h
    exact ⟨a,p⟩
  · rintro ⟨a,p⟩
    exact ⟨allFields defaults,defaults,overwrite w s a defaults p⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def Covers (a : Config) (o : Overrides) :=
  (.exitCode ∈ defects a → o.ciExitCode ≠ none) ∧
  (.stateLimit ∈ defects a → o.maxProductStates ≠ none) ∧
  (.repeatLimit ∈ defects a → o.maxRepeat ≠ none) ∧
  (.timeout ∈ defects a → o.timeoutMs ≠ none)

theorem necessary (a : Config) (o : Overrides) (h : ValidConfig (applyOverrides a o)) :
    Covers a o := by
  obtain ⟨_,he,hs,hr,ht⟩ := all_defects a
  obtain ⟨e,s,r,t⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro k p
    exact he.mp k (by simpa [applyOverrides,p] using e)
  · intro k p
    simp [applyOverrides,p,hs.mp k] at s
  · intro k p
    simp [applyOverrides,p,hr.mp k] at r
  · intro k p
    simp [applyOverrides,p,ht.mp k] at t

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def SafeOptions (o : Overrides) := ValidConfig (applyOverrides defaults o)

theorem sufficient (a : Config) (o : Overrides) (safe : SafeOptions o) (h : Covers a o) :
    ValidConfig (applyOverrides a o) := by
  obtain ⟨_,he,hs,hr,ht⟩ := all_defects a
  obtain ⟨e,s,r,t⟩ := safe
  obtain ⟨ce,cs,cr,ct⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · cases x : o.ciExitCode with
    | some y => simpa [applyOverrides,x] using e
    | none =>
      have k : ¬ ¬ (1 ≤ a.ciExitCode ∧ a.ciExitCode ≤ 255) := fun p => ce (he.mpr p) x
      simpa [applyOverrides,x] using not_not.mp k
  · cases x : o.maxProductStates with
    | some y => simpa [applyOverrides,x] using s
    | none => simpa [applyOverrides,x,Nat.pos_iff_ne_zero] using
        (show a.maxProductStates ≠ 0 from fun p => cs (hs.mpr p) x)
  · cases x : o.maxRepeat with
    | some y => simpa [applyOverrides,x] using r
    | none => simpa [applyOverrides,x,Nat.pos_iff_ne_zero] using
        (show a.maxRepeat ≠ 0 from fun p => cr (hr.mpr p) x)
  · cases x : o.timeoutMs with
    | some y => simpa [applyOverrides,x] using t
    | none => simpa [applyOverrides,x,Nat.pos_iff_ne_zero] using
        (show a.timeoutMs ≠ 0 from fun p => ct (ht.mpr p) x)

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem options_necessary (a : Config) (o : Overrides)
    (h : ValidConfig (applyOverrides a o)) : SafeOptions o := by
  obtain ⟨e,s,r,t⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · cases x : o.ciExitCode with
    | none => rw [applyOverrides]; simp [x,defaults]
    | some y => simpa [applyOverrides,x] using e
  · cases x : o.maxProductStates with
    | none => simp [applyOverrides,x,defaults]
    | some y => simpa [applyOverrides,x] using s
  · cases x : o.maxRepeat with
    | none => simp [applyOverrides,x,defaults]
    | some y => simpa [applyOverrides,x] using r
  · cases x : o.timeoutMs with
    | none => simp [applyOverrides,x,defaults]
    | some y => simpa [applyOverrides,x] using t

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem correction (w : Nat) (s : Files) (o : Overrides) (a : Config)
    (raw : loadRaw w (input s) = .ok a) :
    (∃ c, effective w s o = .ok c) ↔ SafeOptions o ∧ Covers a o := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨b,p,v,_⟩ := (effective_ok ..).mp h
    cases Except.ok.inj (p.symm.trans raw)
    exact ⟨options_necessary _ o v,necessary _ o v⟩
  · rintro ⟨v,k⟩
    exact ⟨_,(effective_ok ..).mpr ⟨a,raw,sufficient a o v k,rfl⟩⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def patch (a : Config) : Overrides where
  maxProductStates := if a.maxProductStates = 0 then some defaults.maxProductStates else none
  timeoutMs := if a.timeoutMs = 0 then some defaults.timeoutMs else none
  maxRepeat := if a.maxRepeat = 0 then some defaults.maxRepeat else none
  ciExitCode := if 1 ≤ a.ciExitCode ∧ a.ciExitCode ≤ 255 then none else some defaults.ciExitCode

theorem patch_safe (a : Config) : SafeOptions (patch a) := by
  simp only [SafeOptions,ValidConfig,applyOverrides,patch]
  split_ifs <;> decide

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem patch_covers (a : Config) : Covers a (patch a) := by
  obtain ⟨_,e,s,r,t⟩ := all_defects a
  simp [Covers,patch,e,s,r,t]

theorem repaired (a : Config) :
    validate (applyOverrides a (patch a)) = .ok (applyOverrides a (patch a)) ∧
    (applyOverrides a (patch a)).alphabet = a.alphabet ∧
    (applyOverrides a (patch a)).dotMatchesNewline = a.dotMatchesNewline :=
  ⟨(validate_exact ..).mpr ⟨sufficient a _ (patch_safe a) (patch_covers a),rfl⟩,rfl,rfl⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def SubsetKeys (a b : Overrides) :=
  (a.alphabet ≠ none → b.alphabet ≠ none) ∧
  (a.maxProductStates ≠ none → b.maxProductStates ≠ none) ∧
  (a.timeoutMs ≠ none → b.timeoutMs ≠ none) ∧
  (a.maxRepeat ≠ none → b.maxRepeat ≠ none) ∧
  (a.dotMatchesNewline ≠ none → b.dotMatchesNewline ≠ none) ∧
  (a.ciExitCode ≠ none → b.ciExitCode ≠ none)

theorem least (a : Config) (o : Overrides) :
    SubsetKeys (patch a) o ↔ Covers a o := by
  obtain ⟨_,e,s,r,t⟩ := all_defects a
  simp [SubsetKeys,patch,Covers,e,s,r,t,and_assoc,and_comm]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem fixed (a : Config) : applyOverrides a (patch a) = a ↔ ValidConfig a := by
  constructor
  · intro h
    have v := (repaired a).1
    rw [h] at v
    exact ((validate_exact ..).mp v).1
  · rintro ⟨e,s,r,t⟩
    simp [patch,applyOverrides,e,Nat.ne_of_gt s,Nat.ne_of_gt r,Nat.ne_of_gt t]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem read_integer (w : Nat) (key : String) (i : Int) (n : Nat) :
    readNat w key (.integer i) = .ok n ↔ i = Int.ofNat n ∧ n ≤ w := by
  rw [readNat]
  change (if 0 ≤ i ∧ i ≤ (w : Int) then Except.ok i.toNat else Except.error (Error.numericRange key)) = .ok n ↔ i = (n : Int) ∧ n ≤ w
  by_cases h : 0 ≤ i ∧ i ≤ (w : Int)
  · rw [ite_eq_left h,Except.ok.injEq]; omega
  · rw [ite_eq_right h]; constructor
    · intro e; contradiction
    · rintro ⟨rfl,k⟩; omega

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem read_ok (w : Nat) (key : String) (v : Value) (n : Nat) :
    readNat w key v = .ok n ↔ v = .integer (Int.ofNat n) ∧ n ≤ w := by
  cases v with
  | integer i => simp only [read_integer, Value.integer.injEq]
  | _ => simp [readNat]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem read_range (w : Nat) (key : String) (v : Value) :
    readNat w key v = .error (.numericRange key) ↔
      ∃ i, v = .integer i ∧ (i < 0 ∨ Int.ofNat w < i) := by
  cases v with
  | integer i => simp [readNat]; omega
  | _ => simp [readNat]

theorem read_type (w : Nat) (key : String) (v : Value) :
    readNat w key v = .error (.wrongType key) ↔ ∀ i, v ≠ .integer i := by
  cases v with
  | integer i => simp [readNat]; split <;> simp_all
  | _ => simp [readNat]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

abbrev Entries := List (String × Value)
def keysOf (l : Entries) := l.map Prod.fst

theorem append_fields (w : Nat) (l r : Entries) (seen : List String) (a : Config) :
    fileFields w (l ++ r) seen a =
      (fileFields w l seen a).bind (fileFields w r ((keysOf l).reverse ++ seen)) := by
  induction l generalizing seen a with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k,v⟩ := p
    by_cases h : seen.contains k = true
    · simp only [List.cons_append,fileFields,ite_eq_left h]
      rfl
    · simp only [List.cons_append,fileFields,ite_eq_right h]
      cases x : fileField w k v a with
      | error e => rfl
      | ok c =>
        have e : (keysOf ((k,v) :: l)).reverse ++ seen = (keysOf l).reverse ++ (k :: seen) := by
          simp [keysOf]
        rw [e]
        exact ih (k :: seen) c

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem sticky (w : Nat) (l r : Entries) (seen : List String) (a : Config) (e : Error)
    (h : fileFields w l seen a = .error e) :
    fileFields w (l ++ r) seen a = .error e := by
  rw [append_fields,h]
  rfl

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem duplicate (w : Nat) (l r : Entries) (k : String) (v : Value) (a : Config)
    (p : fileFields w l [] defaults = .ok a) (h : k ∈ keysOf l) :
    loadRaw w (.ok (l ++ (k,v) :: r)) = .error (.duplicateKey k) := by
  change fileFields w (l ++ (k,v) :: r) [] defaults = _
  rw [append_fields,p]
  change fileFields w ((k,v) :: r) ((keysOf l).reverse ++ []) a = _
  have m : ((keysOf l).reverse ++ []).contains k = true := by simp [h]
  simp only [fileFields,ite_eq_left m]
  rfl

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem unique_keys (w : Nat) (l : Entries) (seen : List String) (a b : Config)
    (h : fileFields w l seen a = .ok b) (s : seen.Nodup) :
    ((keysOf l).reverse ++ seen).Nodup := by
  induction l generalizing seen a with
  | nil => exact s
  | cons p l ih =>
    obtain ⟨k,v⟩ := p
    by_cases m : k ∈ seen
    · have mem : seen.contains k = true := by simp [m]
      simp only [fileFields,ite_eq_left mem] at h
      contradiction
    · cases x : fileField w k v a with
      | error e => simp [fileFields,m,x,bind,Except.bind] at h
      | ok c =>
        simp [fileFields,m,x,bind,Except.bind] at h
        simpa [keysOf] using ih (k :: seen) c h (List.nodup_cons.mpr ⟨m,s⟩)

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem table_of_load (w : Nat) (s : Files) (a : Config)
    (h : loadRaw w (input s) = .ok a) :
    ∃ l, input s = .ok l ∧ (keysOf l).Nodup ∧ fileFields w l [] defaults = .ok a := by
  cases e : input s with
  | error k => rw [e] at h; contradiction
  | ok l =>
    rw [e] at h
    have x : fileFields w l [] defaults = .ok a := h
    exact ⟨l,rfl,by simpa using unique_keys w l [] defaults a x (by simp),x⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def Sized (w : Nat) (c : Config) : Prop :=
  c.maxProductStates ≤ w ∧ c.maxRepeat ≤ w ∧ c.timeoutMs < 2^64 ∧
  -(2^31 : Int) ≤ c.ciExitCode ∧ c.ciExitCode < 2^31

theorem defaults_fit (w : Nat) (h : 100000 ≤ w) : Sized w defaults := by
  simp only [Sized,defaults]
  omega

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem state_field (w : Nat) (v : Value) (a b : Config) :
    fileField w "max_product_states" v a = .ok b ↔
    ∃ n, v = .integer (Int.ofNat n) ∧ n ≤ w ∧ b = {a with maxProductStates := n} := by
  change (readNat w "max_product_states" v).bind
    (fun n => Except.ok {a with maxProductStates := n}) = .ok b ↔ _
  simp only [← and_assoc, ← read_ok w "max_product_states" v]
  cases readNat w "max_product_states" v <;> simp [Except.bind,eq_comm]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem repeat_field (w : Nat) (v : Value) (a b : Config) :
    fileField w "max_repeat" v a = .ok b ↔
    ∃ n, v = .integer (Int.ofNat n) ∧ n ≤ w ∧ b = {a with maxRepeat := n} := by
  change (readNat w "max_repeat" v).bind
    (fun n => Except.ok {a with maxRepeat := n}) = .ok b ↔ _
  simp only [← and_assoc, ← read_ok w "max_repeat" v]
  cases readNat w "max_repeat" v <;> simp [Except.bind,eq_comm]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem timeout_field (w : Nat) (v : Value) (a b : Config) :
    fileField w "timeout_ms" v a = .ok b ↔
    ∃ n, v = .integer (Int.ofNat n) ∧ n ≤ 2^64-1 ∧ b = {a with timeoutMs := n} := by
  change (readNat (2^64-1) "timeout_ms" v).bind
    (fun n => Except.ok {a with timeoutMs := n}) = .ok b ↔ _
  simp only [← and_assoc, ← read_ok (2^64-1) "timeout_ms" v]
  cases readNat (2^64-1) "timeout_ms" v <;> simp [Except.bind,eq_comm]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem exit_field (w : Nat) (v : Value) (a b : Config) :
    fileField w "ci_exit_code" v a = .ok b ↔
    ∃ i, v = .integer i ∧ -(2^31 : Int) ≤ i ∧ i < 2^31 ∧ b = {a with ciExitCode := i} := by
  cases v with
  | integer i =>
    change (if -(2^31 : Int) ≤ i ∧ i < 2^31 then Except.ok {a with ciExitCode := i}
      else Except.error (Error.numericRange "ci_exit_code")) = .ok b ↔ _
    split <;> simp_all [eq_comm]
  | _ => simp [fileField]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem dot_field (w : Nat) (v : Value) (a b : Config) :
    fileField w "dot_matches_newline" v a = .ok b ↔
    ∃ x, v = .boolean x ∧ b = {a with dotMatchesNewline := x} := by
  cases v <;> simp [fileField,pure,Except.pure,eq_comm]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem alphabet_field (w : Nat) (v : Value) (a b : Config) :
    fileField w "alphabet" v a = .ok b ↔
    (v = .text "ascii" ∧ b = {a with alphabet := .ascii}) ∨
    (v = .text "unicode" ∧ b = {a with alphabet := .unicode}) := by
  cases v with
  | text s =>
    by_cases h : s = "ascii"
    · subst s; simp [fileField,pure,Except.pure,eq_comm]
    by_cases k : s = "unicode"
    · subst s; simp [fileField,pure,Except.pure,eq_comm]
    simp [fileField,h,k]
  | _ => simp [fileField]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def schema : List String :=
  ["alphabet","max_product_states","timeout_ms","max_repeat","dot_matches_newline","ci_exit_code"]

theorem unknown (w : Nat) (k : String) (v : Value) (a : Config) (h : k ∉ schema) :
    fileField w k v a = .error (.unknownKey k) := by
  unfold fileField
  split <;> first | rfl | exact False.elim (h (by simp [schema]))

theorem allowed_key {w : Nat} {k : String} {v : Value} {a b : Config}
    (h : fileField w k v a = .ok b) : k ∈ schema := by
  by_contra bad
  rw [unknown _ _ _ _ bad] at h
  contradiction

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem field_preserves {w : Nat} {k : String} {v : Value} {a b : Config}
    (p : Sized w a) (h : fileField w k v a = .ok b) : Sized w b := by
  have known := allowed_key h
  simp only [schema,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (alphabet_field ..).mp h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact p
  · obtain ⟨_,_,bound,rfl⟩ := (state_field ..).mp h
    exact ⟨bound,p.2⟩
  · obtain ⟨_,_,bound,rfl⟩ := (timeout_field ..).mp h
    exact ⟨p.1,p.2.1,by dsimp; omega,p.2.2.2⟩
  · obtain ⟨_,_,bound,rfl⟩ := (repeat_field ..).mp h
    exact ⟨p.1,bound,p.2.2⟩
  · obtain ⟨_,_,rfl⟩ := (dot_field ..).mp h
    exact p
  · obtain ⟨_,_,lo,hi,rfl⟩ := (exit_field ..).mp h
    exact ⟨p.1,p.2.1,p.2.2.1,lo,hi⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem table_preserves (w : Nat) (l : Entries) (seen : List String) (a b : Config)
    (p : Sized w a) (h : fileFields w l seen a = .ok b) :
    Sized w b ∧ keysOf l ⊆ schema := by
  induction l generalizing a seen with
  | nil =>
    have e : Except.ok (ε := Error) a = .ok b := h
    cases e
    exact ⟨p,by simp [keysOf]⟩
  | cons q l ih =>
    obtain ⟨k,v⟩ := q
    by_cases m : k ∈ seen
    · have mem : seen.contains k = true := by simp [m]
      simp only [fileFields,ite_eq_left mem] at h
      contradiction
    · cases x : fileField w k v a with
      | error e => simp [fileFields,m,x,bind,Except.bind] at h
      | ok c =>
        simp [fileFields,m,x,bind,Except.bind] at h
        obtain ⟨bnd,sub⟩ := ih _ _ (field_preserves p x) h
        exact ⟨bnd,List.cons_subset.mpr ⟨allowed_key x,sub⟩⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem load_bound (w : Nat) (s : Files) (a : Config) (platform : 100000 ≤ w)
    (h : loadRaw w (input s) = .ok a) :
    Sized w a ∧ ∃ l, input s = .ok l ∧ (keysOf l).Nodup ∧ keysOf l ⊆ schema ∧ l.length ≤ 6 := by
  obtain ⟨l,e,nd,f⟩ := table_of_load w s a h
  obtain ⟨p,k⟩ := table_preserves w l _ _ _ (defaults_fit w platform) f
  have u := List.Subperm.length_le (List.subperm_of_subset nd k)
  exact ⟨p,l,e,nd,k,by simpa [keysOf,schema] using u⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def Typed (w : Nat) (o : Overrides) : Prop :=
  (∀ x, o.maxProductStates = some x → x ≤ w) ∧
  (∀ x, o.maxRepeat = some x → x ≤ w) ∧
  (∀ x, o.timeoutMs = some x → x < 2^64) ∧
  (∀ x, o.ciExitCode = some x → -(2^31 : Int) ≤ x ∧ x < 2^31)

theorem get_bound {α : Type} {p : α → Prop} (o : Option α) (x : α) (h : p x)
    (k : ∀ y, o = some y → p y) : p (o.getD x) := by
  cases o with
  | none => exact h
  | some v => exact k v rfl

theorem override_preserves (w : Nat) (a : Config) (o : Overrides) (h : Sized w a)
    (t : Typed w o) : Sized w (applyOverrides a o) := by
  exact ⟨get_bound (p := fun x => x ≤ w) _ _ h.1 t.1,
    get_bound (p := fun x => x ≤ w) _ _ h.2.1 t.2.1,
    get_bound (p := fun x => x < 2^64) _ _ h.2.2.1 t.2.2.1,
    get_bound (p := fun x : Int => -(2^31 : Int) ≤ x ∧ x < 2^31) _ _ h.2.2.2 t.2.2.2⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem certified (w : Nat) (s : Files) (o : Overrides) (c : Config)
    (platform : 100000 ≤ w) (typed : Typed w o) (ok : effective w s o = .ok c) :
    ValidConfig c ∧ Sized w c := by
  obtain ⟨a,h,v,rfl⟩ := (effective_ok ..).mp ok
  exact ⟨v,override_preserves w a o (load_bound w s a platform h).1 typed⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def alphaName : Alphabet → String
  | .ascii => "ascii"
  | .unicode => "unicode"

def encode (c : Config) : Entries :=
  [("alphabet",.text (alphaName c.alphabet)),
   ("max_product_states",.integer c.maxProductStates),
   ("timeout_ms",.integer c.timeoutMs),
   ("max_repeat",.integer c.maxRepeat),
   ("dot_matches_newline",.boolean c.dotMatchesNewline),
   ("ci_exit_code",.integer c.ciExitCode)]

theorem encoding_schema (c : Config) : keysOf (encode c) = schema ∧ (keysOf (encode c)).Nodup := by
  have e : keysOf (encode c) = schema := rfl
  exact ⟨e,by rw [e]; decide⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem step {w : Nat} {k : String} {v : Value} {a b c : Config} {l : Entries} {s : List String}
    (fresh : k ∉ s) (x : fileField w k v a = .ok b)
    (r : fileFields w l (k :: s) b = .ok c) :
    fileFields w ((k,v) :: l) s a = .ok c := by
  simp [fileFields,fresh,x,bind,Except.bind,r]

theorem decode (w : Nat) (c : Config) (h : Sized w c) :
    loadRaw w (.ok (encode c)) = .ok c := by
  change fileFields w (encode c) [] defaults = .ok c
  unfold encode
  refine step (b := {defaults with alphabet := c.alphabet}) (by decide) ((alphabet_field ..).mpr ?_) ?_
  · cases c.alphabet <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  refine step (by decide) ((state_field ..).mpr ⟨_,rfl,h.1,rfl⟩) ?_
  refine step (by decide) ((timeout_field ..).mpr ⟨_,rfl,by have := h.2.2.1; omega,rfl⟩) ?_
  refine step (by decide) ((repeat_field ..).mpr ⟨_,rfl,h.2.1,rfl⟩) ?_
  refine step (by decide) ((dot_field ..).mpr ⟨_,rfl,rfl⟩) ?_
  refine step (by decide) ((exit_field ..).mpr ⟨_,rfl,h.2.2.2.1,h.2.2.2.2,rfl⟩) ?_
  rfl

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem reusable (w : Nat) (s : Files) (o : Overrides) (c : Config)
    (platform : 100000 ≤ w) (typed : Typed w o) (ok : effective w s o = .ok c) :
    load w (.ok (encode c)) = .ok c := by
  obtain ⟨v,h⟩ := certified w s o c platform typed ok
  rw [load,decode w c h]
  exact (validate_exact ..).mpr ⟨v,rfl⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem replay_flags (w : Nat) (s : Files) (o : Overrides) (c : Config)
    (platform : 100000 ≤ w) (typed : Typed w o) (ok : effective w s o = .ok c) :
    resolve w (.ok (encode c)) o = .ok c := by
  obtain ⟨v,h⟩ := certified w s o c platform typed ok
  rw [resolve,decode w c h]
  change validate (applyOverrides c o) = .ok c
  obtain ⟨a,_,_,rfl⟩ := (effective_ok ..).mp ok
  rw [idempotent]
  exact (validate_exact ..).mpr ⟨v,rfl⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

abbrev Fields := Bool × Nat × Nat × Nat × Bool × Nat

def fields (c : Config) : Fields :=
  (decide (c.alphabet = .ascii),c.maxProductStates,c.timeoutMs,c.maxRepeat,
    c.dotMatchesNewline,c.ciExitCode.toNat)

def rebuild : Fields → Config
  | (a,s,t,r,d,e) => ⟨if a then .ascii else .unicode,s,t,r,d,e⟩

theorem rebuild_valid (c : Config) (h : ValidConfig c) : rebuild (fields c) = c := by
  have p : 0 ≤ c.ciExitCode := le_trans (by decide : (0 : Int) ≤ 1) h.1.1
  cases c with
  | mk a s t r d e =>
    change 0 ≤ e at p
    cases a <;> simp [rebuild,fields,Int.toNat_of_nonneg p]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

def displayForm : Form Fields :=
  pair (select (lit "alphabet = \"ascii\"\n") (lit "alphabet = \"unicode\"\n") (by decide))
  (pair (quantity (lit "max_product_states = ") '\n' (by decide) [])
  (pair (quantity (lit "timeout_ms = ") '\n' (by decide) [])
  (pair (quantity (lit "max_repeat = ") '\n' (by decide) [])
  (pair (select (lit "dot_matches_newline = true\n") (lit "dot_matches_newline = false\n") (by decide))
        (quantity (lit "ci_exit_code = ") '\n' (by decide) ['\n'])))))

def header (c : Config) := displayForm.emit (fields c)

def readHeader (xs : Text) : Option (Config × Text) := do
  let (v,t) ← displayForm.read xs
  let c ← (validate (rebuild v)).toOption
  return (c,t)

theorem header_inverse (c : Config) (h : ValidConfig c) (t : Text) :
    readHeader (header c ++ t) = some (c,t) := by
  simp only [readHeader,header,displayForm.inverse,Option.bind_eq_bind,Option.bind_some,
    rebuild_valid c h,(validate_exact c c).mpr ⟨h,rfl⟩]
  rfl

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem header_split {a b : Config} {x y : Text} (ha : ValidConfig a) (hb : ValidConfig b)
    (e : header a ++ x = header b ++ y) : a = b ∧ x = y := by
  have p := congrArg readHeader e
  simpa only [header_inverse a ha,header_inverse b hb,Option.some.injEq,Prod.mk.injEq] using p

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

def decodeDisplay (b : ByteArray) : Option Config := do
  let xs ← readText b
  let (c,t) ← readHeader xs
  if t = [] ∧ header c = xs then some c else none

theorem display_suffix (c : Config) (h : ValidConfig c) (t : Text) :
    decodeDisplay ((header c ++ t).utf8Encode) = if t = [] then some c else none := by
  rw [decodeDisplay,(text_iff ..).mpr rfl]
  simp only [Option.bind_eq_bind, Option.bind_some,header_inverse c h]
  by_cases p : t = [] <;> simp [p]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem display_iff (b : ByteArray) (c : Config) :
    decodeDisplay b = some c ↔ ValidConfig c ∧ b = (header c).utf8Encode := by
  constructor
  · intro h
    obtain ⟨xs,xsEq,k⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a,t⟩,p,q⟩ := Option.bind_eq_some_iff.mp k
    dsimp only at q
    split at q
    · rename_i eq
      cases q
      refine ⟨?_,by rw [eq.2]; exact (text_iff ..).mp xsEq⟩
      obtain ⟨⟨v,u⟩,_,z⟩ := Option.bind_eq_some_iff.mp p
      obtain ⟨b',ok,f⟩ := Option.bind_eq_some_iff.mp z
      change some (b',u) = some (c,t) at f
      have bc := (Prod.mk.inj (Option.some.inj f)).1
      rw [← bc]
      cases e : validate (rebuild v) with
      | error err => rw [e] at ok; contradiction
      | ok j =>
        rw [e] at ok
        change some j = some b' at ok
        rw [← Option.some.inj ok]
        obtain ⟨g,e'⟩ := (validate_exact ..).mp e
        exact e'.symm ▸ g
    · contradiction
  · rintro ⟨h,rfl⟩
    simpa using display_suffix c h []

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def Printable (c : Config) : Prop :=
  c.maxProductStates < 2^63 ∧ c.timeoutMs < 2^63 ∧ c.maxRepeat < 2^63

instance (c : Config) : Decidable (Printable c) := by unfold Printable; infer_instance

theorem unprintable (c : Config) : ¬ Printable c ↔
    2^63 ≤ c.maxProductStates ∨ 2^63 ≤ c.timeoutMs ∨ 2^63 ≤ c.maxRepeat := by
  unfold Printable
  omega

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

def wide (n : Nat) : Config := {defaults with timeoutMs := n}

theorem wide_boundary (n : Nat) (positive : 0 < n) (fits : n < 2^64) :
    ValidConfig (wide n) ∧ Sized (2^64-1) (wide n) ∧ (Printable (wide n) ↔ n < 2^63) := by
  simp only [wide,ValidConfig,Sized,Printable,defaults]
  omega

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

def detail (external : Error → String) : Error → String
  | .exitCode => "ci_exit_code must be between 1 and 255"
  | .stateLimit => "max_product_states must be greater than zero"
  | .repeatLimit => "max_repeat must be greater than zero"
  | .timeout => "timeout_ms must be greater than zero"
  | e => external e

def complaint (external : Error → String) (e : Error) : Text :=
  lit "configuration error: " ++ lit (detail external e) ++ ['\n']

def refusedProcess (external : Error → String) (e : Error) : Process :=
  inputError (utf (complaint external e))

theorem distinct_syntax (ext : Error → String) (e : Error) (x : SyntaxError) :
    refusedProcess ext e ≠ syntaxProcess x := by
  intro eq
  have t := (utf_inj (complaint ext e) (stderrText x)).mp (congrArg Process.err eq)
  have z := congrArg List.head? t
  change some 'c' = some 'i' at z
  contradiction

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem complaint_nonempty (ext : Error → String) (e : Error) :
    (refusedProcess ext e).err ≠ ByteArray.empty := by
  change utf (complaint ext e) ≠ _
  rw [Ne,utf_empty]
  exact List.cons_ne_nil _ _

theorem no_collision (ext : Error → String) (e : Error) (ci : CI) (s : Status) (b : ByteArray) :
    refusedProcess ext e ≠ report ci s b :=
  fun h => complaint_nonempty ext e (congrArg Process.err h)

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

def localError : Error → Bool
  | .exitCode | .stateLimit | .repeatLimit | .timeout => true
  | _ => false

theorem distinguish (ext : Error → String) (e f : Error)
    (a : localError e = true) (b : localError f = true) :
    refusedProcess ext e = refusedProcess ext f ↔ e = f := by
  constructor
  · intro h
    have t := (utf_inj (complaint ext e) (complaint ext f)).mp (congrArg Process.err h)
    simp only [complaint,List.append_left_inj,List.append_right_inj,lit,String.toList_inj] at t
    cases e <;> cases f <;> first | contradiction | rfl | (simp [detail] at t)
  · rintro rfl
    rfl

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

def renderFailure : Process :=
  ⟨3,ByteArray.empty,
    utf (lit "internal error while rendering configuration: out-of-range value for u64 type\n")⟩

def display (enabled : Bool) (c : Config) : Except Process ByteArray :=
  if enabled then
    if Printable c then .ok (utf (header c)) else .error renderFailure
  else .ok ByteArray.empty

theorem display_error (enabled : Bool) (c : Config) (x : Process) :
    display enabled c = .error x ↔ enabled = true ∧ ¬ Printable c ∧ x = renderFailure := by
  cases enabled <;> by_cases h : Printable c <;> simp [display,h,eq_comm]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem display_roundtrip (c : Config) (v : ValidConfig c) (b : ByteArray) :
    display true c = .ok b ↔ Printable c ∧ decodeDisplay b = some c := by
  rw [display_iff]
  by_cases h : Printable c <;> simp [display,h,v,utf,eq_comm]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

def printOnly (ext : Error → String) (result : Except Error Config) : Process :=
  match result with
  | .error e => refusedProcess ext e
  | .ok c =>
    match display true c with
    | .error x => x
    | .ok b => ⟨0,b,ByteArray.empty⟩

theorem print_codes (ext : Error → String) (r : Except Error Config) :
    ((printOnly ext r).code = 2 ↔ ∃ e, r = .error e) ∧
    ((printOnly ext r).code = 3 ↔ ∃ c, r = .ok c ∧ ¬ Printable c) ∧
    ((printOnly ext r).code = 0 ↔ ∃ c, r = .ok c ∧ Printable c) := by
  cases r with
  | error e => simp [printOnly,refusedProcess,inputError]
  | ok c => by_cases h : Printable c <;> simp [printOnly,display,h,renderFailure]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem inspect_print (w : Nat) (s : Files) (o : Overrides) (ext : Error → String) (c : Config) :
    let y := printOnly ext (effective w s o)
    (y.code = 0 ∧ decodeDisplay y.out = some c) ↔ effective w s o = .ok c ∧ Printable c := by
  dsimp only
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨a,p,q⟩ := (print_codes ..).2.2.mp z
    rw [p,printOnly,display,ite_eq_left (by rfl),ite_eq_left q] at h
    obtain ⟨_,_,v,rfl⟩ := (effective_ok ..).mp p
    simp only [utf,String.toByteArray_ofList] at h
    have d := (display_iff _ _).mpr ⟨v,rfl⟩
    cases Option.some.inj (d.symm.trans h)
    exact ⟨p,q⟩
  · rintro ⟨p,q⟩
    obtain ⟨_,_,v,rfl⟩ := (effective_ok ..).mp p
    rw [p,printOnly,display,ite_eq_left (by rfl),ite_eq_left q]
    exact ⟨rfl,(display_iff ..).mpr ⟨v,by simp [utf]⟩⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

def bare : Files := ⟨none,false,fun _ => .error .read⟩

theorem print_boundary (n : Nat) (lo : 2^63 ≤ n) (hi : n < 2^64) (ext : Error → String) :
    let r := effective (2^64-1) bare {timeoutMs := some n}
    r = .ok (wide n) ∧ printOnly ext r = renderFailure ∧
    display false (wide n) = .ok ByteArray.empty := by
  dsimp only
  obtain ⟨v,_,b⟩ := wide_boundary n (by omega) hi
  have h : effective (2^64-1) bare {timeoutMs := some n} = .ok (wide n) :=
    (validate_exact ..).mpr ⟨v,rfl⟩
  have k : ¬ Printable (wide n) := fun p => Nat.not_lt_of_le lo (b.mp p)
  rw [h]
  simp [printOnly,display,k]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI

abbrev Checked := {c : Config // ValidConfig c}

theorem valid_of_ok {w : Nat} {s : Files} {o : Overrides} {c : Config}
    (h : effective w s o = .ok c) : ValidConfig c := by
  obtain ⟨_,_,v,rfl⟩ := (effective_ok ..).mp h
  exact v

def check (w : Nat) (s : Files) (o : Overrides) : Except Error Checked :=
  match h : effective w s o with
  | .ok c => .ok ⟨c,valid_of_ok h⟩
  | .error e => .error e

theorem check_ok (w : Nat) (s : Files) (o : Overrides) (c : Checked) :
    check w s o = .ok c ↔ effective w s o = .ok c.val := by
  unfold check
  split <;> rename_i a h <;> simp [h,Subtype.ext_iff]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

theorem check_error (w : Nat) (s : Files) (o : Overrides) (e : Error) :
    check w s o = .error e ↔ Refused w s o e := by
  rw [← effective_error]
  unfold check
  split <;> rename_i a h <;> simp [h]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI

def policy (c : Checked) (r : Rule) : CI :=
  ⟨r,c.val.ciExitCode.toNat,by have := c.property.1; omega,by have := c.property.1; omega⟩

theorem policy_cast (c : Checked) (r : Rule) :
    configure r c.val.ciExitCode = some (policy c r) ∧
    ((UInt8.ofNat (policy c r).value).toNat : Int) = c.val.ciExitCode := by
  have h := c.property.1
  constructor
  · unfold configure
    split
    · rfl
    · omega
  · rw [cast_code]
    exact Int.toNat_of_nonneg (by omega)

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI

theorem policy_exit (c : Checked) (r : Rule) (v : Status) :
    ((exitCode (policy c r) v).toNat : Int) =
      (if fails r v then c.val.ciExitCode else 0) ∧
    (exitCode (policy c r) v ≠ 0 ↔
      (r = .no ∧ v = .no) ∨ (r = .unknown ∧ (v = .unknown ∨ v = .unsupported)) ∨
      (r = .nonYes ∧ v ≠ .yes)) := by
  refine ⟨?_,(exit_failure ..).trans (failure_cases r v)⟩
  rw [exit_value]
  change ((if fails r v then c.val.ciExitCode.toNat else 0 : Nat) : Int) = _
  split
  · exact Int.toNat_of_nonneg (le_trans (by decide : (0 : Int) ≤ 1) c.property.1.1)
  · rfl

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

structure Job where
  rs : RustNfaArena.Resources
  files : Files
  flags : Overrides
  pattern : String
  subject : String
  rule : Rule
  showConfig : Bool
  stats : Bool

def request (j : Job) (c : Checked) : Request :=
  ⟨sourceProfile j.rs.wordMax c.val,j.pattern,j.subject,c.val.maxProductStates,c.val.timeoutMs⟩

theorem request_limits (j : Job) (c : Checked) (h : Sized j.rs.wordMax c.val) :
    let q := request j c
    0 < q.cap ∧ q.cap ≤ j.rs.wordMax ∧ 0 < q.deadline ∧ q.deadline < 2^64 ∧
      0 < q.policy.maxRepeat ∧ q.policy.maxRepeat ≤ j.rs.wordMax :=
  ⟨c.property.2.1,h.1,c.property.2.2.2,h.2.2.1,c.property.2.2.1,h.2.1⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem identify (j : Job) (a b : Checked) (q : request j a = request j b)
    (e : policy a j.rule = policy b j.rule) : a = b := by
  have code := congrArg CI.value e
  change a.val.ciExitCode.toNat = b.val.ciExitCode.toNat at code
  have ia := a.property.1
  have ib := b.property.1
  have ci : a.val.ciExitCode = b.val.ciExitCode := by omega
  simp only [request,sourceProfile,Request.mk.injEq,RegexSourceLanguage.Policy.mk.injEq] at q
  apply Subtype.ext
  have ha := q.1.1
  have hd := q.1.2.1
  have hr := q.1.2.2.1
  have hs := q.2.2.2.1
  have ht := q.2.2.2.2
  change Config.mk a.val.alphabet a.val.maxProductStates a.val.timeoutMs a.val.maxRepeat
    a.val.dotMatchesNewline a.val.ciExitCode = Config.mk b.val.alphabet b.val.maxProductStates
    b.val.timeoutMs b.val.maxRepeat b.val.dotMatchesNewline b.val.ciExitCode
  rw [Config.mk.injEq]
  exact ⟨ha,hs,ht,hr,hd,ci⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

def Space (j : Job) (c : Checked) : Prop :=
  match RustParserAnchors.checkedWhole (request j c).policy j.pattern with
  | .error _ => True
  | .ok z => RustNfaCompile.BuildEnvelope j.rs [] z.expr ∧ j.subject.length ≤ MirLocals.maxWord

theorem space_iff (j : Job) (c : Checked) (p : 100000 ≤ j.rs.wordMax)
    (h : Sized j.rs.wordMax c.val) :
    Admissible j.rs (request j c) ↔ Space j c := by
  unfold Admissible Space
  simp only [request,sourceProfile]
  cases RustParserAnchors.checkedWhole _ _ <;> simp [show 1 ≤ j.rs.wordMax by omega,h.2.1]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

def resolveJob (j : Job) := check j.rs.wordMax j.files j.flags

theorem admitted (j : Job) (c : Checked) (p : 100000 ≤ j.rs.wordMax)
    (t : Typed j.rs.wordMax j.flags) (ok : resolveJob j = .ok c) (room : Space j c) :
    Admissible j.rs (request j c) :=
  (space_iff j c p (certified _ _ _ _ p t ((check_ok ..).mp ok)).2).mpr room

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem origin (j : Job) (c : Checked) (ok : resolveJob j = .ok c) :
    let q := request j c
    ∃ a, loadRaw j.rs.wordMax (input j.files) = .ok a ∧
      q.policy.alphabet = j.flags.alphabet.getD a.alphabet ∧
      q.policy.dotMatchesNewline = j.flags.dotMatchesNewline.getD a.dotMatchesNewline ∧
      q.policy.maxRepeat = j.flags.maxRepeat.getD a.maxRepeat ∧
      q.cap = j.flags.maxProductStates.getD a.maxProductStates ∧
      q.deadline = j.flags.timeoutMs.getD a.timeoutMs ∧
      ((policy c j.rule).value : Int) = j.flags.ciExitCode.getD a.ciExitCode := by
  obtain ⟨a,h,_,e⟩ := (effective_ok ..).mp ((check_ok ..).mp ok)
  have x : ((policy c j.rule).value : Int) = c.val.ciExitCode :=
    Int.toNat_of_nonneg (le_trans (by decide : (0 : Int) ≤ 1) c.property.1.1)
  dsimp only
  rw [x]
  simp only [request,e]
  exact ⟨a,h,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

def startup (ext : Error → String) (j : Job) : Except Process (Checked × ByteArray) :=
  match resolveJob j with
  | .error e => .error (refusedProcess ext e)
  | .ok c => (display j.showConfig c.val).map (fun b => (c,b))

theorem startup_ok (ext : Error → String) (j : Job) (c : Checked) (b : ByteArray) :
    startup ext j = .ok (c,b) ↔ resolveJob j = .ok c ∧ display j.showConfig c.val = .ok b := by
  cases h : resolveJob j with
  | error e => simp [startup,h]
  | ok a =>
    by_cases p : a = c
    · subst a
      cases d : display j.showConfig c.val <;> simp [startup,h,d,Except.map]
    · cases d : display j.showConfig a.val <;> simp [startup,h,d,Except.map,p]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI

def Early (ext : Error → String) (j : Job) (x : Process) : Prop :=
  (∃ e, Refused j.rs.wordMax j.files j.flags e ∧ x = refusedProcess ext e) ∨
  (∃ c, resolveJob j = .ok c ∧ j.showConfig = true ∧ ¬ Printable c.val ∧ x = renderFailure)

theorem startup_error (ext : Error → String) (j : Job) (x : Process) :
    startup ext j = .error x ↔ Early ext j x := by
  have e : ∀ k, Refused j.rs.wordMax j.files j.flags k ↔ resolveJob j = .error k :=
    fun k => (check_error ..).symm
  cases h : resolveJob j with
  | error k => simp only [startup,Early,e,h,Except.error.injEq,reduceCtorEq,false_and,exists_false,or_false,exists_eq_left']; exact eq_comm
  | ok c =>
    simp only [Early,e,h,reduceCtorEq,false_and,exists_false,false_or,
      Except.ok.injEq,exists_eq_left',← display_error,startup]
    cases display j.showConfig c.val <;> simp [Except.map]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI

theorem early_channels (ext : Error → String) (j : Job) (x : Process)
    (h : Early ext j x) :
    x.out = ByteArray.empty ∧ x.err ≠ ByteArray.empty ∧ (x.code = 2 ∨ x.code = 3) := by
  rcases h with ⟨e,_,rfl⟩|⟨_,_,_,_,rfl⟩
  · exact ⟨rfl,complaint_nonempty ext e,.inl rfl⟩
  · exact ⟨rfl,by decide +kernel,.inr rfl⟩

theorem blocked (ext : Error → String) (j : Job) (x : Process) (h : Early ext j x)
    (c : Checked) (b : ByteArray) : startup ext j ≠ .ok (c,b) := by
  rw [(startup_error ..).mpr h]
  exact nofun

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI

theorem can_start (ext : Error → String) (j : Job) (c : Checked) :
    (∃ b, startup ext j = .ok (c,b)) ↔ resolveJob j = .ok c ∧
    (j.showConfig = true → Printable c.val) := by
  cases p : j.showConfig <;> by_cases h : Printable c.val <;>
    simp [startup_ok,display,p,h]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI

def attach (b : ByteArray) (x : Process) : Process := { x with out := b ++ x.out }

theorem attached (b : ByteArray) (x : Process) :
    (attach b x).code = x.code ∧ (attach b x).err = x.err ∧
    (attach b x).out.size = b.size + x.out.size ∧
    (attach b x).out.extract 0 b.size = b := by
  exact ⟨rfl,rfl,ByteArray.size_append ..,by simp [attach,ByteArray.extract_append_size_left]⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI

theorem attach_inj (b : ByteArray) (x y : Process) : attach b x = attach b y ↔ x = y := by
  cases x
  cases y
  simp only [attach,Process.mk.injEq,ByteArray.append_right_inj]

theorem attach_empty (x : Process) : attach ByteArray.empty x = x := by
  simp [attach]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem unframe (a b : Checked) (x y : Text)
    (h : (header a.val).utf8Encode ++ x.utf8Encode = (header b.val).utf8Encode ++ y.utf8Encode) :
    a = b ∧ x = y := by
  rw [← List.utf8Encode_append,← List.utf8Encode_append] at h
  have k := (text_iff _ _).mpr h
  have v := (text_iff (header a.val ++ x).utf8Encode (header a.val ++ x)).mpr rfl
  obtain ⟨e,p⟩ := header_split a.property b.property (Option.some.inj (v.symm.trans k))
  exact ⟨Subtype.ext e,p⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI MatchReport

structure Runtime where
  debugBuild : Bool
  clock : Nat → Nat
  measured : Measured
  strict : Bool := false
  guardTiming : Bool := false

def body (engine : Engine) (j : Job) (t : Runtime) (c : Checked) :=
  executeReport engine j.rs t.debugBuild t.clock (request j c) t.measured (policy c j.rule)
    t.strict t.guardTiming j.stats

def execute (engine : Engine) (ext : Error → String) (j : Job) (t : Runtime) : Option Process :=
  match startup ext j with
  | .error x => some x
  | .ok (c,b) => (body engine j t c).map (attach b)

theorem preempt {ext : Error → String} {j : Job} {x : Process} (h : Early ext j x)
    (engine : Engine) (t : Runtime) : execute engine ext j t = some x := by
  rw [execute,(startup_error ..).mpr h]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI MatchReport

theorem no_process (engine : Engine) (ext : Error → String) (j : Job) (t : Runtime) :
    execute engine ext j t = none ↔
      ∃ c b, startup ext j = .ok (c,b) ∧ body engine j t c = none := by
  cases h : startup ext j with
  | error e => simp [execute,h]
  | ok z =>
    obtain ⟨c,b⟩ := z
    simp [execute,h]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI MatchReport

theorem produced (engine : Engine) (ext : Error → String) (j : Job) (t : Runtime) (x : Process) :
    execute engine ext j t = some x ↔ Early ext j x ∨
      ∃ c b y, startup ext j = .ok (c,b) ∧ body engine j t c = some y ∧ x = attach b y := by
  rw [← startup_error]
  cases h : startup ext j with
  | error e => simp [execute,h]
  | ok z =>
    obtain ⟨c,b⟩ := z
    simp [execute,h,eq_comm]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem silent_display (engine : Engine) (ext : Error → String) (j : Job) (t : Runtime)
    (c : Checked) (ok : resolveJob j = .ok c) (off : j.showConfig = false) :
    execute engine ext j t = body engine j t c := by
  have h := (startup_ok ext j c ByteArray.empty).mpr ⟨ok,by rw [off]; rfl⟩
  rw [execute,h]
  change (body engine j t c).map (attach ByteArray.empty) = body engine j t c
  cases body engine j t c <;> simp [attach_empty]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem printed (engine : Engine) (ext : Error → String) (j : Job) (t : Runtime)
    (c : Checked) (ok : resolveJob j = .ok c) (on : j.showConfig = true) (fits : Printable c.val) :
    execute engine ext j t = (body engine j t c).map (attach (header c.val).utf8Encode) := by
  have h := (startup_ok ext j c (header c.val).utf8Encode).mpr
    ⟨ok,by simp [display,on,fits,utf]⟩
  rw [execute,h]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem preempt_render (engine : Engine) (ext : Error → String) (j : Job) (t : Runtime)
    (c : Checked) (ok : resolveJob j = .ok c) (on : j.showConfig = true)
    (oversize : 2^63 ≤ c.val.maxProductStates ∨ 2^63 ≤ c.val.timeoutMs ∨ 2^63 ≤ c.val.maxRepeat) :
    execute engine ext j t = some renderFailure :=
  preempt (.inr ⟨c,ok,on,(unprintable ..).mpr oversize,rfl⟩) engine t

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem toggle (engine : Engine) (ext : Error → String) (j : Job) (t : Runtime)
    (c : Checked) (ok : resolveJob j = .ok c) :
    execute engine ext {j with showConfig := true} t =
      if Printable c.val then
        (execute engine ext {j with showConfig := false} t).map (attach (header c.val).utf8Encode)
      else some renderFailure := by
  rw [silent_display engine ext {j with showConfig := false} t c ok rfl]
  split
  · rename_i h
    exact printed engine ext {j with showConfig := true} t c ok rfl h
  · rename_i h
    exact preempt_render engine ext {j with showConfig := true} t c ok rfl ((unprintable ..).mp h)

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem resolve_ext (j : Job) (s : Files) (o : Overrides)
    (h : effective j.rs.wordMax j.files j.flags = effective j.rs.wordMax s o) :
    resolveJob j = resolveJob {j with files := s,flags := o} := by
  cases a : resolveJob j with
  | error e =>
    apply Eq.symm
    apply (check_error ..).mpr
    apply (effective_error ..).mp
    exact h.symm.trans ((effective_error ..).mpr ((check_error ..).mp a))
  | ok c =>
    exact ((check_ok _ s o c).mpr (h.symm.trans ((check_ok ..).mp a))).symm

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchJSON MatchCLI

theorem hidden (engine : Engine) (ext : Error → String) (j : Job) (t : Runtime)
    (s : Files) (a b : Config) (x : loadRaw j.rs.wordMax (input j.files) = .ok a)
    (y : loadRaw j.rs.wordMax (input s) = .ok b) (h : Agreement j.flags a b) :
    execute engine ext j t = execute engine ext {j with files := s} t := by
  have same := resolve_ext j s j.flags (resolution_congr _ _ _ _ _ _ x y h)
  have q : startup ext j = startup ext {j with files := s} := by
    unfold startup
    rw [same]
  rw [execute,execute,q]
  cases startup ext {j with files := s} <;> rfl

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI MatchReport

structure Evidence (j : Job) where
  cs : String
  ns : String
  analysis : String
  trace : String
  listing : String
  pinned : AnalysisFiles.extract cs ns analysis trace = AnalysisFiles.pinned
  image : listing = MirBlocks.listing
  platform : 100000 ≤ j.rs.wordMax
  typed : Typed j.rs.wordMax j.flags
  space : ∀ c, resolveJob j = .ok c → Space j c

theorem prepared {j : Job} (h : Evidence j) (t : Runtime) (c : Checked)
    (ok : resolveJob j = .ok c) : Ready j.rs t.debugBuild t.clock (request j c) :=
  ready h.cs h.ns h.analysis h.trace h.listing h.pinned h.image j.rs t.debugBuild t.clock _
    (admitted j c h.platform h.typed ok (h.space c ok))

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI MatchReport

theorem lowered {j : Job} (h : Evidence j) (ext : Error → String) (t : Runtime) :
    execute (Outer.interpret h.listing) ext j t = execute tableEngine ext j t := by
  unfold execute body
  rw [listing_engine _ h.image]

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI MatchReport

theorem body_lines {j : Job} (h : Evidence j) (t : Runtime) (c : Checked)
    (ok : resolveJob j = .ok c) :
    body tableEngine j t c =
      MatchLines.executeLines tableEngine j.rs t.debugBuild t.clock (request j c)
        t.measured (policy c j.rule) t.guardTiming j.stats :=
  execution_eq (prepared h t c ok) _ _ _ _ _

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI MatchReport

theorem strict_same {j : Job} (h : Evidence j) (ext : Error → String) (t : Runtime) (v : Bool) :
    execute tableEngine ext j {t with strict := v} = execute tableEngine ext j t := by
  cases p : startup ext j with
  | error e => rw [execute,execute,p]
  | ok z =>
    obtain ⟨c,b⟩ := z
    have ok := ((startup_ok ..).mp p).1
    rw [execute,execute,p]
    exact congrArg (Option.map (attach b))
      ((body_lines h {t with strict := v} c ok).trans (body_lines h t c ok).symm)

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI MatchReport

def outcome (j : Job) (t : Runtime) (c : Checked) :=
  ParserSites.prepareAt tableEngine j.rs t.debugBuild t.clock (request j c) t.measured

theorem body_domain {j : Job} (h : Evidence j) (t : Runtime) (c : Checked)
    (ok : resolveJob j = .ok c) :
    (∃ y, body tableEngine j t c = some y) ↔ ∃ o, outcome j t c = some o ∧ FitsTime o := by
  rw [body_lines h t c ok]
  constructor
  · rintro ⟨y,k⟩
    obtain ⟨o,p,e⟩ := (MatchLines.execution_iff ..).mp k
    exact ⟨o,p,(MatchLines.lines_domain ..).mp ⟨y,e⟩⟩
  · rintro ⟨o,p,f⟩
    obtain ⟨y,e⟩ := (MatchLines.lines_domain t.guardTiming j.stats (policy c j.rule) o).mpr f
    exact ⟨y,(MatchLines.execution_iff ..).mpr ⟨o,p,e⟩⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI MatchReport

def Certified (j : Job) (t : Runtime) (c : Checked) (y : Process) :=
  MatchLines.BoundLines ParserSites.keys tableEngine j.rs t.debugBuild t.clock
      (request j c) t.measured (policy c j.rule) t.guardTiming j.stats y ∧
  Attribution j.rs t.debugBuild t.clock (request j c) t.measured (policy c j.rule)
      t.guardTiming j.stats y

theorem certify {j : Job} (h : Evidence j) (t : Runtime) (c : Checked) (ok : resolveJob j = .ok c)
    (y : Process) (run : body tableEngine j t c = some y) : Certified j t c y := by
  have e := attributed (prepared h t c ok) t.measured (policy c j.rule) t.strict
    t.guardTiming j.stats y run
  rw [body_lines h t c ok] at run
  exact ⟨MatchLines.bound_lines _ rfl _ _ _ _ _ _ _ _ _ _ run,e⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI MatchReport

def codeFor (j : Job) (c : Checked) : Outcome → Int
  | .invalid _ => 2
  | .result r => if fails j.rule (status r) then c.val.ciExitCode else 0

theorem reported_code {j : Job} {t : Runtime} {c : Checked} {y : Process}
    (p : Certified j t c y) (b : ByteArray) :
    ∃ o, outcome j t c = some o ∧ FitsTime o ∧
      ((attach b y).code.toNat : Int) = codeFor j c o := by
  obtain ⟨_,o,k,_,_,f,z,_⟩ := p.1
  refine ⟨o,k,f,?_⟩
  rw [(attached b y).1,z]
  cases o with
  | invalid e => rfl
  | result r => exact (policy_exit c j.rule (status r)).1

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI MatchReport

def Emits (ext : Error → String) (j : Job) (t : Runtime) (x : Process)
    (c : Checked) (b : ByteArray) (y : Process) :=
  startup ext j = .ok (c,b) ∧ body tableEngine j t c = some y ∧ x = attach b y

theorem unique_origin {ext : Error → String} {j : Job} {t : Runtime} {x : Process}
    {c d : Checked} {b k : ByteArray} {y z : Process}
    (p : Emits ext j t x c b y) (q : Emits ext j t x d k z) :
    c = d ∧ b = k ∧ y = z := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (p.1.symm.trans q.1))
  exact ⟨rfl,rfl,Option.some.inj (p.2.1.symm.trans q.2.1)⟩

end RegexRel.MatchConfig

namespace RegexRel.MatchConfig

open RegexConfig

open MatchCLI MatchReport

def Published (ext : Error → String) (j : Job) (t : Runtime) (x : Process) : Prop :=
  ∃ c b y, Emits ext j t x c b y ∧
    (∀ d k z, Emits ext j t x d k z → c = d ∧ b = k ∧ y = z) ∧
    effective j.rs.wordMax j.files j.flags = .ok c.val ∧ Sized j.rs.wordMax c.val ∧
    (j.showConfig = true → Printable c.val ∧ decodeDisplay b = some c.val) ∧
    (j.showConfig = false → b = ByteArray.empty) ∧ Certified j t c y ∧
    ∃ o, outcome j t c = some o ∧ FitsTime o ∧ (x.code.toNat : Int) = codeFor j c o

theorem contract {j : Job} (h : Evidence j) (ext : Error → String) (t : Runtime) :
    execute (Outer.interpret h.listing) ext j t = execute tableEngine ext j t ∧
    (∀ v, execute tableEngine ext j {t with strict := v} = execute tableEngine ext j t) ∧
    (∀ x, execute tableEngine ext j t = some x ↔ Early ext j x ∨ Published ext j t x) ∧
    (∀ x, Early ext j x → ¬ Published ext j t x) := by
  refine ⟨lowered h ext t,strict_same h ext t,?_,?_⟩
  · intro x
    rw [produced]
    constructor
    · rintro (e | ⟨c,b,y,p,k,r⟩)
      · exact .inl e
      have z : Emits ext j t x c b y := ⟨p,k,r⟩
      obtain ⟨ok,d⟩ := (startup_ok ..).mp p
      have a := (check_ok ..).mp ok
      have cert := certify h t c ok y k
      refine .inr ⟨c,b,y,z,fun _ _ _ q => unique_origin z q,a,
        (certified _ _ _ _ h.platform h.typed a).2,?_,?_,cert,?_⟩
      · intro on
        rw [on] at d
        exact (display_roundtrip _ c.property _).mp d
      · intro off
        rw [off] at d
        exact (Except.ok.inj (show Except.ok (ε := Process) ByteArray.empty = .ok b from d)).symm
      · rw [r]
        exact reported_code cert b
    · rintro (e | ⟨c,b,y,q,_⟩)
      · exact .inl e
      · exact .inr ⟨c,b,y,q⟩
  · rintro x e ⟨c,b,y,q,_⟩
    exact blocked ext j x e c b q.1

end RegexRel.MatchConfig
