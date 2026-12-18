module

public import RegexRel.MatchJSON
public import RegexRel.RustParserAnchors
public import RegexRel.RustUnicodeSearchClassifier

@[expose] public section

namespace RegexRel.MatchCLI

open MatchJSON

inductive Status where
  | yes | no | unknown | unsupported
  deriving DecidableEq, Repr

inductive Rule where
  | never | no | unknown | nonYes
  deriving DecidableEq, Repr

def fails : Rule → Status → Bool
  | .never, _ => false
  | .no, v => v == .no
  | .unknown, v => v == .unknown || v == .unsupported
  | .nonYes, v => v != .yes

theorem failure_cases (f : Rule) (v : Status) :
    fails f v = true ↔ (f = .no ∧ v = .no) ∨
      (f = .unknown ∧ (v = .unknown ∨ v = .unsupported)) ∨
      (f = .nonYes ∧ v ≠ .yes) := by
  cases f <;> cases v <;> decide

theorem unresolved (f : Rule) : fails f .unsupported = fails f .unknown := by
  cases f <;> rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem distinct_rules (f g : Rule) :
    (∀ v, fails f v = fails g v) ↔ f = g := by
  constructor
  · intro h
    have a := h .no
    have b := h .unknown
    cases f <;> cases g <;> first | rfl | contradiction
  · rintro rfl v
    rfl

theorem same_profile (v w : Status) :
    (∀ f, fails f v = fails f w) ↔ v = w ∨
      (v = .unknown ∧ w = .unsupported) ∨ (v = .unsupported ∧ w = .unknown) := by
  constructor
  · intro h
    have a := h .no
    have b := h .unknown
    cases v <;> cases w <;> first | contradiction | decide
  · rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) f
    · rfl
    · exact (unresolved f).symm
    · exact unresolved f

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

structure CI where
  rule : Rule
  value : Nat
  pos : 1 ≤ value
  fits : value ≤ 255

def configure (f : Rule) (k : Int) : Option CI :=
  if h : 1 ≤ k.toNat ∧ k.toNat ≤ 255 then some ⟨f,k.toNat,h.1,h.2⟩ else none

theorem valid_config (f : Rule) (k : Int) :
    (configure f k).isSome = true ↔ 1 ≤ k ∧ k ≤ 255 := by
  unfold configure
  split <;> simp <;> omega

theorem cast_code (c : CI) : (UInt8.ofNat c.value).toNat = c.value := by
  rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt]
  have h := c.fits
  omega

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def exitCode (c : CI) (v : Status) : UInt8 :=
  if fails c.rule v then UInt8.ofNat c.value else 0

theorem exit_value (c : CI) (v : Status) : (exitCode c v).toNat =
    if fails c.rule v then c.value else 0 := by
  unfold exitCode
  split
  · exact cast_code c
  · rfl

theorem exit_failure (c : CI) (v : Status) : exitCode c v ≠ 0 ↔ fails c.rule v = true := by
  have h : UInt8.ofNat c.value ≠ 0 := by
    intro e
    have eq := cast_code c
    rw [e] at eq
    have := c.pos
    change 0 = c.value at eq
    omega
  unfold exitCode
  split <;> rename_i e <;> simp [e,h]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

structure Process where
  code : UInt8
  out : ByteArray
  err : ByteArray

def report (c : CI) (v : Status) (b : ByteArray) : Process := ⟨exitCode c v,b,ByteArray.empty⟩
def inputError (b : ByteArray) : Process := ⟨2,ByteArray.empty,b⟩

theorem channels (c : CI) (v : Status) (b e : ByteArray) :
    report c v b = inputError e ↔
      fails c.rule v = true ∧ c.value = 2 ∧ b = ByteArray.empty ∧ e = ByteArray.empty := by
  have h : exitCode c v = 2 ↔ fails c.rule v = true ∧ c.value = 2 := by
    rw [← UInt8.toNat_inj,exit_value]
    change (if fails c.rule v then c.value else 0) = 2 ↔ _
    split <;> rename_i a <;> simp [a]
  simp only [report,inputError,Process.mk.injEq,h,and_assoc]
  exact ⟨fun ⟨a,d,g,k⟩ => ⟨a,d,g,k.symm⟩,fun ⟨a,d,g,k⟩ => ⟨a,d,g,k.symm⟩⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def recode (c : CI) (v : Status) (x : Process) := {x with code := exitCode c v}

theorem recode_exact (a b : CI) (v : Status) (x : Process) :
    recode b v (recode a v x) = recode b v x ∧
    (recode b v x).out = x.out ∧ (recode b v x).err = x.err := ⟨rfl,rfl,rfl⟩

theorem report_eq (c : CI) (v w : Status) (a b : ByteArray) :
    report c v a = report c w b ↔ a = b ∧ fails c.rule v = fails c.rule w := by
  constructor
  · intro e
    have ec : exitCode c v = exitCode c w := congrArg Process.code e
    refine ⟨congrArg Process.out e,?_⟩
    have eq := (exit_failure c v).symm.trans ((show exitCode c v ≠ 0 ↔ exitCode c w ≠ 0
        by rw [ec]).trans (exit_failure c w))
    exact Bool.eq_iff_iff.mpr eq
  · rintro ⟨rfl,h⟩
    simp only [report,exitCode,h]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def fallback := "run 'regexrel syntax' for the supported subset"
def ensure (x : Option String) := some (x.getD fallback)

theorem completed (x : Option String) :
    ensure (ensure x) = ensure x ∧ ensure x ≠ none ∧
    (∀ h, x = some h → ensure x = some h) := by
  cases x <;> simp [ensure]

theorem default_iff (x : Option String) :
    ensure x = some fallback ↔ x = none ∨ x = some fallback := by
  cases x <;> simp [ensure]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

inductive Advice where
  | general | lower | overflow
  deriving DecidableEq

def help : Advice → String
  | .general => fallback
  | .lower => "use forms such as {2}, {2,}, or {2,5}"
  | .overflow => "use a smaller bound no greater than the platform usize maximum"

def trailer (a : Advice) := lit "\nhint: " ++ (lit (help a) ++ ['\n'])

theorem different (a b : Advice) : help a = help b ↔ a = b := by
  cases a <;> cases b <;> decide +kernel

theorem unambiguous (a b : Advice) (ne : a ≠ b) :
    apart (trailer a).reverse (trailer b).reverse = true := by
  cases a <;> cases b <;> first | contradiction | decide +kernel

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def readLast (xs : Text) : Option (Advice × Text) :=
  match cut (trailer .general).reverse xs with
  | some rest => some (.general,rest)
  | none => match cut (trailer .lower).reverse xs with
    | some rest => some (.lower,rest)
    | none => (cut (trailer .overflow).reverse xs).map (.overflow,·)

theorem wrong_hint {a b : Advice} (ne : a ≠ b) (rest : Text) :
    cut (trailer a).reverse ((trailer b).reverse ++ rest) = none := by
  unfold cut
  exact ite_eq_right (no_hit (unambiguous a b ne) _)

theorem last_inverse (a : Advice) (xs : Text) :
    readLast ((trailer a).reverse ++ xs) = some (a,xs) := by
  cases a with
  | general => rw [readLast,cut_emit]
  | lower =>
    rw [readLast,wrong_hint (a := .general) (by decide),cut_emit]
  | overflow =>
    rw [readLast,wrong_hint (a := .general) (by decide),wrong_hint (a := .lower) (by decide),
      cut_emit]
    rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def stripHint (xs : Text) := (readLast xs.reverse).map
  fun p => (String.ofList p.2.reverse,p.1)

theorem strip_inverse (s : String) (a : Advice) :
    stripHint (lit s ++ trailer a) = some (s,a) := by
  rw [stripHint,List.reverse_append,last_inverse,Option.map_some]
  simp [lit]

theorem message_eq (s t : String) (a b : Advice) :
    lit s ++ trailer a = lit t ++ trailer b ↔ s = t ∧ a = b := by
  constructor
  · intro h
    have e := congrArg stripHint h
    simpa only [strip_inverse,Option.some.injEq,Prod.mk.injEq] using e
  · rintro ⟨rfl,rfl⟩
    rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

structure Location where
  start : Nat
  stop : Nat
  deriving DecidableEq

def syntaxPrefix := lit "input error [syntax] at bytes "
def location : Form Location :=
  via (pair (quantity syntaxPrefix '.' (by decide) ['.']) (quantity [] ':' (by decide) [' ']))
    (fun l => (l.start,l.stop)) (fun (a,b) => ⟨a,b⟩) (by intro l; rfl)

theorem location_text (l : Location) :
    location.emit l = syntaxPrefix ++ (dec l.start ++ (lit ".." ++
      (dec l.stop ++ lit ": "))) := by
  change (syntaxPrefix ++ ((dec l.start ++ ['.']) ++ ['.'])) ++
    ((dec l.stop ++ [':']) ++ [' ']) = _
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem unique_location {x y : Location} {xs ys : Text}
    (h : location.emit x ++ xs = location.emit y ++ ys) :
    x.start = y.start ∧ x.stop = y.stop ∧ xs = ys := by
  obtain ⟨rfl,rfl⟩ := split_form location h
  exact ⟨rfl,rfl,rfl⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

structure SyntaxError where
  loc : Location
  message : String
  advice : Advice

def stderrText (e : SyntaxError) := location.emit e.loc ++ (lit e.message ++ trailer e.advice)
def readSyntax (xs : Text) : Option SyntaxError := do
  let (l,rest) ← location.read xs
  let (msg,a) ← stripHint rest
  return ⟨l,msg,a⟩

theorem syntax_inverse (e : SyntaxError) : readSyntax (stderrText e) = some e := by
  simp only [readSyntax,stderrText,location.inverse,Option.bind_eq_bind,
    Option.bind_some,strip_inverse,Option.pure_def]

theorem syntax_lf (e : SyntaxError) : (stderrText e).getLast? = some '\n' := by
  simp [stderrText,trailer]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

variable {α : Type}

def utf (xs : Text) := (String.ofList xs).toByteArray

def verify (emit : α → Text) (read : Text → Option α) (b : ByteArray) : Option α := do
  let xs ← readText b
  let x ← read xs
  if emit x = xs then some x else none

theorem verify_iff (emit : α → Text) (read : Text → Option α)
    (inverse : ∀ x, read (emit x) = some x) (b : ByteArray) (x : α) :
    verify emit read b = some x ↔ b = utf (emit x) := by
  constructor
  · intro h
    obtain ⟨xs,hb,hx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,_,e⟩ := Option.bind_eq_some_iff.mp hx
    split at e
    · rename_i good
      cases e
      rw [utf,String.toByteArray_ofList,good]
      exact (text_iff ..).mp hb
    · contradiction
  · rintro rfl
    rw [verify,utf,String.toByteArray_ofList,(text_iff ..).mpr rfl,Option.bind_eq_bind,Option.bind_some,
      inverse,Option.bind_eq_bind,Option.bind_some,ite_eq_left rfl]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def syntaxBytes (e : SyntaxError) := utf (stderrText e)
def syntaxDecode := verify stderrText readSyntax

theorem syntax_iff (b : ByteArray) (e : SyntaxError) :
    syntaxDecode b = some e ↔ b = syntaxBytes e := verify_iff _ _ syntax_inverse b e

theorem invalid_syntax (b : ByteArray) (h : ¬ b.IsValidUTF8) :
    syntaxDecode b = none := by
  rw [syntaxDecode,verify,malformed _ h,Option.bind_eq_bind,Option.bind_none]

theorem utf_empty (xs : Text) : utf xs = ByteArray.empty ↔ xs = [] := by
  change (String.ofList xs).toByteArray = "".toByteArray ↔ _
  rw [String.toByteArray_inj]
  exact ⟨fun h => by simpa using congrArg String.toList h,by rintro rfl; rfl⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem syntax_nonempty (e : SyntaxError) : syntaxBytes e ≠ ByteArray.empty := by
  intro h
  have nil := (utf_empty _).mp h
  have last := syntax_lf e
  rw [nil] at last
  contradiction

theorem disjoint (c : CI) (v : Status) (b : ByteArray) (e : SyntaxError) :
    report c v b ≠ inputError (syntaxBytes e) := by
  intro h
  exact syntax_nonempty e ((channels ..).mp h).2.2.2

theorem empty_rejected : syntaxDecode ByteArray.empty = none := by
  cases h : syntaxDecode ByteArray.empty with
  | none => rfl
  | some e => exact False.elim (syntax_nonempty e ((syntax_iff ..).mp h).symm)

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def syntaxProcess (e : SyntaxError) := inputError (syntaxBytes e)
def asSyntax (x : Process) :=
  if x.code = 2 ∧ x.out = ByteArray.empty then syntaxDecode x.err else none

theorem process_syntax (x : Process) (e : SyntaxError) :
    asSyntax x = some e ↔ x = syntaxProcess e := by
  rcases x with ⟨k,b,t⟩
  simp only [asSyntax,syntaxProcess,inputError,Process.mk.injEq]
  split
  · rename_i h
    rw [syntax_iff]
    simp [h.1,h.2]
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun p => h ⟨p.1,p.2.1⟩

theorem report_not_syntax (c : CI) (v : Status) (b : ByteArray) :
    asSyntax (report c v b) = none := by
  simp [asSyntax,report,empty_rejected]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem same_syntax (e f : SyntaxError) :
    syntaxProcess e = syntaxProcess f ↔
      e.loc = f.loc ∧ e.message = f.message ∧ e.advice = f.advice := by
  constructor
  · intro h
    have g := (process_syntax _ f).mpr h
    rw [(process_syntax _ e).mpr rfl] at g
    cases Option.some.inj g
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨a,b,c⟩
    exact congrArg syntaxProcess (by cases e; cases f; simp_all)

theorem syntax_rewrite (x : Process) (e : SyntaxError) (ok : asSyntax x = some e)
    (t : ByteArray) (ne : t ≠ x.err) : asSyntax {x with err := t} ≠ some e := by
  intro h
  have eq := ((process_syntax ..).mp h).trans ((process_syntax ..).mp ok).symm
  exact ne (congrArg Process.err eq)

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

inductive Tip where
  | general | group | suffix | escape | unicode
  deriving DecidableEq

def hint : Tip → String
  | .general => fallback
  | .group => "use a plain capturing group; capture identity has no semantic effect"
  | .suffix => "remove the suffix; language relations ignore backtracking preference"
  | .escape => "use a literal character, an escaped metacharacter, or a documented shorthand class"
  | .unicode => "use --alphabet unicode to analyze this literal"

def hintTag (s : String) : Tip :=
  if s = hint .group then .group else
  if s = hint .suffix then .suffix else
  if s = hint .escape then .escape else
  if s = hint .unicode then .unicode else .general

theorem tip_round (a : Tip) : hintTag (hint a) = a := by cases a <;> decide +kernel

theorem tip_unique (a b : Tip) (e : hint a = hint b) : a = b := by
  simpa only [tip_round] using congrArg hintTag e

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def lastString : Form String := ⟨quoted,readQuoted,quoted_inverse⟩
def tipValue := via lastString hint hintTag tip_round

theorem known_hint (s : String) (a : Tip) :
    parse tipValue (quoted s) = some a ↔ s = hint a := by
  rw [parse_iff]
  exact ⟨fun h => unique_form lastString h,fun h => congrArg quoted h⟩

theorem bad_hint (s : String) (h : ∀ a, s ≠ hint a) :
    parse tipValue (quoted s) = none := by
  cases e : parse tipValue (quoted s) with
  | none => rfl
  | some a => exact False.elim (h a ((known_hint ..).mp e))

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def hintProperty := wrap (lit "\n      \"hint\": ") tipValue (fun _ => (lit "\n    },\n"))

set_option maxRecDepth 4096 in
theorem hint_clear (a : Tip) : Clean (hintProperty.emit a) := by
  cases a <;> decide +kernel

theorem tip_split (a b : Tip) (x y : Text)
    (e : hintProperty.emit a ++ x = hintProperty.emit b ++ y) :
    a = b ∧ x = y := split_form hintProperty e

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def startKey := wrap (lit "\n      \"span_start\": ") commaNat (fun _ => [])

theorem startKey_clean (n : Nat) : Clean (startKey.emit n) :=
  clean_append (show Clean (lit "\n      \"span_start\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))
def stopKey := wrap (lit "\n      \"span_end\": ") commaNat (fun _ => [])

theorem stopKey_clean (n : Nat) : Clean (stopKey.emit n) :=
  clean_append (show Clean (lit "\n      \"span_end\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))

def spanKeys : Form Location :=
  via (pair startKey stopKey) (fun l => (l.start,l.stop))
    (fun (a,b) => ⟨a,b⟩) (by intro x; rfl)

theorem span_clean (l : Location) : Clean (spanKeys.emit l) :=
  clean_append (startKey_clean l.start) (stopKey_clean l.stop)

theorem swap_endpoints (a b : Nat) (h : a ≠ b) :
    spanKeys.emit ⟨a,b⟩ ≠ spanKeys.emit ⟨b,a⟩ := by
  intro e
  exact h (congrArg Location.start (unique_form spanKeys e))

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def topMsg := wrap (lit "\"UNSUPPORTED\",\n  \"diagnostic\": {\n    \"id\": \"RR_UNSUPPORTED\",\n    \"message\": ") field (fun _ => [])

theorem topMsg_clean (s : String) : Clean (topMsg.emit s) :=
  clean_append (show Clean (lit "\"UNSUPPORTED\",\n  \"diagnostic\": {\n    \"id\": \"RR_UNSUPPORTED\",\n    \"message\": ") by decide +kernel) (clean_append (field_clean s) (show Clean [] by decide +kernel))
def detailMsg := wrap (lit "\n    \"input\": \"regex\",\n    \"error\": {\n      \"kind\": \"unsupported\",\n      \"message\": ") field (fun _ => [])

theorem detailMsg_clean (s : String) : Clean (detailMsg.emit s) :=
  clean_append (show Clean (lit "\n    \"input\": \"regex\",\n    \"error\": {\n      \"kind\": \"unsupported\",\n      \"message\": ") by decide +kernel) (clean_append (field_clean s) (show Clean [] by decide +kernel))

def messages := pair topMsg detailMsg

theorem message_pair (a b c d : String) : messages.emit (a,b) = messages.emit (c,d) ↔
    a = c ∧ b = d := product_distinct _ _ _ _

theorem messages_clean (s t : String) : Clean (messages.emit (s,t)) :=
  clean_append (topMsg_clean _) (detailMsg_clean _)

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

structure Issue where
  message : String
  loc : Location
  tip : Tip

def expanded := pair messages (pair spanKeys hintProperty)
def details (x : Issue) := ((x.message,x.message),x.loc,x.tip)
def issue : Form Issue :=
  via expanded details (fun ((s,_),l,a) => ⟨s,l,a⟩) (by intro x; rfl)

theorem issue_exact (s t : String) (l : Location) (a : Tip) (x : Issue) :
    parse issue (expanded.emit ((s,t),l,a)) = some x ↔ s = t ∧ x = ⟨s,l,a⟩ := by
  rw [parse_iff]
  constructor
  · intro h
    have e : ((s,t),l,a) = details x := unique_form expanded h
    simp only [details,Prod.mk.injEq] at e
    rcases e with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem issue_clean (x : Issue) : Clean (issue.emit x) :=
  clean_append (messages_clean _ _) (clean_append (span_clean _) (hint_clear _))

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem unknown_apart (x : Issue) (b : Bool) (t u : Text) :
    issue.emit x ++ t ≠ decision.emit (.unknown b) ++ u := by
  intro e
  have h := congrArg (List.take 4) e
  change ['"','U','N','S'] = ['"','U','N','K'] at h
  contradiction

theorem issue_disjoint (x : Issue) (d : Decision) (t u : Text) :
    issue.emit x ++ t ≠ decision.emit d ++ u := by
  cases d with
  | unknown b => exact unknown_apart x b t u
  | yes s =>
    intro e
    have h : ['"','U'] = ['"','Y'] := congrArg (List.take 2) e
    contradiction
  | no s =>
    intro e
    have h : ['"','U'] = ['"','N'] := congrArg (List.take 2) e
    contradiction

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def zeros : Counters := ⟨0,0,0⟩
def early (n : Nat) : Phases := ⟨n,0,0,0,0⟩

theorem early_total (n r : Nat) : sum (early n) r = n + r := rfl

theorem early_fits (n r : Nat) :
    Fits128 (early n) r ↔ n < 2^128 ∧ r < 2^128 - n := by
  unfold Fits128
  rw [early_total]
  omega

theorem only_parse (t : Phases) :
    t = early t.parse ↔ sum t 0 = t.parse := by
  constructor
  · intro eq
    rw [eq]
    rfl
  · rcases t with ⟨p,b,a,e,v⟩
    intro eq
    change p + b + a + e + v + 0 = p at eq
    have hb : b = 0 := by omega
    have ha : a = 0 := by omega
    have he : e = 0 := by omega
    have hv : v = 0 := by omega
    subst b a e v
    rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

abbrev RawHead := ((String × String) × Location × Tip) × Settings ×
  Counters × (Nat × Nat × Bool) × Phases
def headSchema : Form RawHead :=
  wrap header (pair expanded (pair assumptions (pair counts (pair copied times)))) (fun _ => indent)
abbrev RawReport := RawHead × Nat × Nat × Bool
def schema : Form RawReport := pair headSchema (pair rField (pair tField ending))

theorem schema_eq (a b : RawReport) :
    schema.emit a = schema.emit b ↔ a = b :=
  ⟨unique_form schema,congrArg schema.emit⟩

theorem raw_head (a b : RawReport) (h : schema.emit a = schema.emit b) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 = b.2.2.2 := by
  rw [(schema_eq ..).mp h]
  exact ⟨rfl,rfl,rfl,rfl⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

structure Unsupported where
  issue : Issue
  config : Settings
  parsingMs : Nat
  renderingMs : Nat

def headOf (e : Unsupported) : RawHead :=
  (details e.issue,e.config,zeros,limits e.config,early e.parsingMs)

def expand (e : Unsupported) : RawReport :=
  (headOf e,e.renderingMs,e.parsingMs + e.renderingMs,e.config.dotNewline)

def collapseRaw (z : RawReport) : Unsupported :=
  let (((s,_),l,h),c,_,_,t) := z.1
  ⟨⟨s,l,h⟩,c,t.parse,z.2.1⟩

theorem restore (e : Unsupported) : collapseRaw (expand e) = e := rfl

def unsupported : Form Unsupported := via schema expand collapseRaw restore

theorem expansion_eq (x y : Unsupported) : expand x = expand y ↔ x = y := by
  exact ⟨fun h => congrArg collapseRaw h,congrArg expand⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def Consistent (z : RawReport) : Prop :=
  let (((s,t),_,_),c,k,l,v) := z.1
  s = t ∧ k = zeros ∧ l = limits c ∧ v = early v.parse ∧
    z.2.2.1 = v.parse + z.2.1 ∧ z.2.2.2 = c.dotNewline

theorem consistent_iff (z : RawReport) :
    Consistent z ↔ z = expand (collapseRaw z) := by
  rcases z with ⟨⟨⟨⟨s,t⟩,l,a⟩,c,k,m,v⟩,r,u,b⟩
  simp only [Consistent,expand,headOf,details,collapseRaw,Prod.mk.injEq,true_and,and_true]
  simp [eq_comm,and_assoc]

theorem consistent_image (e : Unsupported) : Consistent (expand e) :=
  (consistent_iff ..).mpr rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem raw_accept (z : RawReport) (x : Unsupported) :
    parse unsupported (schema.emit z) = some x ↔ z = expand x := by
  rw [parse_iff]
  exact schema_eq _ _

theorem raw_outcome (z : RawReport) :
    parse unsupported (schema.emit z) = some (collapseRaw z) ↔ Consistent z := by
  rw [raw_accept,consistent_iff]

theorem raw_reject (z : RawReport) :
    parse unsupported (schema.emit z) = none ↔ ¬ Consistent z := by
  constructor
  · intro e h
    rw [(raw_outcome ..).mpr h] at e
    contradiction
  · intro h
    cases e : parse unsupported (schema.emit z) with
    | none => rfl
    | some x =>
      rw [(raw_accept ..).mp e] at h
      exact False.elim (h (consistent_image x))

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem work_exact (i : Issue) (c : Settings) (k : Counters) (t : Phases) (r : Nat) :
    parse unsupported (schema.emit ((details i,c,k,limits c,t),r,sum t r,c.dotNewline)) = none
    ↔ k ≠ zeros ∨ sum t 0 ≠ t.parse := by
  rw [raw_reject]
  simp only [Consistent,details,only_parse,true_and,and_true]
  have a : sum t r = sum t 0 + r := rfl
  rw [a]
  by_cases h : sum t 0 = t.parse <;> simp [h]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem head_clean (x : Unsupported) : Clean (headSchema.emit (headOf x)) := by
  have a := clean_append (issue_clean x.issue) (clean_append (assumptions_clean x.config)
    (clean_append (counts_clean zeros)
      (clean_append (copied_clean x.config) (times_clean (early x.parsingMs)))))
  exact clean_append header_safe (clean_append a (show Clean indent by decide +kernel))

def headPiece (x : Unsupported) : MatchJSON.Fragment :=
  ⟨headSchema.emit (headOf x),head_clean x⟩

theorem independent (x : Unsupported) (y : Nat) :
    headPiece {x with renderingMs := y} = headPiece x := rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def baseText (e : Unsupported) (r : Nat) :=
  assembled (headPiece e) r (e.parsingMs + r) ('\n' :: semantics.emit e.config.dotNewline)

theorem assembled_text (e : Unsupported) :
    unsupported.emit e = baseText e e.renderingMs ++ ['\n'] := by
  let r := e.renderingMs
  change headSchema.emit (headOf e) ++ ((marker rendering ++ ((dec r ++ [',']) ++ indent)) ++
    ((marker total ++ ((dec (e.parsingMs + r) ++ ['\n']) ++ [])) ++
      ending.emit e.config.dotNewline)) = _
  simp only [r,baseText,assembled,headPiece,show gap = ',' :: indent from rfl,
    line_end,List.append_assoc,List.cons_append,List.nil_append]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def emitIssue (e : Unsupported) (old : Nat) :=
  (finalize (early e.parsingMs) old e.renderingMs (baseText e old)).map
    (fun xs => utf (xs ++ ['\n']))

def issueBytes (e : Unsupported) := utf (unsupported.emit e)

theorem refresh (e : Unsupported) (old r : Nat) :
    finalize (early e.parsingMs) old r (baseText e old) = some (baseText e r) :=
  finalize_eq (headPiece e) (early e.parsingMs) old r _

theorem emitted (e : Unsupported) (old : Nat) : emitIssue e old = some (issueBytes e) := by
  rw [emitIssue,refresh,Option.map_some,issueBytes,assembled_text]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def Ranges (e : Unsupported) (old : Nat) :=
  ∃ mid : Text,
    FirstEdit (marker rendering ++ dec old) (marker rendering ++ dec e.renderingMs)
      (baseText e old) mid ∧
    FirstEdit (marker total ++ dec (e.parsingMs + old))
      (marker total ++ dec (e.parsingMs + e.renderingMs)) mid (baseText e e.renderingMs)

theorem issue_ranges (e : Unsupported) (old : Nat) : Ranges e old := by
  have h := both_edits (headPiece e) old e.renderingMs (e.parsingMs + old)
    (e.parsingMs + e.renderingMs) ('\n' :: semantics.emit e.config.dotNewline)
  exact ⟨_,h.1,h.2⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def decodeIssue := verify unsupported.emit (parse unsupported)

theorem issue_iff (b : ByteArray) (e : Unsupported) : decodeIssue b = some e ↔ b = issueBytes e :=
  verify_iff _ _ (fun _ => (parse_iff ..).mpr rfl) _ _

theorem unsupported_round (e : Unsupported) (old : Nat) :
    (emitIssue e old).bind decodeIssue = some e := by
  rw [emitted,Option.bind_some]
  exact (issue_iff ..).mpr rfl

theorem utf_inj (x y : Text) : utf x = utf y ↔ x = y := by
  unfold utf
  rw [String.toByteArray_inj]
  exact ⟨fun h => by simpa using congrArg String.toList h,congrArg String.ofList⟩

theorem raw_bytes (z : RawReport) (x : Unsupported) :
    decodeIssue (utf (schema.emit z)) = some x ↔ z = expand x := by
  rw [issue_iff,issueBytes,utf_inj]
  exact schema_eq _ _

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem prefix_free (x y : Unsupported) (tail : ByteArray)
    (eq : issueBytes x ++ tail = issueBytes y) : x = y ∧ tail.size = 0 := by
  simp only [issueBytes,utf,String.toByteArray_ofList] at eq
  obtain ⟨xs,h⟩ := List.isPrefix_of_utf8Encode_append_eq_utf8Encode tail eq
  have e := (split_form unsupported (x := x) (y := y) (a := xs) (b := [])
    (by rw [h,List.append_nil])).1
  subst y
  have z := congrArg ByteArray.size eq
  rw [ByteArray.size_append] at z
  exact ⟨rfl,by omega⟩

theorem issue_truncated (e : Unsupported) (a b : ByteArray)
    (eq : a ++ b = issueBytes e) (h : b.size > 0) : decodeIssue a = none := by
  cases d : decodeIssue a with
  | none => rfl
  | some y =>
    rw [(issue_iff ..).mp d] at eq
    have := (prefix_free y e b eq).2
    omega

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def statTail := pair assumptions (pair counts (pair copied times))
def commonTail := pair rField (pair tField ending)

theorem early_head (e : Unsupported) :
    ∃ t, unsupported.emit e = header ++ (issue.emit e.issue ++ t) := by
  change ∃ t, (header ++ ((issue.emit e.issue ++ statTail.emit (headOf e).2) ++ indent)) ++
    commonTail.emit (expand e).2 = _
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

theorem ordinary_head (x : Document) :
    ∃ t, pretty x = header ++ (decision.emit x.pre.d ++ t) := by
  rw [← emit_pretty]
  change ∃ t, (header ++ ((decision.emit x.pre.d ++ statTail.emit (parts x.pre).2) ++ indent)) ++
    commonTail.emit (fields x).2 = _
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem no_overlap (e : Unsupported) (x : Document) : issueBytes e ≠ encode x := by
  obtain ⟨t,h⟩ := early_head e
  obtain ⟨u,k⟩ := ordinary_head x
  change utf (unsupported.emit e) ≠ utf (pretty x)
  rw [h,k,Ne,utf_inj,List.append_cancel_left_eq]
  exact issue_disjoint _ _ _ _

theorem exclusive (b : ByteArray) (x : Document) (h : decode b = some x) :
    decodeIssue b = none := by
  cases k : decodeIssue b with
  | none => rfl
  | some e =>
    exact False.elim (no_overlap e x (((issue_iff ..).mp k).symm.trans ((decode_iff ..).mp h)))

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

inductive Reply where
  | normal (x : Document)
  | declined (x : Unsupported)

def bytesOf : Reply → ByteArray
  | .normal x => encode x
  | .declined e => issueBytes e

def readReply (b : ByteArray) : Option Reply :=
  match decodeIssue b with
  | some e => some (.declined e)
  | none => (decode b).map .normal

theorem read_reply (b : ByteArray) (r : Reply) :
    readReply b = some r ↔ b = bytesOf r := by
  cases r with
  | normal x =>
    constructor
    · intro h
      unfold readReply at h
      split at h
      · cases h
      · obtain ⟨y,k,e⟩ := Option.map_eq_some_iff.mp h
        cases e
        exact (decode_iff ..).mp k
    · rintro rfl
      rw [bytesOf,readReply,exclusive _ _ (decode_encode x),decode_encode]
      rfl
  | declined e =>
    unfold readReply
    cases d : decodeIssue b with
    | none =>
      simp only [Option.map_eq_some_iff,bytesOf,← issue_iff,d]
      simp
    | some a => simp [bytesOf,← issue_iff,d,eq_comm]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem reply_line (r : Reply) :
    ∃ t : Text, bytesOf r = utf (t ++ ['\n']) := by
  cases r with
  | normal x =>
    exact ⟨beforePrint x.pre x.renderingMs,congrArg utf (newline x.pre x.renderingMs).symm⟩
  | declined e => exact ⟨_,congrArg utf (assembled_text e)⟩

theorem occupied (r : Reply) : bytesOf r ≠ ByteArray.empty := by
  obtain ⟨t,h⟩ := reply_line r
  rw [h,Ne,utf_empty]
  simp

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def statusOf : Decision → Status
  | .yes _ => .yes
  | .no _ => .no
  | .unknown _ => .unknown

def status : Reply → Status
  | .normal x => statusOf x.pre.d
  | .declined _ => .unsupported

def response (c : CI) (r : Reply) := report c (status r) (bytesOf r)

theorem failure_policy (c : CI) (r : Reply) :
    (response c r).code ≠ 0 ↔ (c.rule = .no ∧ status r = .no) ∨
      (c.rule = .unknown ∧ (status r = .unknown ∨ status r = .unsupported)) ∨
      (c.rule = .nonYes ∧ status r ≠ .yes) :=
  (exit_failure c _).trans (failure_cases ..)

theorem unsupported_fails (c : CI) (e : Unsupported) :
    (response c (.declined e)).code ≠ 0 ↔ c.rule = .unknown ∨ c.rule = .nonYes := by
  rw [failure_policy]
  simp [status]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def asReport (c : CI) (x : Process) : Option Reply := do
  let r ← readReply x.out
  if x.err = ByteArray.empty ∧ x.code = exitCode c (status r) then some r else none

theorem process_report (c : CI) (x : Process) (r : Reply) :
    asReport c x = some r ↔ x = response c r := by
  constructor
  · intro h
    obtain ⟨s,out,e⟩ := Option.bind_eq_some_iff.mp h
    split at e
    · rename_i a
      cases e
      rcases x with ⟨k,b,t⟩
      exact (Process.mk.injEq ..).mpr ⟨a.2,(read_reply ..).mp out,a.1⟩
    · cases e
  · rintro rfl
    simp only [asReport,response,report,(read_reply (bytesOf r) r).mpr rfl,
      Option.bind_eq_bind,Option.bind_some,and_self,ite_true]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

inductive Outcome where
  | result (r : Reply)
  | invalid (e : SyntaxError)

def deliver (c : CI) : Outcome → Process
  | .result r => response c r
  | .invalid e => syntaxProcess e

def inspectProcess (c : CI) (x : Process) : Option Outcome :=
  if x.err = ByteArray.empty then (asReport c x).map .result else (asSyntax x).map .invalid

theorem inspect_inverse (c : CI) (o : Outcome) :
    inspectProcess c (deliver c o) = some o := by
  cases o with
  | result r =>
    rw [deliver,inspectProcess,ite_eq_left (show (response c r).err = ByteArray.empty from rfl),(process_report ..).mpr rfl,Option.map_some]
  | invalid e =>
    rw [deliver,inspectProcess,ite_eq_right (show (syntaxProcess e).err ≠ ByteArray.empty from syntax_nonempty e),
      (process_syntax ..).mpr rfl,Option.map_some]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem inspect_iff (c : CI) (x : Process) (o : Outcome) :
    inspectProcess c x = some o ↔ x = deliver c o := by
  constructor
  · intro h
    unfold inspectProcess at h
    split at h
    · obtain ⟨r,a,rfl⟩ := Option.map_eq_some_iff.mp h
      exact (process_report ..).mp a
    · obtain ⟨e,a,rfl⟩ := Option.map_eq_some_iff.mp h
      exact (process_syntax ..).mp a
  · rintro rfl
    exact inspect_inverse _ _

theorem injective (c : CI) (x y : Outcome) :
    deliver c x = deliver c y ↔ x = y := by
  constructor
  · intro h
    simpa only [inspect_inverse,Option.some.injEq] using congrArg (inspectProcess c) h
  · exact congrArg _

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem one_channel (c : CI) (o : Outcome) :
    ((deliver c o).out = ByteArray.empty ↔ (deliver c o).err ≠ ByteArray.empty) ∧
    ((deliver c o).out ≠ ByteArray.empty ↔ (deliver c o).err = ByteArray.empty) := by
  cases o with
  | result r => simp [deliver,response,report,occupied r]
  | invalid e => simp [deliver,syntaxProcess,inputError,syntax_nonempty e]

theorem reject_channels (c : CI) (x : Process)
    (bad : x.out = ByteArray.empty ↔ x.err = ByteArray.empty) :
    inspectProcess c x = none := by
  cases h : inspectProcess c x with
  | none => rfl
  | some o =>
    rw [(inspect_iff ..).mp h] at bad
    have k := bad.symm.trans (one_channel c o).1
    have no : (deliver c o).err ≠ ByteArray.empty := fun a => k.mp a a
    exact False.elim (no (k.mpr no))

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def selected (c : CI) : Outcome → UInt8
  | .invalid _ => 2
  | .result r => exitCode c (status r)

theorem changed (c d : CI) (o : Outcome) :
    deliver d o = {deliver c o with code := selected d o} := by cases o <;> rfl

theorem recheck (c d : CI) (o : Outcome) :
    inspectProcess d (deliver c o) = some o ↔ selected c o = selected d o := by
  rw [inspect_iff]
  cases o with
  | invalid e => exact iff_of_true rfl rfl
  | result r => simp [deliver,response,report,selected]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def elapsed : Outcome → Nat
  | .invalid _ => 0
  | .result (.normal x) => sum x.pre.phases x.renderingMs
  | .result (.declined e) => e.parsingMs + e.renderingMs

def FitsTime (o : Outcome) := elapsed o < 2^128

theorem allowed_syntax (e : SyntaxError) : FitsTime (.invalid e) := by
  change 0 < 2^128
  decide

theorem allowed_early (e : Unsupported) :
    FitsTime (.result (.declined e)) ↔ e.parsingMs < 2^128 ∧
      e.renderingMs < 2^128 - e.parsingMs := early_fits _ _

theorem allowed_normal (x : Document) :
    FitsTime (.result (.normal x)) ↔ x.renderingMs < available x.pre.phases :=
  rendering_budget _ _

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def renderReply : Reply → Option ByteArray
  | .normal x => (printReport x.pre 0 x.renderingMs).map utf
  | .declined e => emitIssue e 0

def dispatch (c : CI) : Outcome → Option Process
  | .invalid e => some (syntaxProcess e)
  | .result r => (renderReply r).map (report c (status r))

theorem reply_rendered (r : Reply) : renderReply r = some (bytesOf r) := by
  cases r with
  | normal x => rw [renderReply,printed]; rfl
  | declined e => exact emitted e 0

theorem dispatched (c : CI) (o : Outcome) : dispatch c o = some (deliver c o) := by
  cases o with
  | result r => rw [dispatch,reply_rendered]; rfl
  | invalid e => rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def run (c : CI) (o : Outcome) : Option Process :=
  if elapsed o < 2^128 then dispatch c o else none

theorem run_iff (c : CI) (o : Outcome) (x : Process) :
    run c o = some x ↔ FitsTime o ∧ inspectProcess c x = some o := by
  rw [run,dispatched,inspect_iff,FitsTime]
  split <;> rename_i h <;>
    simp only [h, true_and, false_and, Option.some.injEq, reduceCtorEq, eq_comm]

theorem over_limit (c : CI) (o : Outcome) :
    run c o = none ↔ 2^128 ≤ elapsed o := by
  simp [run,dispatched]

theorem success (c : CI) (o : Outcome) (h : FitsTime o) :
    run c o = some (deliver c o) ∧ (run c o).bind (inspectProcess c) = some o := by
  have e := (run_iff c o _).mpr ⟨h,inspect_inverse c o⟩
  exact ⟨e,by rw [e,Option.bind_some,inspect_inverse]⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

theorem normal_run (c : CI) (x : Document) :
    run c (.result (.normal x)) = (stdout x).map (report c (statusOf x.pre.d)) := by
  by_cases ok : Fits128 x.pre.phases x.renderingMs
  · rw [(success c (.result (.normal x)) ok).1,(sent _ ok).1]
    rfl
  · have h := Nat.le_of_not_gt ok
    rw [(over_limit c (.result (.normal x))).mpr h,stdout,(checked_none x).mpr h]
    rfl

theorem issue_run (c : CI) (e : Unsupported) :
    run c (.result (.declined e)) = if e.parsingMs + e.renderingMs < 2^128 then
      (emitIssue e 0).map (report c .unsupported) else none := rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

def Accurate (c : CI) (o : Outcome) (x : Process) :=
  inspectProcess c x = some o ∧ x.code = selected c o ∧
  (x.err ≠ ByteArray.empty ↔ ∃ e, o = .invalid e) ∧
  (x.out ≠ ByteArray.empty ↔ ∃ r, o = .result r)

theorem accurate (c : CI) (o : Outcome) : Accurate c o (deliver c o) := by
  refine ⟨inspect_inverse ..,?_,?_,?_⟩
  · cases o <;> rfl
  · cases o with
    | invalid e => simp [deliver,syntaxProcess,inputError,syntax_nonempty e]
    | result r => simp [deliver,response,report]
  · cases o with
    | invalid e => simp [deliver,syntaxProcess,inputError]
    | result r => simp [deliver,response,report,occupied r]

theorem accuracy (c : CI) (o : Outcome) (x : Process) :
    run c o = some x ↔ FitsTime o ∧ Accurate c o x := by
  rw [run_iff]
  exact ⟨fun ⟨ok,h⟩ => ⟨ok,by rw [(inspect_iff ..).mp h]; exact accurate c o⟩,
    fun ⟨ok,h⟩ => ⟨ok,h.1⟩⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

def before (s : String) (n : Nat) := s.toByteArray.extract 0 n

theorem byte_size (xs : Text) : (utf xs).size = byteWidth xs := by
  rw [RustParserStream.byte_width_exact]
  rfl

theorem cut_offset (s : String) (i : Nat) :
    before s (currentOffset s i) = utf (s.toList.take i) := by
  have eq : s.toByteArray = utf (s.toList.take i) ++ utf (s.toList.drop i) := by
    simp only [utf,String.toByteArray_ofList,← List.utf8Encode_append,List.take_append_drop]
    rw [← String.toByteArray_ofList,String.ofList_toList]
  rw [before,eq]
  exact ByteArray.extract_append_eq_left (by rw [byte_size,RustParserStream.current_offset_exact])

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

def cursor (s : String) (off : Nat) :=
  ((readText (before s off)).getD []).length

theorem cursor_offset (s : String) (i : Nat) :
    cursor s (currentOffset s i) = min i s.toList.length := by
  rw [cursor,cut_offset,utf,String.toByteArray_ofList,(text_iff ..).mpr rfl]
  exact List.length_take

theorem offset_injective (s : String) {i j : Nat} (hi : i ≤ s.toList.length)
    (hj : j ≤ s.toList.length) (eq : currentOffset s i = currentOffset s j) : i = j := by
  have h := congrArg (cursor s) eq
  rwa [cursor_offset,cursor_offset,Nat.min_eq_left hi,Nat.min_eq_left hj] at h

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

def window (s : String) (span : Span) :=
  (s.toList.take (cursor s span.stop)).drop (cursor s span.start)

theorem window_span (s : String) (i j : Nat) :
    window s (sourceSpan s i j) = (s.toList.take j).drop i := by
  simp only [window,sourceSpan,cursor_offset]
  by_cases hj : j ≤ s.toList.length
  · rw [Nat.min_eq_left hj]
    by_cases hi : i ≤ s.toList.length
    · rw [Nat.min_eq_left hi]
    · rw [Nat.min_eq_right (by omega),List.drop_eq_nil_of_le, List.drop_eq_nil_of_le] <;>
        simp only [List.length_take] <;> omega
  · rw [Nat.min_eq_right (show s.toList.length ≤ j by omega),List.take_length,List.take_of_length_le (by omega)]
    by_cases hi : i ≤ s.toList.length
    · rw [Nat.min_eq_left hi]
    · rw [Nat.min_eq_right (by omega),List.drop_length,List.drop_eq_nil_of_le (by omega)]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

theorem window_one (s : String) (i : Nat) :
    window s (sourceSpan s i (i+1)) = s.toList[i]?.toList := by
  rw [window_span,List.drop_take]
  simp [List.take_one]

theorem window_end (s : String) (i : Nat) (h : s.toList.length ≤ i) :
    window s (sourceSpan s i (i+1)) = [] ∧
      (sourceSpan s i (i+1)).start = s.utf8ByteSize := by
  rw [window_one,List.getElem?_eq_none h]
  simp [sourceSpan,RustParserStream.current_offset_exact,List.take_of_length_le h,
    RustParserStream.byte_width_exact]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

theorem surrounded (a b c : Text) :
    let s := String.ofList (a ++ b ++ c)
    window s (sourceSpan s a.length (a.length + b.length)) = b := by
  dsimp only
  rw [window_span,String.toList_ofList,← List.length_append,List.take_left,List.drop_left]

def place (r : Span) : Location := ⟨r.start,r.stop⟩

theorem bounded (s : String) (i j : Nat) (h : i ≤ j) :
    let l := place (sourceSpan s i j)
    l.start ≤ l.stop ∧ l.stop ≤ s.utf8ByteSize := by
  have eq := RustParserStream.span_valid s i j h
  exact ⟨eq.1,eq.2.1⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def leading : Text → Option (ClassToken × Text)
  | [] => none
  | '\\' :: [] => none
  | '\\' :: c :: xs => some (.escaped c,xs)
  | c :: xs => some (.raw c,xs)

def Canonical : ClassToken → Prop
  | .raw c => c ≠ '\\'
  | .escaped _ => True

theorem leading_exact (a : ClassToken) (xs : Text) (h : Canonical a) :
    leading (a.spelling ++ xs) = some (a,xs) := by
  cases a with
  | escaped c => rfl
  | raw c =>
    change c ≠ '\\' at h
    simp [ClassToken.spelling,leading,h]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

theorem lead_sound (xs : Text) (a : ClassToken) (rest : Text)
    (h : leading xs = some (a,rest)) : xs = a.spelling ++ rest ∧ Canonical a := by
  unfold leading at h
  split at h
  · contradiction
  · contradiction
  · cases h
    exact ⟨rfl,True.intro⟩
  · rename_i c cs h₁ h₂
    cases h
    refine ⟨rfl,?_⟩
    change c ≠ '\\'
    rintro rfl
    cases rest with
    | nil => exact h₁ rfl rfl
    | cons d ds => exact h₂ d ds rfl rfl

theorem width_append (a b : Text) : byteWidth (a ++ b) = byteWidth a + byteWidth b := by
  simp only [RustParserStream.byte_width_exact,String.ofList_append,String.utf8ByteSize_append]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def firstFault (p : Policy) (a : ClassToken) : Option Diagnostic :=
  match a.meaning p true with
  | .error d => if d.category = .unsupported then some d else none
  | .ok _ => none

theorem first_fault (p : Policy) (a : ClassToken) (d : Diagnostic) :
    firstFault p a = some d ↔ a.meaning p true = .error d ∧ d.category = .unsupported := by
  unfold firstFault
  cases e : a.meaning p true with
  | ok val => simp
  | error code =>
    by_cases eq : code.category = .unsupported
    · simp only [eq,ite_true,Option.some.injEq,Except.error.injEq]
      exact ⟨fun x => ⟨x,x ▸ eq⟩,And.left⟩
    · simp only [eq,ite_false,reduceCtorEq,Except.error.injEq,false_iff]
      rintro ⟨rfl,h⟩; exact eq h

theorem fault_range (p : Policy) (a b : ClassToken) (d : Diagnostic)
    (h : firstFault p a = some d) :
    (RegexSourceLanguage.ClassItem.range a b).meaning p true = .error d := by
  rw [RegexSourceLanguage.ClassItem.meaning,(first_fault ..).mp h |>.1]
  rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def refocus (p : Policy) (e : Failure) (xs : Text) : Failure :=
  match leading xs with
  | some (a,'-' :: _) =>
    let mid := e.span.start + byteWidth a.spelling
    match firstFault p a with
    | some d => ⟨d,⟨e.span.start,mid⟩⟩
    | none =>
      if e.reason = .nonLiteralRange then ⟨e.reason,⟨mid,e.span.stop⟩⟩
      else ⟨e.reason,⟨mid+1,e.span.stop⟩⟩
  | _ => e

theorem left_first (p : Policy) (e : Failure) (a : ClassToken) (tail : Text)
    (ok : Canonical a) (d : Diagnostic) (bad : firstFault p a = some d) :
    refocus p e (a.spelling ++ '-' :: tail) =
      ⟨d,⟨e.span.start,e.span.start + byteWidth a.spelling⟩⟩ := by
  simp only [refocus,leading_exact _ _ ok,bad]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

theorem right_focus (p : Policy) (e : Failure) (a : ClassToken) (tail : Text)
    (ok : Canonical a) (good : firstFault p a = none) :
    let mid := e.span.start + byteWidth a.spelling
    refocus p e (a.spelling ++ '-' :: tail) =
      ⟨e.reason,⟨if e.reason = .nonLiteralRange then mid else mid + 1,e.span.stop⟩⟩ := by
  simp only [refocus,leading_exact _ _ ok,good]
  split <;> rfl

theorem range_width (s : Nat) (a b : Text) :
    s + byteWidth (a ++ '-' :: b) = (s + byteWidth a + 1) + byteWidth b := by
  rw [width_append,byteWidth,show '-'.utf8Size = 1 from rfl]
  omega

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

theorem contained (p : Policy) (e : Failure) (xs : Text)
    (h : e.span.stop = e.span.start + byteWidth xs) :
    let r := refocus p e xs
    e.span.start ≤ r.span.start ∧ r.span.start ≤ r.span.stop ∧ r.span.stop ≤ e.span.stop := by
  unfold refocus
  split
  · rename_i a rest read
    have same := (lead_sound _ _ _ read).1
    rw [same,range_width] at h
    split
    · dsimp only
      omega
    · split <;> dsimp only <;> omega
  · dsimp only
    omega

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def rewind : Text → Nat
  | [] => 0
  | c :: rest => if c = '{' then 1 else 1 + rewind rest

theorem rewind_exact (xs rest : Text) (plain : '{' ∉ xs) :
    rewind (xs ++ '{' :: rest) = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have ne : c ≠ '{' := by rintro rfl; exact plain (by simp)
    have tail : '{' ∉ xs := fun h => plain (List.mem_cons_of_mem c h)
    rw [List.cons_append,rewind,ite_eq_right ne,ih tail,List.length_cons]
    omega

theorem rewind_bound (xs : Text) : rewind xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih => rw [rewind,List.length_cons]; split <;> omega

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def openSpan (s : String) :=
  sourceSpan s (s.toList.length - rewind s.toList.reverse) s.toList.length

theorem open_span (a xs : Text) (plain : '{' ∉ xs) :
    openSpan (String.ofList (a ++ '{' :: xs)) =
      ⟨byteWidth a,byteWidth (a ++ '{' :: xs)⟩ := by
  have rev : '{' ∉ xs.reverse := by simpa using plain
  simp only [openSpan,String.toList_ofList,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.singleton_append,rewind_exact _ _ rev,List.length_reverse]
  rw [show (a ++ '{' :: xs).length - (xs.length+1) = a.length from by
    rw [List.length_append,List.length_cons]; omega]
  simp only [sourceSpan,RustParserStream.current_offset_exact,String.toList_ofList,
    List.take_left,List.take_length]

theorem open_valid (s : String) : (openSpan s).start ≤ (openSpan s).stop ∧
    (openSpan s).stop ≤ s.utf8ByteSize := bounded _ _ _ (Nat.sub_le _ _)

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def refineFailure (p : Policy) (s : String) (e : Failure) : Failure :=
  match e.reason with
  | .malformedCount =>
    if e.span.start = s.utf8ByteSize then ⟨.malformedCount,openSpan s⟩ else e
  | .trailingBackslash | .nonLiteralRange | .unknownEscape | .nonAlphabetLiteral | .backreference =>
    refocus p e (window s e.span)
  | _ => e

theorem correct_eof (p : Policy) (a xs : Text) (plain : '{' ∉ xs) :
    let s := String.ofList (a ++ '{' :: xs)
    refineFailure p s ⟨.malformedCount,⟨s.utf8ByteSize,s.utf8ByteSize⟩⟩ =
      ⟨.malformedCount,⟨byteWidth a,s.utf8ByteSize⟩⟩ := by
  simp only [refineFailure,ite_true,open_span a xs plain,
    RustParserStream.byte_width_exact (a ++ '{' :: xs)]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

theorem narrowed_reason (p : Policy) (e : Failure) (xs : Text) :
    (refocus p e xs).reason = e.reason ∨
    (refocus p e xs).reason.category = .unsupported := by
  unfold refocus
  split
  · split
    · rename_i d h
      exact Or.inr ((first_fault ..).mp h).2
    · split <;> exact Or.inl rfl
  · exact Or.inl rfl

set_option maxHeartbeats 900000 in
theorem changed_category (p : Policy) (s : String) (e : Failure)
    (h : (refineFailure p s e).reason.category ≠ e.reason.category) :
    e.reason = .trailingBackslash ∧ (refineFailure p s e).reason.category = .unsupported := by
  have f := narrowed_reason p e (window s e.span)
  rcases e with ⟨d,l⟩
  cases d <;> simp only [refineFailure] at h ⊢
  all_goals try exact False.elim (h rfl)
  all_goals try split at h <;> exact False.elim (h rfl)
  all_goals rcases f with eq | eq
  all_goals first | exact False.elim (h (congrArg Diagnostic.category eq)) |
    exact False.elim (h eq) | exact ⟨True.intro,eq⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

theorem priority_case (p : Policy) (a : Text) :
    let xs := ['\\','q','-','\\']
    let s := String.ofList (a ++ xs ++ [])
    let l := sourceSpan s a.length (a.length + xs.length)
    refineFailure p s ⟨.trailingBackslash,l⟩ =
      ⟨.unknownEscape,⟨l.start,l.start+2⟩⟩ := by
  dsimp only
  rw [refineFailure]
  change refocus p _ (window _ _) = _
  rw [surrounded]
  exact left_first p _ (.escaped 'q') ['\\'] True.intro .unknownEscape rfl

theorem hyphen_case (p : Policy) (start stop : Nat) :
    refocus p ⟨.nonLiteralRange,⟨start,stop⟩⟩ ['\\','d','-','z'] =
    ⟨.nonLiteralRange,⟨start+2,stop⟩⟩ := by
  exact right_focus p _ (.escaped 'd') ['z'] True.intro rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def debug (c : Char) :=
  let v := RustDebugChar.ofChar c
  RustDebugChar.encode (RustUnicodeSearchClassifier.binaryPolicy v) v

theorem debug_round (c : Char) (tail : Text) :
    RustDebugChar.parse (debug c ++ tail) = some (RustDebugChar.ofChar c,tail) :=
  RustDebugChar.parse_encode_append _ _ _

theorem debug_unique (a b : Char) (xs ys : Text) (e : debug a ++ xs = debug b ++ ys) :
    a = b ∧ xs = ys := by
  have h := congrArg RustDebugChar.parse e
  simp only [debug_round,Option.some.injEq,Prod.mk.injEq] at h
  exact ⟨by simpa using congrArg RustDebugChar.toChar h.1,h.2⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def reversed (a b : Char) := String.ofList
  (lit "reversed character range " ++ (debug a ++ '-' :: debug b))

theorem range_unique (a b c d : Char) : reversed a b = reversed c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have e := congrArg String.toList h
    simp only [reversed,String.toList_ofList,List.append_cancel_left_eq] at e
    obtain ⟨eq,hs⟩ := debug_unique _ _ _ _ e
    have hb : debug b ++ [] = debug d ++ [] := by simpa using (List.cons.inj hs).2
    exact ⟨eq,(debug_unique _ _ _ _ hb).1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def literalOf (p : Policy) (t : ClassToken) : Char :=
  match t.meaning p true with
  | .ok (.literal c) => c
  | _ => '?'

def rangeMessage (p : Policy) (xs : Text) : String :=
  match leading xs with
  | some (a,'-' :: rest) =>
    match leading rest with
    | some (b,_) => reversed (literalOf p a) (literalOf p b)
    | none => "unterminated character class"
  | _ => "unterminated character class"

theorem range_message (p : Policy) (a b : ClassToken) (x y : Char)
    (ca : Canonical a) (cb : Canonical b)
    (ha : a.meaning p true = .ok (.literal x)) (hb : b.meaning p true = .ok (.literal y)) :
    rangeMessage p (a.spelling ++ '-' :: b.spelling) = reversed x y := by
  have t := leading_exact b [] cb
  rw [List.append_nil] at t
  simp only [rangeMessage,leading_exact _ _ ca,t,literalOf,ha,hb]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def limitText (maximum lo : Nat) (hi : Option Nat) :=
  let bound := match hi with
    | none => "lower bound " ++ toString lo
    | some n => "upper bound " ++ toString n
  "repetition " ++ bound ++ " exceeds configured max_repeat " ++ toString maximum

theorem over_repeat (p : Policy) (lo : Nat) (hi : Option Nat) :
    RegexSourceLanguage.enforceRepeat p lo hi = .error .repeatLimit ↔
      match hi with
      | none => p.maxRepeat < lo
      | some n => lo ≤ n ∧ p.maxRepeat < n := by
  cases hi with
  | none => simp [RegexSourceLanguage.enforceRepeat]
  | some n =>
    simp only [RegexSourceLanguage.enforceRepeat]
    split <;> rename_i h <;> simp [h]
    omega

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def limitBody (m : Nat) (body : Text) : String :=
  let lower := body.takeWhile Char.isDigit
  let lo := value lower
  match body.drop lower.length with
  | ',' :: rest =>
    let upper := rest.takeWhile Char.isDigit
    limitText m lo (if upper.isEmpty then none else some (value upper))
  | _ => limitText m lo (some lo)

theorem digits_split (n : Nat) (sep : Char) (xs : Text) (h : sep.isDigit = false) :
    (dec n ++ sep :: xs).takeWhile Char.isDigit = dec n ∧
    (dec n ++ sep :: xs).drop (dec n).length = sep :: xs := by
  exact ⟨congrArg Prod.fst (scan_append (dec n) sep xs (digits n).2 h),List.drop_left⟩

theorem exact_limit (m n : Nat) : limitBody m (dec n ++ ['}']) = limitText m n (some n) := by
  obtain ⟨h,k⟩ := digits_split n '}' [] (by decide)
  simp only [limitBody,h,k,value_dec]
  rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

theorem open_limit (m n : Nat) : limitBody m (dec n ++ [',','}']) = limitText m n none := by
  obtain ⟨h,k⟩ := digits_split n ',' ['}'] (by decide)
  simp only [limitBody,h,k,value_dec]
  rfl

theorem bounded_limit (m n t : Nat) :
    limitBody m (dec n ++ ',' :: (dec t ++ ['}'])) = limitText m n (some t) := by
  obtain ⟨h,k⟩ := digits_split n ',' (dec t ++ ['}']) (by decide)
  have e := (digits_split t '}' [] (by decide)).1
  have ne : (dec t).isEmpty = false := List.isEmpty_eq_false_iff.mpr (digits t).1
  simp only [limitBody,h,k,e,value_dec,ne,Bool.false_eq_true,ite_false]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def inCount (p : Policy) (pre : Text) :=
  let s := String.ofList pre
  match RustParserRecursive.wholeRun p s with
  | .ok _ => false
  | .error e => e.reason == Diagnostic.malformedCount && e.span.start == s.utf8ByteSize

def afterComma (pre : Text) :=
  (pre.reverse.dropWhile Char.isDigit).head? == some ','

theorem comma_suffix (pre : Text) (n : Nat) : afterComma (pre ++ ',' :: (dec n).reverse) = true := by
  have h := congrArg Prod.snd (scan_append (dec n) ',' pre.reverse (digits n).2 (by decide))
  change (dec n ++ ',' :: pre.reverse).dropWhile Char.isDigit = ',' :: pre.reverse at h
  simp only [afterComma,List.reverse_append,List.reverse_cons,List.reverse_reverse,
    List.append_assoc,List.singleton_append,h]
  rfl

theorem open_count (p : Policy) (pre : Text) (r : Failure)
    (h : RustParserRecursive.wholeRun p (String.ofList pre) = .error r) :
    inCount p pre = true ↔ r.reason = .malformedCount ∧
      r.span.start = byteWidth pre := by
  simp [inCount,h,RustParserStream.byte_width_exact]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def showChar (c : Char) := String.ofList (debug c)

def wrongClose (comma : Bool) (c : Char) :=
  (if comma then "expected '}', found " else "expected ',' or '}', found ") ++ showChar c

def countDetail (p : Policy) (pre xs : Text) : String × Advice :=
  match xs with
  | [c] => if c = '{' ∧ inCount p pre = false then
      ("expected a decimal lower bound after '{'",.lower)
    else (wrongClose (afterComma pre) c,.general)
  | _ => ("unterminated repetition",.general)

theorem lower_iff (p : Policy) (pre xs : Text) :
    (countDetail p pre xs).2 = .lower ↔ xs = ['{'] ∧ inCount p pre = false := by
  unfold countDetail
  split
  · split <;> rename_i h <;> simp_all
  · rename_i h
    exact iff_of_false (by decide) (fun e => h '{' e.1)

theorem unfinished (p : Policy) (pre : Text) (a b : Char) (xs : Text) :
    countDetail p pre (a::b::xs) = ("unterminated repetition",.general) := rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

open RustParserAnchors (AnchorErrorKind validateAnchors checkedWhole)

def anchorKind (p : Policy) (s : String) :=
  match RustParserRecursive.wholeRun p s with
  | .error _ => AnchorErrorKind.nested
  | .ok y => ((validateAnchors y.expr).map RustParserAnchors.AnchorError.kind).getD AnchorErrorKind.nested

def anchorText : AnchorErrorKind → String
  | .start => "'^' is only supported at the beginning of the whole regex"
  | .finish => "'$' is only supported at the end of the whole regex"
  | .nested => "anchors are only supported at the outer full-expression boundary"

theorem anchor_failure (p : Policy) (s : String) (y : RustParserRecursive.Parsed)
    (e : RustParserAnchors.AnchorError) (h : RustParserRecursive.wholeRun p s = .ok y)
    (bad : validateAnchors y.expr = some e) :
    checkedWhole p s = .error ⟨.anchorPosition,e.span⟩ ∧ anchorKind p s = e.kind := by
  rw [checkedWhole,anchorKind,h]
  simp only [bind,Except.bind,bad]
  exact ⟨rfl,rfl⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def unsupportedEscape (c : Char) := "escape \\" ++ String.singleton c ++ " is not supported"
def outside (c : Char) :=
  "non-ASCII literal " ++ showChar c ++ " is outside the configured ASCII alphabet"

theorem exact_escape (c d : Char) :
    unsupportedEscape c = unsupportedEscape d ↔ c = d := by
  simp [unsupportedEscape]

theorem exact_literal (c d : Char) : outside c = outside d ↔ c = d := by
  constructor
  · intro h
    have e := congrArg String.toList h
    simp only [outside,showChar,String.toList_append,String.toList_ofList,
      List.append_cancel_left_eq,List.append_cancel_right_eq] at e
    exact (debug_unique c d [] [] (by rw [e])).1
  · rintro rfl
    rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

inductive Rejection where
  | invalid (e : SyntaxError)
  | declined (i : Issue)

def severity : Rejection → RegexSourceLanguage.ErrorCategory
  | .invalid _ => .syntax
  | .declined _ => .unsupported

def locationOf : Rejection → Location
  | .invalid e => e.loc
  | .declined i => i.loc

def messageOf : Rejection → String
  | .invalid e => e.message
  | .declined i => i.message

def guidance : Rejection → String
  | .invalid e => help e.advice
  | .declined i => hint i.tip

theorem rejection_fields (a b : Rejection) :
    a = b ↔ severity a = severity b ∧ locationOf a = locationOf b ∧
      messageOf a = messageOf b ∧ guidance a = guidance b := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro ⟨k,l,m,h⟩
    cases a with
    | invalid x =>
      cases b with
      | declined _ => contradiction
      | invalid y =>
        exact congrArg Rejection.invalid ((SyntaxError.mk.injEq ..).mpr ⟨l,m,(different ..).mp h⟩)
    | declined x =>
      cases b with
      | invalid _ => contradiction
      | declined y =>
        exact congrArg Rejection.declined ((Issue.mk.injEq ..).mpr ⟨m,l,tip_unique _ _ h⟩)

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def explain (p : Policy) (s : String) (e : Failure) : Rejection :=
  let loc := place e.span
  let xs := window s e.span
  let c := xs.head?.getD '?'
  let last := xs.getLast?.getD '?'
  let bad := fun msg a => Rejection.invalid ⟨loc,msg,a⟩
  let unsupportedMsg := fun msg a => Rejection.declined ⟨msg,loc,a⟩
  match e.reason with
  | .missingAtom => bad ("quantifier " ++ showChar c ++ " has no preceding atom") .general
  | .unmatchedGroup => bad (if c = ')' then "unexpected character ')'" else "unterminated group") .general
  | .unterminatedClass => bad "unterminated character class" .general
  | .trailingBackslash => bad "trailing backslash" .general
  | .malformedCount =>
    let pair := countDetail p (s.toList.take (cursor s e.span.start)) xs
    bad pair.1 pair.2
  | .countOverflow => bad "repetition bound overflows the representable range" .overflow
  | .reversedCount => bad "repetition upper bound is smaller than lower bound" .general
  | .repeatedQuantifier =>
    bad ("multiple quantifiers are not allowed; found " ++ showChar c) .general
  | .reversedRange => bad (rangeMessage p xs) .general
  | .groupPrefix => unsupportedMsg
      "lookaround, inline flags, and non-capturing group prefixes are not supported" .group
  | .lazyOrPossessive => unsupportedMsg
      ("lazy or possessive quantifier suffix " ++ showChar c ++ " is not supported") .suffix
  | .backreference =>
    unsupportedMsg "backreferences are not regular and are not supported" .general
  | .assertion => unsupportedMsg (if last = 'b' then "word-boundary assertions are not supported"
      else "this zero-width assertion is not supported") .general
  | .unknownEscape => unsupportedMsg (unsupportedEscape last) .escape
  | .nonAlphabetLiteral => unsupportedMsg (outside c) .unicode
  | .nonLiteralRange => unsupportedMsg "character-class ranges require literal endpoints" .general
  | .repeatLimit => unsupportedMsg (limitBody p.maxRepeat xs.tail) .general
  | .anchorPosition => unsupportedMsg (anchorText (anchorKind p s)) .general

theorem explanation (p : Policy) (s : String) (e : Failure) :
    severity (explain p s e) = e.reason.category ∧ locationOf (explain p s e) = place e.span := by
  rcases e with ⟨d,l⟩
  cases d <;> exact ⟨rfl,rfl⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

def diagnose (p : Policy) (s : String) (e : Failure) :=
  explain p s (refineFailure p s e)

theorem escape_case (p : Policy) (a b : Text) (c : Char) :
    let xs := ['\\',c]
    let s := String.ofList (a ++ xs ++ b)
    let l := sourceSpan s a.length (a.length + xs.length)
    diagnose p s ⟨.unknownEscape,l⟩ =
      .declined ⟨unsupportedEscape c,place l,.escape⟩ := by
  dsimp only
  have w := surrounded a ['\\',c] b
  dsimp only at w
  unfold diagnose
  simp only [refineFailure,w]
  have h : ∀ l, refocus p ⟨.unknownEscape,l⟩ ['\\',c] = ⟨.unknownEscape,l⟩ :=
    fun _ => rfl
  simp only [h,explain,w]
  rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

theorem original_category (p : Policy) (s : String) (e : Failure)
    (h : e.reason ≠ .trailingBackslash) :
    severity (diagnose p s e) = e.reason.category := by
  rw [diagnose,(explanation ..).1]
  exact Classical.byContradiction (fun bad => h (changed_category p s e bad).1)

theorem stable_unsupported (p : Policy) (s : String) (e : Failure)
    (h : e.reason.category = .unsupported) :
    severity (diagnose p s e) = .unsupported := by
  have bad : e.reason ≠ .trailingBackslash := by
    intro eq
    rw [eq] at h
    contradiction
  exact (original_category p s e bad).trans h

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open RustParserStream (currentOffset sourceSpan byteWidth)
open RustAstAdapter (Span)

open RegexSourceLanguage (Policy Diagnostic ClassToken)
open RustParserLeaves (Failure)

open RustParserAnchors (checkedWhole)

def frontend (p : Policy) (s : String) :=
  match checkedWhole p s with
  | .ok x => Except.ok x
  | .error e => Except.error (diagnose p s e)

theorem success_iff (p : Policy) (s : String) (x : RustParserRecursive.Parsed) :
    frontend p s = .ok x ↔ checkedWhole p s = .ok x := by
  unfold frontend
  cases checkedWhole p s <;> simp

theorem failure_iff (p : Policy) (s : String) (r : Rejection) :
    frontend p s = .error r ↔ ∃ e, checkedWhole p s = .error e ∧ diagnose p s e = r := by
  unfold frontend
  cases checkedWhole p s <;> simp

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

structure Request where
  policy : Policy
  pattern : String
  subject : String
  cap : Nat
  deadline : Nat

def earlyDoc (q : Request) (m : Measured) (e : Issue) : Unsupported :=
  ⟨e,settings q.policy q.cap q.deadline,m.parsingMs,m.renderingMs⟩

def rejectedBy (q : Request) (m : Measured) : Rejection → Outcome
  | .invalid e => .invalid e
  | .declined i => .result (.declined (earlyDoc q m i))

theorem independent_input (q : Request) (m : Measured) (r : Rejection)
    (s : String) (b v : Nat) :
    rejectedBy {q with subject := s} {m with buildMs := b,validationMs := v} r =
      rejectedBy q m r := by cases r <;> rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

def rejectionOf : Outcome → Option Rejection
  | .invalid e => some (.invalid e)
  | .result (.declined e) => some (.declined e.issue)
  | .result (.normal _) => none

def readFailure (c : CI) (x : Process) := (inspectProcess c x).bind rejectionOf

theorem invert_rejection (q : Request) (m : Measured) (r : Rejection) :
    rejectionOf (rejectedBy q m r) = some r := by cases r <;> rfl

theorem read_failure (c : CI) (q : Request) (m : Measured) (r : Rejection) :
    readFailure c (deliver c (rejectedBy q m r)) = some r := by
  rw [readFailure,inspect_inverse,Option.bind_some,invert_rejection]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

theorem rejection_fits (q : Request) (m : Measured) (r : Rejection) :
    FitsTime (rejectedBy q m r) ↔
      (severity r = .unsupported → m.parsingMs + m.renderingMs < 2^128) := by
  cases r with
  | invalid e => exact iff_of_true (allowed_syntax _) (by intro h; contradiction)
  | declined i =>
    change m.parsingMs + m.renderingMs < 2^128 ↔
      (RegexSourceLanguage.ErrorCategory.unsupported = .unsupported → _)
    simp

theorem early_clock (q : Request) (m : Measured) (i : Issue) :
    elapsed (rejectedBy q m (.declined i)) = m.parsingMs + m.renderingMs ∧
      Ranges (earlyDoc q m i) 0 := ⟨rfl,issue_ranges ..⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

abbrev Engine := Context → Option Raw

def context (q : Request) (rs : Resources) (dbg : Bool) (ns : Nat → Nat) (g : Nfa) :
    Context := ⟨g,rs.stateSlots,dbg,q.subject,q.cap,q.deadline,ns⟩

def prepare (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) : Option Outcome :=
  match frontend q.policy q.pattern with
  | .error r => some (rejectedBy q m r)
  | .ok x => do
    let g ← RustNfaCompile.fromExpr rs x.expr
    let c := context q rs dbg ns g
    let o ← engine c
    return .result (.normal (materialize q.policy c m o))

theorem bypass (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (r : Rejection) (h : frontend q.policy q.pattern = .error r) :
    prepare engine rs dbg ns q m = some (rejectedBy q m r) := by rw [prepare,h]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

def evaluate (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (c : CI) :=
  (prepare engine rs dbg ns q m).bind (run c)

theorem evaluate_iff (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (c : CI) (x : Process) :
    evaluate engine rs dbg ns q m c = some x ↔
      ∃ o, prepare engine rs dbg ns q m = some o ∧ FitsTime o ∧ Accurate c o x := by
  simp only [evaluate,Option.bind_eq_some_iff,accuracy]

theorem emitted_process (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (c : CI) (o : Outcome)
    (got : prepare engine rs dbg ns q m = some o) (ok : FitsTime o) :
    evaluate engine rs dbg ns q m c = some (deliver c o) :=
  (evaluate_iff ..).mpr ⟨o,got,ok,accurate c o⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

theorem syntax_route (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (c : CI) (e : SyntaxError)
    (failed : frontend q.policy q.pattern = .error (.invalid e)) :
    evaluate engine rs dbg ns q m c = some ⟨2,ByteArray.empty,syntaxBytes e⟩ ∧
    inspectProcess c (syntaxProcess e) = some (.invalid e) := by
  exact ⟨emitted_process engine rs dbg ns q m c (.invalid e)
    (bypass engine rs dbg ns q m _ failed) (allowed_syntax e),inspect_inverse c (.invalid e)⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

theorem declined_route (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (c : CI) (i : Issue)
    (failed : frontend q.policy q.pattern = .error (.declined i))
    (ok : m.parsingMs + m.renderingMs < 2^128) :
    let e := earlyDoc q m i
    let x := response c (.declined e)
    evaluate engine rs dbg ns q m c = some x ∧ decodeIssue x.out = some e ∧
      x.err = ByteArray.empty ∧ (x.code ≠ 0 ↔ c.rule = .unknown ∨ c.rule = .nonYes) ∧
      Ranges e 0 := by
  exact ⟨emitted_process engine rs dbg ns q m c (rejectedBy q m (.declined i))
    (bypass engine rs dbg ns q m _ failed) ok,
    (issue_iff _ _).mpr rfl,rfl,unsupported_fails ..,issue_ranges ..⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

open MirLoop (expected)
open RustNfaMatch (Report)

def tableEngine : Engine := Outer.execute Outer.layout RegSyntax.code

theorem listing_engine (text : String) (h : text = MirBlocks.listing) :
    Outer.interpret text = tableEngine := by
  funext c
  rw [Outer.interpret,(Outer.accepts text Outer.original).mpr ⟨h,rfl⟩,Option.bind_some,
    Outer.tables.1,Outer.tables.2]
  rfl

theorem evaluator_eq (text : String) (h : text = MirBlocks.listing) :
    evaluate (Outer.interpret text) = evaluate tableEngine := by rw [listing_engine text h]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

open MirLoop (expected)
open RustNfaMatch (Report)
theorem normal_prepared (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (x : RustParserRecursive.Parsed) (g : Nfa) (o : Raw)
    (parsed : checkedWhole q.policy q.pattern = .ok x)
    (built : RustNfaCompile.fromExpr rs x.expr = some g)
    (ret : engine (context q rs dbg ns g) = some o) :
    prepare engine rs dbg ns q m = some (.result (.normal
      (materialize q.policy (context q rs dbg ns g) m o))) := by
  rw [prepare,(success_iff ..).mpr parsed]
  simp only [built,Option.bind_eq_bind,Option.bind_some,ret,Option.pure_def]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

open MirLoop (expected)
open RustNfaMatch (Report)
theorem normal_stdout (text : String) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (x : RustParserRecursive.Parsed) (g : Nfa) (o : Raw)
    (parsed : checkedWhole q.policy q.pattern = .ok x)
    (built : RustNfaCompile.fromExpr rs x.expr = some g)
    (ret : Outer.interpret text (context q rs dbg ns g) = some o)
    (ci : CI) :
    (evaluate (Outer.interpret text) rs dbg ns q m ci).map Process.out =
      runJSON text q.policy (context q rs dbg ns g) m := by
  rw [evaluate,normal_prepared _ _ _ _ _ _ _ _ _ parsed built ret,Option.bind_some,
    normal_run,runJSON,ret,Option.bind_some]
  cases stdout (materialize q.policy (context q rs dbg ns g) m o) <;> rfl

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

open MirLoop (expected)
open RustNfaMatch (Report)

def Truth (v : Status) (member fits : Prop) :=
  (v = .yes ↔ member ∧ fits) ∧ (v = .no ↔ ¬ member ∧ fits) ∧
  (v = .unknown ↔ ¬ fits) ∧ v ≠ .unsupported

theorem truth_of_bytes (b : ByteArray) (x : Document) (s : String) (r : Report)
    (member fits : Prop) (h : decode b = some x) (ok : Semantics b s r member fits) :
    Truth (statusOf x.pre.d) member fits := by
  have v : observe b = some x.pre.d := by rw [observe,h,Option.map_some]
  have yes : (∃ y, x.pre.d = .yes y) ↔ member ∧ fits := by
    have a : (∃ y, observe b = some (.yes y)) ↔ member ∧ fits := by simp [ok.1]
    simpa only [v,Option.some.injEq] using a
  have no : (∃ y, x.pre.d = .no y) ↔ ¬ member ∧ fits := by
    have a : (∃ y, observe b = some (.no y)) ↔ ¬ member ∧ fits := by simp [ok.2.1]
    simpa only [v,Option.some.injEq] using a
  have unk := ok.2.2.1
  simp only [v,Option.some.injEq] at unk
  unfold Truth
  rw [← yes,← no,← unk]
  cases x.pre.d <;> simp [statusOf]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

open MirLoop (expected)
open RustNfaMatch (Report)

def Triggers (f : Rule) (member fits : Prop) :=
  match f with
  | .never => False
  | .no => ¬ member ∧ fits
  | .unknown => ¬ fits
  | .nonYes => ¬ (member ∧ fits)

theorem exit_meaning (c : CI) (r : Reply) (member fits : Prop)
    (t : Truth (status r) member fits) :
    (response c r).code ≠ 0 ↔ Triggers c.rule member fits := by
  rw [failure_policy]
  have ⟨a,b,d,n⟩ := t
  cases c.rule <;> simp [Triggers,a,b,d,n]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

open MirLoop (expected)
open RustNfaMatch (Report)

def Ordinary (text : String) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (g : Nfa) (r : Report) (member fits : Prop) :=
  let c := context q rs dbg ns g
  ∀ (m : Measured) (ci : CI),
    let doc := materialize q.policy c m (expected c r)
    let out := Outcome.result (.normal doc)
    let x := deliver ci out
    (evaluate (Outer.interpret text) rs dbg ns q m ci = none ↔ ¬ within m (expected c r)) ∧
    (within m (expected c r) →
      evaluate (Outer.interpret text) rs dbg ns q m ci = some x ∧
      Accurate ci out x ∧ x.err = ByteArray.empty ∧ readFailure ci x = none ∧
      (x.code ≠ 0 ↔ Triggers ci.rule member fits) ∧ Bound x.out q.policy c m r ∧
      Edits doc x.out ∧ Semantics x.out q.subject r member fits)

theorem ordinary (text : String) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (g : Nfa) (r : Report) (member fits : Prop) (y : RustParserRecursive.Parsed)
    (parsed : checkedWhole q.policy q.pattern = .ok y)
    (built : RustNfaCompile.fromExpr rs y.expr = some g)
    (ran : Outer.interpret text (context q rs dbg ns g) = some (expected (context q rs dbg ns g) r))
    (proof : Certified text q.policy (context q rs dbg ns g) r member fits) :
    Ordinary text rs dbg ns q g r member fits := by
  intro m ci
  let c := context q rs dbg ns g
  let doc := materialize q.policy c m (expected c r)
  let o := Outcome.result (.normal doc)
  have pre : prepare (Outer.interpret text) rs dbg ns q m = some o :=
    normal_prepared _ _ _ _ _ _ _ _ _ parsed built ran
  constructor
  · rw [evaluate,pre,Option.bind_some,over_limit]
    exact Nat.not_lt.symm
  · intro h
    obtain ⟨b,_,db,bound,edits,sem⟩ := (proof m).2 h
    have eq : b = encode doc := (decode_iff ..).mp db
    subst b
    have truth := truth_of_bytes _ doc q.subject r member fits db sem
    have clean : readFailure ci (deliver ci o) = none := by
      rw [readFailure,inspect_inverse,Option.bind_some]; rfl
    exact ⟨emitted_process _ _ _ _ _ _ _ _ pre h,accurate ci o,rfl,clean,
      exit_meaning ci (.normal doc) member fits truth,bound,edits,sem⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

open MirLoop (expected)
open RustNfaMatch (Report)

def FailureProof (q : Request) (r : Rejection) :=
  ∀ (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat) (m : Measured) (ci : CI),
    let o := rejectedBy q m r
    let x := deliver ci o
    (evaluate engine rs dbg ns q m ci = none ↔
      severity r = .unsupported ∧ 2^128 ≤ m.parsingMs + m.renderingMs) ∧
    (FitsTime o → evaluate engine rs dbg ns q m ci = some x ∧ Accurate ci o x ∧
      readFailure ci x = some r ∧
      match r with
      | .invalid e => x.code = 2 ∧ x.out = ByteArray.empty ∧ x.err = syntaxBytes e
      | .declined i => decodeIssue x.out = some (earlyDoc q m i) ∧ x.err = ByteArray.empty ∧
        (x.code ≠ 0 ↔ ci.rule = .unknown ∨ ci.rule = .nonYes) ∧ Ranges (earlyDoc q m i) 0)

theorem rejection_proof (q : Request) (r : Rejection) (h : frontend q.policy q.pattern = .error r) :
    FailureProof q r := by
  intro engine rs dbg ns m ci
  have pre := bypass engine rs dbg ns q m r h
  constructor
  · rw [evaluate,pre,Option.bind_some,over_limit,← Nat.not_lt]
    change (¬ FitsTime (rejectedBy q m r)) ↔ _
    rw [rejection_fits]
    simp only [Classical.not_imp,Nat.not_lt]
  · intro ok
    refine ⟨emitted_process _ _ _ _ _ _ _ _ pre ok,accurate ..,read_failure ..,?_⟩
    cases r with
    | invalid e => exact ⟨rfl,rfl,rfl⟩
    | declined i => exact ⟨(issue_iff ..).mpr rfl,rfl,unsupported_fails ..,issue_ranges ..⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

open MirLoop (expected)
open RustNfaMatch (Report)

open AnalysisFiles (Input pinned)
open MirLoop MirContract

def Rejected (src : Input) (dbg : Bool) (rs : Resources) (ns : Nat → Nat)
    (q : Request) (e : RustParserLeaves.Failure) :=
  let r := diagnose q.policy q.pattern e
  AnalysisContract.check src dbg q.policy rs q.pattern q.subject q.cap q.deadline (clock ns) =
    .ok (some (match e.reason.category with
      | .unsupported => AnalysisGateway.Result.unsupported e "in_process_automata"
          ⟨.unsupported,none,"RR_UNSUPPORTED",some "regex",0,0,0,q.cap,q.deadline⟩
      | .syntax => AnalysisGateway.Result.syntaxError e)) ∧
  frontend q.policy q.pattern = .error r ∧
  locationOf r = place (refineFailure q.policy q.pattern e).span ∧
  (severity r ≠ e.reason.category → e.reason = .trailingBackslash ∧ severity r = .unsupported) ∧
  FailureProof q r

theorem rejected_source (src : Input) (ok : src = pinned) (dbg : Bool) (rs : Resources)
    (ns : Nat → Nat) (q : Request) (e : RustParserLeaves.Failure)
    (h : checkedWhole q.policy q.pattern = .error e) : Rejected src dbg rs ns q e := by
  have f := (failure_iff q.policy q.pattern (diagnose q.policy q.pattern e)).mpr ⟨e,h,rfl⟩
  refine ⟨AnalysisContract.rejection ok h dbg rs q.subject q.cap q.deadline (clock ns),
    f,(explanation ..).2,?_,rejection_proof q _ f⟩
  rw [diagnose,(explanation ..).1]
  exact changed_category _ _ _

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals (Context Raw)
open RustNfaArena (Resources Nfa)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy)
open MatchJSON (Measured)

open MirLoop (expected)
open RustNfaMatch (Report)

theorem detect (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (x : Process)
    (got : evaluate engine rs dbg ns q m ci = some x) (r : Rejection) :
    readFailure ci x = some r ↔ frontend q.policy q.pattern = .error r := by
  obtain ⟨o,pre,_,acc⟩ := (evaluate_iff ..).mp got
  rw [readFailure,acc.1,Option.bind_some]
  unfold prepare at pre
  cases f : frontend q.policy q.pattern with
  | error e =>
    rw [f] at pre
    cases pre
    rw [invert_rejection]
    simp
  | ok y =>
    rw [f] at pre
    obtain ⟨g,_,step⟩ := Option.bind_eq_some_iff.mp pre
    obtain ⟨a,_,z⟩ := Option.bind_eq_some_iff.mp step
    cases z
    simp [rejectionOf]

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals MirLoop MirCost MirContract
open RustNfaArena
open RustNfaMatch (Report prefixStates)
open RustPublicParsedMatch (sourceWord)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy PatternLanguage)
open AnalysisFiles (extract pinned)
open AnalysisFirstStop (Earliest tests)

open SlicePublic (Fits)


def Accepted (cs ns a t text : String) (debug : Bool) (policy : Policy)
    (resources : Resources) (pattern s : String) (cap d : Nat) (nanos : Nat → Nat)
    (out : RustParserRecursive.Parsed) : Prop :=
    ∃ g start keys r xs,
      RustNfaCompile.fromExpr resources out.expr = some g ∧
      RustNfaStep.startSubset g resources.stateSlots = some start ∧
      prefixStates g resources.stateSlots (sourceWord s) start = some keys ∧
      (let c : Context := ⟨g,resources.stateSlots,debug,s,cap,d,nanos⟩
       let o := AnalysisGateway.project g.states.length cap d s r
       Outer.interpret text c = some (expected c r) ∧
       Exact r xs ∧ MirContract.execute text c (cost r) = some (xs,halt (expected c r)) ∧
       (∀ ys z, Valid text c ys z ↔ ys = xs ∧ z = halt (expected c r)) ∧
       (∀ n, MirContract.execute text c n =
          if cost r ≤ n then some (xs,halt (expected c r)) else none) ∧
       (∀ n, MirContract.execute text c n = none ↔ n < cost r) ∧
       AnalysisContract.check (extract cs ns a t) debug policy resources pattern s cap d (clock nanos) =
         .ok (some (.returned "in_process_automata" o)) ∧
       Earliest cap d 0 (tests (clock nanos) 0 {start} keys.tail)
         r.position.cursor (AnalysisExecute.reason r.stop) ∧
       MatchExactAdmission.Charges s.length r ∧
       o.visited = (expected c r).visited ∧ o.generated = (expected c r).generated ∧
       (o.witness = some ⟨s,"in_language",s.length⟩ ↔ (expected c r).witness = some s) ∧
       AnalysisContract.Answers o.verdict (sourceWord s ∈ PatternLanguage policy pattern.toList)
         (Fits keys s cap d (clock nanos)) ∧
       Certified text policy c r (sourceWord s ∈ PatternLanguage policy pattern.toList)
         (Fits keys s cap d (clock nanos)) ∧
       Ordinary text resources debug nanos ⟨policy,pattern,s,cap,d⟩ g r
         (sourceWord s ∈ PatternLanguage policy pattern.toList) (Fits keys s cap d (clock nanos)))

theorem successful (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing)
    (debug : Bool) (policy : Policy) (resources : Resources) (pattern s : String)
    (cap d : Nat) (nanos : Nat → Nat) (out : RustParserRecursive.Parsed)
    (sameWord : resources.wordMax = policy.wordMax) (positiveWord : 1 ≤ policy.wordMax)
    (repeatFits : policy.maxRepeat ≤ policy.wordMax)
    (parsed : checkedWhole policy pattern = .ok out)
    (room : RustNfaCompile.BuildEnvelope resources [] out.expr)
    (fits : s.length ≤ maxWord) :
    Accepted cs ns a t text debug policy resources pattern s cap d nanos out := by
  obtain ⟨g,start,keys,r,xs,built,firstKey,route,ran,counts,driven,all,bound,below,reported,
    earliest,charges,vis,gen,wit,answers,verified⟩ :=
    MatchJSON.contract cs ns a t text ok image debug policy resources pattern s cap d nanos
      out sameWord positiveWord repeatFits parsed room fits
  exact ⟨g,start,keys,r,xs,built,firstKey,route,ran,counts,driven,all,bound,below,reported,
    earliest,charges,vis,gen,wit,answers,verified,
    ordinary text resources debug nanos ⟨policy,pattern,s,cap,d⟩ g r _ _ out parsed built ran verified⟩

end RegexRel.MatchCLI

namespace RegexRel.MatchCLI

open MatchJSON

open MirLocals MirLoop MirCost MirContract
open RustNfaArena
open RustNfaMatch (Report prefixStates)
open RustPublicParsedMatch (sourceWord)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy PatternLanguage)
open AnalysisFiles (extract pinned)
open AnalysisFirstStop (Earliest tests)

open SlicePublic (Fits)


def Admissible (resources : Resources) (q : Request) : Prop :=
  match checkedWhole q.policy q.pattern with
  | .error _ => True
  | .ok y => resources.wordMax = q.policy.wordMax ∧ 1 ≤ q.policy.wordMax ∧
      q.policy.maxRepeat ≤ q.policy.wordMax ∧
      RustNfaCompile.BuildEnvelope resources [] y.expr ∧ q.subject.length ≤ maxWord

theorem contract (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing) (dbg : Bool) (rs : Resources) (q : Request)
    (nanos : Nat → Nat) (admitted : Admissible rs q) :
    evaluate (Outer.interpret text) = evaluate tableEngine ∧
    (∀ m ci x, evaluate tableEngine rs dbg nanos q m ci = some x →
      ∀ r, readFailure ci x = some r ↔ frontend q.policy q.pattern = .error r) ∧
    (match checkedWhole q.policy q.pattern with
    | .error e => Rejected (extract cs ns a t) dbg rs nanos q e
    | .ok y => Accepted cs ns a t text dbg q.policy rs q.pattern q.subject
        q.cap q.deadline nanos y) := by
  refine ⟨evaluator_eq text image,fun m ci x h => detect _ _ _ _ _ m ci x h,?_⟩
  unfold Admissible at admitted
  cases parsed : checkedWhole q.policy q.pattern with
  | error e => exact rejected_source _ ok dbg rs nanos q e parsed
  | ok y =>
    rw [parsed] at admitted
    obtain ⟨word,pos,rep,room,fits⟩ := admitted
    exact successful cs ns a t text ok image dbg q.policy rs q.pattern q.subject
      q.cap q.deadline nanos y word pos rep parsed room fits

end RegexRel.MatchCLI
