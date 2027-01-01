import RegexRel.OneReader.MatchValidatorPathBase
import RegexRel.OneReader.MatchValidatorService
import RegexRel.OneReader.ReportVerdictLeaf
import RegexRel.OneReader.Promotions
/-! Pinned verdict equality and promoted Yes, with no malformed model fallback. -/
namespace RegexRel.OneReader.MatchValidatorService
open Validate (Report Verdict report times witness message validateCode validated)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def strictWorld (image : Array String) (elapsed : Nat) : World :=
  let base := world image elapsed
  {base with call := fun name args s =>
    if name = "<Verdict as PartialEq>::eq" then ReportVerdictLeaf.checkedCall image args s
    else base.call name args s}

def strictCheck (image : Array String) : Bool :=
  check image && ReportVerdictLeaf.gate image && Promotions.check image #[] .validationVerdict

theorem strictCheck_parts {image} (ok : strictCheck image = true) :
    check image = true ∧ ReportVerdictLeaf.gate image = true ∧
    Promotions.check image #[] .validationVerdict = true := by
  simpa only [strictCheck,Bool.and_eq_true, and_assoc] using ok

def strictStart (image : Array String) (report raw : Val) (subject : String) : Option Store := do
  let promotion ← Promotions.runChecked image #[] .validationVerdict BaseReport.scratch
  return (start report raw subject).set 900 (promotion 1)

theorem strictStart_exact {image} (ok : Promotions.check image #[] .validationVerdict = true)
    (report raw : Val) (subject : String) : strictStart image report raw subject = some (start report raw subject) := by
  have h := Promotions.checked_exact image #[] .validationVerdict BaseReport.scratch ok
  have payload := congrArg (Option.map Prod.fst) h
  simp only [Promotions.observe,Option.map_map,Function.comp_def,Promotions.Id.value] at payload
  unfold strictStart
  cases hp : Promotions.runChecked image #[] .validationVerdict BaseReport.scratch with
  | none => simp [hp] at payload
  | some s =>
    simp [hp] at payload
    change some ((start report raw subject).set 900 (s 1)) = some (start report raw subject)
    congr 1
    funext k
    by_cases hk : k=900
    · subst k
      simp [Store.set,start,payload]
    · simp [Store.set,hk]

def invokeStrict (image : Array String) (elapsed : Nat) (report raw : Val)
    (subject : String) (fuel : Nat) : Option (Val × Val × Val) := do
  guard (strictCheck image)
  let code ← compile pinnedText
  let initial ← strictStart image report raw subject
  let final ← run (strictWorld image elapsed) code fuel 0 initial
  return (final 0,final 800,final 901)

theorem checkedCall_guarded {image} (ok : ReportVerdictLeaf.gate image = true) (args : List Val) (s : Store) :
    ReportVerdictLeaf.checkedCall image args s =
      (ReportVerdictLeaf.readPair s args).bind (fun (a,b) =>
        if ReportVerdictLeaf.validTag a ∧ ReportVerdictLeaf.validTag b then some (.bool (a == b),s) else none) := by
  unfold ReportVerdictLeaf.checkedCall
  cases h : ReportVerdictLeaf.readPair s args with
  | none => rfl
  | some pair =>
    rcases pair with ⟨a,b⟩
    by_cases ht : ReportVerdictLeaf.validTag a ∧ ReportVerdictLeaf.validTag b
    · simp [ht, ReportVerdictLeaf.checkPair_exact ok ht.1 ht.2]
    · simp [ht, ReportVerdictLeaf.checkPair,guard]

section WorldProjection
variable (image : Array String) (elapsed : Nat) (s : Store)

@[local simp] theorem stricttagEq (tag : String) :
    (strictWorld image elapsed).tagNumber tag =
      (if tag = "Yes" then 0 else if tag = "No" then 1 else if tag = "Unknown" then 2
        else if tag = "Unsupported" then 3 else if tag = "Some" then 1 else 0) := rfl

@[local simp] theorem strictconstEq (name : String) :
    (strictWorld image elapsed).const name =
      (if name = "analysis::validate_match_witness::promoted[0]" then some (.ref 900 []) else
        if name = "report::relation::IN_LANGUAGE" then some (.str "in_language") else none) := rfl

@[local simp] theorem strictreplayEq (raw : Val) (subject : String) :
    (strictWorld image elapsed).call "Nfa::matches" [raw,.str subject] s =
      (do let .bool actual ← replay image raw subject | none
          return (.bool actual,s)) := rfl

@[local simp] theorem strictrefreshEq (owner : Nat) (path : List Nat) :
    (strictWorld image elapsed).call "Timings::refresh_total" [.ref owner path] s = (do
      let old ← sub (s owner) path
      let next ← BaseReport.refreshValue image old
      let replaced ← put next (s owner) path
      return (.node "()" [],s.set owner replaced)) := rfl


@[local simp] theorem strictdropEq (old : Val) :
    (strictWorld image elapsed).call "@drop" [.ref 800 [5,0,1],old] s =
      some (.node "()" [],s.set 901 (.node "retired" [old])) := rfl

@[local simp] theorem strictnowEq :
    (strictWorld image elapsed).call "Instant::now" [] s = some (.nat 0,s) := rfl

@[local simp] theorem strictverdictEq (owner1 owner2 : Nat) (path1 path2 : List Nat)
    (ok : ReportVerdictLeaf.gate image = true) :
    (strictWorld image elapsed).call "<Verdict as PartialEq>::eq" [.ref owner1 path1,.ref owner2 path2] s =
      (ReportVerdictLeaf.readPair s [.ref owner1 path1,.ref owner2 path2]).bind (fun (a,b) =>
        if ReportVerdictLeaf.validTag a ∧ ReportVerdictLeaf.validTag b then some (.bool (a == b),s) else none) :=
  checkedCall_guarded ok _ _

@[local simp] theorem strictdebugEq (owner : Nat) (path : List Nat) :
    (strictWorld image elapsed).call "core::fmt::rt::Argument::<'_>::new_debug::<&str>" [.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "debug" [v],s)) := rfl

@[local simp] theorem strictdisplayEq (owner : Nat) (path : List Nat) :
    (strictWorld image elapsed).call "core::fmt::rt::Argument::<'_>::new_display::<bool>" [.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "display" [v],s)) := rfl

@[local simp] theorem strictargumentsEq (t : Val) (owner : Nat) (path : List Nat) :
    (strictWorld image elapsed).call "Arguments::<'_>::new::<57, 3>" [t,.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "arguments" [t,v],s)) := rfl

@[local simp] theorem strictformatEq (a : Val) :
    (strictWorld image elapsed).call "format" [a] s = some (.node "String" [a],s) := rfl

@[local simp] theorem strictownedStringEq (a : Val) :
    (strictWorld image elapsed).call "must_use::<std::string::String>" [a] s = some (a,s) := rfl

@[local simp] theorem strictasMutEq (r : Nat) (q : List Nat) :
    (strictWorld image elapsed).call "std::option::Option::<Witness>::as_mut" [.ref r q] s =
      (match sub (s r) q with
      | some (.node "Some" _) => some (.node "Some" [.ref r (q ++ [0])],s)
      | some (.node "None" _) => some (.node "None" [],s)
      | _ => none) := rfl

@[local simp] theorem strictownedStrEq (a : Val) :
    (strictWorld image elapsed).call "<str as ToOwned>::to_owned" [a] s = some (a,s) := rfl

@[local simp] theorem strictelapsedCallEq (owner : Nat) (path : List Nat) :
    (strictWorld image elapsed).call "Instant::elapsed" [.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "elapsed" [v],s)) := rfl

@[local simp] theorem strictmillisEq (owner : Nat) (path : List Nat) :
    (strictWorld image elapsed).call "Duration::as_millis" [.ref owner path] s =
      (sub (s owner) path).map (fun _ => (.nat elapsed,s)) := rfl

end WorldProjection
macro "strictBlock" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      dropArgs,finishDrop,truth,binaryValue,compareUnsigned,binary,start,stricttagEq,strictconstEq,strictreplayEq,strictrefreshEq,strictdropEq,strictnowEq,strictverdictEq,strictdebugEq,strictdisplayEq,strictargumentsEq,strictformatEq,strictownedStringEq,strictasMutEq,strictownedStrEq,strictelapsedCallEq,strictmillisEq,setSame,setOther,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | with_reducible rfl) ?_))


end RegexRel.OneReader.MatchValidatorService
