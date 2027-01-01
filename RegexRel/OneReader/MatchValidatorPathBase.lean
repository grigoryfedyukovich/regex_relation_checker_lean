import RegexRel.OneReader.MatchValidatorWorld

/-! The exact, loop-free paths through the pinned validator.  Only reached
first-party calls require successful interpreter executions. -/
namespace RegexRel.OneReader.MatchValidatorService

open Validate (Report Verdict report times witness message validateCode validated)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def refreshInput (r : Report) (elapsed : Nat) : Val :=
  let (a,b,c,d,_,f,g) := r.timings
  times (a,b,c,d,.nat elapsed,f,g)

def agrees (v : Verdict) (actual : Bool) : Prop :=
  (v = .yes ∧ actual = true) ∨ (v = .no ∧ actual = false)

def definite (v : Verdict) : Prop := v = .yes ∨ v = .no

def verdictEnv (elapsed : Nat) (actual : Bool) (updated : Val) : Validate.Env :=
  { e3 elapsed with matches_ := fun _ _ => actual, refresh := fun _ => updated }

def expected (elapsed : Nat) (r : Report) (raw : Val) (subject : String)
    (actual : Bool) (updated : Val) : Val × Val × Val :=
  let (status,output) := validated (verdictEnv elapsed actual updated) r raw (.str subject)
  let retirement := match r.verdict,actual,r.witness with
    | .yes,true,some (_,old,_) | .no,false,some (_,old,_) => .node "retired" [old]
    | _,_,_ => .released
  (status,output,retirement)

section WorldProjection
variable (image : Array String) (elapsed : Nat) (s : Store)

@[local simp] theorem tagEq (tag : String) :
    (world image elapsed).tagNumber tag =
      (if tag = "Yes" then 0 else if tag = "No" then 1 else if tag = "Unknown" then 2
        else if tag = "Unsupported" then 3 else if tag = "Some" then 1 else 0) := rfl

@[local simp] theorem constEq (name : String) :
    (world image elapsed).const name =
      (if name = "analysis::validate_match_witness::promoted[0]" then some (.ref 900 []) else
        if name = "report::relation::IN_LANGUAGE" then some (.str "in_language") else none) := rfl

@[local simp] theorem replayEq (raw : Val) (subject : String) :
    (world image elapsed).call "Nfa::matches" [raw,.str subject] s =
      (do let .bool actual ← replay image raw subject | none
          return (.bool actual,s)) := rfl

@[local simp] theorem refreshEq (owner : Nat) (path : List Nat) :
    (world image elapsed).call "Timings::refresh_total" [.ref owner path] s = (do
      let old ← sub (s owner) path
      let next ← BaseReport.refreshValue image old
      let replaced ← put next (s owner) path
      return (.node "()" [],s.set owner replaced)) := rfl


@[local simp] theorem dropEq (old : Val) :
    (world image elapsed).call "@drop" [.ref 800 [5,0,1],old] s =
      some (.node "()" [],s.set 901 (.node "retired" [old])) := rfl

@[local simp] theorem nowEq :
    (world image elapsed).call "Instant::now" [] s = some (.nat 0,s) := rfl

@[local simp] theorem verdictEq (owner1 owner2 : Nat) (path1 path2 : List Nat) :
    (world image elapsed).call "<Verdict as PartialEq>::eq" [.ref owner1 path1,.ref owner2 path2] s =
      (match sub (s owner1) path1,sub (s owner2) path2 with
      | some (.node x _),some (.node y _) => some (.bool (decide (x = y)),s)
      | _,_ => none) := rfl

@[local simp] theorem debugEq (owner : Nat) (path : List Nat) :
    (world image elapsed).call "core::fmt::rt::Argument::<'_>::new_debug::<&str>" [.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "debug" [v],s)) := rfl

@[local simp] theorem displayEq (owner : Nat) (path : List Nat) :
    (world image elapsed).call "core::fmt::rt::Argument::<'_>::new_display::<bool>" [.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "display" [v],s)) := rfl

@[local simp] theorem argumentsEq (t : Val) (owner : Nat) (path : List Nat) :
    (world image elapsed).call "Arguments::<'_>::new::<57, 3>" [t,.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "arguments" [t,v],s)) := rfl

@[local simp] theorem formatEq (a : Val) :
    (world image elapsed).call "format" [a] s = some (.node "String" [a],s) := rfl

@[local simp] theorem ownedStringEq (a : Val) :
    (world image elapsed).call "must_use::<std::string::String>" [a] s = some (a,s) := rfl

@[local simp] theorem asMutEq (r : Nat) (q : List Nat) :
    (world image elapsed).call "std::option::Option::<Witness>::as_mut" [.ref r q] s =
      (match sub (s r) q with
      | some (.node "Some" _) => some (.node "Some" [.ref r (q ++ [0])],s)
      | some (.node "None" _) => some (.node "None" [],s)
      | _ => none) := rfl

@[local simp] theorem ownedStrEq (a : Val) :
    (world image elapsed).call "<str as ToOwned>::to_owned" [a] s = some (a,s) := rfl

@[local simp] theorem elapsedCallEq (owner : Nat) (path : List Nat) :
    (world image elapsed).call "Instant::elapsed" [.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "elapsed" [v],s)) := rfl

@[local simp] theorem millisEq (owner : Nat) (path : List Nat) :
    (world image elapsed).call "Duration::as_millis" [.ref owner path] s =
      (sub (s owner) path).map (fun _ => (.nat elapsed,s)) := rfl

end WorldProjection
attribute [local simp] tagEq constEq replayEq refreshEq dropEq nowEq verdictEq debugEq displayEq argumentsEq formatEq ownedStringEq asMutEq ownedStrEq elapsedCallEq millisEq

@[local simp] theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

macro "validatorBlock" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      dropArgs,finishDrop,truth,binaryValue,compareUnsigned,binary,start,tagEq,constEq,replayEq,refreshEq,dropEq,nowEq,verdictEq,debugEq,displayEq,argumentsEq,formatEq,ownedStringEq,asMutEq,ownedStrEq,elapsedCallEq,millisEq,setSame,setOther,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | with_reducible rfl) ?_))

/-- Continuation propositions can be transported without rerunning the body. -/
theorem post {w code pc s P Q} (ran : Returns w code pc s P)
    (imp : ∀ t, P t → Q t) : Returns w code pc s Q := by
  obtain ⟨n,t,h,all⟩ := ran
  exact ⟨n,t,imp t h,all⟩

def relabelReport (r : Report) : Report :=
  { r with witness := r.witness.map fun (a,_,c) => (a,.str "in_language",c) }

def retireWitness (r : Report) (prior : Val) : Val :=
  match r.witness with
  | some (_,old,_) => .node "retired" [old]
  | none => prior

end RegexRel.OneReader.MatchValidatorService
