import RegexRel.OneReader.ClosedCliPinned
import RegexRel.OneReader.ValueCallSites

/-! Public call sites of the captured runner. A reached public record
provides the actual operand list, including its configuration loan and
receiver. The call instruction stores at local 102 and returns to bb83. -/
namespace RegexRel.OneReader.ForwardCli
open ClosedCli ValueMemory
open RelationCli (runnerCode)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def publicName (n : String) : Bool := [matchName,emptyName,binaryName].contains n

structure Site where
  configLoan : Nat
  callee : String
  inputPlaces : List Nat

def publicSite : Nat → Option Site
  | 74 => some ⟨106,emptyName,[105]⟩
  | 76 => some ⟨111,matchName,[109,110]⟩
  | 78 => some ⟨117,binaryName,[114,115,116]⟩
  | 80 => some ⟨123,binaryName,[120,121,122]⟩
  | 82 => some ⟨129,binaryName,[126,127,128]⟩
  | _ => none

def Site.operands (site : Site) : List Arg :=
  (site.inputPlaces ++ [site.configLoan,97]).map fun i => .at ⟨i,[]⟩

def Site.code (site : Site) : Code :=
  ⟨[(⟨site.configLoan,[]⟩,.ref ⟨2,[]⟩)],.call ⟨102,[]⟩ site.callee site.operands 83⟩

private def siteCheck (p : Nat) (c : Code) : Bool :=
  match publicSite p with
  | none => !(endCalls c.last).any publicName
  | some site => decide (c = site.code)

private theorem sites_checked : checkBlocks (List.range runnerCode.length) siteCheck = true := by decide +kernel

private theorem site_code {r : CallRecord} {c : Code} (isPublic : publicName r.name = true)
    (found : runnerCode[r.pc]? = some c) (called : endCallSite c.last = some (r.name,r.isDrop)) :
    ∃ site, publicSite r.pc = some site ∧ c = site.code ∧ site.callee = r.name := by
  have inside := List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1
  have static := checkedBlock sites_checked inside found
  cases h : publicSite r.pc with
  | none =>
    have named : r.name ∈ endCalls c.last := by cases last : c.last <;> simp_all [endCallSite,endCalls]
    have yes := List.any_eq_true.mpr ⟨r.name,named,isPublic⟩
    simp [siteCheck,h,yes] at static
  | some site =>
    have eq : c = site.code := by simpa [siteCheck,h] using static
    subst c
    have name : site.callee = r.name := congrArg Prod.fst (Option.some.inj called)
    exact ⟨site,rfl,rfl,name⟩

private theorem evaluated_next {w p caller last state records} (next : recordedNext w p caller last = some (state,records))
    {r : CallRecord} (member : r ∈ records) (isPublic : publicName r.name = true) :
    r.caller = caller ∧ r.isDrop = false ∧
      ∃ dest args k, last = .call dest r.name args k ∧ args.mapM (Arg.eval w caller) = some r.args := by
  have site := (recordedNext_site next r member).2
  cases last <;> simp only [endCallSite] at site
  case call dest name args k =>
    simp only [recordedNext,Bind.bind] at next
    obtain ⟨values,read,reply⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨⟨v,t⟩,returned,save⟩ := Option.bind_eq_some_iff.mp reply
    obtain ⟨u,stored,record⟩ := Option.bind_eq_some_iff.mp save
    have recordsEq : [CallRecord.mk p name values caller v t false] = records := congrArg Prod.snd (Option.some.inj record)
    subst records
    have same := List.mem_singleton.mp member
    subst r
    exact ⟨rfl,rfl,dest,args,k,rfl,read⟩
  case drop =>
    have name : "@drop" = r.name := congrArg Prod.fst (Option.some.inj site)
    rw [← name] at isPublic
    contradiction
  all_goals contradiction

theorem evaluated_public {w fuel pc initial out records} {r : CallRecord}
    (ran : runCalls w runnerCode fuel pc initial = some (out,records))
    (member : r ∈ records) (isPublic : publicName r.name = true) :
    ∃ site, publicSite r.pc = some site ∧ r.name = site.callee ∧
      runnerCode[r.pc]? = some site.code ∧ r.isDrop = false ∧
      r.caller site.configLoan = .ref 2 [] ∧
      ∃ leading, r.args = leading ++ [.ref 2 [],r.caller 97] := by
  induction fuel generalizing pc initial out records with
  | zero => contradiction
  | succ fuel ih =>
    simp only [runCalls,Bind.bind] at ran
    obtain ⟨c,found,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨t,assigned,next⟩ := Option.bind_eq_some_iff.mp more
    by_cases done : c.last = .ret
    · simp only [done,ite_true] at next
      have empty : [] = records := congrArg Prod.snd (Option.some.inj next)
      subst records
      contradiction
    · simp only [done,ite_false] at next
      obtain ⟨⟨⟨q,u⟩,head⟩,moved,tail⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨⟨same,rest⟩,ret,eq⟩ := Option.bind_eq_some_iff.mp tail
      have concat : head++rest = records := congrArg Prod.snd (Option.some.inj eq)
      subst records
      rcases List.mem_append.mp member with here | later
      · obtain ⟨sitePC,term⟩ := recordedNext_site moved r here
        have located : runnerCode[r.pc]? = some c := by rwa [sitePC]
        obtain ⟨site,atSite,code,name⟩ := site_code isPublic located term
        obtain ⟨caller,noDrop,dest,args,n,last,read⟩ := evaluated_next moved here isPublic
        subst c
        have written : t = initial.set site.configLoan (.ref 2 []) := by
          exact (Option.some.inj assigned).symm
        have loan : r.caller site.configLoan = .ref 2 [] := by simp [caller,written,Store.set]
        have sameArgs : site.operands = args := by
          exact (End.call.inj last).2.2.1
        rw [← sameArgs,← caller] at read
        simp only [Site.operands,List.map_append,List.mapM_append,Bind.bind,Arg.eval,load,locate,sub,loan] at read
        obtain ⟨leading,_,joined⟩ := Option.bind_eq_some_iff.mp read
        have packet : r.args = leading ++ [r.caller site.configLoan,r.caller 97] :=
          (Option.some.inj joined).symm
        exact ⟨site,atSite,name.symm,located,noDrop,loan,leading,by rw [packet,loan]⟩
      · exact ih ret later

end RegexRel.OneReader.ForwardCli
