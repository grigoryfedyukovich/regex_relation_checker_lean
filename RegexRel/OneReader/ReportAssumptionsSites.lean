import RegexRel.OneReader.ReportAssumptionsFlow

namespace RegexRel.OneReader.ReportAssumptionsAdapter
open MatchJSON (Settings)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- A syntax-level audit: normal calls write only a scratch local; the one
timing mutation uses a reference freshly assigned by its own block; the
assumptions service receives the original config local, not a synthesized
configuration. Drops retain their original place and are not skipped. -/
inductive Site (local_ : Nat) (writes : List (Loc × Rhs)) : End → Prop
  | ret : Site local_ writes .ret
  | ordinary (d name args next) (dest : Plain local_ d)
      (other : name ≠ "assumptions") (immutable : name ≠ "Timings::refresh_total") :
      Site local_ writes (.call d name args next)
  | assumptions (d next) (dest : Plain local_ d) :
      Site local_ writes (.call d "assumptions" [.at ⟨local_,[]⟩] next)
  | refresh (d p root next) (dest : Plain local_ d) (safeRoot : root ≠ local_ ∧ root ≠ 45)
      (last : writes.getLast? = some (⟨p,[]⟩,.ref ⟨root,[]⟩)) :
      Site local_ writes (.call d "Timings::refresh_total" [.at ⟨p,[]⟩] next)
  | drop (d next) (dest : Plain local_ d) : Site local_ writes (.drop d next)

structure CodeSafe (local_ : Nat) (c : Code) : Prop where
  assigns : ∀ pair ∈ c.body, Plain local_ pair.1
  site : Site local_ c.body c.last

theorem last_ref {w : World} {s t : Store} {xs : List (Loc × Rhs)} {p root : Nat}
    (last : xs.getLast? = some (⟨p,[]⟩,.ref ⟨root,[]⟩))
    (ran : assignAll w s xs = some t) : t p = .ref root [] := by
  obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
  change (List.foldlM (fun s (x : Loc × Rhs) => (x.2.eval w s).bind (store s x.1)) s
    (ys ++ [(⟨p,[]⟩,.ref ⟨root,[]⟩)])) = some t at ran
  rw [List.foldlM_append] at ran
  obtain ⟨mid,_,last⟩ := Option.bind_eq_some_iff.mp ran
  change some (mid.set p (.ref root [])) = some t at last
  cases last; simp [Store.set]

theorem arg_list_replace (img : Array String) (old : World) (s : Store) (args : List Arg) :
    args.mapM (Arg.eval (replace img old) s) = args.mapM (Arg.eval old s) := by
  induction args with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons,arg_replace,ih]

def AssumptionAgreement (img : Array String) (old : World) (cfg : Settings) (local_ : Nat) : Prop :=
  ∀ s, Kept cfg local_ s →
    (replace img old).call "assumptions" [.ref 45 []] s = old.call "assumptions" [.ref 45 []] s

theorem base_agreement {img r enc cfg local_} (gate : ReportAssumptions.gate img = true)
    (fit : ReportAssumptions.WordFit cfg) (runtime : RuntimeFits r enc cfg) :
    AssumptionAgreement img (BaseReport.world img r enc) cfg local_ := by
  intro s held
  have resolved := resolves held.1 held.2
  rw [held.1] at resolved
  exact baseAssumption gate fit runtime resolved

theorem unsupported_agreement {img r enc cfg local_} (gate : ReportAssumptions.gate img = true)
    (fit : ReportAssumptions.WordFit cfg) (runtime : RuntimeFits r enc cfg) :
    AssumptionAgreement img (UnsupportedReport.world img r enc) cfg local_ := by
  intro s held
  have resolved := resolves held.1 held.2
  rw [held.1] at resolved
  exact unsupportedAssumption gate fit runtime resolved

theorem next_same {img old cfg local_ xs last s} (agree : AssumptionAgreement img old cfg local_)
    (site : Site local_ xs last) (held : Kept cfg local_ s) :
    last.next (replace img old) s = last.next old s := by
  cases site with
  | ret => rfl
  | ordinary d name args next dest other immutable =>
    simp only [End.next]
    rw [arg_list_replace]
    simp only [replace,if_neg other]
  | assumptions d next dest =>
    have h := agree s held
    change (((replace img old).call "assumptions" [s local_] s).bind fun (v,t) =>
      (store t d v).bind fun out => some (next,out)) =
      ((old.call "assumptions" [s local_] s).bind fun (v,t) =>
      (store t d v).bind fun out => some (next,out))
    rw [held.1,h]
  | refresh d p root next dest safeRoot last =>
    simp only [End.next]
    rw [arg_list_replace]
    simp only [replace,show "Timings::refresh_total" ≠ "assumptions" from by decide,if_false]
  | drop d next dest =>
    simp only [End.next,replace,show "@drop" ≠ "assumptions" from by decide,if_false]

theorem kept_call {old cfg local_ s d name} {args : List Arg} {next pc t}
    (worldSafe : SafeWorld old local_) (held : Kept cfg local_ s)
    (dest : Plain local_ d) (safe : ∀ vs, args.mapM (Arg.eval old s) = some vs → CallSafe local_ name vs)
    (ran : (End.call d name args next).next old s = some (pc,t)) :
    Kept cfg local_ t := by
  change (args.mapM (Arg.eval old s)).bind (fun vs =>
    (old.call name vs s).bind (fun (v,u) => (store u d v).bind (fun out => some (next,out)))) = some (pc,t) at ran
  obtain ⟨vs,read,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨result,called,ran⟩ := Option.bind_eq_some_iff.mp ran
  rcases result with ⟨v,u⟩
  obtain ⟨out,stored,eq⟩ := Option.bind_eq_some_iff.mp ran
  have same := (Prod.mk.inj (Option.some.inj eq)).2
  subst out
  obtain ⟨hr,ho⟩ := worldSafe name vs s v u (safe vs read) called
  have hu : Kept cfg local_ u := ⟨hr.trans held.1,ho.trans held.2⟩
  exact kept_store hu dest stored

theorem kept_next {old cfg local_ xs last s mid pc t}
    (worldSafe : SafeWorld old local_) (site : Site local_ xs last)
    (held : Kept cfg local_ mid) (assigned : assignAll old s xs = some mid)
    (ran : last.next old mid = some (pc,t)) : Kept cfg local_ t := by
  cases site with
  | ret => contradiction
  | ordinary d name args next dest other immutable => exact kept_call worldSafe held dest (fun _ _ => Or.inl immutable) ran
  | assumptions d next dest => exact kept_call worldSafe held dest (fun _ _ => Or.inl (by decide)) ran
  | refresh d p root next dest safeRoot last =>
    have ptr := last_ref last assigned
    refine kept_call worldSafe held dest (fun vs read => ?_) ran
    change some [mid p] = some vs at read
    rw [ptr] at read
    cases read
    exact Or.inr ⟨root,[],rfl,safeRoot⟩
  | drop d next dest =>
    rcases d with ⟨i,path⟩
    obtain ⟨rfl,a,b⟩ := dest
    change (old.call "@drop" [.ref i [],mid i] mid).bind
      (finishDrop mid ⟨i,[]⟩ next) = some (pc,t) at ran
    obtain ⟨value,called,finish⟩ := Option.bind_eq_some_iff.mp ran
    rcases value with ⟨value,u⟩
    obtain ⟨hr,ho⟩ := worldSafe "@drop" [.ref i [],mid i] mid value u (Or.inl (by decide)) called
    have hu : Kept cfg local_ u := ⟨hr.trans held.1,ho.trans held.2⟩
    cases value <;> try contradiction
    rename_i tag fields
    cases fields with
    | cons _ _ => simp [finishDrop] at finish
    | nil =>
      by_cases h : tag = "()"
      · subst tag
        change some (next,u.set i .released) = some (pc,t) at finish
        cases finish
        exact kept_set hu a b
      · simp [finishDrop,h] at finish

/-- Every actual block runs in the new world and the old world with the
same store. The only replaced service reads the maintained original config
place, and the replacement theorem discharges that call. -/
theorem run_same {img old cfg local_ g s} (worldSafe : SafeWorld old local_)
    (agree : AssumptionAgreement img old cfg local_)
    (safe : ∀ c ∈ g, CodeSafe local_ c)
    (held : Kept cfg local_ s) (fuel pc : Nat) :
    run (replace img old) g fuel pc s = run old g fuel pc s := by
  induction fuel generalizing pc s with
  | zero => rfl
  | succ fuel ih =>
    cases found : g[pc]? with
    | none => simp [run,found]
    | some c =>
      have valid := safe c (List.mem_of_getElem? found)
      simp only [run,found]
      change ((assignAll (replace img old) s c.body).bind fun mid =>
        if c.last = .ret then some mid else
          (c.last.next (replace img old) mid).bind (fun (next,t) => run (replace img old) g fuel next t)) =
        ((assignAll old s c.body).bind fun mid =>
        if c.last = .ret then some mid else
          (c.last.next old mid).bind (fun (next,t) => run old g fuel next t))
      rw [assigns_replace]
      cases hb : assignAll old s c.body with
      | none => simp [hb]
      | some mid =>
        have hm := kept_assigns held valid.assigns hb
        change (if c.last = .ret then some mid else
          (c.last.next (replace img old) mid).bind (fun (next,t) => run (replace img old) g fuel next t)) =
          (if c.last = .ret then some mid else
          (c.last.next old mid).bind (fun (next,t) => run old g fuel next t))
        rw [next_same agree valid.site hm]
        by_cases ret : c.last = .ret
        · simp [ret]
        · simp only [ret,if_false]
          cases hs : c.last.next old mid with
          | none => rfl
          | some pair =>
            rcases pair with ⟨next,t⟩
            have ht := kept_next worldSafe valid.site hm hb hs
            exact ih ht next

end RegexRel.OneReader.ReportAssumptionsAdapter
