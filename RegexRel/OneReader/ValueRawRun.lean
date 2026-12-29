import RegexRel.OneReader.ValueRawAccess

/-! The audit is defined from the same parsed texts as the ordinary
interpreter. It computes the reached stores once and retains the raw
access modes, not just the erased Args. Projecting its result returns
exactly the existing interpreter result. -/
namespace RegexRel.OneReader.ValueMemory
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

structure RawBlock where
  assignments : List Assign
  last : Term
  deriving Repr

def readRawBlock (b : List String × String) : Option RawBlock := do
  return ⟨← b.1.mapM assign,← term b.2⟩

def lowerAssign (locals : Nat → Option String) (a : Assign) : Option (Loc × Rhs) := do
  return (← a.dest.core,← a.value.coreTyped locals)

def RawBlock.lower (locals : Nat → Option String) (b : RawBlock) : Option Code := do
  return ⟨← b.assignments.mapM (lowerAssign locals),← b.last.core⟩

theorem mapM_bind_option {A B D : Type} (f : A → Option B) (g : B → Option D) (xs : List A) :
    (xs.mapM f).bind (fun bs => bs.mapM g) = xs.mapM (fun a => (f a).bind g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,Bind.bind]
    cases h : f a with
    | none => rfl
    | some b =>
      cases tail : xs.mapM f with
      | none => simp [tail,Option.bind_some,← ih]
      | some bs =>
        simp only [tail,Option.bind_some] at ih ⊢
        cases gb : g b <;> simp [gb,← ih]

theorem readRawBlock_lower (locals : Nat → Option String) (b : List String × String) :
    (readRawBlock b).bind (RawBlock.lower locals) = blockTyped locals b := by
  have eq := mapM_bind_option assign (lowerAssign locals) b.1
  change (readRawBlock b).bind (RawBlock.lower locals) =
    (do let lowered ← b.1.mapM (fun a => (assign a).bind (lowerAssign locals))
        return Code.mk lowered (← (← term b.2).core))
  rw [← eq]
  unfold readRawBlock RawBlock.lower
  cases h : b.1.mapM assign <;> simp only [h,Bind.bind,Option.bind_some] <;> try rfl
  rename_i as_
  cases parsed : term b.2 <;> cases lowered : as_.mapM (lowerAssign locals) <;> simp [parsed,lowered]

def readRawProgram (text : List (List String × String)) : Option (List RawBlock) :=
  text.mapM readRawBlock

theorem readRawProgram_lower (locals : Nat → Option String) (text : List (List String × String)) :
    (readRawProgram text).bind (fun bs => bs.mapM (RawBlock.lower locals)) =
      compileTyped locals text := by
  unfold readRawProgram compileTyped
  rw [mapM_bind_option]
  congr 1
  funext b
  exact readRawBlock_lower locals b

def auditAssigns (locals : Nat → Option String) (w : World) :
    List Assign → Store → Option (Store × List Access)
  | [], s => some (s,[])
  | a::as_, s => do
    let (loc,rhs) ← lowerAssign locals a
    let v ← rhs.eval w s
    let t ← store s loc v
    let (u,rest) ← auditAssigns locals w as_ t
    return (u,assignAccesses locals s a ++ rest)

theorem auditAssigns_erased {locals w as_ lowered}
    (compiled : as_.mapM (lowerAssign locals) = some lowered) (s : Store) :
    (auditAssigns locals w as_ s).map Prod.fst = assignAll w s lowered := by
  induction as_ generalizing lowered s with
  | nil =>
    have eq : lowered = [] := by simpa using compiled.symm
    subst lowered
    rfl
  | cons a as_ ih =>
    simp only [List.mapM_cons,Bind.bind] at compiled
    cases head : lowerAssign locals a with
    | none => simp [head] at compiled
    | some pair =>
      cases tail : as_.mapM (lowerAssign locals) with
      | none => simp [head,tail] at compiled
      | some body =>
        have eq : lowered = pair::body := by simpa [head,tail] using compiled.symm
        subst lowered
        rcases pair with ⟨loc,rhs⟩
        simp only [auditAssigns,head,Bind.bind,Option.bind_some,assignAll,List.foldlM_cons]
        cases evaluated : rhs.eval w s with
        | none => simp [evaluated]
        | some v =>
          simp only [evaluated,Option.bind_some]
          cases written : store s loc v with
          | none => simp [written]
          | some t =>
            simp only [written,Option.bind_some]
            have same := ih tail t
            change (Option.map Prod.fst (auditAssigns locals w as_ t)) = assignAll w t body at same
            change _ = assignAll w t body
            cases audited : auditAssigns locals w as_ t with
            | none => simp_all
            | some result => cases result; simp_all

/-- Call destination place is resolved in the actual post-callee store,
exactly as in End.next. The drop is recorded at its pre-drop place, not
as a fresh ownership transfer. No second service invocation is made. -/
def auditNext (locals : Nat → Option String) (w : World) (s : Store) (raw : Term) (last : End) :
    Option ((Nat × Store) × List Access) :=
  match last with
  | .call d c args n => do
    let vs ← args.mapM (·.eval w s)
    let (v,t) ← w.call c vs s
    let u ← store t d v
    return ((n,u),termReads locals s raw ++ termWrites locals t raw)
  | _ => (last.next w s).map (fun p => (p,termReads locals s raw))

theorem auditNext_erased (locals : Nat → Option String) (w : World) (s : Store)
    (raw : Term) (last : End) :
    (auditNext locals w s raw last).map Prod.fst = last.next w s := by
  cases last <;> try (simp [auditNext,End.next,Bind.bind]; done)
  case switch a arms other =>
    change (((End.switch a arms other).next w s).map (fun p => (p,termReads locals s raw))).map Prod.fst = _
    cases (End.switch a arms other).next w s <;> rfl
  case check want a n =>
    change (((End.check want a n).next w s).map (fun p => (p,termReads locals s raw))).map Prod.fst = _
    cases (End.check want a n).next w s <;> rfl
  case drop d n =>
    change (((End.drop d n).next w s).map (fun p => (p,termReads locals s raw))).map Prod.fst = _
    cases (End.drop d n).next w s <;> rfl
  case call d c args n =>
    simp only [auditNext,End.next,Bind.bind]
    cases evaluated : args.mapM (·.eval w s) with
    | none => rfl
    | some vs =>
      simp only [Option.bind_some]
      cases called : w.call c vs s with
      | none => simp [called]
      | some pair =>
        rcases pair with ⟨v,t⟩
        simp only [called,Option.bind_some]
        cases stored : store t d v <;> simp [stored]

end RegexRel.OneReader.ValueMemory
