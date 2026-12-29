import RegexRel.OneReader.ValueCallbackContract

/-! The converse of `RunTrace.project`. In the plain value memory, where a
state is a store and a reference is its target, every successful interpreter
run has a trace. With a complete registry the same holds through all nested
first-party calls. So the trace premise of the release candidates is
satisfiable, and for the real machine it is exactly what E1 and E2 state. -/
namespace RegexRel.OneReader.ValueMemory

/-- A state is a store, a reference is its target. -/
def plain : Memory Store Target where
  onRoute _ := True
  view s := s
  origin r := r
  live _ _ := True
  writable _ _ := True
  fetch := read
  update := write
  occupies _ a i := a = i
  history _ := []

theorem plain_e4v : E4V plain where
  reads _ _ _ _ := rfl
  writes x r v _ _ _ := by simp [plain]
  separate _ _ _ _ _ a b := a.trans b.symm
  noReuse _ _ := rfl

def plainBox : BoxAccess plain where
  permitted _ _ := True
  fetch := load
  update := store
  readExact _ _ _ _ _ := rfl
  writeExact x p v _ _ _ := by simp [plain]

variable {w : World} {s t : Store}

theorem plainBinding {p : Loc} {r : Nat × List Nat} (h : ordinaryLocate s p = some r) :
    PlaceBinding plain s p ⟨r.1,r.2⟩ := ⟨trivial,trivial,h⟩

theorem Read.realize {p : Loc} {v : Val} (h : load s p = some v) : Read plain plainBox s p v := by
  cases o : ordinaryLocate s p with
  | none => exact .box trivial trivial o v h
  | some r =>
    refine .ordinary ⟨r.1,r.2⟩ (plainBinding o) v ?_
    change read s ⟨r.1,r.2⟩ = some v
    simpa [read,load,ordinaryLocate_sound o] using h

theorem Write.realize {p : Loc} {v : Val} (h : store s p v = some t) : Write plain plainBox s p v t := by
  cases o : ordinaryLocate s p with
  | none => exact .box trivial trivial o t h
  | some r =>
    refine .ordinary ⟨r.1,r.2⟩ (plainBinding o) trivial t ?_
    change write s ⟨r.1,r.2⟩ v = some t
    simpa [write,store,ordinaryLocate_sound o] using h

theorem ReferenceTrace.realize {p : Loc} {o : Nat} {q : List Nat} (h : locate s p = some (o,q)) :
    ReferenceTrace plain plainBox s p o q := by
  cases c : ordinaryLocate s p with
  | none => exact .box o q trivial trivial c h
  | some r =>
    have := (ordinaryLocate_sound c).symm.trans h
    exact .ordinary o q (c.trans this)

theorem ArgTrace.realize {a : Arg} {v : Val} (h : a.eval w s = some v) : ArgTrace plain plainBox w s a v := by
  cases a with
  | «at» p => exact .readAt p v (Read.realize h)
  | _ => exact .const _ v (by intro p; simp) (by simpa [Arg.eval] using h)

theorem ArgsTrace.realize : ∀ {args : List Arg} {vals : List Val},
    args.mapM (·.eval w s) = some vals → ArgsTrace plain plainBox w s args vals
  | [], vals, h => by simp at h; subst h; exact .nil
  | a :: rest, vals, h => by
    simp only [List.mapM_cons,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨v,head,vs,tail,rfl⟩ := h
    exact .cons (ArgTrace.realize head) (ArgsTrace.realize tail)

theorem RhsTrace.realize {r : Rhs} {v : Val} (h : r.eval w s = some v) : RhsTrace plain plainBox w s r v := by
  cases r with
  | use a => exact .use (ArgTrace.realize h)
  | ref p =>
    simp only [Rhs.eval,Option.map_eq_some_iff] at h
    obtain ⟨⟨o,q⟩,at_,rfl⟩ := h
    exact .ref (ReferenceTrace.realize at_)
  | disc p =>
    simp only [Rhs.eval] at h
    split at h
    · rename_i tag fields got
      cases h
      exact .disc (Read.realize got)
    · cases h
  | cast k a =>
    simp only [Rhs.eval,Option.bind_eq_some_iff] at h
    obtain ⟨val,arg,done⟩ := h
    exact .cast (ArgTrace.realize arg) done
  | wordOp n width a b =>
    simp only [Rhs.eval,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨l,left,h⟩ := h
    split at h
    · obtain ⟨r,right,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · exact .word (ArgTrace.realize left) (ArgTrace.realize right) h
      · cases h
    · cases h
  | op n args =>
    match args, h with
    | [], h => simp [Rhs.eval] at h
    | [a], h =>
      simp only [Rhs.eval,Option.bind_eq_some_iff] at h
      obtain ⟨val,arg,done⟩ := h
      exact .unary (ArgTrace.realize arg) done
    | [a,b], h =>
      simp only [Rhs.eval,Bind.bind,Option.bind_eq_some_iff] at h
      obtain ⟨l,left,r,right,done⟩ := h
      exact .binary (ArgTrace.realize left) (ArgTrace.realize right) done
    | _ :: _ :: _ :: _, h => simp [Rhs.eval] at h
  | make tag args =>
    simp only [Rhs.eval,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨vals,all,rfl⟩ := h
    exact .make (ArgsTrace.realize all)

theorem AssignmentTrace.realize : ∀ {b : List (Loc × Rhs)} {s t : Store},
    assignAll w s b = some t → AssignmentTrace plain plainBox w s b t
  | [], s, t, h => by simp [assignAll] at h; subst h; exact .nil s
  | (p,r) :: rest, s, t, h => by
    simp only [assignAll,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨v,value,stored⟩,tail⟩ := h
    exact .cons (RhsTrace.realize value) (Write.realize stored) (AssignmentTrace.realize tail)

/-- `calls` need only cover the calls that this world answers. -/
def Answers (w : World) (calls : CallTrace Store) : Prop :=
  ∀ s name args out t, w.call name args s = some (out,t) → calls s name args out t

theorem EndTrace.realize {calls : CallTrace Store} (answers : Answers w calls) {e : End} {n : Nat}
    (h : e.next w s = some (n,t)) : EndTrace plain plainBox w calls s e n t := by
  cases e with
  | goto d => simp only [End.next,Option.some.injEq,Prod.mk.injEq] at h; obtain ⟨rfl,rfl⟩ := h; exact .goto _
  | ret => simp [End.next] at h
  | stop => simp [End.next] at h
  | switch a arms other =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨k,⟨v,arg,tagged⟩,h⟩ := h
    have both : selected arms other k = some n ∧ s = t := by
      unfold selected
      split at h
      · rename_i pair found
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        simp [found,h.1,h.2]
      · rename_i found
        obtain ⟨d,rfl,eq⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at eq
        simp [found,eq.1,eq.2]
    obtain ⟨branch,rfl⟩ := both
    exact .switch (ArgTrace.realize arg) tagged branch
  | check want a d =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨k,⟨v,arg,tagged⟩,h⟩ := h
    split at h
    · rename_i same
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .check (ArgTrace.realize arg) (same ▸ tagged)
    · cases h
  | drop d k =>
    simp only [End.next,dropArgs,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨args,⟨⟨o,q⟩,at_,v,got,rfl⟩,⟨out,u⟩,called,done⟩ := h
    unfold finishDrop at done
    split at done
    · rename_i eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      simp only [Bind.bind,Option.bind_eq_some_iff,at_,Option.some.injEq,exists_eq_left'] at done
      obtain ⟨next,released,done⟩ := done
      cases done
      exact .drop (ReferenceTrace.realize at_) (Read.realize (by simp [load,at_,got]))
        (answers _ _ _ _ _ called) ⟨next,released,rfl⟩
    · cases done
  | call d c args k =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨vals,all,⟨out,u⟩,called,z,stored,rfl,rfl⟩ := h
    exact .call (ArgsTrace.realize all) (answers _ _ _ _ _ called) (Write.realize stored)

/-- Every successful run of any code has a trace in the plain memory. -/
theorem RunTrace.realize {calls : CallTrace Store} (answers : Answers w calls) {g : List Code} :
    ∀ {fuel pc : Nat} {s t : Store}, run w g fuel pc s = some t →
      RunTrace plain plainBox w calls g fuel pc s t
  | 0, _, _, _, h => by simp [run] at h
  | fuel + 1, pc, s, t, h => by
    simp only [run,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨c,found,u,body,h⟩ := h
    split at h
    · rename_i last
      cases h
      exact .ret trivial trivial found (AssignmentTrace.realize body) last
    · rename_i active
      obtain ⟨⟨next,z⟩,moved,rest⟩ := Option.bind_eq_some_iff.mp h
      exact .step trivial trivial trivial found (AssignmentTrace.realize body) active
        (EndTrace.realize answers moved) (RunTrace.realize answers rest)

/-- What a finished inventory must provide: every call that a world answers is
an allowed external service, or selects a checked frame of smaller rank that
runs to the same answer. No input-specific list of bindings is needed. -/
structure Complete (r : CallRegistry Store) (rank : Nat → Nat) : Prop where
  answered : ∀ id name args s out t, (r.world id).call name args s = some (out,t) →
    (r.firstParty id name = false ∧ r.externalAllowed id name = true ∧ r.e3 id s name args out t) ∨
    ∃ f, r.select id name args s = some f ∧ rank f.callee < rank id ∧
      f.invoke r.world = some (out,t)

/-- The recursive trace witness, through every nested first-party call. -/
theorem BoundCalls.realize {r : CallRegistry Store} {rank : Nat → Nat} (complete : Complete r rank) :
    ∀ (depth id : Nat), rank id ≤ depth → Answers (r.world id) (BoundCalls plain plainBox r depth id)
  | 0, id, low => by
    intro s name args out t called
    rcases complete.answered id name args s out t called with outside | ⟨f,_,less,_⟩
    · exact outside
    · omega
  | depth + 1, id, low => by
    intro s name args out t called
    rcases complete.answered id name args s out t called with outside | ⟨f,selected,less,invoked⟩
    · exact .inl outside
    · simp only [Frame.invoke,Option.bind_eq_some_iff] at invoked
      obtain ⟨finished,ran,returned⟩ := invoked
      exact .inr ⟨f,f.initial,finished,selected,rfl,
        RunTrace.realize (BoundCalls.realize complete depth f.callee (by omega)) ran,returned⟩

/-- Runs and traces coincide in the plain memory, at any call depth. -/
theorem run_iff_trace {r : CallRegistry Store} {rank : Nat → Nat} (complete : Complete r rank)
    (fit : RegistryFit plain r) (id fuel pc : Nat) (g : List Code) (s t : Store) :
    run (r.world id) g fuel pc s = some t ↔
      RunTrace plain plainBox (r.world id) (BoundCalls plain plainBox r (rank id) id) g fuel pc s t :=
  ⟨RunTrace.realize (BoundCalls.realize complete _ _ (Nat.le_refl _)),
    fun trace => RunTrace.project_registry plain_e4v fit trace⟩

/-- The same inventory condition with library calls that run first-party
callbacks. The wrapper protocol supplies the ordered requests. Each request
must select a checked frame of smaller rank that runs to the stated answer. -/
structure CompleteWithCallbacks (r : CallRegistry Store) (wrappers : CallbackRegistry Store)
    (rank : Nat → Nat) : Prop where
  positive : ∀ id name, wrappers.permitted id name = true → 0 < rank id
  answered : ∀ id name args s out t, (r.world id).call name args s = some (out,t) →
    (r.firstParty id name = false ∧ r.externalAllowed id name = true ∧ r.e3 id s name args out t) ∨
    (wrappers.permitted id name = false ∧ ∃ f, r.select id name args s = some f ∧
      rank f.callee < rank id ∧ f.invoke r.world = some (out,t)) ∨
    (wrappers.permitted id name = true ∧ ∃ requests, wrappers.trace id s name args requests out t ∧
      ∀ q ∈ requests, r.firstParty q.context q.name = true ∧
        ∃ f, r.select q.context q.name q.args q.before = some f ∧
          rank f.callee < rank id ∧ f.invoke r.world = some (q.result,q.after))

theorem BoundCallsWithCallbacks.realize {r : CallRegistry Store} {wrappers : CallbackRegistry Store}
    {rank : Nat → Nat} (complete : CompleteWithCallbacks r wrappers rank) :
    ∀ (depth id : Nat), rank id ≤ depth →
      Answers (r.world id) (BoundCallsWithCallbacks plain plainBox r wrappers depth id)
  | 0, id, low => by
    intro s name args out t called
    rcases complete.answered id name args s out t called with outside | ⟨_,f,_,less,_⟩ | ⟨permitted,requests,receipt,all⟩
    · exact outside
    · omega
    · have := complete.positive id name permitted
      omega
  | depth + 1, id, low => by
    intro s name args out t called
    rcases complete.answered id name args s out t called with
      outside | ⟨direct,f,selected,less,invoked⟩ | ⟨permitted,requests,receipt,all⟩
    · exact .inl outside
    · simp only [Frame.invoke,Option.bind_eq_some_iff] at invoked
      obtain ⟨finished,ran,returned⟩ := invoked
      exact .inr (.inl ⟨f,f.initial,finished,direct,selected,rfl,
        RunTrace.realize (BoundCallsWithCallbacks.realize complete depth f.callee (by omega)) ran,returned⟩)
    · refine .inr (.inr ⟨requests,permitted,receipt,fun q inside => ?_⟩)
      obtain ⟨first,f,selected,less,invoked⟩ := all q inside
      simp only [Frame.invoke,Option.bind_eq_some_iff] at invoked
      obtain ⟨finished,ran,returned⟩ := invoked
      exact ⟨f,f.initial,finished,first,selected,rfl,
        RunTrace.realize (BoundCallsWithCallbacks.realize complete depth f.callee (by omega)) ran,returned⟩

/-- Runs and traces coincide for the call relation that the release
candidates use. -/
theorem run_iff_trace_with_callbacks {r : CallRegistry Store} {wrappers : CallbackRegistry Store}
    {rank : Nat → Nat} (complete : CompleteWithCallbacks r wrappers rank)
    (fit : RegistryFit plain r) (callbacks : CallbackFit plain r wrappers)
    (id fuel pc : Nat) (g : List Code) (s t : Store) :
    run (r.world id) g fuel pc s = some t ↔
      RunTrace plain plainBox (r.world id)
        (BoundCallsWithCallbacks plain plainBox r wrappers (rank id) id) g fuel pc s t :=
  ⟨RunTrace.realize (BoundCallsWithCallbacks.realize complete _ _ (Nat.le_refl _)),
    fun trace => RunTrace.project_with_callbacks plain_e4v fit callbacks trace⟩

#print axioms run_iff_trace
#print axioms run_iff_trace_with_callbacks
end RegexRel.OneReader.ValueMemory
