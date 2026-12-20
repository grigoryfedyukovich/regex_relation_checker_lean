module

public import RegexRel.SourceMatch.EmitProcess

/-! The intended call list is a specification. Evaluating play inspects
no continuation after an abort. The first-fault theorem allows arbitrary
short delivery on earlier, returning calls. -/

@[expose] public section
namespace RegexRel.SourceMatch.Emit

def calls : Script → List Action
  | .step a k => a :: calls (k ())
  | _ => []

def record (io : Service) (as : List Action) : List Event :=
  as.map fun a => (a, response io a)

def Returns (io : Service) (as : List Action) : Prop :=
  ∀ a ∈ as, (response io a).fault = none

def Complete (io : Service) (s : Script) : Prop :=
  ∀ site frame, Action.write site frame ∈ calls s → io site frame = .delivered

def First (io : Service) (s : Script) (prior : List Action) (site : Site) (frame : ByteArray)
    (f : Fault) (n : Nat) : Prop :=
  (∃ later, calls s = prior ++ .write site frame :: later) ∧
  Returns io prior ∧ io site frame = .abort f n

theorem good_complete (s : Script) : Complete good s := fun _ _ _ => rfl

theorem play_complete {io : Service} {s : Script} (full : Complete io s) :
    play io s = play good s := by
  induction s with
  | exit | unavailable => rfl
  | step a k ih =>
    have here : response io a = .delivered := by
      cases a with
      | write site frame => exact full site frame (by rw [calls]; exact .head _)
      | _ => rfl
    have later : Complete io (k ()) := by
      intro site frame h
      exact full _ _ (by rw [calls]; exact .tail _ h)
    rw [step_good, play, here]
    exact congrArg (Trace.push a .delivered) (ih () later)

theorem complete_run {io : Service} {input : MatchRelG3CliEndpoint.Input}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : MatchRelG3CliEndpoint.Format I S}
    {analyze : Analyze} {render : Render} {args : List String}
    (full : Complete io (program input fs fmt analyze render args)) :
    run io input fs fmt analyze render args = run good input fs fmt analyze render args :=
  play_complete full

theorem returning_trace {io : Service} {s : Script} (ok : Returns io (calls s)) :
    play io s = ⟨record io (calls s), (play good s).stop⟩ := by
  induction s with
  | exit | unavailable => rfl
  | step a k ih =>
    rw [calls] at ok
    rw [step_return (ok a (.head _)), step_good, ih () (fun _ h => ok _ (.tail _ h))]
    rfl

theorem first_trace {io : Service} {s : Script} {prior : List Action} {site : Site}
    {frame : ByteArray} {f : Fault} {n : Nat} (first : First io s prior site frame f n) :
    play io s = ⟨record io prior ++ [(.write site frame, .abort f n)], .abort f⟩ := by
  obtain ⟨⟨later, h⟩, ok, bad⟩ := first
  induction prior generalizing s with
  | nil =>
    cases s with
    | exit | unavailable => contradiction
    | step a k =>
      obtain ⟨rfl, _⟩ := List.cons.inj h
      exact step_abort bad k
  | cons a prior ih =>
    cases s with
    | exit | unavailable => contradiction
    | step b k =>
      obtain ⟨rfl, eq⟩ := List.cons.inj h
      rw [step_return (ok _ (.head _)), ih eq (fun _ mem => ok _ (.tail _ mem))]
      rfl

theorem first_iff (io : Service) (s : Script) (f : Fault) :
    (play io s).stop = .abort f ↔ ∃ prior site frame n, First io s prior site frame f n := by
  constructor
  · induction s with
    | exit | unavailable => intro h; contradiction
    | step a k ih =>
      intro stop
      cases h : (response io a).fault with
      | none =>
        rw [step_return h] at stop
        obtain ⟨prior,site,frame,n,⟨later,eq⟩,ok,bad⟩ := ih () stop
        refine ⟨a :: prior,site,frame,n,⟨later, ?_⟩,?_,bad⟩
        · rw [calls,eq,List.cons_append]
        · intro b mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact h
          · exact ok _ mem
      | some why =>
        rw [play] at stop
        simp only [h, Stop.abort.injEq] at stop
        subst why
        cases a with
        | write site frame =>
          rw [response] at h
          cases heard : io site frame with
          | delivered | short => rw [heard] at h; contradiction
          | abort g n =>
            rw [heard] at h
            obtain rfl := Option.some.inj h
            exact ⟨[],site,frame,n,⟨calls (k ()),rfl⟩,by intro _ hm; contradiction,heard⟩
        | _ => contradiction
  · rintro ⟨_,_,_,_,first⟩
    rw [first_trace first]

theorem stream_append (ch : MatchRelG3CliControl.OutputChannel) (as bs : List Event) :
    stream ch (as ++ bs) = stream ch as ++ stream ch bs := by
  induction as with
  | nil => exact ByteArray.empty_append.symm
  | cons event es ih =>
    obtain ⟨a,r⟩ := event
    cases a with
    | write site bytes =>
      rw [List.cons_append, stream, stream, ih]
      split <;> simp [ByteArray.append_assoc]
    | _ => exact ih

theorem first_bytes {io : Service} {s : Script} {prior : List Action} {site : Site}
    {frame : ByteArray} {f : Fault} {n : Nat} (first : First io s prior site frame f n)
    (ch : MatchRelG3CliControl.OutputChannel) :
    stream ch (play io s).events =
      stream ch (record io prior) ++
        (if site.channel = ch then frame.extract 0 n else ByteArray.empty) ∧
      observe (play io s) = none := by
  rw [first_trace first]
  refine ⟨?_,rfl⟩
  simp only [stream_append, stream, Receipt.bytes, ByteArray.append_empty]

end RegexRel.SourceMatch.Emit
