import RegexRel.OneReader.RelocateFrontendHint
import RegexRel.OneReader.RelocateSpan

namespace RegexRel.OneReader.Relocate
open ValueMemory FrontendErrors
set_option maxRecDepth 19000
set_option maxHeartbeats 5000000

def frontendValue (img : Array String) : String → List Val → Option Val
  | "Span::join", [l,r] => ClassParser.runSpanJoin img l r
  | "FrontendError::syntax::<&str>", [.str msg,sp]
  | "FrontendError::syntax::<std::string::String>", [.str msg,sp] => syntaxError img msg sp
  | "FrontendError::unsupported::<&str>", [.str msg,sp]
  | "FrontendError::unsupported::<std::string::String>", [.str msg,sp] => unsupported img msg sp
  | "FrontendError::with_hint::<&str>", [e,.str msg] => (withHint img e msg).map Prod.fst
  | _,_ => none

def frontendCall (img : Array String) : Call := fun n args s =>
  (frontendValue img n args).map (·,s)

variable {img : Array String} {ρ : Map}

theorem construct_moves {sp SP kind K v : Val} {msg : String}
    (kind_ : Same ρ kind K) (same : Same ρ sp SP)
    (got : construct img kind msg sp = some v) :
    ∃ V, construct img K msg SP = some V ∧ Same ρ v V := by
  obtain ⟨gate,a,b,x,y,rfl⟩ := construct_some.mp got
  obtain ⟨A,x',sa⟩ := same.sub x
  obtain ⟨B,y',sb⟩ := same.sub y
  refine ⟨_,construct_some.mpr ⟨gate,A,B,x',y',rfl⟩,?_⟩
  exact .node _ (.cons kind_ (.cons (.str _) (.cons sa (.cons sb (.cons (.node _ .nil) .nil)))))

theorem hint_moves {e E v drop : Val} {msg : String} (same : Same ρ e E)
    (got : withHint img e msg = some (v,drop)) :
    ∃ V D, withHint img E msg = some (V,D) ∧ Same ρ v V ∧ Same ρ drop D := by
  obtain ⟨gate,t,a,b,c,d,xs,rfl,rfl⟩ := hint_some.mp got
  cases same with
  | node _ fields =>
    cases fields with | cons sa fields =>
    cases fields with | cons sb fields =>
    cases fields with | cons sc fields =>
    cases fields with | cons sd fields =>
    cases fields with | cons old tail =>
    refine ⟨_,_,hint_some.mpr ⟨gate,_,_,_,_,_,_,rfl,rfl⟩,?_,old⟩
    exact .node _ (.cons sa (.cons sb (.cons sc (.cons sd
      (.cons (.node _ (.cons (.str _) .nil)) tail)))))

private theorem bounds_move {t : String} {a b : Nat} {xs : List Val} {V : Val}
    (h : Same ρ (.node t (.nat a :: .nat b :: xs)) V) :
    ∃ ys, V = .node t (.nat a :: .nat b :: ys) := by
  cases h with
  | node _ fields =>
    cases fields with | cons x rest =>
    cases rest with | cons y _ =>
    cases x; cases y
    exact ⟨_,rfl⟩

theorem join_moves {l r L R v : Val} (hl : Same ρ l L) (hr : Same ρ r R)
    (got : ClassParser.runSpanJoin img l r = some v) :
    ClassParser.runSpanJoin img L R = some v ∧ Same ρ v v := by
  obtain ⟨gate,lt,a,b,ls,rt,c,d,rs,rfl,rfl,rfl⟩ := join_some.mp got
  obtain ⟨_,rfl⟩ := bounds_move hl
  obtain ⟨_,rfl⟩ := bounds_move hr
  exact ⟨join_some.mpr ⟨gate,_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩,same_solid _ rfl⟩

theorem FrontendOn.move {call : Call} (h : FrontendOn img call) {n : String} {vs VS : List Val}
    {v : Val} (s : Store) (args : SameL ρ vs VS) (got : frontendValue img n vs = some v) :
    ∃ V, call n VS s = some (V,s) ∧ Same ρ v V := by
  unfold frontendValue at got
  split at got <;> try contradiction
  all_goals
    obtain _ | ⟨x,_ | ⟨y,rest⟩⟩ := args
    cases rest
  case h_1 =>
    obtain ⟨ran,same⟩ := join_moves x y got
    exact ⟨_,h.join _ _ _ s ran,same⟩
  case h_2 | h_3 =>
    cases x
    obtain ⟨gate,built⟩ := syntaxError_some.mp got
    obtain ⟨V,ran,same⟩ := construct_moves (.node _ .nil) y built
    exact ⟨_,h.syntaxError _ _ _ _ s (by first | exact .inl rfl | exact .inr rfl)
      (syntaxError_some.mpr ⟨gate,ran⟩),same⟩
  case h_4 | h_5 =>
    cases x
    obtain ⟨gate,built⟩ := unsupported_some.mp got
    obtain ⟨V,ran,same⟩ := construct_moves (.node _ .nil) y built
    exact ⟨_,h.unsupported _ _ _ _ s (by first | exact .inl rfl | exact .inr rfl)
      (unsupported_some.mpr ⟨gate,ran⟩),same⟩
  case h_6 =>
    cases y
    obtain ⟨⟨v,drop⟩,ran,rfl⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨_,_,done,same,_⟩ := hint_moves x ran
    exact ⟨_,h.hint _ _ _ _ s done,same⟩

theorem FrontendOn.answer {W : World} {r : CallRecord} (h : FrontendOn img W.call)
    (got : frontendCall img r.name r.args r.caller = some (r.result,r.returned)) :
    Answers ρ W r := by
  obtain ⟨v,seen,eq⟩ := Option.map_eq_some_iff.mp got
  obtain ⟨rfl,store⟩ := Prod.mk.inj eq
  intro VS S args rel
  obtain ⟨_,done,same⟩ := h.move S args seen
  exact ⟨_,_,done,same,store ▸ rel,Kept.refl rel⟩

end RegexRel.OneReader.Relocate
