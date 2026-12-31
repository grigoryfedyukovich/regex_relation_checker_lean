import RegexRel.OneReader.GroupSccConcat
import RegexRel.OneReader.GroupSccConcatLoop
import RegexRel.OneReader.GroupSccConcatMany
import RegexRel.OneReader.GroupSccCompose

/-! Induction over an arbitrary successful sequence of actual repeat
calls. Concat's loop count is not bounded by a finite path enumeration;
the trace describes each successful call, which remains a real
interpreter invocation when this result is composed. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

structure PieceInfo where
  kind : Val
  lo : Nat
  hi : Nat

def PieceInfo.encoded (p : PieceInfo) : Val := expr p.kind p.lo p.hi

def concatResult (start : Nat) (pieces : List PieceInfo) : Val :=
  match pieces.reverse with
  | [] => emptyExpr start start
  | [a] => a.encoded
  | a :: _ :: _ => expr (.node "Concat" [.node "slice" (pieces.map PieceInfo.encoded)]) start a.hi

private def traceBb0 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.bool false)),             ((⟨3, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨2, []⟩)              "Parser::<'_>::current_offset"              [Arg.at (⟨3, []⟩)]              1 }
private theorem traceAt0 : code54411[0]? = some traceBb0 := rfl
private def traceBb1 : Code := { body := [], last := End.call (⟨4, []⟩) "Vec::<Expr>::new" [] 2 }
private theorem traceAt1 : code54411[1]? = some traceBb1 := rfl
private def traceBb2 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 3 }
private theorem traceAt2 : code54411[2]? = some traceBb2 := rfl
private def traceBb3 : Code := { body := [((⟨6, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨5, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨6, []⟩)]              4 }
private theorem traceAt3 : code54411[3]? = some traceBb3 := rfl
private def traceBb4 : Code := { body := [((⟨7, []⟩), Rhs.disc (⟨5, []⟩))],    last := End.switch              (Arg.at (⟨7, []⟩))              [(1, 5), (0, 16)]              (some 12) }
private theorem traceAt4 : code54411[4]? = some traceBb4 := rfl
private def traceBb5 : Code := { body := [((⟨8, []⟩),              Rhs.use                (Arg.at                  (⟨5, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at (⟨8, []⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(41, 7), (124, 7)]              (some 6) }
private theorem traceAt5 : code54411[5]? = some traceBb5 := rfl
private def traceBb7 : Code := { body := [((⟨9, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 8 }
private theorem traceAt7 : code54411[7]? = some traceBb7 := rfl
private def traceBb8 : Code := { body := [],    last := End.switch (Arg.at (⟨9, []⟩)) [(0, 9)] (some 16) }
private theorem traceAt8 : code54411[8]? = some traceBb8 := rfl

/-- Fully general successful concat tail, selected by the actual vector
length case, not by the mathematical model. -/
theorem concatFinish (invoke : Invoke) (s : Store) (owner : Val) (start : Nat)
    (pieces : List PieceInfo) (vec : s 4 = .node "slice" (pieces.map PieceInfo.encoded))
    (flag : s 35 = .bool true) (atStart : s 2 = .nat start) (state : s 100 = owner) :
    Returns (world fixed {} invoke) code54411 16 s
      (fun t => t 0 = .node "Ok" [concatResult start pieces] ∧ t parserOwner = owner) := by
  induction pieces using List.reverseRecOn with
  | nil =>
    exact groupWeaken (concatTailEmpty invoke s owner start vec flag atStart state)
      (fun _ h => ⟨h.1,h.2.1⟩)
  | append_singleton pre last ih =>
    rcases last with ⟨kind,lo,hi⟩
    cases pre with
    | nil =>
      exact groupWeaken (concatTailSingle invoke s owner kind start lo hi vec flag atStart state)
        (fun _ h => ⟨h.1,h.2.1⟩)
    | cons p ps =>
      have held : s 4 = .node "slice" ((p::ps).map PieceInfo.encoded ++ [expr kind lo hi]) := by
        simpa [List.map_append,PieceInfo.encoded] using vec
      have nonempty : (p::ps).map PieceInfo.encoded ≠ [] := by simp
      have body := concatTailMany invoke s owner kind ((p::ps).map PieceInfo.encoded) start lo hi
        nonempty held flag atStart state
      apply groupWeaken body
      intro t h
      refine ⟨?_,h.2.1⟩
      rw [h.1]
      unfold concatResult
      rw [List.reverse_append]
      cases rev : (p::ps).reverse with
      | nil => simp at rev
      | cons first rest => simp [List.map_append,PieceInfo.encoded]

inductive ConcatBoundary where
  | eof | close (byte : Nat) | bar (byte : Nat)

def ConcatBoundary.encoded : ConcatBoundary → Val
  | .eof => closingLook none
  | .close n => closingLook (some n)
  | .bar n => .node "Some" [.node "" [.nat n,.char '|']]

private theorem concatTraceStop (invoke : Invoke) (s : Store) (owner : Val)
    (close : ConcatBoundary) (P : Store → Prop)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (peeked : invoke .peek owner = some (close.encoded,owner))
    (tail : ∀ t : Store, t 4 = s 4 → t 35 = s 35 → t 2 = s 2 → t 100 = owner →
      Returns (world fixed {} invoke) code54411 16 t P) :
    Returns (world fixed {} invoke) code54411 3 s P := by
  change s 1 = .ref 100 [] at self
  gsblock traceAt3 [traceBb3,self,state,peeked]
  cases close with
  | eof =>
    gsblock traceAt4 [traceBb4,self,state,peeked,ConcatBoundary.encoded]
    apply tail
    all_goals simp [Store.set,state]
  | close offset =>
    gsblock traceAt4 [traceBb4,self,state,peeked,ConcatBoundary.encoded]
    gsblock traceAt5 [traceBb5,self,state,peeked,ConcatBoundary.encoded]
    gsblock traceAt7 [traceBb7,self,state,peeked]
    gsblock traceAt8 [traceBb8,self,state,peeked]
    apply tail
    all_goals simp [Store.set,state]

  | bar offset =>
    gsblock traceAt4 [traceBb4,self,state,peeked,ConcatBoundary.encoded]
    gsblock traceAt5 [traceBb5,self,state,peeked,ConcatBoundary.encoded]
    gsblock traceAt7 [traceBb7,self,state,peeked]
    gsblock traceAt8 [traceBb8,self,state,peeked]
    apply tail
    all_goals simp [Store.set,state]

/-- The trace consists of actual invoke facts for the successive owners;
there are no premises asserting a concat result. -/
inductive PieceTrace (invoke : Invoke) : Val → Val → List PieceInfo → Prop
  | stop (owner : Val) (close : ConcatBoundary) :
      invoke .peek owner = some (close.encoded,owner) → PieceTrace invoke owner owner []
  | more {owner next final : Val} {pieces : List PieceInfo}
      (piece : PieceInfo) (offset : Nat) (look : Char) :
      invoke .peek owner = some (.node "Some" [.node "" [.nat offset,.char look]],owner) →
      41 ≠ look.toNat → 124 ≠ look.toNat →
      invoke .repeat owner = some (.node "Ok" [piece.encoded],next) →
      PieceTrace invoke next final pieces →
      PieceTrace invoke owner final (piece::pieces)

/-- Induct over the complete actual concat loop from any accumulated
prefix. Each iteration executes the real repeat transfer and Vec push. -/
theorem concatLoopTrace (invoke : Invoke) (owner final : Val) (pieces : List PieceInfo)
    (trace : PieceTrace invoke owner final pieces) (s : Store) (start : Nat)
    (pre : List PieceInfo) (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (vec : s 4 = .node "slice" (pre.map PieceInfo.encoded)) (flag : s 35 = .bool true)
    (atStart : s 2 = .nat start) :
    Returns (world fixed {} invoke) code54411 3 s
      (fun t => t 0 = .node "Ok" [concatResult start (pre ++ pieces)] ∧ t parserOwner = final) := by
  induction trace generalizing s pre with
  | stop owner close peeked =>
    apply concatTraceStop invoke s owner close _ self state peeked
    intro t v f st ow
    simpa using concatFinish invoke t owner start pre (v.trans vec) (f.trans flag) (st.trans atStart) ow
  | @more owner next final pieces piece offset look peeked notClose notBar repeated trace ih =>
    rcases piece with ⟨kind,lo,hi⟩
    apply concatPushOne invoke s owner next kind (pre.map PieceInfo.encoded) start lo hi offset look
      self state vec flag atStart peeked notClose notBar repeated
    intro t se ow vs fl st
    have newer : t 4 = .node "slice" ((pre ++ [PieceInfo.mk kind lo hi]).map PieceInfo.encoded) := by
      simpa [List.map_append,PieceInfo.encoded] using vs
    have usingIH := ih t (pre ++ [PieceInfo.mk kind lo hi]) se ow newer fl st
    simpa only [List.append_assoc,List.singleton_append] using usingIH

/-- Entire captured concat body, from entry, for any finite successful
trace with all typed repeat results. -/
theorem concatTraceReturns (invoke : Invoke) (owner final : Val) (start : Nat)
    (pieces : List PieceInfo) (offsetCall : invoke .offset owner = some (.nat start,owner))
    (trace : PieceTrace invoke owner final pieces) :
    Returns (world fixed {} invoke) code54411 0 (frame owner)
      (fun t => t 0 = .node "Ok" [concatResult start pieces] ∧ t parserOwner = final) := by
  gsblock traceAt0 [traceBb0,offsetCall]
  gsblock traceAt1 [traceBb1,offsetCall]
  gsblock traceAt2 [traceBb2,offsetCall]
  simpa using concatLoopTrace invoke owner final pieces trace _ start [] rfl rfl rfl rfl rfl

end RegexRel.OneReader.ParserGroup
