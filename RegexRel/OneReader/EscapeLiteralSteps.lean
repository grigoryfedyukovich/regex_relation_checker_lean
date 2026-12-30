import RegexRel.OneReader.EscapeLiteralWorld
import RegexRel.OneReader.EscapeLiteralConstructors

namespace RegexRel.OneReader.EscapeLiteral

open Decimal (blank readRef syntaxValue)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Within (w : World) (g : List Code) (fuel pc : Nat) (s : Store) (P : Store → Prop) : Prop :=
  ∃ t, P t ∧ run w g fuel pc s = some t

theorem Within.back {w g pc s next t P fuel} {c : Code}
    (atPc : g[pc]? = some c) (live : c.last ≠ .ret)
    (moved : advance w c s = some (next,t)) (rest : Within w g fuel next t P) :
    Within w g (fuel + 1) pc s P := by
  obtain ⟨final,post,ran⟩ := rest
  simp only [advance,Option.bind_eq_some_iff] at moved
  obtain ⟨m,body,nextStep⟩ := moved
  exact ⟨final,post,by simp [run,atPc,live,body,nextStep,ran]⟩

theorem Within.done {w g pc s t P fuel} {c : Code}
    (atPc : g[pc]? = some c) (last : c.last = .ret)
    (body : assignAll w s c.body = some t) (post : P t) :
    Within w g (fuel+1) pc s P :=
  ⟨t,post,by simp [run,atPc,last,body]⟩

theorem Within.widen {w g fuel fuel' pc s P}
    (enough : fuel ≤ fuel') (proved : Within w g fuel pc s P) : Within w g fuel' pc s P := by
  obtain ⟨final,post,ran⟩ := proved
  obtain ⟨left,rfl⟩ := Nat.le.dest enough
  exact ⟨final,post,run_add_fuel ran left⟩

theorem spanService_exact {img} (ok : Leaves.Id.spanNew.capture.check img = true) (s : Store)
    (lo hi : Nat) : (commonWorld img).call "Span::new" [.nat lo,.nat hi] s =
      some (FrontendErrors.span lo hi,s) := by
  change (Leaves.runChecked Leaves.Id.spanNew.capture img Leaves.world
    ((blank.set 1 (.nat lo)).set 2 (.nat hi))).map (·,s) = _
  rw [Leaves.runChecked_eq _ _ _ _ ok,Leaves.spanNew_exact]
  rfl

theorem exprService_exact {img} (ok : Leaves.Id.exprNew.capture.check img = true)
    (kind sp : Val) : exprService img kind sp = some (.node "Expr" [kind,sp]) := by
  unfold exprService
  rw [Leaves.runChecked_eq _ _ _ _ ok, Leaves.exprNew_exact]

theorem exprCall_exact {img} (ok : Leaves.Id.exprNew.capture.check img = true)
    (s : Store) (kind sp : Val) :
    (commonWorld img).call "Expr::new" [kind,sp] s = some (.node "Expr" [kind,sp],s) := by
  change (exprService img kind sp).map (·,s) = _
  rw [exprService_exact ok]; rfl

theorem strLenCall (img : Array String) (s : Store) (input : String) :
    (commonWorld img).call "core::str::<impl str>::len" [.str input] s =
      some (.nat input.utf8ByteSize,s) := rfl

theorem charLenCall (img : Array String) (s : Store) (c : Char) :
    (commonWorld img).call "char::methods::<impl char>::len_utf8" [.char c] s =
      some (.nat c.utf8Size,s) := rfl

theorem syntaxCall_exact {img} (newOk : FrontendErrors.newCheck img = true)
    (synOk : FrontendErrors.syntaxCheck img = true) (s : Store) (msg : String) (lo hi : Nat) :
    (commonWorld img).call "FrontendError::syntax::<&str>" [.str msg,FrontendErrors.span lo hi] s =
      some (syntaxValue msg lo hi,s) := by
  change (FrontendErrors.syntaxError img msg (FrontendErrors.span lo hi)).map (·,s) = _
  rw [FrontendErrors.syntax_exact newOk synOk]; rfl

theorem unsupportedCall_exact {img} (newOk : FrontendErrors.newCheck img = true)
    (ok : FrontendErrors.unsupportedCheck img = true) (s : Store) (msg : String) (lo hi : Nat) :
    (commonWorld img).call "FrontendError::unsupported::<&str>" [.str msg,FrontendErrors.span lo hi] s =
      some (FrontendErrors.error (.node "Unsupported" []) msg lo hi FrontendErrors.absent,s) := by
  change (FrontendErrors.unsupported img msg (FrontendErrors.span lo hi)).map (·,s) = _
  rw [FrontendErrors.unsupported_exact newOk ok]; rfl

theorem unsupportedStringCall_exact {img} (newOk : FrontendErrors.newCheck img = true)
    (ok : FrontendErrors.unsupportedCheck img = true) (s : Store) (msg : String) (lo hi : Nat) :
    (commonWorld img).call "FrontendError::unsupported::<std::string::String>" [.str msg,FrontendErrors.span lo hi] s =
      some (FrontendErrors.error (.node "Unsupported" []) msg lo hi FrontendErrors.absent,s) := by
  change (FrontendErrors.unsupported img msg (FrontendErrors.span lo hi)).map (·,s) = _
  rw [FrontendErrors.unsupported_exact newOk ok]; rfl

theorem hintCall_exact {img} (hintOk : FrontendErrors.hintCheck img = true)
    (s : Store) (kind : Val) (msg hint : String) (lo hi : Nat) (old : Val) :
    (commonWorld img).call "FrontendError::with_hint::<&str>"
      [FrontendErrors.error kind msg lo hi old,.str hint] s =
      some (FrontendErrors.error kind msg lo hi (FrontendErrors.present hint),s) := by
  change (FrontendErrors.withHint img (FrontendErrors.error kind msg lo hi old) hint).map (fun (v,_) => (v,s)) = _
  rw [FrontendErrors.hint_exact hintOk]; rfl

theorem eqService_exact {img} (ok : Leaves.Id.alphabetEq.capture.check img = true)
    (s : Store) (a b : Val) (mode : Alphabet)
    (readA : readRef s a = some (ScalarIntervals.tag mode))
    (readB : readRef s b = some (.node "Ascii" [])) :
    eqService img s a b = some (.bool (mode == .ascii)) := by
  unfold eqService
  rw [readA,readB]
  cases mode <;> simp [ScalarIntervals.tag,guard,Leaves.runChecked_eq _ _ _ _ ok,
    Leaves.alphabetEq_exact,Leaves.alphabetTag]

theorem eqCall_exact {img} (ok : Leaves.Id.alphabetEq.capture.check img = true)
    (s : Store) (a b : Val) (mode : Alphabet)
    (readA : readRef s a = some (ScalarIntervals.tag mode))
    (readB : readRef s b = some (.node "Ascii" [])) :
    (commonWorld img).call "<Alphabet as PartialEq>::eq" [a,b] s = some (.bool (mode == .ascii),s) := by
  change (eqService img s a b).map (·,s) = _
  rw [eqService_exact ok s a b mode readA readB]; rfl

theorem debugCall (img : Array String) (s : Store) (r : Val) :
    (commonWorld img).call "core::fmt::rt::Argument::<'_>::new_debug::<char>" [r] s =
      (do let .char c ← readRef s r | none
          return (.node "debug" [.char c],s)) := rfl

theorem displayCall (img : Array String) (s : Store) (r : Val) :
    (commonWorld img).call "core::fmt::rt::Argument::<'_>::new_display::<char>" [r] s =
      (do let .char c ← readRef s r | none
          return (.node "display" [.char c],s)) := rfl

theorem literalArgsCall (img : Array String) (s : Store) (r : Val) :
    (commonWorld img).call "Arguments::<'_>::new::<63, 1>" [.str literalFmt,r] s =
      (do let .node "[]" [.node "debug" [.char c]] ← readRef s r | none
          return (.node "FmtArgs" [.str (literalMessage c)],s)) := rfl

theorem escapeArgsCall (img : Array String) (s : Store) (r : Val) :
    (commonWorld img).call "Arguments::<'_>::new::<29, 1>" [.str escapeFmt,r] s =
      (do let .node "[]" [.node "display" [.char c]] ← readRef s r | none
          return (.node "FmtArgs" [.str (escapeMessage c)],s)) := rfl

theorem formatCall (img : Array String) (s : Store) (msg : String) :
    (commonWorld img).call "format" [.node "FmtArgs" [.str msg]] s = some (.str msg,s) := rfl

theorem mustUseCall (img : Array String) (s : Store) (msg : String) :
    (commonWorld img).call "must_use::<std::string::String>" [.str msg] s = some (.str msg,s) := rfl

end RegexRel.OneReader.EscapeLiteral
