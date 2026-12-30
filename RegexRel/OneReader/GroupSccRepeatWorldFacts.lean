import RegexRel.OneReader.GroupSccRepeatWorld

namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 12000

@[simp] theorem repeatTags (img) (inv) (brace) (name) :
    (repeatWorld img inv brace).tagNumber name = tags name := rfl

@[simp] theorem repeatConstant (img) (inv) (brace) (name) :
    (repeatWorld img inv brace).const name = constants {} name := rfl

@[simp] theorem repeatAtomCall (img) (inv) (brace) (s) (r) :
    (repeatWorld img inv brace).call "Parser::<'_>::parse_atom" [r] s = transfer inv .atom [r] s := rfl
@[simp] theorem repeatPeekCall (img) (inv) (brace) (s) (r) :
    (repeatWorld img inv brace).call "Parser::<'_>::peek" [r] s = transfer inv .peek [r] s := rfl
@[simp] theorem repeatBumpCall (img) (inv) (brace) (s) (r) :
    (repeatWorld img inv brace).call "Parser::<'_>::bump" [r] s = transfer inv .bump [r] s := rfl
@[simp] theorem repeatBraceCall (img) (inv) (brace) (s) (r) :
    (repeatWorld img inv brace).call "Parser::<'_>::parse_braced_quantifier" [r] s = braceTransfer brace r s := rfl
@[simp] theorem repeatAtomBranch (img) (inv) (brace) (s) (v) :
    (repeatWorld img inv brace).call "<Result<Expr, FrontendError> as Try>::branch" [v] s =
      service fixed {} "<Result<Expr, FrontendError> as Try>::branch" [v] s := rfl
@[simp] theorem repeatBraceBranch (img) (inv) (brace) (s) (v) :
    (repeatWorld img inv brace).call "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as Try>::branch" [v] s =
      (repeatTry v).map (·,s) := rfl
@[simp] theorem repeatResidual (img) (inv) (brace) (s) (v) :
    (repeatWorld img inv brace).call "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [v] s =
      service fixed {} "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [v] s := rfl
@[simp] theorem repeatSpanNew (img) (inv) (brace) (s) (a b : Val) :
    (repeatWorld img inv brace).call "Span::new" [a,b] s =
      service fixed {} "Span::new" [a,b] s := rfl
@[simp] theorem repeatSpanJoin (img) (inv) (brace) (s) (a b : Val) :
    (repeatWorld img inv brace).call "Span::join" [a,b] s =
      (ClassParser.runSpanJoin img a b).map (·,s) := rfl
@[simp] theorem repeatBox (img) (inv) (brace) (s) (kind sp : Val) :
    (repeatWorld img inv brace).call "Box::<Expr>::new" [.node "Expr" [kind,sp]] s =
      some (.node "Box" [.node "Expr" [kind,sp]],s) := rfl
@[simp] theorem repeatExprNew (img) (inv) (brace) (s) (kind sp : Val) :
    (repeatWorld img inv brace).call "Expr::new" [kind,sp] s =
      service fixed {} "Expr::new" [kind,sp] s := rfl
@[simp] theorem repeatDebug (img) (inv) (brace) (s) (r : Val) :
    (repeatWorld img inv brace).call "core::fmt::rt::Argument::<'_>::new_debug::<char>" [r] s =
      (do let .char c ← readRef s r | none
          return (.node "debug" [.char c],s)) := rfl
@[simp] theorem repeatFormatLazy (img) (inv) (brace) (s) (b : String) (r : Val) :
    (repeatWorld img inv brace).call "Arguments::<'_>::new::<58, 1>" [.str b,r] s =
      (do guard (b == suffixTemplate)
          let .node "[]" [.node "debug" [.char c]] ← readRef s r | none
          return (.node "FmtArgs" [.str (suffixMessage c)],s)) := rfl
@[simp] theorem repeatFormatAgain (img) (inv) (brace) (s) (b : String) (r : Val) :
    (repeatWorld img inv brace).call "Arguments::<'_>::new::<47, 1>" [.str b,r] s =
      (do guard (b == repeatedTemplate)
          let .node "[]" [.node "debug" [.char c]] ← readRef s r | none
          return (.node "FmtArgs" [.str (repeatedMessage c)],s)) := rfl
@[simp] theorem repeatFormat (img) (inv) (brace) (s) (m : String) :
    (repeatWorld img inv brace).call "format" [.node "FmtArgs" [.str m]] s = some (.str m,s) := rfl
@[simp] theorem repeatMust (img) (inv) (brace) (s) (m : String) :
    (repeatWorld img inv brace).call "must_use::<std::string::String>" [.str m] s = some (.str m,s) := rfl
@[simp] theorem repeatUnsupported (img) (inv) (brace) (s) (m : String) (sp : Val) :
    (repeatWorld img inv brace).call "FrontendError::unsupported::<std::string::String>" [.str m,sp] s =
      (FrontendErrors.unsupported img m sp).map (·,s) := rfl
@[simp] theorem repeatSyntax (img) (inv) (brace) (s) (m : String) (sp : Val) :
    (repeatWorld img inv brace).call "FrontendError::syntax::<std::string::String>" [.str m,sp] s =
      (FrontendErrors.syntaxError img m sp).map (·,s) := rfl
@[simp] theorem repeatHint (img) (inv) (brace) (s) (e : Val) (m : String) :
    (repeatWorld img inv brace).call "FrontendError::with_hint::<&str>" [e,.str m] s =
      (do let (out,old) ← FrontendErrors.withHint img e m
          guard (old == FrontendErrors.absent)
          return (out,s)) := rfl
@[simp] theorem repeatExpect (img) (inv) (brace) (s) (a b : Val) :
    (repeatWorld img inv brace).call "std::option::Option::<(usize, char)>::expect" [a,b] s =
      service fixed {} "std::option::Option::<(usize, char)>::expect" [a,b] s := rfl
@[simp] theorem repeatCharWidth (img) (inv) (brace) (s) (c : Char) :
    (repeatWorld img inv brace).call "char::methods::<impl char>::len_utf8" [.char c] s =
      some (.nat c.utf8Size,s) := rfl
@[simp] theorem repeatDrop (img) (inv) (brace) (s) (r v : Val) :
    (repeatWorld img inv brace).call "@drop" [r,v] s = service fixed {} "@drop" [r,v] s := rfl

end RegexRel.OneReader.ParserGroup
