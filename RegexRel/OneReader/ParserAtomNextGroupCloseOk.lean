import RegexRel.OneReader.ParserAtomNextGroupCloseDefs

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem closeOkTail {img : Array String} (g : GroupReady img) (clipFuel classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos start lo hi off : Nat) (kind : Val)
    (own : s ownerSlot = ownerValue input pos)
    (opening : s 2 = .nat start) (child : s 28 = expr kind lo hi)
    (bumped : s 39 = opt (some (.node "" [.nat off,.char ')'])))
    (spanFits : off+1 < 2^64) :
    Returns (groupWorld img clipFuel classFuel alt) code56131 38 s
      (leafPost (ok (expr kind start (off+1))) (ownerValue input pos)) := by
  change s 180 = _ at own
  change s 39 = .node "Some" [.node "" [.nat off,.char ')']] at bumped
  group_step 38 [bumped]
  group_step 39 [Store.set,bumped]
  group_step 50 [child,expr,add_exact _ _ spanFits]
  group_step 51 [opening,span_exact g.base.span]
  group_step 52 [expr_exact g.base.expression]
  group_step 53 []
  refine Returns.done leafAt71 rfl rfl ?_
  simp [leafPost,Store.set,ownerSlot,expr,ok,own]


end RegexRel.OneReader.ParserAtomLeaves
