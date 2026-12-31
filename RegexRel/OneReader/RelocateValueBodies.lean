import RegexRel.OneReader.RelocateValueService

namespace RegexRel.OneReader.Relocate.ByValue
open ValueMemory ClosedStack FrontendErrors
open ClosedRegistry.ParseFit (push_node)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {W : World} {img : Array String} {k fuel : Nat}

def Placed (W : World) (k fuel : Nat) (g : List Code) (args : List Val) (ret : Val) : Prop :=
  ∀ s : Store, (run W g fuel 0 (enter k args s)).bind (finish k) = some (ret,s)

theorem new_at (room : 200 < k) (paid : 2 ≤ fuel)
    (tags : ∀ t, W.tagNumber t = 0) (into : Converts W.call)
    {kind sp v : Val} {msg : String} (got : construct img kind msg sp = some v) :
    Placed W k fuel newCode [kind,.str msg,sp] v := by
  obtain ⟨gate,a,b,x,y,rfl⟩ := construct_some.mp got
  obtain ⟨t,xs,rfl⟩ := fields x y
  obtain ⟨f,pairs⟩ := mark ((kind::a::b::xs).map (push k))
  simp only [List.map_cons,holes] at pairs
  obtain _ | ⟨knd,_ | ⟨sa,_ | ⟨sb,tail⟩⟩⟩ := pairs
  let sp' := Val.node t (hole 1 :: hole 2 :: holes 3 (xs.map (push k)))
  have old : construct img (hole 0) msg sp' = some (errPacket (hole 0) msg (hole 1) (hole 2)) :=
    construct_some.mpr ⟨gate,_,_,rfl,rfl,rfl⟩
  rw [construct,ite_eq_left gate] at old
  obtain ⟨u,ran,result⟩ := observed old
  refine transport (f := f) room paid (by decide : low newCode = true)
    ⟨tags,fun _ _ h => by contradiction⟩ ?_ ran ?_ ?_
  · simp only [List.map_cons,List.map_nil,push_node]
    exact .cons knd (.cons (.str _) (.cons (.node _ (.cons sa (.cons sb tail))) .nil))
  · simp only [result,errPacket,absent,push_node,List.map_cons,List.map_nil]
    exact .node _ (.cons knd (.cons (.str _) (.cons sa (.cons sb (.cons (.node _ .nil) .nil)))))
  · intro r names ok
    exact converts into (List.mem_singleton.mp (show r.name ∈
      ["<impl Into<String> as Into<std::string::String>>::into"] from names)) ok

theorem wrapper_at {g : List Code} {tag : String}
    (checked : low g = true) (children : callNames g = ["FrontendError::new::<impl Into<String>>"])
    (room : 200 < k) (paid : 2 ≤ fuel)
    (tags : ∀ t, W.tagNumber t = 0) (create : Creates img W.call)
    {sp v : Val} {msg : String} (got : construct img (.node tag []) msg sp = some v)
    (uses : ∀ sp' x, construct img (.node tag []) msg sp' = some x →
      (observe (constructorWorld img) g 2 [.str msg, sp']).map Prod.fst = some x) :
    Placed W k fuel g [.str msg,sp] v := by
  obtain ⟨gate,a,b,x,y,rfl⟩ := construct_some.mp got
  obtain ⟨t,xs,rfl⟩ := fields x y
  obtain ⟨f,pairs⟩ := mark ((a::b::xs).map (push k))
  simp only [List.map_cons,holes] at pairs
  obtain _ | ⟨sa,_ | ⟨sb,tail⟩⟩ := pairs
  let sp' := Val.node t (hole 0 :: hole 1 :: holes 2 (xs.map (push k)))
  have old : construct img (.node tag []) msg sp' = some (errPacket (.node tag []) msg (hole 0) (hole 1)) :=
    construct_some.mpr ⟨gate,_,_,rfl,rfl,rfl⟩
  obtain ⟨u,ran,result⟩ := observed (uses _ _ old)
  refine transport (f := f) room paid checked ⟨tags,fun _ _ h => by contradiction⟩ ?_ ran ?_ ?_
  · simp only [List.map_cons,List.map_nil,push_node]
    exact .cons (.str _) (.cons (.node _ (.cons sa (.cons sb tail))) .nil)
  · simp only [result,errPacket,absent,push_node,List.map_cons,List.map_nil]
    exact .node _ (.cons (.node _ .nil) (.cons (.str _) (.cons sa (.cons sb (.cons (.node _ .nil) .nil)))))
  · intro r names ok
    rw [children] at names
    exact creates create (List.mem_singleton.mp names) ok

theorem syntax_at (room : 200 < k) (paid : 2 ≤ fuel)
    (tags : ∀ t, W.tagNumber t = 0) (create : Creates img W.call)
    {sp v : Val} {msg : String} (got : syntaxError img msg sp = some v) :
    Placed W k fuel syntaxCode [.str msg,sp] v := by
  obtain ⟨gate,made⟩ := syntaxError_some.mp got
  apply wrapper_at (by decide) rfl room paid tags create made
  intro sp' x old
  simpa only [syntaxError,ite_eq_left gate] using syntaxError_some.mpr ⟨gate,old⟩

theorem unsupported_at (room : 200 < k) (paid : 2 ≤ fuel)
    (tags : ∀ t, W.tagNumber t = 0) (create : Creates img W.call)
    {sp v : Val} {msg : String} (got : unsupported img msg sp = some v) :
    Placed W k fuel unsupportedCode [.str msg,sp] v := by
  obtain ⟨gate,made⟩ := unsupported_some.mp got
  apply wrapper_at (by decide) rfl room paid tags create made
  intro sp' x old
  simpa only [unsupported,ite_eq_left gate] using unsupported_some.mpr ⟨gate,old⟩

theorem hint_at (room : 200 < k) (paid : 3 ≤ fuel)
    (tags : ∀ t, W.tagNumber t = 0) (into : Converts W.call) (drop : Drops W.call)
    {e v prev : Val} {msg : String} (got : withHint img e msg = some (v,prev)) :
    Placed W k fuel hintCode [e,.str msg] v := by
  obtain ⟨gate,t,a,b,c,d,xs,rfl,rfl⟩ := hint_some.mp got
  obtain ⟨f,pairs⟩ := mark ((a::b::c::d::prev::xs).map (push k))
  simp only [List.map_cons,holes] at pairs
  obtain _ | ⟨sa,_ | ⟨sb,_ | ⟨sc,_ | ⟨sd,_ | ⟨se,tail⟩⟩⟩⟩⟩ := pairs
  let more := holes 5 (xs.map (push k))
  let e' := Val.node t (hole 0 :: hole 1 :: hole 2 :: hole 3 :: hole 4 :: more)
  have old : withHint img e' msg = some
      (.node t (hole 0 :: hole 1 :: hole 2 :: hole 3 :: present msg :: more),hole 4) :=
    hint_some.mpr ⟨gate,_,_,_,_,_,_,rfl,rfl⟩
  rw [withHint,ite_eq_left gate,observe] at old
  obtain ⟨u,ran,result⟩ := Option.map_eq_some_iff.mp old
  refine transport (f := f) room paid (by decide : low hintCode = true)
    ⟨tags,fun _ _ h => by contradiction⟩ ?_ ran ?_ ?_
  · simp only [List.map_cons,List.map_nil,push_node]
    exact .cons (.node _ (.cons sa (.cons sb (.cons sc (.cons sd (.cons se tail)))))) (.cons (.str _) .nil)
  · simp only [(Prod.mk.inj result).1,present,push_node,List.map_cons,List.map_nil]
    exact .node _ (.cons sa (.cons sb (.cons sc (.cons sd (.cons (.node _ (.cons (.str _) .nil)) tail)))))
  · intro r names ok
    change r.name ∈ ["<impl Into<String> as Into<std::string::String>>::into","@drop"] at names
    rcases List.mem_cons.mp names with h|h
    · exact converts into h ok
    · exact drops drop (List.mem_singleton.mp h) ok

private theorem two_frame (l r : Val) :
    (ClassParser.blank.set 1 l).set 2 r = frame [l,r] := by
  funext i
  match i with
  | 0 | 1 | 2 => rfl
  | n+3 => simp [ClassParser.blank,Store.set,frame]

theorem join_at (room : 200 < k) (paid : 3 ≤ fuel)
    (tags : ∀ t, W.tagNumber t = 0) (ord : Orders W.call)
    {l r v : Val} (got : ClassParser.runSpanJoin img l r = some v) :
    Placed W k fuel ClassParser.spanJoinCode [l,r] v := by
  obtain ⟨gate,lt,a,b,ls,rt,c,d,rs,rfl,rfl,rfl⟩ := join_some.mp got
  obtain ⟨f,p,q⟩ := markBoth (ls.map (push k)) (rs.map (push k))
  let l' := Val.node lt (.nat a :: .nat b :: holes 0 (ls.map (push k)))
  let r' := Val.node rt (.nat c :: .nat d :: holes (ls.map (push k)).length (rs.map (push k)))
  have old : ClassParser.runSpanJoin img l' r' = some (ClassParser.span (min a c) (max b d)) :=
    join_some.mpr ⟨gate,_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩
  simp only [ClassParser.runSpanJoin,gate,Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind,Option.bind_eq_some_iff,two_frame] at old
  obtain ⟨u,ran,result⟩ := old
  refine transport (f := f) room paid (by decide : low ClassParser.spanJoinCode = true)
    ⟨tags,fun _ _ h => by contradiction⟩ ?_ ran ?_ (fun _ _ => orders ord)
  · simp only [List.map_cons,List.map_nil,push_node]
    exact .cons (.node _ (.cons (.nat _) (.cons (.nat _) p)))
      (.cons (.node _ (.cons (.nat _) (.cons (.nat _) q))) .nil)
  · rw [Option.some.inj result]
    exact .node _ (.cons (.nat _) (.cons (.nat _) .nil))

end RegexRel.OneReader.Relocate.ByValue
