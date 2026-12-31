import RegexRel.OneReader.RelocateGroupTable

/-! A witness for the group library laws. This adapter only runs at
the six direct, non-atom parser places and only for names accepted as
external by the installed machine. The older repeat world's parser and
brace handlers are both disabled. Constructors, callbacks and recursive
calls are selected by the machine. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedRegistry
open ParserGroup (service fixed identify)
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def groupPlace : ClosedRegistry.Place → Bool
  | .direct n =>
    match identify n with
    | some .atom | none => false
    | some _ => true
  | _ => false

def repeatExternal (img : Array String) : Call :=
  (ParserGroup.repeatWorld img (fun _ _ => none) (fun _ => none)).call

def groupCall (img : Array String) (n : String) (args : List Val) (s : Store) :
    Option (Val × Store) :=
  if nested.outside n then
    (service fixed {} n args s).orElse fun _ => repeatExternal img n args s
  else none

def parserE3 (img : Array String) (base : Services) : Services where
  tag c := if groupPlace c then ParserGroup.tags else base.tag c
  constant c := if groupPlace c then ParserGroup.constants {} else base.constant c
  external c n := if groupPlace c then groupCall img n.val else base.external c n

theorem groupPlace_iff (id : ParserGroup.Id) :
    groupPlace (.direct (parserName id)) = true ↔ id ≠ .atom := by
  cases id <;> decide

theorem parserE3_group {img : Array String} {base : Services} {id : ParserGroup.Id}
    (ordinary : id ≠ .atom) :
    GroupE3 (parserE3 img base) id := by
  have placed := (groupPlace_iff id).mpr ordinary
  refine ⟨?_,?_,?_⟩
  · simp [parserE3,placed]
  · simp [parserE3,placed]
  · intro n args s v t outside ok
    have listed := (nested_external outside).1
    simp [Services.world,callService,listed,parserE3,placed,groupCall,outside,ok]

end RegexRel.OneReader.Relocate
