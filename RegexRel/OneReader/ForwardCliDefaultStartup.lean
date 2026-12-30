import RegexRel.OneReader.ForwardCliDefaultServices
import RegexRel.OneReader.ValueEquality

/-! The original startup reaches bb67 with the same live Cli packet,
checked default configuration and newly constructed Forward owner. The
proof follows the captured edges and all six backend constructors. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup
open ClosedCli
open RelationCli (runnerCode)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def continueWith (value : Val) : Val := .node "Continue" [value]
def function (n : String) : Val := .node "Function" [.str n]
def closure1 := "ZeroSized: {closure@src/main.rs:464:18: 464:25}"
def closure2 := "ZeroSized: {closure@src/main.rs:467:18: 467:25}"
def backends := ["AutomataBackend","MinimizedBackend","DerivativeBackend","AntimirovBackend","AntichainBackend","HkcBackend"]
def constructorName (tag : String) := "AbstractionBackend::<" ++ tag ++ ">::with_inner"
def constructorValue (tag : String) : Val := .node "AbstractionBackend" [.node tag [],.nat 8]

def world (cli img : Array String) : World where
  tagNumber := tags
  const n := if n == "run::promoted[8]" then some (.ref promotionOwner [])
    else if n == closure1 || n == closure2 then some (function n)
    else if backends.contains n then some (.node n []) else none
  call name xs s := match name,xs with
    | "Option::<PathBuf>::as_deref",[r] => do
      let (none,.node "None" []) ← receiver s r | none
      return (nonePacket,s)
    | "load_config",[v] => (load cli img v).map (·,s)
    | "Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:464:18: 464:25}>",
        [.node "Ok" [v],.node "Function" [.str "ZeroSized: {closure@src/main.rs:464:18: 464:25}"]] => some (ok v,s)
    | "Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:467:18: 467:25}>",
        [.node "Ok" [v],.node "Function" [.str "ZeroSized: {closure@src/main.rs:467:18: 467:25}"]] => some (ok v,s)
    | "<Result<Config, (u8, std::string::String)> as Try>::branch",[.node "Ok" [v]] => some (continueWith v,s)
    | "apply_overrides",[r,.ref slot []] => do
      let (none,packet) ← receiver s r | none
      let (result,cfg) ← override cli packet (s slot)
      return (result,s.set slot cfg)
    | "Config::validate",[cfg] => (validate img cfg).map (·,s)
    | "<OrientationArg as Into<Orientation>>::into",[v] => (RelationCli.invokeOrientation cli v).map (·,s)
    | "OrientedBackend::<'_>::new",[ptr,dir] => do
      guard (ValueEquality.same ptr inner && ValueEquality.same (s promotionOwner) backend)
      (RelationCli.invokeNew img ptr dir).map (·,s)
    | _,[.node tag []] =>
      if backends.contains tag && name == constructorName tag then
        (makeAbstraction img (.node tag [])).map (·,s)
      else none
    | _,_ => none

def prepare (cli : Array String) (s : Store) : Option Store :=
  (promote cli).map (s.set promotionOwner)

def entered (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) : Store :=
  (seed.set promotionOwner backend).set 1 (Dispatch.argument (header json verbose rule) cmd)

def loaded (s : Store) : Store :=
  s |>.set 7 (.ref 1 [0]) |>.set 6 nonePacket |>.set 5 (ok config) |>.set 4 (ok config)
    |>.set 3 (continueWith config) |>.set 8 (.nat 0)

def afterOverride (s : Store) : Store :=
  s |>.set 10 config |>.set 2 config |>.set 12 (.ref 1 []) |>.set 13 (.ref 2 []) |>.set 2 config |>.set 11 unit

def configured (s : Store) : Store :=
  afterOverride (loaded s) |>.set 17 config |>.set 16 (ok config) |>.set 15 (ok config)
    |>.set 14 (continueWith config) |>.set 18 (.nat 0) |>.set 20 config |>.set 2 config |>.set 21 (.bool false)

def commandReady (s : Store) (cmd : Dispatch.Command) : Store :=
  s |>.set 48 (.nat 1) |>.set 47 (.ref 1 [17,0]) |>.set 50 (.ref 47 []) |>.set 209 (.ref 1 [17,0])
    |>.set 51 (.nat (Dispatch.number cmd)) |>.set 49 (.bool false) |>.set 60 (.nat (Dispatch.number cmd))

def constructed (s : Store) : Store :=
  s |>.set 67 (constructorValue "AutomataBackend") |>.set 68 (constructorValue "MinimizedBackend")
    |>.set 69 (constructorValue "DerivativeBackend") |>.set 70 (constructorValue "AntimirovBackend")
    |>.set 71 (constructorValue "AntichainBackend") |>.set 72 (constructorValue "HkcBackend")

def ready (s : Store) : Store :=
  let auto := Val.node "Automata" []
  s |>.set 76 auto |>.set 77 auto |>.set 75 (.node "" [auto,auto]) |>.set 79 (.nat 0)
    |>.set 80 (.ref promotionOwner []) |>.set 74 inner |>.set 73 inner |>.set 96 forward |>.set 95 forward |>.set 94 owner

def finalStartup (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) : Store :=
  ready (constructed (commandReady (configured (entered seed cmd json verbose rule)) cmd))

theorem prepared {cli img} (g : Gates cli img) (s : Store) :
    prepare cli s = some (s.set promotionOwner backend) := by
  rw [prepare,promote_exact g]
  rfl

private theorem step {w p q fuel s t c} (active : p ≠ 67) (at_ : runnerCode[p]? = some c)
    (moved : advance w c s = some (q,t)) :
    runTo w runnerCode 67 (fuel+1) p s = runTo w runnerCode 67 fuel q t := by
  simp [runTo,active,at_,moved]

private theorem configure {cli img} (g : Gates cli img) (seed : Store)
    (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) (fuel : Nat) :
    let s := entered seed cmd json verbose rule
    runTo (world cli img) runnerCode 67 (fuel+11) 0 s = runTo (world cli img) runnerCode 67 fuel 23 (configured s) := by
  let w := world cli img
  let s := entered seed cmd json verbose rule
  let a := (s.set 7 (.ref 1 [0])).set 6 nonePacket
  let b := a.set 5 (ok config)
  let c := b.set 4 (ok config)
  let d := c.set 3 (continueWith config)
  let e := d.set 8 (.nat 0)
  let f := afterOverride e
  let j := (f.set 17 config).set 16 (ok config)
  let k := j.set 15 (ok config)
  let l := k.set 14 (continueWith config)
  let m := l.set 18 (.nat 0)
  let n := m |>.set 20 config |>.set 2 config |>.set 21 (.bool false)
  have m0 : advance w runnerCode[0] s = some (1,a) := rfl
  have m1 : advance w runnerCode[1] a = some (2,b) := by
    change ((load cli img nonePacket).map (·,a)).bind _ = _
    rw [load_exact g]
    rfl
  have m2 : advance w runnerCode[2] b = some (3,c) := rfl
  have m3 : advance w runnerCode[3] c = some (4,d) := rfl
  have m4 : advance w runnerCode[4] d = some (6,e) := rfl
  have m6 : advance w runnerCode[6] e = some (8,f) := by
    let t := e |>.set 10 config |>.set 2 config |>.set 12 (.ref 1 []) |>.set 13 (.ref 2 [])
    have called : w.call "apply_overrides" [.ref 1 [],.ref 2 []] t = some (unit,t.set 2 config) := by
      change (override cli (Dispatch.argument (header json verbose rule) cmd) config).bind
        (fun (value,cfg) => some (value,t.set 2 cfg)) = _
      rw [override_exact g]
      rfl
    change (w.call "apply_overrides" [.ref 1 [],.ref 2 []] t).bind _ = _
    rw [called]
    rfl
  have m8 : advance w runnerCode[8] f = some (9,j) := by
    change ((validate img config).map (·,f.set 17 config)).bind _ = _
    rw [validate_exact g]
    rfl
  have m9 : advance w runnerCode[9] j = some (10,k) := rfl
  have m10 : advance w runnerCode[10] k = some (11,l) := rfl
  have m11 : advance w runnerCode[11] l = some (12,m) := rfl
  have m12 : advance w runnerCode[12] m = some (23,n) := rfl
  change runTo w runnerCode 67 (fuel+11) 0 s = _
  rw [step (p:=0) (fuel:=fuel+10) (by decide) rfl m0,step (p:=1) (fuel:=fuel+9) (by decide) rfl m1,
    step (p:=2) (fuel:=fuel+8) (by decide) rfl m2,step (p:=3) (fuel:=fuel+7) (by decide) rfl m3,
    step (p:=4) (fuel:=fuel+6) (by decide) rfl m4,step (p:=6) (fuel:=fuel+5) (by decide) rfl m6,
    step (p:=8) (fuel:=fuel+4) (by decide) rfl m8,step (p:=9) (fuel:=fuel+3) (by decide) rfl m9,
    step (p:=10) (fuel:=fuel+2) (by decide) rfl m10,step (p:=11) (fuel:=fuel+1) (by decide) rfl m11,
    step (p:=12) (fuel:=fuel) (by decide) rfl m12]
  rfl

private theorem command_exact {cli img} (seed : Store) (cmd : Dispatch.Command) (j v : Bool) (rule : Val) (fuel : Nat) :
    let s := configured (entered seed cmd j v rule)
    runTo (world cli img) runnerCode 67 (fuel+5) 23 s = runTo (world cli img) runnerCode 67 fuel 41 (commandReady s cmd) := by
  let w := world cli img
  let s := configured (entered seed cmd j v rule)
  let a := s.set 48 (.nat 1)
  let b := a |>.set 47 (.ref 1 [17,0]) |>.set 50 (.ref 47 []) |>.set 209 (.ref 1 [17,0]) |>.set 51 (.nat (Dispatch.number cmd))
  let c := b.set 49 (.bool false)
  let d := c.set 60 (.nat (Dispatch.number cmd))
  have m23 : advance w runnerCode[23] s = some (32,a) := rfl
  have m32 : advance w runnerCode[32] a = some (33,b) := by cases cmd <;> rfl
  have m33 : advance w runnerCode[33] b = some (35,c) := rfl
  have m35 : advance w runnerCode[35] c = some (40,c) := rfl
  have m40 : advance w runnerCode[40] c = some (41,d) := by cases cmd <;> rfl
  change runTo w runnerCode 67 (fuel+5) 23 s = _
  rw [step (p:=23) (fuel:=fuel+4) (by decide) rfl m23,step (p:=32) (fuel:=fuel+3) (by decide) rfl m32,
    step (p:=33) (fuel:=fuel+2) (by decide) rfl m33,step (p:=35) (fuel:=fuel+1) (by decide) rfl m35,
    step (p:=40) (fuel:=fuel) (by decide) rfl m40]
  rfl

private theorem construction_step {cli img} (g : Gates cli img) (tag : String) (admitted : tag ∈ backends)
    (s : Store) (dst next : Nat) :
    advance (world cli img) ⟨[],.call ⟨dst,[]⟩ (constructorName tag) [.named tag] next⟩ s =
      some (next,s.set dst (constructorValue tag)) := by
  simp only [backends,List.mem_cons,List.not_mem_nil,or_false] at admitted
  rcases admitted with rfl | rfl | rfl | rfl | rfl | rfl <;>
    change ((makeAbstraction img (.node _ [])).map (·,s)).bind _ = _ <;> rw [abstract_exact g] <;> rfl

private theorem constructors_exact {cli img} (g : Gates cli img) (s : Store) (fuel : Nat) :
    runTo (world cli img) runnerCode 67 (fuel+6) 41 s = runTo (world cli img) runnerCode 67 fuel 49 (constructed s) := by
  let a := s.set 67 (constructorValue "AutomataBackend")
  let b := a.set 68 (constructorValue "MinimizedBackend")
  let c := b.set 69 (constructorValue "DerivativeBackend")
  let d := c.set 70 (constructorValue "AntimirovBackend")
  let e := d.set 71 (constructorValue "AntichainBackend")
  rw [step (p:=41) (fuel:=fuel+5) (by decide) rfl (construction_step g "AutomataBackend" (by decide) s 67 44),
    step (p:=44) (fuel:=fuel+4) (by decide) rfl (construction_step g "MinimizedBackend" (by decide) a 68 45),
    step (p:=45) (fuel:=fuel+3) (by decide) rfl (construction_step g "DerivativeBackend" (by decide) b 69 46),
    step (p:=46) (fuel:=fuel+2) (by decide) rfl (construction_step g "AntimirovBackend" (by decide) c 70 47),
    step (p:=47) (fuel:=fuel+1) (by decide) rfl (construction_step g "AntichainBackend" (by decide) d 71 48),
    step (p:=48) (fuel:=fuel) (by decide) rfl (construction_step g "HkcBackend" (by decide) e 72 49)]
  rfl

private theorem owner_exact {cli img} (g : Gates cli img) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) :
    let s := constructed (commandReady (configured (entered seed cmd json verbose rule)) cmd)
    runTo (world cli img) runnerCode 67 5 49 s = some (ready s) := by
  let w := world cli img
  let auto := Val.node "Automata" []
  let s := constructed (commandReady (configured (entered seed cmd json verbose rule)) cmd)
  let a := s |>.set 76 auto |>.set 77 auto |>.set 75 (.node "" [auto,auto]) |>.set 79 (.nat 0)
  let b := (a.set 80 (.ref promotionOwner [])).set 74 inner
  let c := ((b.set 73 inner).set 96 forward).set 95 forward
  let d := c.set 94 owner
  have m49 : advance w runnerCode[49] s = some (64,a) := rfl
  have m64 : advance w runnerCode[64] a = some (65,b) := rfl
  have m65 : advance w runnerCode[65] b = some (66,c) := by
    change ((RelationCli.invokeOrientation cli forward).map _).bind _ = _
    have direction : RelationCli.invokeOrientation cli forward = some forward :=
      RelationCli.orientation_exact g.orientation .forward
    rw [direction]
    rfl
  have m66 : advance w runnerCode[66] c = some (67,d) := by
    have promoted : c promotionOwner = backend := rfl
    have checked : w.call "OrientedBackend::<'_>::new" [inner,forward] c = some (owner,c) := by
      change (do
        guard (ValueEquality.same inner inner && ValueEquality.same (c promotionOwner) backend)
        (RelationCli.invokeNew img inner forward).map (·,c)) = _
      simp [promoted,ValueEquality.same_iff,guard,RelationCli.new_exact g.owner,owner]
    change (w.call "OrientedBackend::<'_>::new" [inner,forward] c).bind _ = _
    rw [checked]
    rfl
  change runTo w runnerCode 67 5 49 s = _
  rw [step (p:=49) (fuel:=4) (by decide) rfl m49,step (p:=64) (fuel:=3) (by decide) rfl m64,
    step (p:=65) (fuel:=2) (by decide) rfl m65,step (p:=66) (fuel:=1) (by decide) rfl m66]
  rfl

theorem startup_exact {cli img} (g : Gates cli img) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) :
    runTo (world cli img) runnerCode 67 27 0 (entered seed cmd json verbose rule) =
      some (finalStartup seed cmd json verbose rule) := by
  rw [configure g seed cmd json verbose rule 16,command_exact seed cmd json verbose rule 11,
    constructors_exact g _ 5,owner_exact g seed cmd json verbose rule]
  rfl

theorem native_frame (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) :
    let s := finalStartup seed cmd json verbose rule
    s 1 = Dispatch.argument (header json verbose rule) cmd ∧ s 2 = config ∧
      s 47 = .ref 1 [17,0] ∧ s 94 = owner ∧ s promotionOwner = backend := ⟨rfl,rfl,rfl,rfl,rfl⟩

end RegexRel.OneReader.ForwardCli.DefaultStartup
