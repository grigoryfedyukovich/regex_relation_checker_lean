module

public import RegexRel.SourceRelation.Publication
public import RegexRel.SourceMatch.ArgvSyntax

@[expose] public section
namespace RegexRel.SourceRelation.Startup

open SourceMatch
open RelationModel (Request)
open MatchRelG3CliEndpoint (Input Options Format defaultSelection defaultRule)
open MatchRelG3RawNfa (NativeConfig)

structure Parsed where
  options : Options
  request : Request

def suffix : Request → List String
  | .empty t => ["empty","--",t]
  | .pair .inclusion a b => ["includes","--",a,b]
  | .pair .overlap a b => ["overlap","--",a,b]
  | .pair .equivalence a b => ["equivalent","--",a,b]

/-- Split after reversing so positional values can themselves be command
names or option-looking strings. The separator is part of this grammar. -/
def split (rev : List String) : Option (List String × Request) :=
  match rev with
  | b :: a :: "--" :: "includes" :: flags => some (flags.reverse,.pair .inclusion a b)
  | b :: a :: "--" :: "overlap" :: flags => some (flags.reverse,.pair .overlap a b)
  | b :: a :: "--" :: "equivalent" :: flags => some (flags.reverse,.pair .equivalence a b)
  | t :: "--" :: "empty" :: flags => some (flags.reverse,.empty t)
  | _ => none

def recognize (args : List String) : Option Parsed := do
  let (flagsArg,x) ← split args.reverse
  let flags ← Argv.Syntax.readFlags flagsArg
  pure ⟨flags,x⟩

theorem split_suffix (flagsArg : List String) (x : Request) :
    split (flagsArg ++ suffix x).reverse = some (flagsArg,x) := by
  cases x with
  | empty => simp [suffix,split]
  | pair k => cases k <;> simp [suffix,split]

theorem syntax_read (flagsArg : List String) (x : Request) (o : Options)
    (read : Argv.Syntax.readFlags flagsArg = some o) :
    recognize (flagsArg ++ suffix x) = some ⟨o,x⟩ := by
  unfold recognize
  rw [split_suffix]
  simp [read]

structure Services where
  isFile : String → Bool
  parseFrom : List String → Option Parsed

def decode (svc : Services) (args : List String) : Option Parsed :=
  let rewritten := Argv.rewrite args
  if (Argv.pathToProbe rewritten).any svc.isFile then none else svc.parseFrom rewritten

structure Ordinary (svc : Services) (args : List String) : Prop where
  native : Argv.Native args
  plain : Argv.Plain args
  ordinary : ∀ path, Argv.pathToProbe args = some path → svc.isFile path = false
  clap : ∀ fields, recognize args = some fields → svc.parseFrom args = some fields

theorem decoded {svc : Services} {flagsArg : List String} {x : Request} {o : Options}
    (admit : Ordinary svc (flagsArg ++ suffix x))
    (read : Argv.Syntax.readFlags flagsArg = some o) :
    decode svc (flagsArg ++ suffix x) = some ⟨o,x⟩ := by
  have same := admit.clap _ (syntax_read flagsArg x o read)
  simp only [decode, Argv.rewrite_plain admit.plain]
  cases hp : Argv.pathToProbe (flagsArg ++ suffix x) with
  | none => exact same
  | some path => simp [Option.any,admit.ordinary path hp,same]

theorem file_first {svc : Services} {args : List String} {path : String}
    (selected : Argv.pathToProbe (Argv.rewrite args) = some path)
    (existsFile : svc.isFile path = true) : decode svc args = none := by
  simp [decode,selected,Option.any,existsFile]

/-- Only the global option record is read by the common configuration
loader. No projection of a binary command to unary Match is used. -/
def configInput (o : Options) : Input := ⟨o,"","",by decide,by decide⟩

theorem config_independent (input : Input) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    Config.startup (configInput input.options) fs fmt = Config.startup input fs fmt := rfl

def start (svc : Services) (args : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) : Option (Except MatchCLI.Process (Parsed × NativeConfig × ByteArray)) := do
  let decoded ← decode svc args
  pure ((Config.startup (configInput decoded.options) fs fmt).map fun result => (decoded,result))

theorem start_error {svc : Services} {args : List String} {o : Options} {x : Request}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {e}
    (read : decode svc args = some ⟨o,x⟩) (bad : Config.resolved (configInput o) fs = .error e) :
    start svc args fs fmt = some (.error (Config.rejected fmt e)) := by
  simp [start, read, Config.startup, bad, Except.map]

theorem start_exact {svc : Services} {args : List String} {o : Options} {x : Request}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {cfg : NativeConfig}
    (read : decode svc args = some ⟨o,x⟩) (silent : o.printConfig = false) :
    start svc args fs fmt = some (.ok (⟨o,x⟩,cfg,ByteArray.empty)) ↔
      ∃ raw, (Config.load fs o.explicit).result = .ok raw ∧
        cfg.values = Config.writes o.flags raw ∧ RegexConfig.ValidConfig cfg.values := by
  have resolved := Config.resolved_iff (configInput o) fs cfg.values
  rw [Config.resolved_eq] at resolved
  change _ ↔ ∃ raw, (Config.load fs (configInput o).options.explicit).result = .ok raw ∧
      cfg.values = Config.writes (configInput o).options.flags raw ∧ RegexConfig.ValidConfig cfg.values
  rw [← resolved]
  have h := Config.startup_ok (configInput o) fs fmt (cfg := cfg) (header := ByteArray.empty)
  simp only [show (configInput o).options.printConfig = false from silent,
    MatchRelG3Config.executableDisplay, Bool.false_eq_true, ↓reduceIte, and_true] at h
  rw [← h]
  cases started : Config.startup (configInput o) fs fmt <;> simp [start,read,started,Except.map]

def Settings (opts : Publication.Options) (o : Options) (cfg : NativeConfig) : Prop :=
  o.selection = defaultSelection ∧ cfg.alphabet = .ascii ∧
  opts.json = o.json ∧ opts.stats = o.stats ∧
  MatchCLI.configure (o.rule.getD defaultRule) cfg.ciExit.toInt = some opts.ci

end RegexRel.SourceRelation.Startup
