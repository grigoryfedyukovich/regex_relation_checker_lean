module

public import RegexRel.SourceMatch.BuiltinPinDispatch
public import RegexRel.SourceMatch.OrientMetadata

/-!
# Metadata returned by the selected receiver

Check the whole block of each constant getter against the strings used
in the orientation model. The Automata reverse-order getter delegates to
the ordinary getter. Its delegation site is certified separately.
-/

@[expose] public section
namespace RegexRel.SourceMatch.BuiltinPin.Metadata

open PublicPin (Body Block Bound)
open RegexConfig (Selection Backend InnerBackend)
open MatchOrient (select)

structure Getter where
  line : Nat
  value : String

def Getter.statement (g : Getter) : String := "_0 = const \"" ++ g.value ++ "\";"

def Getter.check (g : Getter) : Bool :=
  allPin.any fun b => b.first == g.line &&
    b.blocks.map (fun op => (op.statements, op.terminator)) == [([g.statement], "return;")]

def Getter.Present (f : Files) (g : Getter) : Prop :=
  ∃ (text : String) (b : Body), f.publicFiles.nfa.mir = text.toUTF8 ∧
    Bound b (Artifact.rows text) ∧ b.first = g.line ∧
    b.blocks = [⟨[g.statement], "return;"⟩]

theorem Getter.present {f : Files} {p} (pin : load f = some p) {g : Getter}
    (checked : g.check = true) : g.Present f := by
  simp only [check, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨b, inside, line, code⟩ := checked
  obtain ⟨text, bytes, admitted⟩ := library_bound pin
  refine ⟨text, b, bytes, admitted b inside, line, ?_⟩
  cases h : b.blocks with
  | nil => simp [h] at code
  | cons head tail =>
    cases head
    simp [h] at code
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := code
    rfl

def getters (b : Backend) (i : InnerBackend) (q : MatchCLI.Request) : List Getter :=
  let base := select b i
  let r := Orient.innerRuntime base q
  [⟨(Dispatch.getters b).1, r.name⟩, ⟨(Dispatch.getters b).2, r.version⟩,
   ⟨if b = .reversal then 7173 else 6485, r.orientation⟩,
   ⟨6509, r.witnessOrder⟩,
   ⟨if b = .automata then 6509 else 6526, Orient.reversedOrder base q⟩]

set_option maxRecDepth 8192

theorem checked (b : Backend) (i : InnerBackend) (q : MatchCLI.Request) :
    (getters b i q).all Getter.check = true := by
  cases b <;> simp only [getters, select, Orient.innerRuntime, Orient.name, Orient.version,
    Orient.reversedOrder] <;> decide +kernel

def automataDelegate : Dispatch.Edge := ⟨4, .pin 7080, 0, .pin 6509⟩

theorem delegated {f : Files} {p} (pin : load f = some p) : automataDelegate.Present f :=
  Dispatch.Edge.present pin (by decide +kernel)

theorem bound {f : Files} {p} (pin : load f = some p) (s : Selection) (q : MatchCLI.Request) :
    ∀ g ∈ getters s.backend s.inner q, g.Present f :=
  fun _ inside => Getter.present pin (List.all_eq_true.mp (checked _ _ _) _ inside)

theorem configured {f : Files} {p} (pin : load f = some p) (s : Selection) (q : MatchCLI.Request) :
    (∀ e ∈ Dispatch.references s, e.Present f) ∧
    (∀ g ∈ getters s.backend s.inner q, g.Present f) ∧
    Orient.runtime s q = MatchRelG3Measured.metadata s q :=
  ⟨(Dispatch.configured pin s).2, bound pin s q, Orient.runtime_eq s q⟩

end RegexRel.SourceMatch.BuiltinPin.Metadata
