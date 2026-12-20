module

public import RegexRel.SourceMatch.AntiReceipt
public import RegexRel.SourceMatch.PublicCases
public import RegexRel.MatchRelM3Coverage

/-!
# Boundary and mutation controls

An extra dead suffix starts with a multibyte scalar. A timestamp on the
deadline after a decisive move is observable only in the report. The
duplicate-vector mutant accepts the same empty word yet fails interning.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Anti.Controls

open MatchRelG3Measured (Hashes)
open MatchRelM3Coverage (policy literal)
open Public.Cases (tape)
open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open RustResidualMatch (intern)
open RustPublicParsedMatch (sourceWord)

def request (s : String) (cap : Nat) : MatchCLI.Request := ⟨policy .ascii,"a",s,cap,1⟩

def call (h : Hashes) (s : String) (cap tie : Nat) :=
  run h (tape tie) (MatchRelM3Coverage.literal .ascii) s (request s cap)

theorem bytes : "bλ".utf8ByteSize < 2^64 ∧ "bλ".utf8ByteSize = 3 ∧
    (sourceWord "bλ").length = 2 := by decide +kernel

open RustResidualMatch (antimirov seed keyAt advance walk)
open RustAntimirovSearch (sourceForm)

def dead : NormalForm := ⟨[],by simp⟩
def root := MatchRelD1MirInit.antimirovInitial (Reg.fromExpr (MatchRelM3Coverage.literal .ascii))
  (Reg.fromExpr_normal _)

theorem root_eq : root = sourceForm (MatchRelM3Coverage.literal .ascii) :=
  MatchRelD1MirInit.antimirov_initial_exact _ _
def b := RustDebugChar.ofChar 'b'

theorem dead_step : antimirov.step root b = dead := by
  apply Subtype.ext
  change RustAntimirovSearch.lazyVector b root = []
  rw [RustAntimirovSearch.lazyVector_eq,RustLinearForm.step,
    show root.val = [.atom [⟨97,97⟩]] from by cbv]
  simp [RustLinearForm.rawPartial,show Reg.label [⟨97,97⟩] b = false from by cbv,
    RustLinearForm.canonical]

theorem spelled : sourceWord "bλ" = [b,RustDebugChar.ofChar 'λ'] := by decide +kernel

theorem refused_dead (h : Hashes) :
    call h "bλ" 1 1 = some ⟨.limit,none,none,1,1,1,0⟩ := by
  rw [call,run_exact _ _ _ _ _ (width_of_bytes _ _ bytes.1)]
  simp only [raw,report,RustResidualMatch.run,spelled,walk,advance,seed, RustResidualMatch.lookup,
    keyAt, Option.bind, Bind.bind, List.getElem?_cons_zero, ← root_eq,
    dead_step]
  cbv

theorem admitted_dead (h : Hashes) :
    call h "bλ" 2 1 = some ⟨.exhausted,none,none,2,1,1,0⟩ := by
  rw [call,run_exact _ _ _ _ _ (width_of_bytes _ _ bytes.1)]
  simp only [raw,report,RustResidualMatch.run,spelled,walk,advance,seed, RustResidualMatch.lookup,
    keyAt, Option.bind, Bind.bind, List.getElem?_cons_zero, ← root_eq,
    dead_step]
  cbv

theorem timeout_first (h : Hashes) :
    call h "bλ" 1 0 = some ⟨.timeout,none,none,1,0,3,0⟩ := by
  rw [call,run_exact _ _ _ _ _ (width_of_bytes _ _ bytes.1)]
  decide +kernel

theorem dead_mutant (h : Hashes) :
    MatchSource.clock (tape 1) 1 ≥ (request "bλ" 2).deadline ∧
    (call h "bλ" 2 1).map MatchReport.RawResult.code ≠ some .timeout ∧
    (call h "bλ" 1 1).map MatchReport.RawResult.code ≠ some .exhausted := by
  rw [admitted_dead,refused_dead]
  decide +kernel

def one : NormalForm := ⟨[.eps],by intro r hr; simp only [List.mem_singleton] at hr; exact hr ▸ .eps⟩
def duplicate : NormalForm := ⟨[.eps,.eps],by
  intro r hr
  simp at hr
  subst r; exact Reg.Normal.eps⟩

theorem duplicate_language : RustLinearForm.denote one.val = RustLinearForm.denote duplicate.val := by
  ext w
  simp [RustLinearForm.mem_denote,one,duplicate]

theorem duplicate_vector_mutant :
    RustLinearForm.canonical duplicate.val = one.val ∧
    ¬RustLinearForm.Canonical duplicate.val ∧
    intern [one] one 1 = some (0,[one]) ∧ intern [one] duplicate 1 = none := by
  refine ⟨?_, fun ok => ?_, ?_, ?_⟩
  · simp [RustLinearForm.canonical,duplicate,one]
  · have contradiction := ok.1
    simp [duplicate] at contradiction
  · decide +kernel
  · decide +kernel

theorem duplicate_excluded (e : Expr) (s : String) (n : Nat) :
    duplicate ∉ inventory e s n := fun present =>
  duplicate_vector_mutant.2.1 (inventory_canonical e s n duplicate present)

end RegexRel.SourceMatch.Anti.Controls
