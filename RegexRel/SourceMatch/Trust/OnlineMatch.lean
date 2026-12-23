module

public import RegexRel.SourceMatch.Trust.OnlineDepth
public import RegexRel.SourceMatch.Trust.NestedMatch

/-! The Match entry guards the nested frontend with the online payload
budget. A resource refusal returns the precise request and paid prefix
without invoking the ordinary Match continuation. A returned syntax
error still passes through the ordinary frontend and diagnostic handling. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineMatch

open OnlineCuts
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open PublicMatchExecution (Result)
open NestedParserStorage (measure denial ceiling)

variable {files : PublicPin.Files}

def run (c : FrameMatch.Certificate files) (d : NestedParserStorage.Certificate files)
    (room held : Nat) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (text input : String) (width : text.utf8ByteSize < 2^64) :
    Ledger (Option Result) :=
  chain (OnlineParser.run d cfg text width room held) fun _ =>
    succeed (NestedMatch.run c rs time cfg text input)

theorem admitted (c : FrameMatch.Certificate files) (d : NestedParserStorage.Certificate files)
    (room held : Nat) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (text input : String) (width : text.utf8ByteSize < 2^64)
    (fit : denial room ((measure d cfg text width).hold held).cuts = none) :
    let r := run c d room held rs time cfg text input width
    r.paid.map Request.bytes = ((measure d cfg text width).hold held).cuts ∧
      r.result = .ok (NestedMatch.run c rs time cfg text input) := by
  have ⟨paid,result⟩ := OnlineParser.admitted d cfg text width room held fit
  simp only [run,chain,result,prepend,succeed,List.append_nil]
  exact ⟨paid,trivial⟩

theorem full_return (c : FrameMatch.Certificate files) (d : NestedParserStorage.Certificate files)
    (room held : Nat) {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {text input : String}
    (domain : Public.Domain rs time cfg text input) (width : text.utf8ByteSize < 2^64)
    (fit : denial room ((measure d cfg text width).hold held).cuts = none) :
    let r := run c d room held rs time cfg text input width
    ∃ reply, r.paid.map Request.bytes = ((measure d cfg text width).hold held).cuts ∧
      r.result = .ok reply ∧
      reply.map Result.output = Public.analyze files rs time cfg text input ∧
      Public.Result files.nfa rs time cfg text input (reply.map Result.output) := by
  obtain ⟨paid,done⟩ := admitted c d room held rs time cfg text input width fit
  exact ⟨_,paid,done,NestedMatch.full_return c domain⟩

theorem first_stop (d : NestedParserStorage.Certificate files) (room held : Nat)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) {n : Nat}
    (stop : denial room ((measure d cfg text width).hold held).cuts = some n) :
    ∃ prior denied suffix,
      ((measure d cfg text width).hold held).cuts = prior.map Request.bytes ++ n :: suffix ∧
      denied.bytes = n ∧
      (∀ paid ∈ prior, paid.bytes ≤ room ∧ paid.bytes < ceiling) ∧
      (room < denied.bytes ∨ ceiling ≤ denied.bytes) ∧
      (∀ (consume : OnlineParser.Answer → Ledger α),
        chain (OnlineParser.run d cfg text width room held) consume = ⟨prior,.error denied⟩) ∧
      ∀ (c : FrameMatch.Certificate files) rs time input,
        run c d room held rs time cfg text input width = ⟨prior,.error denied⟩ := by
  obtain ⟨denied,suffix,stopped,amount,split,paid,excess,ignore⟩ :=
    OnlineParser.first_stop (α := α) d cfg text width room held stop
  refine ⟨_,denied,suffix,split,amount,paid,excess,ignore,?_⟩
  intro c rs time input
  rw [run,chain,stopped]

theorem requests (c : FrameMatch.Certificate files) (d : NestedParserStorage.Certificate files)
    (room held : Nat) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (text input : String) (width : text.utf8ByteSize < 2^64) :
    OnlineOwners.EveryRequest OnlineDepth.Ordinary (run c d room held rs time cfg text input width) := by
  exact OnlineOwners.chained _ _ _ (OnlineDepth.no_cutoff d cfg text width room held)
    (fun _ _ => OnlineOwners.no_requests _ _)

end RegexRel.SourceMatch.Trust.OnlineMatch
