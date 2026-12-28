module

public import RegexRel.SourceMatch.Trust.NativeCoexistLayout14
public import RegexRel.SourceMatch.Trust.NativeReceiverBytes14

/-! A receiver bump writes one word in the shared physical heap and
returns the same vector census and readable owners. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexist14

open NativeReceiverBytes14 (State Ready Result afterBump)

theorem ready {limit} {m : State} {out address parent a l t s}
    (fit : LayoutFits limit address l t s) (keeps : Keeps limit m.bytes out)
    (r : Ready m address parent a l t s) :
    Ready {m with bytes := out} address parent a l t s :=
  ⟨r.live,r.payload,r.exclusive,readable fit keeps r.readable⟩

/-- The actual MIR-backed bump writes the protected word, restores the
exclusive receiver, and preserves every registered vector read. -/
theorem bump {limit frontier} {m : State} {address parent a l t s owners places}
    (fit : LayoutFits limit address l t s) (enclosed : limit ≤ frontier)
    (lower : Lower limit owners) (r : Ready m address parent a l t s)
    (valid : NativeCensus14.Valid m.bytes owners places frontier) :
    ∃ out : Result, NativeReceiverBytes14.bump m address parent = some out ∧
      out.state = afterBump m address a l s ∧
      out.item = (RustParserStream.bump s.input s.pos).1 ∧
      Ready out.state address parent (NativeReceiverBytes14.inspectedAllocation a) l t (MirCursorModel14.advance s) ∧
      LayoutFits limit address l t (MirCursorModel14.advance s) ∧
      NativeCensus14.Valid out.state.bytes owners places frontier ∧
      (∀ p, NativeNormalize14.read out.state.bytes owners p =
        NativeNormalize14.read m.bytes owners p) ∧
      NativeReceiverBytesLayout14.readOffset out.state.bytes l address =
        some (RustParserStream.currentOffset s.input (MirCursorModel14.advance s).pos) := by
  have frame := (NativeReceiverBytes14.bump_frame (m := m) (address := address) (a := a) (l := l) (s := s)).2.2
  obtain ⟨valid',reads⟩ := census_replace lower enclosed
    (fun q above => frame q (.inr (fit.position.trans above))) valid
  have next := NativeReceiverBytes14.bump_ready r
  exact ⟨_,NativeReceiverBytes14.bump_exact r,rfl,rfl,next,fit.bump,valid',reads,
    (NativeReceiverBytesLayout14.offset_exact next.readable).1⟩

end RegexRel.SourceMatch.Trust.NativeCoexist14
