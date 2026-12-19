module

public import RegexRel.MatchRelA4MatchReportDecode

@[expose] public section
namespace RegexRel.MatchRelA4MatchReport

/-- MIR SHA-256 for the report body `ca741aa9fa7379804fcd1c3692f92be59e41532858f30ef5cc6246014067fcff`,
the witness closure `4e67805b0c89fab3628eb87f72fcb887e28dd035d2dd9335281bc259b2c130c0`,
and the promoted verdict `bec5634c85a1535c9922cd9a3db09c829ddafb2d094f36e2d62e77d626bafa39`. -/
def capturedReport : Image := ⟨
  ⟨.yes,true,"match.yes","input belongs to the language"⟩,
  ⟨.no,false,"match.no","input does not belong to the language"⟩,
  ⟨.unknown,false,"match.state_limit","analysis reached the configured product-state limit"⟩,
  ⟨.unknown,false,"match.timeout","analysis reached the configured timeout"⟩,
  ⟨.unknown,false,"match.unsupported","this backend does not implement this entry point directly (internal error)"⟩,
  .no,"in_language"⟩

theorem captured_identifiers :
    [capturedReport.found.id,capturedReport.exhausted.id,capturedReport.limit.id,
      capturedReport.timeout.id,capturedReport.unsupported.id] = ["match.yes","match.no","match.state_limit","match.timeout","match.unsupported"] := rfl

end RegexRel.MatchRelA4MatchReport
