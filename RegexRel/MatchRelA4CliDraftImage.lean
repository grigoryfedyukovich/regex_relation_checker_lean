module

public import RegexRel.MatchRelA4CliTiming

@[expose] public section
namespace RegexRel.MatchRelA4CliDraft

structure DraftImage where
  labels : List String
  witness : List String
  reason : List String
  input : List String
  location : List String
  hint : List String
  states : List String
  forceUnknownStats : Bool

-- Generated from CLI rustc MIR SHA-256 1b5c6d186679c8a9563f9a7af8f0928491a70c81b6a18c04d73ff64b9bcf1e83
-- Selected body SHA-256 e2403713097e81439f2413b1f22ac1922fe00e6d969b0e09779bf8bb8974f30b
def pinnedDraft : DraftImage :=
  ⟨["YES", "NO", "UNKNOWN", "UNSUPPORTED"],
    ["matched input: ", ""],
    ["reason: ", ""],
    ["input: ", ""],
    ["location: bytes ", "..", ""],
    ["hint: ", ""],
    ["states: left=", ", right=", ", product=", " / ", "; transitions=", "; timeout=", " ms"], true⟩

def badWitnessDraft : DraftImage :=
  ⟨["YES", "NO", "UNKNOWN", "UNSUPPORTED"],
    ["matched value: ", ""],
    ["reason: ", ""],
    ["input: ", ""],
    ["location: bytes ", "..", ""],
    ["hint: ", ""],
    ["states: left=", ", right=", ", product=", " / ", "; transitions=", "; timeout=", " ms"], true⟩

def missingUnknownStatsDraft : DraftImage :=
  ⟨["YES", "NO", "UNKNOWN", "UNSUPPORTED"],
    ["matched input: ", ""],
    ["reason: ", ""],
    ["input: ", ""],
    ["location: bytes ", "..", ""],
    ["hint: ", ""],
    ["states: left=", ", right=", ", product=", " / ", "; transitions=", "; timeout=", " ms"], false⟩

theorem pinned_draft_forces_unknown_stats : pinnedDraft.forceUnknownStats = true := by decide +kernel

end RegexRel.MatchRelA4CliDraft
