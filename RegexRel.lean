module

-- Regex semantics and matching
public import RegexRel.ThompsonMatching
public import RegexRel.Minimization
public import RegexRel.Antichain
public import RegexRel.HKC
public import RegexRel.Reversal
public import RegexRel.Separator
public import RegexRel.CanonicalOverlap
public import RegexRel.CegarEncoding

-- Parsing and compilation
public import RegexRel.RustParserComplete
public import RegexRel.RustParsedMatchRouteContract

-- Timed NFA execution and diagnostics
public import RegexRel.Outer
public import RegexRel.ParserSites

-- Reports and independent validation
public import RegexRel.MatchReport

-- Configuration, orientation and resource limits
public import RegexRel.MatchConfig
public import RegexRel.MatchArena
public import RegexRel.MatchSource
