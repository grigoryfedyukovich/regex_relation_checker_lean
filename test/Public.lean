import RegexRel

-- Regex semantics and matching
#check RegexRel.thompsonMachine_correct
#check RegexRel.thompson_eq_brzozowski
#check RegexRel.thompson_eq_antimirov

-- Parsing and compilation
#check RegexRel.RustParserComplete.admitted_iff_success
#check RegexRel.RustParsedMatchRouteContract.definitive_parsed_membership_receipts_have_identical_outcomes
