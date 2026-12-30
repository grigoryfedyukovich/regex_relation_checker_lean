import RegexRel.OneReader.EscapeLiteralEscapeDispatchKnown
import RegexRel.OneReader.EscapeLiteralEscapeFallback

namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem otherDispatch {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (c : Char) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char c) (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    (h0 : c ≠ 'd')
    (h1 : c ≠ 'D')
    (h2 : c ≠ 'w')
    (h3 : c ≠ 'W')
    (h4 : c ≠ 's')
    (h5 : c ≠ 'S')
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass c lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  by_cases h6 : c = 'n'
  · subst c
    exact knownOther6 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h7 : c = 'r'
  · subst c
    exact knownOther7 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h8 : c = 't'
  · subst c
    exact knownOther8 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h9 : c = '0'
  · subst c
    exact knownOther9 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h10 : c = 'b'
  · subst c
    exact knownOther10 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h11 : c = 'A'
  · subst c
    exact knownOther11 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h12 : c = 'z'
  · subst c
    exact knownOther12 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h13 : c = 'Z'
  · subst c
    exact knownOther13 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h14 : c = 'G'
  · subst c
    exact knownOther14 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h15 : c = '\\'
  · subst c
    exact knownOther15 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h16 : c = '.'
  · subst c
    exact knownOther16 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h17 : c = '+'
  · subst c
    exact knownOther17 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h18 : c = '*'
  · subst c
    exact knownOther18 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h19 : c = '?'
  · subst c
    exact knownOther19 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h20 : c = '('
  · subst c
    exact knownOther20 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h21 : c = ')'
  · subst c
    exact knownOther21 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h22 : c = '['
  · subst c
    exact knownOther22 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h23 : c = ']'
  · subst c
    exact knownOther23 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h24 : c = '{'
  · subst c
    exact knownOther24 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h25 : c = '}'
  · subst c
    exact knownOther25 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h26 : c = '|'
  · subst c
    exact knownOther26 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h27 : c = '^'
  · subst c
    exact knownOther27 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h28 : c = '$'
  · subst c
    exact knownOther28 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h29 : c = '-'
  · subst c
    exact knownOther29 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  by_cases h30 : c = '/'
  · subst c
    exact knownOther30 ok s mode input entries position cfgTail inClass lo hi self owner cfg hc hs inside free
  exact fallbackDispatch ok s mode input entries position cfgTail inClass c lo hi self owner cfg hc hs inside free h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30

end RegexRel.OneReader.EscapeLiteral
