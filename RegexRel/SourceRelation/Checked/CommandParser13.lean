module

public import RegexRel.SourceRelation.Checked.CommandPin
public import RegexRel.SourceRelation.Checked.SidedFrames
public import RegexRel.SourceMatch.Trust.ClassCursorBridge13
public import RegexRel.SourceMatch.Trust.ClassSetBridge13
public import RegexRel.SourceMatch.Trust.ParserIntegration13

/-! Connect the new local interpreters to the actual command's admitted
parser and character-set images. Transport is justified by the existing
common capture theorem, not by a second independently supplied image.
Recursive parser service execution remains a model call, and this module
does not establish physical native effects. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandParser13

open SourceMatch SourceMatch.Trust
open RustParserStream (Entry)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)

variable {pin : Canonical.Capture}

def cursor (c : Command42.Certificate pin) : CursorRoute.Image pin.mir :=
  (SidedFrames.common_image (pin := pin) c.matcher.live.parser.frame) ▸ c.cursor

def charset (c : Command42.Certificate pin) : CharsetMatch.Image pin.mir :=
  (SidedFrames.common_image (pin := pin) c.matcher.live.parser.frame) ▸ c.atomImage.base.base

def classRoute (c : Command42.Certificate pin) : ClassRoute.Image pin.mir :=
  (SidedFrames.common_image (pin := pin) c.matcher.live.parser.frame) ▸ c.atomImage.base.base.norm.classes.sh.esc.cls

theorem parse_exact (c : Command42.Certificate pin)
    (p : Policy) (input : String) (width : input.utf8ByteSize < 2^64) :
    ParserEntry13.execute c.semantic.entry (cursor c) c.semantic.anchors input
      (ParserEntry13.layerService p) = some (ParserSites.parse p input) :=
  c.semantic.entry.parse_exact (cursor c) c.semantic.anchors p input width

theorem dot_exact (c : Command42.Certificate pin) (a : Address)
    (p : Policy) (s : CursorRoute.State) (pos : Nat) (e : Entry)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64)
    (seen : RustParserStream.peek s.input pos = some e) (isDot : e.character = '.') :
    DotCaller13.run c.semantic.dotCaller.code.val c.semantic.dot (charset c) (cursor c)
      a c.semantic.charset p s pos =
      some ⟨RustCharsetAlphabet.dotIntervals p.alphabet p.dotMatchesNewline,
        RustParserStream.sourceSpan s.input pos (pos+1),pos+1⟩ :=
  c.semantic.dotCaller.exact c.semantic.dot (charset c) (cursor c) a c.semantic.charset p s pos e entries width seen isDot

theorem class_token_exact (c : Command42.Certificate pin)
    (s : ClassRoute.Ready) (seen : Bool) (pos : Nat) :
    ClassCursorBridge13.token c.semantic.classes (classRoute c) c.semantic.escapeCursor s seen pos =
      ClassLoop.token ClassLoop.atomControl s.state.input seen pos :=
  ClassCursorBridge13.token_exact c.semantic.classes (classRoute c) c.semantic.escapeCursor s seen pos

theorem class_range_exact (c : Command42.Certificate pin)
    (s : ClassRoute.Ready) (pos : Nat) :
    ClassCursorBridge13.look c.semantic.classes (classRoute c) s pos =
      ClassLoop.look ClassLoop.rangeControl s.state.input pos :=
  ClassCursorBridge13.look_exact c.semantic.classes (classRoute c) s pos

theorem class_entries_exact (c : Command42.Certificate pin) (p : Policy)
    (s : ClassRoute.Ready) (start : Nat) :
    ClassCursorBridge13.entries c.semantic.classes (classRoute c) c.semantic.escapeCursor p s start =
      c.semantic.classes.entries p s.state.input start :=
  ClassCursorBridge13.entries_exact c.semantic.classes (classRoute c) c.semantic.escapeCursor p s start

theorem escape_exact (c : Command42.Certificate pin) (a : Address)
    (p : Policy) (inside : Bool) (s : CursorRoute.State) (slash : Nat) (e : Entry)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64)
    (seen : RustParserStream.peek s.input slash = some e) :
    EscapeValue13.run c.semantic.escapeValue c.semantic.escapeCursor (cursor c) (charset c)
      c.semantic.charset a p inside s slash =
      some (.ok ((RustParserLeaves.parseEscape p inside s.input (slash+1)).map
        (MatchRelB2MirShorthandRefine.NativeLeaf.encode p))) :=
  c.semantic.escapeValue.exact c.semantic.escapeCursor (cursor c) (charset c)
    c.semantic.charset a p inside s slash e entries width seen

theorem shorthand_exact (c : Command42.Certificate pin) (p : Policy) (a : Address) (inside : Bool) (ch : Char) :
    EscapeValue13.linkedShorthand (charset c) c.semantic.charset p.alphabet (some a.value) ch =
      ShorthandRoute.run c.semantic.shorthand.program.val p.alphabet (some a.value) ch := by
  rw [EscapeValue13.linked_shorthand_exact,CharsetMatch.shorthand_exact,c.semantic.shorthand.agrees]

theorem class_ranges_exact (c : Command42.Certificate pin) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (start : Nat) :
    ClassSetBridge13.ranges c.semantic.classes c.semantic.escapeCursor (charset c) c.semantic.charset a p s start =
      CharsetMatch.ranges (charset c) a p s start :=
  ClassSetBridge13.ranges_exact c.semantic.classes c.semantic.escapeCursor (charset c) c.semantic.charset a p s start

theorem group_exact (c : Command42.Certificate pin) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64)
    (alt : Nat → ParserSites.Result RustParserRecursive.Parsed)
    (start : Nat) (e : Entry)
    (seen : RustParserStream.peek s.input start = some e) (opens : e.character = '(') :
    GroupCaller13.run c.semantic.group c.semantic.controls (cursor c) s alt start =
      some (ParserSites.groupAt s.input alt start) :=
  c.semantic.group.exact c.semantic.controls (cursor c) s entries width alt start e seen opens

theorem charset_lookup_exact (c : Command42.Certificate pin) (xs : RustAstAdapter.CheckedSet) (ch : Scalar) :
    PackedLabel.contains c.semantic.charsetInputs.code.val.lookup xs ch = some (RustIntervals.test xs.val ch) :=
  c.semantic.charsetInputs.lookup_exact xs ch

theorem charset_normalize_exact (c : Command42.Certificate pin) (xs : List Interval) :
    ClassMatch.Normalization.run c.semantic.charsetInputs.code.val.norm xs =
      some (MatchRelA3Charset.pinnedNormalize.run xs) :=
  c.semantic.charsetInputs.normalize_exact xs

theorem charset_interval_exact (c : Command42.Certificate pin) (lo hi : Scalar) :
    CharsetInputs13.fromInterval c.semantic.charsetInputs.code.val lo hi =
      RustCharsetPrimitives.checkedRange lo hi :=
  c.semantic.charsetInputs.from_interval_exact lo hi

def integration (c : Command42.Certificate pin) (a : Address) : ParserIntegration13.Image pin.mir :=
  let semantic := c.semantic
  let leaves : LeafBridge13.Image pin.mir :=
    ⟨cursor c,charset c,semantic.charset,semantic.dot,semantic.dotCaller,
      semantic.escapeCursor,semantic.escapeValue,semantic.classes⟩
  ⟨leaves,a,semantic.atom,semantic.group,semantic.controls,semantic.sequence,c.callers.braces⟩

theorem integrated_parse_exact (c : Command42.Certificate pin) (a : Address)
    (p : Policy) (input : String) (width : input.utf8ByteSize < 2^64) :
    ParserIntegration13.execute (integration c a) c.semantic.entry c.semantic.anchors p input =
      some (ParserSites.parse p input) :=
  ParserIntegration13.parse_exact (integration c a) c.semantic.entry c.semantic.anchors p input width

end RegexRel.SourceRelation.Checked.CommandParser13
