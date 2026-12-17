module

public import RegexRel.RustPublicInput
public import RegexRel.RegexConfig

@[expose] public section

namespace RegexRel.RegexScalarCodec

/-- A fixed byte alphabet for self-delimiting numbers and tree constructors.
The number field uses low bits first, followed by the byte 2. Natural
arithmetic retains the full value until a typed field checks its bound. -/
def encodeNat (n : Nat) : List UInt8 :=
  if n = 0 then [2]
  else UInt8.ofNat (n % 2) :: encodeNat (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹n ≠ 0›) (by decide)

def decodeNat : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | tag :: more =>
    if tag = 2 then some (0, more)
    else if tag.toNat < 2 then do
      let (higher, following) ← decodeNat more
      pure (tag.toNat + 2 * higher, following)
    else none

theorem decode_nat_prefix (n : Nat) (rest : List UInt8) :
    decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [encodeNat]
    split
    next zero => simp [zero, decodeNat]
    next nonzero =>
      have digit : n % 2 < 2 := Nat.mod_lt _ (by decide)
      have byteNat : (UInt8.ofNat (n % 2)).toNat = n % 2 := by
        simp [Nat.mod_eq_of_lt (show n % 2 < 256 by omega)]
      have notStop : UInt8.ofNat (n % 2) ≠ 2 := by
        intro stop
        have stopNat := congrArg UInt8.toNat stop
        rw [byteNat] at stopNat
        change n % 2 = 2 at stopNat
        omega
      have reduced := Nat.div_lt_self (Nat.pos_of_ne_zero nonzero) (by decide : 1 < 2)
      have recombined : n % 2 + 2 * (n / 2) = n := Nat.mod_add_div n 2
      simp [decodeNat, notStop, byteNat, digit, ih (n / 2) reduced, recombined]

inductive Wire where
  | nil
  | value (n : Nat)
  | pair (first rest : Wire)
  deriving DecidableEq

def Wire.encode : Wire → List UInt8
  | .nil => [3]
  | .value n => 4 :: encodeNat n
  | .pair first rest => 5 :: first.encode ++ rest.encode

def Wire.height : Wire → Nat
  | .nil | .value _ => 1
  | .pair first rest => max first.height rest.height + 1

def decodeWire : Nat → List UInt8 → Option (Wire × List UInt8)
  | 0, _ | _, [] => none
  | fuel + 1, tag :: tail =>
    if tag = 3 then some (.nil, tail)
    else if tag = 4 then (decodeNat tail).map fun (n, rest) => (.value n, rest)
    else if tag = 5 then do
      let (first, afterFirst) ← decodeWire fuel tail
      let (rest, suffix) ← decodeWire fuel afterFirst
      pure (.pair first rest, suffix)
    else none

private theorem height_le_bytes (tree : Wire) : tree.height ≤ tree.encode.length := by
  induction tree with
  | nil => decide
  | value n => simp [Wire.height, Wire.encode]
  | pair first rest firstRoom restRoom =>
    simp only [Wire.height, Wire.encode, List.cons_append, List.length_cons, List.length_append]
    omega

theorem decode_wire_prefix (tree : Wire) (suffix : List UInt8) (fuel : Nat) (room : tree.height ≤ fuel) :
    decodeWire fuel (tree.encode ++ suffix) = some (tree, suffix) := by
  induction tree generalizing suffix fuel with
  | nil =>
    cases fuel with
    | zero => contradiction
    | succ fuel => rfl
  | value n =>
    cases fuel with
    | zero => contradiction
    | succ fuel => simp [Wire.encode, decodeWire, decode_nat_prefix]
  | pair first rest firstIH restIH =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      have firstRoom : first.height ≤ fuel := by simp [Wire.height] at room; omega
      have restRoom : rest.height ≤ fuel := by simp [Wire.height] at room; omega
      have left := firstIH (rest.encode ++ suffix) fuel firstRoom
      have right := restIH suffix fuel restRoom
      simp [Wire.encode, decodeWire, List.append_assoc, left, right]

/-- Canonical framing rejects unused bytes and alternate spellings of the
same number, including redundant leading zero bits. -/
def readWire (bytes : List UInt8) : Option Wire := do
  let (value, rest) ← decodeWire bytes.length bytes
  if rest.isEmpty && value.encode == bytes then some value else none

theorem read_wire_exact (tree : Wire) (bytes : List UInt8) :
    readWire bytes = some tree ↔ tree.encode = bytes := by
  constructor
  · intro reads
    unfold readWire at reads
    cases parsed : decodeWire bytes.length bytes with
    | none => simp [parsed] at reads
    | some result =>
      obtain ⟨value, rest⟩ := result
      simp only [parsed, bind, Option.bind] at reads
      split at reads
      next canonical =>
        obtain rfl := (Option.some.inj reads).symm
        have formed : rest.isEmpty = true ∧ (tree.encode == bytes) = true := by
          simpa only [Bool.and_eq_true] using canonical
        exact beq_iff_eq.mp formed.2
      · contradiction
  · intro bytesEq
    subst bytes
    have parsed := decode_wire_prefix tree [] tree.encode.length (height_le_bytes tree)
    simp only [List.append_nil] at parsed
    simp [readWire, parsed]

def encodeList (encode : α → Wire) : List α → Wire
  | [] => .nil
  | first :: rest => .pair (encode first) (encodeList encode rest)

def readList (decode : Wire → Option α) : Wire → Option (List α)
  | .nil => some []
  | .pair first rest => do
    let item ← decode first
    let tail ← readList decode rest
    pure (item :: tail)
  | .value _ => none

theorem read_list_roundtrip (encode : α → Wire) (decode : Wire → Option α) (items : List α)
    (valid : ∀ item ∈ items, decode (encode item) = some item) :
    readList decode (encodeList encode items) = some items := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    simp [readList, encodeList, valid first (by simp),
      ih (fun item member => valid item (List.mem_cons_of_mem _ member))]

def encodeScalar (letter : Scalar) : Wire := .value letter.val

def readScalar : Wire → Option Scalar
  | .value n => RustDebugRestore.scalar? n
  | _ => none

theorem read_scalar_roundtrip (letter : Scalar) : readScalar (encodeScalar letter) = some letter :=
  RustDebugRestore.scalar?_value letter

def encodeInterval (interval : Interval) : Wire := .pair (.value interval.lo) (.value interval.hi)

def readInterval : Wire → Option Interval
  | .pair (.value lo) (.value hi) => some ⟨lo, hi⟩
  | _ => none

theorem read_interval_roundtrip (interval : Interval) : readInterval (encodeInterval interval) = some interval := rfl

open RustAstAdapter (Expr Span)

def SpanFits (maximum : Nat) (span : Span) : Prop :=
    span.start ≤ span.stop ∧ span.stop ≤ maximum

instance (maximum : Nat) (span : Span) : Decidable (SpanFits maximum span) :=
  inferInstanceAs (Decidable (span.start ≤ span.stop ∧ span.stop ≤ maximum))

def encodeSpan (span : Span) : Wire := .pair (.value span.start) (.value span.stop)

def readSpan (maximum : Nat) : Wire → Option Span
  | .pair (.value start) (.value stop) =>
    if SpanFits maximum ⟨start, stop⟩ then some ⟨start, stop⟩ else none
  | _ => none

theorem read_span_roundtrip (maximum : Nat) (span : Span) (valid : SpanFits maximum span) :
    readSpan maximum (encodeSpan span) = some span := by
  cases span
  simp [readSpan, encodeSpan, valid]

def RepeatFits (maximum lower : Nat) (upper : Option Nat) : Prop :=
  lower ≤ upper.getD lower ∧ upper.getD lower ≤ maximum

instance (maximum lower : Nat) (upper : Option Nat) : Decidable (RepeatFits maximum lower upper) :=
  inferInstanceAs (Decidable (lower ≤ upper.getD lower ∧ upper.getD lower ≤ maximum))

def encodeOptNat : Option Nat → Wire
  | none => .nil
  | some n => .value n

def readOptNat : Wire → Option (Option Nat)
  | .nil => some none
  | .value n => some (some n)
  | .pair .. => none

@[simp] theorem read_opt_nat_roundtrip (n : Option Nat) : readOptNat (encodeOptNat n) = some n := by
  cases n <;> rfl

def node (tag : Nat) (span : Span) (contents : Wire) : Wire :=
  .pair (.value tag) (.pair (encodeSpan span) contents)

mutual
  def encodeExpr : Expr → Wire
    | .empty span => node 0 span .nil
    | .literal value span => node 1 span (encodeScalar value)
    | .charSet ranges span => node 2 span (encodeList encodeInterval ranges.val)
    | .concat parts span => node 3 span (encodeExprs parts)
    | .alt branches span => node 4 span (encodeExprs branches)
    | .repeat body lo hi span => node 5 span (.pair (.value lo) (.pair (encodeOptNat hi) (encodeExpr body)))
    | .anchorStart span => node 6 span .nil
    | .anchorEnd span => node 7 span .nil
  termination_by expr => sizeOf expr
  decreasing_by all_goals simp_wf; all_goals omega

  def encodeExprs : List Expr → Wire
    | [] => .nil
    | first :: rest => .pair (encodeExpr first) (encodeExprs rest)
  termination_by exprs => sizeOf exprs
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  def readExpr (maximum : Nat) : Wire → Option Expr
    | .pair (.value tag) (.pair span contents) => do
      let located ← readSpan maximum span
      match tag, contents with
      | 0, .nil => pure (.empty located)
      | 1, leaf => (readScalar leaf).map fun value => .literal value located
      | 2, ranges => do
        let intervals ← readList readInterval ranges
        let label ← RustPublicInput.admitLabel intervals
        pure (.charSet label located)
      | 3, parts => (readExprs maximum parts).map fun children => .concat children located
      | 4, branches => (readExprs maximum branches).map fun children => .alt children located
      | 5, .pair (.value lower) (.pair upper body) => do
        let ceiling ← readOptNat upper
        if RepeatFits maximum lower ceiling then
          (readExpr maximum body).map fun child => .repeat child lower ceiling located
        else none
      | 6, .nil => pure (.anchorStart located)
      | 7, .nil => pure (.anchorEnd located)
      | _, _ => none
    | _ => none
  termination_by wire => sizeOf wire
  decreasing_by all_goals simp_wf; all_goals omega

  def readExprs (maximum : Nat) : Wire → Option (List Expr)
    | .nil => some []
    | .pair first rest => do
      let head ← readExpr maximum first
      let tail ← readExprs maximum rest
      pure (head :: tail)
    | .value _ => none
  termination_by wire => sizeOf wire
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  def ExprFits (maximum : Nat) : Expr → Prop
    | .empty span | .literal _ span | .anchorStart span | .anchorEnd span => SpanFits maximum span
    | .charSet label span => SpanFits maximum span ∧ RustPublicInput.checkRawLabel label.val = true
    | .concat parts span | .alt parts span => SpanFits maximum span ∧ ExprsFit maximum parts
    | .repeat body lower upper span => SpanFits maximum span ∧ RepeatFits maximum lower upper ∧ ExprFits maximum body
  termination_by expr => sizeOf expr
  decreasing_by all_goals simp_wf; all_goals omega

  def ExprsFit (maximum : Nat) : List Expr → Prop
    | [] => True
    | first :: rest => ExprFits maximum first ∧ ExprsFit maximum rest
  termination_by exprs => sizeOf exprs
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem read_expr_roundtrip (maximum : Nat) (expr : Expr) (fits : ExprFits maximum expr) :
    readExpr maximum (encodeExpr expr) = some expr := by
  induction expr using Expr.rec
    (motive_2 := fun parts => ExprsFit maximum parts → readExprs maximum (encodeExprs parts) = some parts) with
  | empty span | anchorStart span | anchorEnd span =>
    simp only [ExprFits] at fits
    simp [encodeExpr, node, readExpr, read_span_roundtrip maximum span fits]
  | literal value span =>
    simp only [ExprFits] at fits
    simp [encodeExpr, node, readExpr, read_span_roundtrip maximum span fits, read_scalar_roundtrip]
  | charSet ranges span =>
    simp only [ExprFits] at fits
    obtain ⟨spanFits, rangeFits⟩ := fits
    have exactIntervals := read_list_roundtrip encodeInterval readInterval ranges.val
      (fun interval _ => read_interval_roundtrip interval)
    have parsed : RustPublicInput.admitLabel ranges.val = some ranges := by
      unfold RustPublicInput.admitLabel
      rw [dite_eq_left rangeFits]
    simp [encodeExpr, node, readExpr, read_span_roundtrip maximum span spanFits, exactIntervals, parsed]
  | concat children span ih | alt children span ih =>
    simp only [ExprFits] at fits
    simp [encodeExpr, node, readExpr, read_span_roundtrip maximum span fits.1, ih fits.2]
  | «repeat» child lo hi span ih =>
    simp only [ExprFits] at fits
    simp [encodeExpr, node, readExpr, read_span_roundtrip maximum span fits.1, fits.2.1, ih fits.2.2]
  | nil => simp [readExprs, encodeExprs]
  | cons first rest ihFirst ihRest fits =>
    simp only [ExprsFit] at fits
    simp [encodeExprs, readExprs, ihFirst fits.1, ihRest fits.2]

def encodeText (text : String) : Wire :=
  encodeList encodeScalar (text.toList.map RustDebugChar.ofChar)

def readText (wire : Wire) : Option String :=
  (readList readScalar wire).map fun letters => String.ofList (letters.map RustDebugChar.toChar)

theorem read_text_roundtrip (text : String) : readText (encodeText text) = some text := by
  have full := read_list_roundtrip encodeScalar readScalar (text.toList.map RustDebugChar.ofChar)
    (fun letter _ => read_scalar_roundtrip letter)
  simp [readText, encodeText, full, List.map_map, Function.comp_def]

def configNumbers (cfg : RegexConfig.Config) : List Nat :=
  [if cfg.alphabet = .ascii then 0 else 1, cfg.maxProductStates, cfg.timeoutMs, cfg.maxRepeat,
    cfg.dotMatchesNewline.toNat, cfg.ciExitCode.toNat]

def readValue : Wire → Option Nat
  | .value n => some n
  | _ => none

def encodeConfig (cfg : RegexConfig.Config) : Wire := encodeList Wire.value (configNumbers cfg)

def readAlphabet : Nat → Option Alphabet
  | 0 => some .ascii
  | 1 => some .unicode
  | _ => none

def readFlag : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

def ConfigFits (maximum : Nat) (cfg : RegexConfig.Config) : Prop :=
  RegexConfig.ValidConfig cfg ∧ cfg.maxProductStates ≤ maximum ∧ cfg.maxRepeat ≤ maximum ∧ cfg.timeoutMs ≤ 2 ^ 64 - 1

def readConfig (maximum : Nat) (wire : Wire) : Option RegexConfig.Config := do
  let numbers ← readList readValue wire
  match numbers with
  | [mode, cap, time, count, flag, exit] => do
    let alphabet ← readAlphabet mode
    let newline ← readFlag flag
    if cap ≤ maximum ∧ count ≤ maximum ∧ time ≤ 2 ^ 64 - 1 then
      (RegexConfig.validate ⟨alphabet, cap, time, count, newline, Int.ofNat exit⟩).toOption
    else none
  | _ => none

theorem read_config_roundtrip (maximum : Nat) (cfg : RegexConfig.Config) (room : ConfigFits maximum cfg) :
    readConfig maximum (encodeConfig cfg) = some cfg := by
  have read := read_list_roundtrip Wire.value readValue (configNumbers cfg) (fun _ _ => rfl)
  have valid := (RegexConfig.validate_exact cfg cfg).mpr ⟨room.1, rfl⟩
  have exit : Int.ofNat cfg.ciExitCode.toNat = cfg.ciExitCode := Int.toNat_of_nonneg (by
    have positive := room.1.1.1
    omega)
  have build : RegexConfig.Config.mk cfg.alphabet cfg.maxProductStates cfg.timeoutMs cfg.maxRepeat
      cfg.dotMatchesNewline (Int.ofNat cfg.ciExitCode.toNat) = cfg := by
    obtain ⟨mode, cap, time, count, newline, code⟩ := cfg
    exact congrArg (RegexConfig.Config.mk mode cap time count newline) exit
  have mode : readAlphabet (if cfg.alphabet = .ascii then 0 else 1) = some cfg.alphabet := by
    cases cfg.alphabet <;> rfl
  have flag : readFlag cfg.dotMatchesNewline.toNat = some cfg.dotMatchesNewline := by
    cases cfg.dotMatchesNewline <;> rfl
  unfold readConfig encodeConfig
  rw [read]
  have numeric : cfg.maxProductStates ≤ maximum ∧ cfg.maxRepeat ≤ maximum ∧ cfg.timeoutMs ≤ 2 ^ 64 - 1 := room.2
  simp only [configNumbers, bind, Option.bind, mode, flag, numeric, true_and, ite_true, build, valid, Except.toOption]

inductive Operand where
  | direct (ast : Expr)
  | source (text : String) (ast : Expr)
  deriving DecidableEq

def Operand.ast : Operand → Expr
  | .direct ast | .source _ ast => ast

def encodeOperand : Operand → Wire
  | .direct ast => .pair (.value 0) (encodeExpr ast)
  | .source text ast => .pair (.value 1) (.pair (encodeText text) (encodeExpr ast))

def readOperand (maximum : Nat) : Wire → Option Operand
  | .pair (.value 0) ast => (readExpr maximum ast).map Operand.direct
  | .pair (.value 1) (.pair text ast) => do
    let source ← readText text
    let expression ← readExpr maximum ast
    pure (.source source expression)
  | _ => none

theorem read_operand_roundtrip (maximum : Nat) (operand : Operand) (within : ExprFits maximum operand.ast) :
    readOperand maximum (encodeOperand operand) = some operand := by
  have known := read_expr_roundtrip maximum operand.ast within
  cases operand <;> simp only [Operand.ast] at known
  · simp [readOperand, encodeOperand, known]
  · simp [readOperand, encodeOperand, read_text_roundtrip, known]

def bindingCheck (policy : RegexSourceLanguage.Policy) : Operand → Bool
  | .direct _ => true
  | .source text expr =>
    match RustParserAnchors.checkedWhole policy text with
    | .error _ => false
    | .ok parsed => parsed.expr == expr

theorem text_binding_exact (policy : RegexSourceLanguage.Policy) (text : String) (expr : Expr) :
    bindingCheck policy (.source text expr) = true ↔
      ∃ parsed, RustParserAnchors.checkedWhole policy text = .ok parsed ∧ parsed.expr = expr := by
  unfold bindingCheck
  cases parsed : RustParserAnchors.checkedWhole policy text <;> simp [parsed]

open RustSearchMachine (ProductQuery)

def queryTag : ProductQuery → Nat
  | .overlap => 0
  | .inclusion => 1
  | .equivalence => 2

def readQuery : Nat → Option ProductQuery
  | 0 => some .overlap
  | 1 => some .inclusion
  | 2 => some .equivalence
  | _ => none

@[simp] theorem read_query_roundtrip (query : ProductQuery) : readQuery (queryTag query) = some query := by
  cases query <;> rfl

inductive QueryInput where
  | single (operand : Operand)
  | paired (query : ProductQuery) (left right : Operand)
  deriving DecidableEq

def encodeQuery : QueryInput → Wire
  | .single operand => .pair (.value 0) (encodeOperand operand)
  | .paired kind left right =>
    .pair (.value 1) (.pair (.value (queryTag kind)) (.pair (encodeOperand left) (encodeOperand right)))

def readQueryInput (maximum : Nat) : Wire → Option QueryInput
  | .pair (.value 0) operand => (readOperand maximum operand).map QueryInput.single
  | .pair (.value 1) (.pair (.value tag) (.pair left right)) => do
    let query ← readQuery tag
    let a ← readOperand maximum left
    let b ← readOperand maximum right
    pure (.paired query a b)
  | _ => none

def QueryFits (maximum : Nat) : QueryInput → Prop
  | .single operand => ExprFits maximum operand.ast
  | .paired _ a b => ExprFits maximum a.ast ∧ ExprFits maximum b.ast

theorem read_query_input_roundtrip (maximum : Nat) (request : QueryInput) (valid : QueryFits maximum request) :
    readQueryInput maximum (encodeQuery request) = some request := by
  cases request with
  | single operand =>
    have roundtrip := read_operand_roundtrip maximum operand valid
    simp [readQueryInput, encodeQuery, roundtrip]
  | paired kind left right =>
    have leftRead := read_operand_roundtrip maximum left valid.1
    have rightRead := read_operand_roundtrip maximum right valid.2
    simp [readQueryInput, encodeQuery, leftRead, rightRead]

def checkBindings (policy : RegexSourceLanguage.Policy) : QueryInput → Bool
  | .single operand => bindingCheck policy operand
  | .paired _ left right => bindingCheck policy left && bindingCheck policy right

def QueryInput.operands : QueryInput → List Operand
  | .single operand => [operand]
  | .paired _ left right => [left, right]

theorem checked_operand_binding (policy : RegexSourceLanguage.Policy) (request : QueryInput)
    (valid : checkBindings policy request = true) (operand : Operand) (included : operand ∈ request.operands) :
    bindingCheck policy operand = true := by
  cases request <;> simp_all [QueryInput.operands, checkBindings]
  rcases included with rfl | rfl
  · exact valid.1
  · exact valid.2

/-- The certificate can ask for a valid witness alone or for the least word
in scalar shortlex order. This field identifies the requested guarantee. -/
inductive WitnessOrder where
  | anyValid | scalarShortlex
  deriving DecidableEq

def encodeOrder : WitnessOrder → Wire
  | .anyValid => .value 0
  | .scalarShortlex => .value 1

def readOrder : Wire → Option WitnessOrder
  | .value 0 => some .anyValid
  | .value 1 => some .scalarShortlex
  | _ => none

@[simp] theorem read_order_roundtrip (order : WitnessOrder) : readOrder (encodeOrder order) = some order := by
  cases order <;> rfl

structure Input where
  wordMax : Nat
  config : RegexConfig.Config
  order : WitnessOrder
  query : QueryInput
  deriving DecidableEq

def Input.policy (input : Input) : RegexSourceLanguage.Policy :=
  RegexConfig.sourceProfile input.wordMax input.config

def encodeInputWire (input : Input) : Wire :=
  .pair (.value 1) (.pair (.value input.wordMax) (.pair (encodeConfig input.config)
    (.pair (encodeOrder input.order) (encodeQuery input.query))))

def encodeInput (input : Input) : List UInt8 := (encodeInputWire input).encode

def readInputWire : Wire → Option Input
  | .pair (.value 1) (.pair (.value maximum) (.pair config (.pair order query))) => do
    if 1 ≤ maximum ∧ maximum ≤ 2 ^ 64 - 1 then
      let settings ← readConfig maximum config
      let ordered ← readOrder order
      let requested ← readQueryInput maximum query
      pure ⟨maximum, settings, ordered, requested⟩
    else none
  | _ => none

def InputFits (input : Input) : Prop :=
  (1 ≤ input.wordMax ∧ input.wordMax ≤ 2 ^ 64 - 1) ∧
    ConfigFits input.wordMax input.config ∧ QueryFits input.wordMax input.query ∧
    checkBindings input.policy input.query = true

def decodeInput (bytes : List UInt8) : Option Input := do
  let wire ← readWire bytes
  let input ← readInputWire wire
  if encodeInputWire input == wire && checkBindings input.policy input.query then some input else none

theorem decode_encode_input (input : Input) (valid : InputFits input) :
    decodeInput (encodeInput input) = some input := by
  obtain ⟨maximum, configFits, queryFits, bindings⟩ := valid
  have config := read_config_roundtrip input.wordMax input.config configFits
  have query := read_query_input_roundtrip input.wordMax input.query queryFits
  have parsed : readInputWire (encodeInputWire input) = some input := by
    simp only [readInputWire, encodeInputWire, maximum, true_and, ite_true, config, read_order_roundtrip, query,
      bind, Option.bind, pure]
  simp [decodeInput, encodeInput, (read_wire_exact _ _).mpr rfl, parsed, bindings]

theorem decode_identifies_input (bytes : List UInt8) (input : Input)
    (checked : decodeInput bytes = some input) :
    encodeInput input = bytes ∧ checkBindings input.policy input.query = true := by
  unfold decodeInput at checked
  cases framed : readWire bytes with
  | none => simp [framed] at checked
  | some wire =>
    simp only [framed, bind, Option.bind] at checked
    cases parsed : readInputWire wire with
    | none => simp [parsed] at checked
    | some result =>
      simp only [parsed] at checked
      split at checked
      next verified =>
        obtain rfl := (Option.some.inj checked).symm
        have good : encodeInputWire input = wire ∧ checkBindings input.policy input.query = true := by
          simpa using verified
        exact ⟨congrArg Wire.encode good.1 |>.trans ((read_wire_exact wire bytes).mp framed), good.2⟩
      · contradiction

theorem decode_encode_and_input_binding (bytes : List UInt8) (input : Input) :
    (InputFits input → decodeInput (encodeInput input) = some input) ∧
    (decodeInput bytes = some input → encodeInput input = bytes ∧
      ∀ text ast, Operand.source text ast ∈ input.query.operands →
        ∃ parsed, RustParserAnchors.checkedWhole input.policy text = .ok parsed ∧ parsed.expr = ast) := by
  refine ⟨decode_encode_input input, ?_⟩
  intro read
  obtain ⟨exactBytes, bindings⟩ := decode_identifies_input bytes input read
  exact ⟨exactBytes, fun text ast included => (text_binding_exact input.policy text ast).mp
    (checked_operand_binding input.policy input.query bindings _ included)⟩

namespace Controls

theorem malformed_byte_frames :
    readWire [3, 3] = none ∧ readWire [255] = none ∧
    readWire [4, 1] = none ∧ readWire [4, 0, 2] = none := by
  simp [readWire, decodeWire, decodeNat, Wire.encode, encodeNat]

theorem invalid_scalar_and_source_packet :
    readScalar (.value 0xD800) = none ∧ readScalar (.value 0x110000) = none ∧
    readOperand 255 (.pair (.value 1) .nil) = none ∧
    readOrder (.value 2) = none := by decide +kernel

theorem reversed_and_overflowing_counts :
    readExpr 15 (encodeExpr (.repeat (.empty ⟨0, 0⟩) 2 (some 1) ⟨0, 0⟩)) = none ∧
    readExpr 15 (encodeExpr (.repeat (.empty ⟨0, 0⟩) 16 none ⟨0, 0⟩)) = none := by
  simp [encodeExpr, node, readExpr, encodeSpan, readSpan, SpanFits, RepeatFits]

theorem full_scalar_text_control :
    readText (encodeText (String.ofList [Char.ofNat 0, '\n', '雪', '🙂'])) =
      some (String.ofList [Char.ofNat 0, '\n', '雪', '🙂']) :=
  read_text_roundtrip _

end Controls

end RegexRel.RegexScalarCodec
