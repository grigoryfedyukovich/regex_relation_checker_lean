module

public import RegexRel.SourceMatch.Trust.LeafResidualCalls

/-! Connect same-error FromResidual to an inlined capture of the first-party
parser. Each checked block extracts a Break residual, checks its Err tag,
and copies the full FrontendError into the return register. The next edge
can release a caller local only after that write. The ordinary capture
continues to supply its own block numbers and release semantics. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafResidualInline

open LeafResidualCalls (containsPhrase)
open MatchRelA4Unsupported (FrontendError)
open PublicPin (Block Body)

inductive Tail where
  | jump (next : Nat)
  | drop (localId next : Nat)
  deriving DecidableEq, Repr

def Tail.render : Tail → String
  | .jump next => s!"goto -> bb{next};"
  | .drop localId next => s!"drop(_{localId}) -> [return: bb{next}, unwind unreachable];"

structure Code where
  block : Nat
  residual : Nat
  control : Nat
  discriminant : Nat
  valid : Nat
  payload : Nat
  outputType : String
  tail : Tail
  deriving DecidableEq, Repr

def Code.statements (c : Code) : List String :=
  [s!"_{c.residual} = move ((_{c.control} as Break).0: std::result::Result<!, parser::FrontendError>);",
   s!"_{c.discriminant} = discriminant(_{c.residual});",
   s!"_{c.valid} = Eq(copy _{c.discriminant}, const 1_isize);",
   s!"assume(move _{c.valid});",
   s!"_{c.payload} = copy ((_{c.residual} as Err).0: parser::FrontendError);",
   s!"_0 = Result::<{c.outputType}, FrontendError>::Err(copy _{c.payload});"]

def Code.check (blocks : List Block) (c : Code) : Bool :=
  ((blocks[c.block]?).map fun actual =>
    actual.statements == c.statements && actual.terminator == c.tail.render).getD false

theorem Code.checked_block (blocks : List Block) (code : Code) (checked : code.check blocks = true) :
    ∃ block, blocks[code.block]? = some block ∧
      block.statements = code.statements ∧ block.terminator = code.tail.render := by
  unfold Code.check at checked
  cases read : blocks[code.block]? with
  | none => simp [read] at checked
  | some block =>
    simp only [read, Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at checked
    exact ⟨block,rfl,checked⟩

def writesResidual (b : Block) : Bool :=
  b.statements.any (fun line => containsPhrase
    " as Break).0: std::result::Result<!, parser::FrontendError>".toList line.toList) &&
  b.statements.any (fun line => line.startsWith "_0 = Result::<" &&
    containsPhrase ", FrontendError>::Err(copy _".toList line.toList)

def readBlock (raw : String) (pc : Nat) : Option Block :=
  MatchExecution.readBlock raw pc <|> do
    let rest ← stripPrefix ("    bb" ++ toString pc ++ " (cleanup): {\n") raw
    let decoded ← MatchExecution.readBlock (("    bb" ++ toString pc ++ ": {\n") ++ rest) pc
    return {decoded with statements := "cleanup" :: decoded.statements}

/-- Read a complete named function body and retain its inlining preamble.
The inlined image has different line and block numbers from the normal
capture, so use the exact shared signature as its body key. -/
def readBody (rows : List String) (body : Body) : Option (List String × List Block) := do
  guard (rows.count body.signature == 1)
  let first ← rows.findIdx? (· == body.signature)
  let captured := (rows.drop (first+1)).takeWhile (· != "}")
  let (preamble, code) := captured.span (fun line => !line.startsWith "    bb")
  let blocks ← ((Artifact.join code).splitOn "\n\n").zipIdx.mapM
    (fun (raw,pc) => readBlock raw pc)
  return (preamble,blocks)

def inlinedScopeCount (preamble : List String) (phrase : String) : Nat :=
  (preamble.filter fun line => containsPhrase phrase.toList line.toList).length

/-- The markers certify that both standard-library calls were inlined.
The actual block operands, rather than the markers, determine execution. -/
def checkBody (preamble : List String) (blocks : List Block) (codes : List Code) : Bool :=
  inlinedScopeCount preamble " as FromResidual<Result<!, FrontendError>>>::from_residual" == codes.length &&
  inlinedScopeCount preamble " <FrontendError as From<FrontendError>>::from" == codes.length &&
  blocks.zipIdx.filterMap (fun (b,pc) => if writesResidual b then some pc else none) ==
    codes.map Code.block &&
  codes.all (Code.check blocks)

def catalogue : List (List Code) := [
  [⟨5, 9, 5, 40, 42, 41, "Expr", .jump 16⟩,
   ⟨14, 33, 29, 61, 63, 62, "Expr", .jump 15⟩],
  [⟨5, 10, 7, 58, 60, 59, "Expr", .drop 6 24⟩,
   ⟨16, 21, 18, 66, 68, 67, "Expr", .drop 4 24⟩],
  [⟨12, 14, 11, 44, 46, 45, "Expr", .drop 4 23⟩],
  [⟨4, 6, 3, 91, 93, 92, "Expr", .jump 46⟩,
   ⟨21, 33, 30, 98, 100, 99, "Expr", .jump 49⟩],
  [⟨5, 12, 9, 136, 138, 137, "(usize, std::option::Option<usize>, usize)", .jump 47⟩,
   ⟨7, 18, 7, 143, 145, 144, "(usize, std::option::Option<usize>, usize)", .jump 47⟩,
   ⟨17, 28, 25, 156, 158, 157, "(usize, std::option::Option<usize>, usize)", .jump 47⟩,
   ⟨25, 56, 50, 197, 199, 198, "(usize, std::option::Option<usize>, usize)", .jump 47⟩],
  [⟨9, 26, 14, 57, 59, 58, "std::option::Option<usize>", .jump 11⟩],
  [⟨4, 9, 4, 117, 119, 118, "Expr", .jump 53⟩,
   ⟨28, 32, 29, 139, 141, 140, "Expr", .jump 53⟩],
  [⟨29, 39, 35, 112, 114, 113, "Expr", .jump 64⟩,
   ⟨45, 57, 54, 121, 123, 122, "Expr", .jump 63⟩],
  [⟨4, 12, 6, 71, 73, 72, "ClassAtom", .jump 26⟩,
   ⟨15, 25, 22, 78, 80, 79, "ClassAtom", .jump 26⟩,
   ⟨22, 42, 38, 94, 96, 95, "ClassAtom", .jump 26⟩],
  [⟨16, 28, 25, 62, 64, 63, "()", .jump 17⟩],
  [⟨12, 17, 14, 69, 71, 70, "()", .jump 13⟩]]

abbrev Pairs := List (Nat × List (Nat × Code))

def compatible (calls : List LeafResidualCalls.Site) (codes : List Code) : Bool :=
  calls.map LeafResidualCalls.Site.outType == codes.map Code.outputType

def checkEntry (rows : List String) (body : Body) (calls : List LeafResidualCalls.Site)
    (codes : List Code) : Option Unit := do
  guard (compatible calls codes)
  let (preamble, blocks) ← readBody rows body
  guard (checkBody preamble blocks codes)

def expected : Pairs :=
  (LeafResidualCalls.inventory.zip catalogue).map fun ((body,calls),codes) =>
    (body.first, (calls.map LeafResidualCalls.Site.failure).zip codes)

def candidate (rows : List String) : Option Pairs :=
  if (LeafResidualCalls.inventory.zip catalogue).all (fun ((body,calls),codes) =>
      (checkEntry rows body calls codes).isSome) then some expected else none

structure Certificate (ordinary stdInline : String) where
  calls : LeafResidualCalls.Certificate ordinary
  blocks : Pairs
  decoded : candidate (Artifact.rows stdInline) = some blocks

def certify (ordinary stdInline : String) : Option (Certificate ordinary stdInline) := do
  let calls ← LeafResidualCalls.certify ordinary
  match decoded : candidate (Artifact.rows stdInline) with
  | none => none
  | some blocks => some ⟨calls,blocks,decoded⟩

theorem Certificate.blocks_exact {ordinary stdInline : String} (certificate : Certificate ordinary stdInline) :
    certificate.blocks = expected := by
  have checked := certificate.decoded
  unfold candidate at checked
  split at checked
  · exact (Option.some.inj checked).symm
  · contradiction

theorem Certificate.entry_exact {ordinary stdInline : String} (certificate : Certificate ordinary stdInline)
    (body : Body) (calls : List LeafResidualCalls.Site) (codes : List Code)
    (listed : ((body,calls),codes) ∈ LeafResidualCalls.inventory.zip catalogue) :
    checkEntry (Artifact.rows stdInline) body calls codes = some () := by
  have checked := certificate.decoded
  unfold candidate at checked
  split at checked
  · rename_i all
    have accepted := List.all_eq_true.mp all ((body,calls),codes) listed
    cases read : checkEntry (Artifact.rows stdInline) body calls codes with
    | none => simp [read] at accepted
    | some receipt => cases receipt; rfl
  · contradiction

theorem Certificate.block_exact {ordinary stdInline : String} (certificate : Certificate ordinary stdInline)
    (body : Body) (calls : List LeafResidualCalls.Site) (codes : List Code)
    (listed : ((body,calls),codes) ∈ LeafResidualCalls.inventory.zip catalogue)
    (code : Code) (member : code ∈ codes) :
    ∃ preamble blocks block, readBody (Artifact.rows stdInline) body = some (preamble, blocks) ∧
      blocks[code.block]? = some block ∧ block.statements = code.statements ∧
        block.terminator = code.tail.render := by
  have checked := certificate.entry_exact body calls codes listed
  unfold checkEntry at checked
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨⟨preamble,blocks⟩,read,accepted⟩ := Option.bind_eq_some_iff.mp step
  have all : checkBody preamble blocks codes = true := by simpa [guard] using accepted
  simp only [checkBody, Bool.and_eq_true] at all
  obtain ⟨block,observed,fields⟩ := Code.checked_block blocks code
    (List.all_eq_true.mp all.2 code member)
  exact ⟨preamble,blocks,block,read,observed,fields⟩

theorem catalogue_agrees :
    (LeafResidualCalls.inventory.map (fun x => x.2.map LeafResidualCalls.Site.outType)) =
      catalogue.map (List.map Code.outputType) := by decide

theorem inline_count : catalogue.flatten.length = 21 := by decide

/-- Only an Err inhabitant can be extracted from Result<!,
FrontendError>. The payload copy occurs before the selected next edge. -/
def Code.execute (c : Code) (broken : Except FrontendError Empty) :
    Option (FrontendError × Tail) := do
  let slots := [(c.residual,broken)]
  let .error error ← slots.lookup c.residual | none
  let copied := [(c.payload,error)]
  let result ← copied.lookup c.payload
  return (result,c.tail)

theorem Code.err (c : Code) (error : FrontendError) :
    c.execute (.error error) = some (error,c.tail) := by
  simp [Code.execute]

def Code.residualService (c : Code) : ParserReleases.Residual :=
  fun error => (c.execute (.error error)).map Prod.fst

theorem Code.service_exact (c : Code) : c.residualService = ParserReleases.identityResidual := by
  funext error
  rw [Code.residualService, Code.err]
  rfl

def runAt {ordinary stdInline : String} (certificate : Certificate ordinary stdInline)
    (routineStart pc : Nat) (error : FrontendError) : Option (FrontendError × Tail) := do
  let sites ← certificate.blocks.lookup routineStart
  let code ← sites.lookup pc
  code.execute (.error error)

theorem at_exact {ordinary stdInline : String} (certificate : Certificate ordinary stdInline)
    (routineStart pc : Nat) (error : FrontendError) (sites : List (Nat × Code)) (code : Code)
    (routine : certificate.blocks.lookup routineStart = some sites)
    (found : sites.lookup pc = some code) :
    runAt certificate routineStart pc error = some (error,code.tail) := by
  simp only [runAt, routine, found, Bind.bind, Option.bind_some, Code.err]

theorem close_exact (code : Code) (program : ParserReleases.Program)
    (routine : ParserReleases.Routine) (pc : Nat)
    (live : List (Nat × ParserReleases.Value)) (flags : List (Nat × Bool)) :
    ParserReleases.close program code.residualService routine pc live flags =
      ParserReleases.close program ParserReleases.identityResidual routine pc live flags := by
  rw [Code.service_exact]


def codeAt (table : Pairs) (routineStart pc : Nat) : Option Code :=
  (table.lookup routineStart).bind (·.lookup pc)

/-- Every residual edge selected by the normal release interpreter has
a paired, operand-checked residual projection in the inlined capture. -/
theorem release_pairs :
    LeafResidualCalls.releaseSites.all (fun (body,pc,_,_) => (codeAt expected body pc).isSome) =
      true := by decide

def serviceAt {ordinary stdInline : String} (certificate : Certificate ordinary stdInline)
    (routineStart pc : Nat) : ParserReleases.Residual :=
  fun error => (runAt certificate routineStart pc error).map Prod.fst

theorem selected_service_exact {ordinary stdInline : String} (certificate : Certificate ordinary stdInline)
    (routine : ParserReleases.Routine) (pc reg next : Nat)
    (selected : (LeafResidualCalls.bodyNumber routine,pc,reg,next) ∈ LeafResidualCalls.releaseSites) :
    serviceAt certificate (LeafResidualCalls.bodyNumber routine) pc = ParserReleases.identityResidual := by
  have present := List.all_eq_true.mp release_pairs _ selected
  funext error
  unfold serviceAt runAt
  rw [certificate.blocks_exact]
  unfold codeAt at present
  cases body : expected.lookup (LeafResidualCalls.bodyNumber routine) with
  | none => simp [body] at present
  | some sites =>
    cases found : sites.lookup pc with
    | none => simp [body, found] at present
    | some code =>
      simp only [Bind.bind, Option.bind_some, found, Code.err, Option.map_some]
      rfl

theorem selected_close_exact {ordinary stdInline : String} (certificate : Certificate ordinary stdInline)
    (program : ParserReleases.Program) (r : ParserReleases.Routine) (pc reg next : Nat)
    (selected : (LeafResidualCalls.bodyNumber r,pc,reg,next) ∈ LeafResidualCalls.releaseSites)
    (live : List (Nat × ParserReleases.Value)) (flags : List (Nat × Bool)) :
    ParserReleases.close program (serviceAt certificate (LeafResidualCalls.bodyNumber r) pc) r pc live flags =
      ParserReleases.close program ParserReleases.identityResidual r pc live flags := by
  rw [selected_service_exact certificate r pc reg next selected]

end RegexRel.SourceMatch.Trust.LeafResidualInline
