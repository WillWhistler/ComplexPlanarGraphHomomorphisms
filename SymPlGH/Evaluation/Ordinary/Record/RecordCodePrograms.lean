module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerBlocks
public import SymPlGH.Geometry.PlaneTreeOneProgram

/-!
# The group codes and the scalar of an input, printed from its plane tree code

See Lemma 17.26 and Theorem 17.23.

A program printing the plane tree code of every nonempty connected input
(`nonempty_planeTreeProgramOn_public`, from a contour program of planar maps) is composed with the
group printer and the scalar program of the compiled expression with the blocks of trivial charge
(`blockGroupsOfProgram`, `blockScalarProgram`), which read the walk and the cap order of the code.
This gives the inputs `groupsP` with `hgroups` and `scalarP` with `hscalar` of the ordinary record
parts, at the plane tree code `recordTreeCode C` of the input, which is correct for the one-sorted far
ends and legs (`recordTreeCode_correct`, the hypothesis `hcode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Geometry Strand PlanarCounting.Statement SymPlGH.GHStatement

/-- The walk and the cap order of a plane tree code. -/
def codeTailProgram : Program PlaneTreeCode (List WalkStep × List ℕ) planeTreeCodeBits walkCapsBits :=
  projectSecond (prodBitEncoding boolBitEncoding natBitEncoding) walkCapsBits

/-- The tail program returns the tail of a plane tree code. -/
theorem codeTailProgram_run (code : PlaneTreeCode) : codeTailProgram.run code = code.2 := rfl

section Input

variable {X : Type} {enc : BitEncoding X} {far : X → ℕ → VertexCode → Option VertexCode}
  {verts : X → List VertexCode} {edgeCount : X → ℕ} {legsOf : X → ℕ → List (ℕ × VertexCode)}
  (Pt : PlaneTreeProgramOn enc far verts edgeCount legsOf)
  {N : ℕ} {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (charge : LineLetter N → G)
  (gBits : BitEncoding G) (hN : 0 < N) {M : ℕ} (roleCode : CompiledRole N (LineBlock charge) ≃ Fin M)

/-- **The group codes of an input** (Lemmas 17.26 and 17.9): the group codes of the
compiled expression of the plane tree code printed for the input. -/
def inputGroupsProgram : Program X (List (GroupCode M)) enc (codesBits M) :=
  (blockGroupsOfProgram charge gBits hN roleCode).comp (codeTailProgram.comp Pt.program)

/-- The input groups program computes the compiled groups of the input. -/
theorem inputGroupsProgram_run (x : X) :
    (inputGroupsProgram Pt charge gBits hN roleCode).run x =
      (compiledGroupsOf hN Subtype.val (collectBlocks charge) (Pt.program.run x)).map
        (encodeGroup roleCode) := by
  simp only [inputGroupsProgram, Program.comp_run, codeTailProgram_run]
  exact blockGroupsOfProgram_run charge gBits hN roleCode (Pt.program.run x)

/-- The group codes of an input for compiled roles whose collected words are the blocks. -/
theorem inputGroupsProgram_run_roles {L : ExactFieldPresentation} {Tb : TypedRecordTables L}
    (ρ : CompiledRoles Tb N (LineBlock charge)) (hw : ρ.words = Subtype.val) (x : X) :
    (inputGroupsProgram Pt charge gBits hN roleCode).run x =
      (compiledGroupsOf hN ρ.words (collectBlocks charge) (Pt.program.run x)).map
        (encodeGroup roleCode) := by
  rw [hw]
  exact inputGroupsProgram_run Pt charge gBits hN roleCode x

/-- **The scalar of an input** (for Lemma 17.27): the scalar of the compiled expression of the
plane tree code printed for the input. -/
def inputScalarProgram {L : ExactFieldPresentation} (s single : L.K) (κ : LineLetter N → L.K) :
    Program X L.K enc L.toValueCodecPresentation.bitEncoding :=
  (blockScalarProgram charge gBits hN s single κ).comp (codeTailProgram.comp Pt.program)

/-- The input scalar program computes the compiled scalar of the input. -/
theorem inputScalarProgram_run {L : ExactFieldPresentation} (s single : L.K) (κ : LineLetter N → L.K)
    (x : X) :
    (inputScalarProgram Pt charge gBits hN s single κ).run x =
      compiledScalar hN (collectBlocks charge) s single κ (Pt.program.run x) := by
  exact blockScalarProgram_run charge gBits hN s single κ (Pt.program.run x)

end Input

section Public

variable (C : MapContourProgram)

/-- The plane tree program of nonempty connected public inputs from a contour program. -/
def recordTreeProgram : PlaneTreeProgramOn nonemptyConnectedPublicGraphBits
    (fun G => farOne G.val.val.val.edges)
    (fun G => (List.range G.val.val.val.vertices).map fun i => (false, i))
    (fun G => G.val.val.val.edges.length) (fun G => legsOne G.val.val.val.edges) :=
  Classical.choice (nonempty_planeTreeProgramOn_public C)

/-- **The plane tree code of an input** (Lemma 17.26). -/
def recordTreeCode (G : NonemptyConnectedPublicGraphInput) : PlaneTreeCode := (recordTreeProgram C).program.run G

/-- The plane tree code of an input is correct for its one-sorted far ends and legs. -/
theorem recordTreeCode_correct (G : NonemptyConnectedPublicGraphInput) :
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (recordTreeCode C G) :=
  (recordTreeProgram C).correct G

variable {N : ℕ} {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (charge : LineLetter N → G)
  (gBits : BitEncoding G) (hN : 0 < N) {M : ℕ} (roleCode : CompiledRole N (LineBlock charge) ≃ Fin M)

/-- **The group codes of a public input** at its plane tree code: the input `groupsP` of the
ordinary record parts. -/
def publicGroupsProgram : Program NonemptyConnectedPublicGraphInput (List (GroupCode M))
    nonemptyConnectedPublicGraphBits (listBitEncoding (groupCodeBits M)) :=
  inputGroupsProgram (recordTreeProgram C) charge gBits hN roleCode

/-- The hypothesis `hgroups` of the ordinary record parts at the code `recordTreeCode C`. -/
theorem publicGroupsProgram_run {L : ExactFieldPresentation} {Tb : TypedRecordTables L}
    (ρ : CompiledRoles Tb N (LineBlock charge)) (hw : ρ.words = Subtype.val)
    (G' : NonemptyConnectedPublicGraphInput) :
    (publicGroupsProgram C charge gBits hN roleCode).run G' =
      (compiledGroupsOf hN ρ.words (collectBlocks charge) (recordTreeCode C G')).map (encodeGroup roleCode) :=
  inputGroupsProgram_run_roles (recordTreeProgram C) charge gBits hN roleCode ρ hw G'

/-- **The scalar of a public input** at its plane tree code: the input `scalarP` of the ordinary
record parts. -/
def publicScalarProgram {L : ExactFieldPresentation} (s single : L.K) (κ : LineLetter N → L.K) :
    Program NonemptyConnectedPublicGraphInput L.K nonemptyConnectedPublicGraphBits
      L.toValueCodecPresentation.bitEncoding :=
  inputScalarProgram (recordTreeProgram C) charge gBits hN s single κ

/-- The hypothesis `hscalar` of the ordinary record parts at the code `recordTreeCode C`, with
`scalar := compiledScalar hN (collectBlocks charge) s single κ ∘ recordTreeCode C`. -/
theorem publicScalarProgram_run {L : ExactFieldPresentation} (s single : L.K) (κ : LineLetter N → L.K)
    (G' : NonemptyConnectedPublicGraphInput) :
    (publicScalarProgram C charge gBits hN s single κ).run G' =
      compiledScalar hN (collectBlocks charge) s single κ (recordTreeCode C G') :=
  inputScalarProgram_run (recordTreeProgram C) charge gBits hN s single κ G'

end Public

end SymPlGH.Evaluation.Ordinary.TypedRecord
