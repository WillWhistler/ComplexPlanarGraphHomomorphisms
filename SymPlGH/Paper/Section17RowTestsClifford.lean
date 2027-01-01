module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapWitness

/-!
# The row tests on Clifford summands (Lemma 17.24)

The data of the cap rule of a record of type Q (`CliffordRowTestsAt`): the compiled roles, the printed steps of the
prefix witness and the links at every input (`QCapLinks`), which put the tables of the tests in the scaled family: the
summed norms of the rows after the first guarded group, the trace kernels of the group steps, the kernel of the last
step and the record. Its witness (`CliffordRowTestsAt.witness`) is the cap rule of these steps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Evaluation.Odd.Overlap SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen Strand LabelProp SymPlGH.Geometry

namespace Ribbon

/-- **The row tests of a record of type Q** over a record field `L` and the alphabet `Fin D`, in a closed family
`family` with finitely many rays: the data of the cap rule of the record, with the links of the prefix witness at every
input, which put every table tested at a row in the scaled family. -/
structure CliffordRowTestsAt (L : PlanarCounting.Statement.ExactFieldPresentation) (D : ℕ) [NeZero D]
    (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
    (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite) : Type 1 where
  Tb : TypedRecordTables L
  N : ℕ
  W : Type
  ρ : CompiledRoles Tb N W
  hN : 0 < N
  M : ℕ
  [nM : NeZero M]
  roleCode : CompiledRole N W ≃ Fin M
  collect : List (LineLetter N) → Option (List W)
  hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ
  code : NonemptyConnectedPublicGraphInput → PlaneTreeCode
  hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G)
  groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M))
  hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode)
  sd : ℕ
  [nsd : NeZero sd]
  Λ : Type
  [fΛ : Fintype Λ]
  [dΛ : DecidableEq Λ]
  σ : L.K →+* L.K
  m : ℕ
  R : ℕ
  nA : ℕ
  nC : ℕ
  nJ : ℕ
  [nR : NeZero R]
  codeLetter : Fin m → Fin 4 → Fin m
  sdT : ℕ
  [nsdT : NeZero sdT]
  par : Fin sdT → ZMod 2
  Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K
  Bq : Type
  bq : BitEncoding Bq
  tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits)
  qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits)
  κ : L.K →+* ℂ
  F : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
    RefAtomL (withReaders Tb.signature) (1 + 2 * N) → List Λ → List Λ → List (Fin sd) → List (Fin sd) → L.K
  cmpT : NonemptyConnectedPublicGraphInput → ℕ → QTemplateL m R nA nC Bq
  testT : NonemptyConnectedPublicGraphInput → ℕ → QTemplateL m R nA nC Bq
  cmp0 : NonemptyConnectedPublicGraphInput → QTemplateL m R nA nC Bq
  cmpLast : NonemptyConnectedPublicGraphInput → QTemplateL m R nA nC Bq
  testLast : NonemptyConnectedPublicGraphInput → QTemplateL m R nA nC Bq
  record : ∀ G : NonemptyConnectedPublicGraphInput,
    (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → L.K
  stepsP : Program NonemptyConnectedPublicGraphInput (List (QCapStepL m R nA nC Bq)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (qCapStepLBits m R nA nC bq))
  hstepsP : ∀ G, stepsP.run G = qCapSteps ρ (compiledGroupsOf hN ρ.words collect (code G)) (cmpT G) (testT G)
    (cmp0 G) (cmpLast G) (testLast G)
  hκσ : ∀ x, κ (σ x) = star (κ x)
  hσ : ∀ x, σ (σ x) = x
  hJ : Nonempty Λ
  hF : ∀ G, ReadsRefs (F G)
  hguard : ∀ G, firstGuard (compiledGroupsOf hN ρ.words collect (code G)) <
    (compiledGroupsOf hN ρ.words collect (code G)).length
  /-- **The links of the prefix witness at every input**: the tables of the tests of every row lie in the scaled
  family. -/
  hlinks : ∀ G, QCapLinks ρ σ codeLetter par Tab bq tabP qBitL family (F G)
    (compiledGroupsOf hN ρ.words collect (code G)) (cmpT G) (testT G) (cmp0 G) (cmpLast G) (testLast G) (record G)

attribute [instance] CliffordRowTestsAt.nM CliffordRowTestsAt.nsd CliffordRowTestsAt.fΛ CliffordRowTestsAt.dΛ
  CliffordRowTestsAt.nR CliffordRowTestsAt.nsdT

/-- **The witness of the row tests of type Q**: the cap rule of the printed steps. -/
def CliffordRowTestsAt.witness {L : PlanarCounting.Statement.ExactFieldPresentation} {D : ℕ} [NeZero D]
    {family : ClosedRecordFamily (L.toMatrixValuePresentation D)}
    {hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite}
    (X : CliffordRowTestsAt L D family hfin) :
    Program NonemptyConnectedPublicGraphInput (RecordFrameCode D) nonemptyConnectedPublicGraphBits
      (recordFrameCodeBits D) :=
  let Wd := qCapWitnessData X.ρ X.hN X.roleCode X.collect X.hcollect X.code X.hcode X.groupsP X.hgroups X.σ
    X.codeLetter X.par X.Tab X.bq X.tabP X.qBitL family hfin X.κ X.F X.cmpT X.testT X.cmp0 X.cmpLast X.testLast
    X.record X.stepsP X.hstepsP X.hκσ X.hσ X.hJ X.hF X.hguard X.hlinks
  SymPlGH.Evaluation.Summation.capWitness Wd.ebits Wd.same Wd.keep Wd.r Wd.positive Wd.fallback Wd.operation
    nonemptyConnectedPublicGraphBits Wd.start Wd.steps

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
