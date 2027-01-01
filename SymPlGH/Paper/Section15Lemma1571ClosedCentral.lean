module

public import SymPlGH.Paper.Section15Lemma1571ClosedScalar
public import SymPlGH.Paper.Section15Lemma1571Printed
public import SymPlGH.Paper.Section15NumberingPartialTrace
public import SymPlGH.Paper.Section15CutsActionsAlike

/-! # Realisable central projections as closed diagrams of lifts -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps
open SignedCoordsAt

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "IW" => IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
local notation "A" => frobRegAlg R


local notation "CLS" => ClosedLiftDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc hper R
local notation "WL" => wordL M xfer roots conj keep positive d hpc
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

/-- The empty carrier adds a literal wire to the witness on the full lists. -/
theorem wordRealisable_nil_of_numberingRealisable (T : Matrix (Fin k) (Fin k) ℂ)
    (hT : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R T) :
    WordRealisable M xfer roots conj keep positive d lxfer hpc hper R (U := []) (U' := [])
      (T ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) := by
  obtain ⟨F,hp,hFT,hreal,hl,hr⟩ := hT
  obtain ⟨c,hc,hrF⟩ := (fullListRealisable_iff_frameWC M xfer roots conj keep positive d lxfer hpc hper
    (Cs := Cs) F).mp hreal
  right
  refine ⟨F ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ), ?_, ?_, ⟨c,hc,?_⟩, fun a => ?_, fun z => ?_⟩
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hp]
  · simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hFT, Matrix.mul_one]
  · rw [← Matrix.smul_kronecker]
    exact hrF.tensor (wordWC_wire M xfer roots conj keep positive d hpc [])
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hl]
  · have he : listRightThrough M xfer roots conj keep positive d lxfer hpc (Cs := Cs) (wc []) z =
        rightMulM Cs.fullMul z ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ) :=
      frameRight_literal Cs (wc []) (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc) z
    rw [he, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hr]

/-- A realisable central multiplication agreeing across all words is a map of lifts. -/
theorem wordLeft_nil_isWordLiftMap_of_numbering (O : OuterOpening (shoreFamily M)) {z : Fin k → ℂ}
    (hz : InNumberedC M xfer roots conj keep positive d lxfer Wc R O z)
    (h : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR A z)) :
    IW (Lf [] z) := by
  have ha := wordRight_eq_wordLeft_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hz
  refine ⟨wordRealisable_nil_of_numberingRealisable M xfer roots conj keep positive d lxfer hpc hper R _ h,
    ?_, wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R [] z, ?_⟩
  · intro w
    rw [← ha []]
    exact (wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R [] w z).symm
  · intro Z
    rw [liftWordCross_nil_left, Matrix.one_mul, Matrix.mul_one,
      ← wordLeft_append M xfer roots conj keep positive d lxfer hpc R [] [Z] z,
      ← ha [], ← wordRight_append M xfer roots conj keep positive d lxfer hpc R [Z] [] z]
    exact (ha [Z]).symm

/-- Scalarity on the printed closed diagrams applies to every realisable central projection. -/
theorem scalar_of_realisableCentralProj_of_printed_closed (O : OuterOpening (shoreFamily M)) {e z : Fin k → ℂ}
    (hdiag : CLS e) (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z) :
    ∃ c : ℂ, regAlgProd A e z = c • e :=
  hdiag z hz.1 (Submodule.subset_span
    (wordLeft_nil_isWordLiftMap_of_numbering M xfer roots conj keep positive d lxfer hpc hper R O
      (realisableCentralProj_inNumberedC M xfer roots conj keep positive d lxfer hpc hper R O hz) hz.2.2.2))

/-- The entire left endpoint acts as the identity on a nonzero cut of the piece. -/
theorem le_leftEndProj_of_printed_closed (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (_hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hdiag : CLS e)
    (hne : leftCut M xfer roots conj keep positive d lxfer hpc R e
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ≠ 0) :
    regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set s := leftEndProj M xfer roots conj keep positive d lxfer hpc R G
  have hspec := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R G
  obtain ⟨c, hcs⟩ := scalar_of_realisableCentralProj_of_printed_closed M xfer roots conj keep positive d lxfer
    hpc hper R O hdiag (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hA := frobRegAlg_assoc R
  have hes : leftMulR (frobRegAlg R) e * leftMulR (frobRegAlg R) s = c • leftMulR (frobRegAlg R) e := by
    rw [← leftMulR_regAlgProd _ hA, hcs, leftMulR_smul']
  -- the cut by `e` factors through the cut by `s`
  have hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e G =
      c • leftCut M xfer roots conj keep positive d lxfer hpc R e G := by
    have hG : leftCut M xfer roots conj keep positive d lxfer hpc R s G = G := hspec.2.1
    conv_lhs => rw [← hG]
    unfold leftCut numLeft
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hes, Matrix.smul_kronecker,
      Matrix.smul_mul]
  have hc1 : c = 1 := by
    by_contra h1
    apply hne
    have h2 : (1 - c) • leftCut M xfer roots conj keep positive d lxfer hpc R e G = 0 := by
      rw [sub_smul, one_smul, ← hcut, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm h1))
  rw [hcs, hc1, one_smul]

/-- The unrestricted two-letter test asks for scalarity of every element of the numbered centre. -/
theorem closedDiagramsScalarOn_iff_numbered (O : OuterOpening (shoreFamily M)) (e : Fin k → ℂ) :
    ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e ↔
      ∀ z, InNumberedC M xfer roots conj keep positive d lxfer Wc R O z → ∃ c : ℂ, regAlgProd A e z = c • e := by
  constructor
  · intro h z hz
    exact scalar_of_inNumberedC_of_closedDiagrams M xfer roots conj keep positive d lxfer hpc R O h hz
  · intro h T hl hr hp
    exact h _ (closedDiagram_inNumberedC M xfer roots conj keep positive d lxfer Wc R O T hl hr hp).2

end SymPlGH.Paper.Section15Steps
