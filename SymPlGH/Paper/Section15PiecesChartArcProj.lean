module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Defs
public import SymPlGH.Paper.Section15PiecesT3_1572InsTailCut
public import SymPlGH.Paper.Section15PiecesT2_1572DualTransparent

/-!
# The projection of a single doubled cup

The two nested cups give a column of squared norm `q²`. Its normalized
range projection commutes with the numbering actions on the two wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The outer and inner arcs give two independent indices. -/
theorem chart_arc_cup_norm (q : ℕ) :
    (doubledCup (q := q))ᴴ * doubledCup (q := q) =
      (q : ℂ) ^ 2 • (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ) := by
  ext ⟨⟩ ⟨⟩
  change (∑ t : Fin q × Fin q × Fin q × Fin q × Unit,
    star (if t.1 = t.2.2.2.1 ∧ t.2.1 = t.2.2.1 then (1 : ℂ) else 0) *
      (if t.1 = t.2.2.2.1 ∧ t.2.1 = t.2.2.1 then (1 : ℂ) else 0)) =
    (q : ℂ) ^ 2 * (1 : Matrix Unit Unit ℂ) () ()
  simp [Fintype.sum_prod_type, ite_and, apply_ite star, mul_ite, sq]

/-- The same identity beside a numbering. -/
theorem chart_arc_numbered_norm (q k : ℕ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q))ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q)) =
      (q : ℂ) ^ 2 • (1 : Matrix (Fin k × strType q (doubledWord 0)) (Fin k × strType q (doubledWord 0)) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, chart_arc_cup_norm, Matrix.kronecker_smul, Matrix.one_kronecker_one]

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cup" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q))

/-- Right linearity of the cup in numbered string coordinates. -/
theorem chart_arc_cup_right (z : Fin k → ℂ) :
    (@id (Matrix (Fin k × strType q (doubledWord 2)) (Fin k × strType q (doubledWord 0)) ℂ) Cup) * Nr 0 z =
      Nr 2 z * Cup := by
  have h := doubledCup_rightLin M xfer roots conj keep positive d lxfer hpc Wc R () () z
  rw [rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R,
    rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R] at h
  exact h

/-- The normalized range of a realisable doubled cup is a realisable projection
on the two-letter string. -/
theorem chart_arc_proj
    (ha : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (jointLegCarrier lxfer Wc (doubledWord 0)) (jointLegCarrier lxfer Wc (doubledWord 2))
      (KindCharts.legString (shoreKindCharts M) (doubledWord 0))
      (KindCharts.legString (shoreKindCharts M) (doubledWord 2)) Cup) :
    ∃ c : ℂ, c ≠ 0 ∧ StringRealisableProj M xfer roots conj keep positive d lxfer hpc hper R 2
      (c • (Cup * (Cup)ᴴ)) := by
  have hq : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne')
  refine ⟨_, inv_ne_zero hq, ?_, ?_, ?_, ?_⟩
  · exact liftNumberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R
      (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R ha
        (liftNumberingRealisable_adjoint M xfer roots conj keep positive d lxfer hpc hper R ha))
      (inv_ne_zero hq)
  · exact arcProj_mul_self (TI := [(), ()]) Cup hq (chart_arc_numbered_norm q k) (Matrix.mul_one _)
  · intro z
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  · intro z
    have h := congrArg Matrix.conjTranspose (chart_arc_cup_right M xfer roots conj keep positive d lxfer hpc R
      (rightStar (frobRegAlg R) z))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← numRightString_conjTranspose,
      ← numRightString_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at h
    have hra := chart_arc_cup_right M xfer roots conj keep positive d lxfer hpc R z
    simp only [id_eq] at h hra
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hra, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
