module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsCross
public import SymPlGH.Paper.Section15PiecesLiftCrossWords
public import SymPlGH.Paper.Section15PiecesLiftGenerators

/-!
# Crossing the two middle factors in multiplication of a word

For a bundle followed by a word, the product interchanges the first copy
of the word with the second copy of the bundle. The resulting map is a
map of the lifts before cutting by a central projection.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WT" => wordTensor M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => wordCrossB M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WAs" => wordAssoc M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "PC" => wordCross M xfer roots conj keep positive d hpc

/-- Cross the two middle factors of the product of two copies of a word beginning with B. -/
def chartMulShuffle (B : LO) (W : List LO) :
    Matrix (WL ([B,B] ++ (W ++ W))) (WL ((B :: W) ++ (B :: W))) ℂ :=
  wordTensor M xfer roots conj keep positive d hpc (U₁ := [B]) (U₁' := [B]) (U₂ := W ++ ([B] ++ W)) (U₂' := ([B] ++ W) ++ W)
    (1 : Matrix (WL [B]) (WL [B]) ℂ)
    ((WT (WC W [B]) (1 : Matrix (WL W) (WL W) ℂ)).submatrix id (WAs W [B] W).symm)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sh" => chartMulShuffle M xfer roots conj keep positive d hpc

theorem chartMulShuffle_apply (B : LO) (W : List LO) (l m a b : B.L) (z t w u : WL W) :
    Sh B W (l,m,(WA W W).symm (z,t)) (a,(WA W ([B] ++ W)).symm (w,(b,u))) =
      (if l = a then 1 else 0) * (PC W [B] ((m,()),z) (w,(b,())) * (if t = u then 1 else 0)) := by
  have hap : WA ([B] ++ W) W (m,(WA W W).symm (z,t)) = ((m,z),t) := by
    change ((m, (WA W W ((WA W W).symm (z,t))).1), (WA W W ((WA W W).symm (z,t))).2) = _
    rw [Equiv.apply_symm_apply]
  have hl : ((l,()) : WL [B]) = (a,()) ↔ l = a := by
    change ((l,()) : B.L × Unit) = (a,()) ↔ l = a
    simp
  simp only [chartMulShuffle, wordTensor, wordCrossB, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    id, hap, wordAppend_cons_apply, wordAppend_nil_apply, wordAppend_wordAssoc_symm, Equiv.apply_symm_apply,
    Matrix.one_apply, hl]
  rfl

/-- Entries of the product obtained by applying two maps after the middle crossing. -/
theorem chart_mul_shuffle_entry (B : LO) (W : List LO)
    (A : Matrix (WL [B]) (WL [B,B]) ℂ) (T : Matrix (WL W) (WL (W ++ W)) ℂ)
    (j a b : B.L) (v w u : WL W) :
    (WT A T * Sh B W) (j,v) (a,(WA W ([B] ++ W)).symm (w,(b,u))) =
      ∑ z : WL W, ∑ m : B.L, PC W [B] ((m,()),z) (w,(b,())) * A (j,()) (a,m,()) *
        T v ((WA W W).symm (z,u)) := by
  rw [Matrix.mul_apply]
  change (∑ x : WL (B :: B :: (W ++ W)), WT A T (j,v) x *
    Sh B W x (a,(WA W ([B] ++ W)).symm (w,(b,u)))) = _
  simp only [sum_wordL_cons]
  conv_lhs =>
    enter [2, l, 2, m]
    rw [← Equiv.sum_comp (WA W W).symm, Fintype.sum_prod_type]
    enter [2, z, 2, t]
    rw [chartMulShuffle_apply M xfer roots conj keep positive d hpc B W l m a b z t w u]
    change (A (j,()) (l,m,()) * T v ((WA W W).symm (z,t))) *
      ((if l = a then 1 else 0) * (PC W [B] ((m,()),z) (w,(b,())) * (if t = u then 1 else 0)))
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)
local notation "IK" => (1 : Matrix (Fin k) (Fin k) ℂ)
local notation "IW" => IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R

theorem chart_mul_lift_id (W : List LO) :
    IW (IK ⊗ₖ (1 : Matrix (WL W) (WL W) ℂ)) := by
  rw [Matrix.one_kronecker_one]
  exact isWordLiftMap_one M xfer roots conj keep positive d lxfer hpc hper R W

private theorem chart_mul_lift_cast {U U' V : List LO} (h : U' = U) (X : Matrix (WL V) (WL U) ℂ)
    (hX : IW (IK ⊗ₖ X)) :
    IW (IK ⊗ₖ X.submatrix id (Equiv.cast (congrArg WL h))) := by
  subst U'
  exact hX

/-- The middle crossing is a map of the lifts. -/
theorem chart_mul_shuffle_lift (B : LO) (W : List LO) : IW (IK ⊗ₖ Sh B W) := by
  have hc : IW (IK ⊗ₖ WC W [B]) := by
    have h : liftWordCross M xfer roots conj keep positive d hpc (k := k) W [B] = IK ⊗ₖ WC W [B] := by
      ext ⟨i, a⟩ ⟨j, b⟩
      rfl
    rw [← h]
    exact isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R W [B]
  have hT := isWordLiftMap_one_kron_wordTensor M xfer roots conj keep positive d lxfer hpc hper R hc
    (chart_mul_lift_id M xfer roots conj keep positive d lxfer hpc hper R W)
  have he : ((WAs W [B] W).symm : WL (W ++ ([B] ++ W)) → _) =
      (Equiv.cast (congrArg WL (List.append_assoc W [B] W).symm) : WL (W ++ ([B] ++ W)) → _) := by
    funext i
    exact SignedCoordsAt.wordAssoc_symm_eq_cast M xfer roots conj keep positive d hpc W [B] W i
  unfold chartMulShuffle
  rw [he]
  exact isWordLiftMap_one_kron_wordTensor M xfer roots conj keep positive d lxfer hpc hper R
    (chart_mul_lift_id M xfer roots conj keep positive d lxfer hpc hper R [B])
    (chart_mul_lift_cast M xfer roots conj keep positive d lxfer hpc hper R
      (List.append_assoc W [B] W).symm _ hT)

end SymPlGH.Paper.Section15Steps
