module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15PiecesCalcAdjoint
public import SymPlGH.Paper.Section15PiecesLiftClosures

/-!
# The form on columns of a signed reading at a cut

The empty word has one signed coordinate. An adjoint followed by a column
therefore gives a scalar on the cut. Reading both columns on the physical
unit multiplies the scalar by the squared norm of the cut vector.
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


private theorem chart_single_column {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (hc : Fintype.card I = 1) (z w : Matrix X I ℂ) :
    zᴴ * w = (star (stringColOf z) ⬝ᵥ stringColOf w) • (1 : Matrix I I ℂ) := by
  let : Unique I := Fintype.card_eq_one_iff_nonempty_unique.mp hc |>.some
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  simp [Matrix.mul_apply, stringColOf, dotProduct]

private theorem chart_column_dot {I X : Type} [Fintype I] [Fintype X]
    (u : I → ℂ) (z w : Matrix X I ℂ) (Q : Matrix I I ℂ)
    (hQ : Qᴴ * Q = Q) (c : ℂ) (h : zᴴ * w = c • Q) :
    star (z *ᵥ u) ⬝ᵥ (w *ᵥ u) = (star (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u)) * c := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQ, mul_comm]

private theorem chart_column_cut_dot {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (A : RegAlgebra Λ ℂ) (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (e : Λ → ℂ) :
    let v := (leftMulR A e ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ fun p => A.unit p.1
    star v ⬝ᵥ v = star e ⬝ᵥ e := by
  have hv : (leftMulR A e ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ (fun p => A.unit p.1) =
      fun p => e p.1 := by
    funext ⟨i,⟨⟩⟩
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
      using congrFun (StepsBimoduleMaps.leftMulR_mulVec_unit A hmu e) i
  dsimp only
  rw [hv]
  simp [dotProduct, Fintype.sum_prod_type]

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
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
local notation "Ke" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
local notation "UV" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ}

/-- The signed space of the empty word is one-dimensional. -/
theorem chart_signed_nil_card (ω : CutSignedCoords (Ke e)) : Fintype.card (ω.S []) = 1 := by
  have ht := ω.trace _ (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [])
  rw [ω.id, Matrix.trace_one, trace_cutLiftCalc_idm_nil] at ht
  have hc : (Fintype.card (ω.S []) : ℂ) = 1 :=
    mul_left_cancel₀ ω.cutTrace_ne (ht.symm.trans (mul_one _).symm)
  exact_mod_cast hc

/-- A pair of columns composed over the target gives the signed scalar times the cut identity. -/
theorem chart_signed_column_form (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (ω : CutSignedCoords (Ke e)) {U : List LO} {z w : Matrix (LL k U) (LL k []) ℂ}
    (hz : z ∈ (Ke e).maps [] U) (hw : w ∈ (Ke e).maps [] U) :
    zᴴ * w =
      (star (stringColOf (ω.ω [] U z)) ⬝ᵥ stringColOf (ω.ω [] U w)) • (Ke e).idm [] := by
  have hza := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R he.2.2 hz
  have hzw := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he.2.1 hw hza
  have hi := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e []
  refine sub_eq_zero.mp (ω.faithful _ (((Ke e).maps [] []).sub_mem hzw
    (((Ke e).maps [] []).smul_mem _ hi)) ?_)
  rw [map_sub, map_smul, ω.comp _ _ hw hza, ω.adj _ hz, ω.id,
    chart_single_column (chart_signed_nil_card M xfer roots conj keep positive d lxfer hpc hper R ω), sub_self]

set_option maxHeartbeats 500000 in
/-- Passing to the physical unit multiplies the signed form by the squared norm of the cut vector. -/
theorem chart_mapUnitVec_form (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (ω : CutSignedCoords (Ke e)) {U : List LO} {z w : Matrix (LL k U) (LL k []) ℂ}
    (hz : z ∈ (Ke e).maps [] U) (hw : w ∈ (Ke e).maps [] U) :
    star (UV z) ⬝ᵥ UV w = (star e ⬝ᵥ e) *
      (star (stringColOf (ω.ω [] U z)) ⬝ᵥ stringColOf (ω.ω [] U w)) := by
  have hQ : ((Ke e).idm [])ᴴ * (Ke e).idm [] = (Ke e).idm [] := by
    change (Lf [] e)ᴴ * Lf [] e = Lf [] e
    rw [wordLeft_conjTranspose, he.2.2, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he.2.1]
  have hzw := chart_signed_column_form M xfer roots conj keep positive d lxfer hpc hper R he ω hz hw
  have hd := chart_column_dot (I := LL k []) (X := LL k U) (fun p => (frobRegAlg R).unit p.1)
    z w ((Ke e).idm []) hQ _ hzw
  refine hd.trans ?_
  exact congrArg (fun c => c * (star (stringColOf (ω.ω [] U z)) ⬝ᵥ stringColOf (ω.ω [] U w)))
    (chart_column_cut_dot (frobRegAlg R) (frobRegAlg_mul_unit R) e)

end SymPlGH.Paper.Section15Steps
