module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15Lemma1572ClauseOne

/-!
# Lemma 15.76 ((T3) insertion): the projection reached after a closed string

* `minimalRealisable_eq_of_cut`: two minimal realisable central projections above a common nonzero cut coincide;
* `stringRuns_end_minimal`: the projection reached at the end of a string running from a minimal realisable `k₀` is
  minimal realisable;
* `mul_proj_eq_of_gram`: a map with a scalar Gram on a projection is fixed by it.

Paper: Lemma 15.76, the proof; Lemma 15.72(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)


variable (hper : 2 < period)

/-- **Two minimal realisable central projections above a common nonzero cut coincide** (Lemma 15.72(iii)): for a
nonzero `e` with `e k₁ = e` and `e k₂ = e`, the realisable central projection `k₁ k₂` lies below both and is not zero,
so it is each of them. -/
theorem minimalRealisable_eq_of_cut
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) {k₁ k₂ e : Fin k → ℂ}
    (h₁ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₁)
    (h₂ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₂)
    (he₁ : regAlgProd (frobRegAlg R) e k₁ = e) (he₂ : regAlgProd (frobRegAlg R) e k₂ = e) (he : e ≠ 0) :
    k₁ = k₂ := by
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  set A := frobRegAlg R
  set z := regAlgProd A k₁ k₂ with hz
  have hzR := realisableCentralProj_mul M xfer roots conj keep positive d lxfer hpc hper R h₁.1 h₂.1
  have hc₁ := h₁.1.1
  have hc₂ := h₂.1.1
  have hi₁ := h₁.1.2.1
  have hi₂ := h₂.1.2.1
  have hz0 : z ≠ 0 := by
    intro h0
    apply he
    rw [← he₂, ← he₁, regAlgProd_assoc' hA hmu, ← hz, h0, regAlgProd_zero_right]
  have hz₁ : regAlgProd A z k₁ = z := by
    rw [hz, ← regAlgProd_comm_of_central hc₁, ← regAlgProd_assoc' hA hmu, hi₁]
  have hz₂ : regAlgProd A z k₂ = z := by
    rw [hz, regAlgProd_assoc' hA hmu, hi₂]
  rcases h₁.2.2 z hzR hz₁ with h | h
  · exact absurd h hz0
  rcases h₂.2.2 z hzR hz₂ with h' | h'
  · exact absurd h' hz0
  rw [← h, ← h']

/-- **The projection reached at the end of a string running from a minimal realisable `k₀`** is minimal realisable. -/
theorem stringRuns_end_minimal {Z O : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup O]
    (S : CutAlgebra Z O) (MinR : Z → Prop) :
    ∀ (k₀ : Z) (L : List (O × Z)), MinR k₀ → S.StringRuns MinR k₀ L → MinR (CutAlgebra.stringEnd k₀ L)
  | _, [], h, _ => h
  | _, (_, k₁) :: L, _, ⟨_, _, h₃, h₄⟩ => stringRuns_end_minimal S MinR k₁ L h₃ h₄

/-- **A map with a scalar Gram on a projection is fixed by it**: for `Aᴴ A = ϰ P`, `P` a self-adjoint idempotent,
`A P = A`. -/
theorem mul_proj_eq_of_gram {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ)
    (P : Matrix n n ℂ) (hPh : Pᴴ = P) (hPi : P * P = P) (κ : ℂ) (h : Aᴴ * A = κ • P) : A * P = A := by
  have hD : (A - A * P)ᴴ * (A - A * P) = 0 := by
    have e1 : A - A * P = A * (1 - P) := by rw [Matrix.mul_sub, Matrix.mul_one]
    have e2 : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPi, sub_self]
    rw [e1, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, h, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, ← Matrix.mul_assoc, e2,
      Matrix.zero_mul, smul_zero]
  have := Matrix.conjTranspose_mul_self_eq_zero.mp hD
  exact (sub_eq_zero.mp this).symm

end SymPlGH.Paper.Section15Steps
