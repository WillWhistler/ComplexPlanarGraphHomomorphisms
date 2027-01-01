module

public import SymPlGH.Decision.Compile.Bal.ChartTensor
public import SymPlGH.Evaluation.Frames.FrameDecode

/-!
# The encoders of the frame at the unit are monoidal

Section 43 (for free images `J_W = η' ⊗ 1_W` in merged coordinates: the merge first passes the inner reference
and multiplies the two reference factors, which on two inserted units is the unit law, and the merge is
unitary on the balanced range) and Theorem 43.4.

The multiplication map of two openings carries two encodings at a vector `u` of the reference with `u · k = k`
to the encoding of the product (`Record.jt_mul_refEnc`); at the whole realized frame the comparison of the
openings is this multiplication map and absorbs the balancing projection, so on balanced classes the tensorator
of the realization of the frame category carries the product of the encoders `η ⊗ 1` of two words to the
encoder of their product (`frameEncoder_tensor`). With the monoidal charts of the corner
(`towerWordEnc_succ_succ`) the encoders of the words `L^n` in a range `L` of the corner are monoidal. The
coordinates of the unit of the frame are the unit of the realized frame (`frameUnitCol_eq`), and the encoder of
the empty word is the realized unit at the unit of the reference (`frameEncoder_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The encoding at a vector of the reference**: `y ↦ u ⊗ y`. -/
def refEnc (u : Λ → 𝕜) (Y : Type) [DecidableEq Y] : Matrix (Λ × Y) Y 𝕜 :=
  Matrix.of fun p y => u p.1 * if p.2 = y then 1 else 0

/-- The right action is linear in the multiplier. -/
theorem sum_smul_passRightAct_single (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (u : Λ → 𝕜) :
    ∑ t, u t • passRightAct A P (Pi.single t 1) = passRightAct A P u := by
  have hR : ∑ t, u t • rightMulR A (Pi.single t 1) = rightMulR A u := by
    ext i a
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rightMulR, Matrix.of_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  unfold passRightAct
  rw [← hR, kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The multiplication map on two encodings at a right unit is the encoding of the product**: with
`u · k = k` for all `k`, `(u ⊗ y) · u ⊗ y' = u ⊗ y ⊗ y'`. -/
theorem jt_mul_refEnc (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (u : Λ → 𝕜) (hR : rightMulR A u = 1) :
    jt A P Y' * (refEnc u Y ⊗ₖ refEnc u Y') = refEnc u (Y × Y') := by
  have hP : passRightAct A P u = 1 := by
    rw [passRightAct, hR, one_kronecker_one, Matrix.mul_one, P.cinv_c]
  ext ⟨i, w, w'⟩ ⟨y₀, y₀'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, jt, refEnc, kroneckerMap_apply, Matrix.of_apply]
  have inner : ∀ (p : Λ) (x : Y) (t : Λ), ∑ x' : Y', passRightAct A P (Pi.single t 1) (i, w) (p, x) *
      (if w' = x' then 1 else 0) * ((u p * if x = y₀ then 1 else 0) * (u t * if x' = y₀' then 1 else 0)) =
      passRightAct A P (Pi.single t 1) (i, w) (p, x) * (u p * if x = y₀ then 1 else 0) * u t *
        (if w' = y₀' then 1 else 0) := by
    intro p x t
    rw [Finset.sum_eq_single w']
    · simp only [ite_true, mul_one]; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [inner]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm]
  have h1 : ∀ (p : Λ) (t : Λ), ∑ x : Y, passRightAct A P (Pi.single t 1) (i, w) (p, x) *
      (u p * if x = y₀ then 1 else 0) * u t * (if w' = y₀' then 1 else 0) =
      u t * passRightAct A P (Pi.single t 1) (i, w) (p, y₀) * u p * (if w' = y₀' then 1 else 0) := by
    intro p t
    rw [Finset.sum_eq_single y₀]
    · simp only [ite_true, mul_one]; ring
    · intro b _ hb; simp [hb]
    · simp
  simp only [h1]
  have h2 : ∀ p : Λ, ∑ t : Λ, u t * passRightAct A P (Pi.single t 1) (i, w) (p, y₀) * u p *
      (if w' = y₀' then 1 else 0) =
      passRightAct A P u (i, w) (p, y₀) * u p * (if w' = y₀' then 1 else 0) := by
    intro p
    rw [← sum_smul_passRightAct_single A P u, Matrix.sum_apply, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by simp only [Matrix.smul_apply, smul_eq_mul]
  simp only [h2, hP, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · by_cases hw : w = y₀
    · subst hw
      by_cases hw' : w' = y₀'
      · subst hw'; simp
      · simp [hw']
    · simp [hw]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section Unit

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

/-- The right unit law of a special dagger Frobenius reference in coordinates. -/
theorem frobenius_mul_unit (laws : SpecialDaggerFrobeniusMatrix m η 1) (i a : X) :
    ∑ b, m i (a, b) * η b () = if i = a then 1 else 0 := by
  have h := congrFun (congrFun laws.rightUnit i) a
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h
  rw [← h]
  symm
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [insertRightUnit, kroneckerMap_apply, Matrix.one_apply]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [insertRightUnit, kroneckerMap_apply, Matrix.one_apply, hx]
  · simp

/-- **Right multiplication by the unit is the identity.** -/
theorem rightMulR_refRegAlgebra_unit (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    Record.rightMulR (refRegAlgebra laws) (fun i => η i ()) = 1 := by
  ext i a
  simp only [Record.rightMulR, Matrix.of_apply, Matrix.one_apply]
  exact frobenius_mul_unit laws i a

end Unit

section Corner

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

/-- A matrix absorbing a projection absorbs its coordinates. -/
theorem mul_mul_adj_of {a b c : Type*} [Fintype b] [Fintype c] (T : Matrix a b ℂ) (E : Matrix b c ℂ)
    (Pi : Matrix b b ℂ) (hE : E ⬝ Eᴴ = Pi) (hT : T ⬝ Pi = T) : T ⬝ E ⬝ Eᴴ = T := by
  rw [Matrix.mul_assoc, hE, hT]

namespace OpenedCarrierData

variable (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- **The comparison absorbs the balancing projection.** -/
theorem tensorMap_mul_balancing :
    (tensorMap D₁ D₂ : Matrix (Fin r × (D₁.Y × D₂.Y)) (D₁.letter.bim.ι × D₂.letter.bim.ι) ℂ) ⬝
        D₁.letter.bim.balancing D₂.letter.bim (cornerRefFrobenius hV).toSeparability =
      tensorMap D₁ D₂ :=
  RefBimodule.mul_balancing_of_balanced D₁.letter.bim D₂.letter.bim _ (tensorMap D₁ D₂) fun a => by
    rw [letter_right, letter_left, unop_op]
    exact tensorMap_balanced D₁ D₂ (Supported.pre a).2

/-- On balanced classes the tensorator of the openings is the comparison. -/
theorem mat_tensorIso_hom_mul_Eadj (c₃ hc passMul pass) :
    BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom ⬝ (BimCat.bc D₁.letter D₂.letter).Eᴴ =
      tensorMap D₁ D₂ := by
  exact mul_mul_adj_of _ _ _ (BimCat.bc D₁.letter D₂.letter).range (tensorMap_mul_balancing D₁ D₂)

end OpenedCarrierData

end Corner

section Whole

variable {r : ℕ} {m : Matrix (Fin r) (Fin r × Fin r) ℂ} {η : Matrix (Fin r) Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) (1 : Matrix (Fin r) (Fin r) ℂ)}
  {hp : (1 : Matrix (Fin r) (Fin r) ℂ) * (1 : Matrix (Fin r) (Fin r) ℂ)ᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- **At the whole reference the comparison carries two encodings at the unit to the encoding of the
product**: `(η ⊗ y) · η ⊗ y' = η ⊗ y ⊗ y'` (Theorem 43.9). -/
theorem tensorMap_mul_refEnc :
    tensorMap D₁ D₂ * (Record.refEnc (fun i => η i ()) D₁.Y ⊗ₖ Record.refEnc (fun i => η i ()) D₂.Y) =
      Record.refEnc (fun i => η i ()) (D₁.Y × D₂.Y) := by
  unfold tensorMap
  rw [W_whole, W_whole, one_kronecker_one, Matrix.mul_one, conjTranspose_one, one_kronecker_one, Matrix.one_mul]
  exact Record.jt_mul_refEnc _ _ _ (rightMulR_refRegAlgebra_unit laws)

end OpenedCarrierData

end Whole

section UnitColumns

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The unit columns of a vector read at the unit of the reference give the vector.** -/
theorem unitColumns_mul_refOne (M : RefBimodule K) (ε : Matrix M.ι Unit ℂ) :
    unitColumns F M ε * refOne F = ε := by
  have h1 : ∑ j, F.τ (F.b j) • F.b j = 1 := by
    have e := F.expand 1
    simp only [mul_one] at e
    exact e
  ext q u
  cases u
  have e : (unitColumns F M ε * refOne F) q () = (M.left (∑ j, F.τ (F.b j) • F.b j) * ε) q () := by
    rw [Matrix.mul_apply, map_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [unitColumns, refOne, Matrix.of_apply]
    rw [map_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [e, h1, map_one, Matrix.one_mul]

end UnitColumns

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Frames.FrameCat

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger OrderedCoordinateMatrix
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

variable {U : FrameCat.Input}

/-- **The coordinates of the unit of the frame are the unit of the realized frame.** -/
theorem frameUnitCol_eq : frameUnitCol U = U.B.frameUnitCo U.D U.m := by
  simp only [frameUnitCol, FrameCat.Input.iota, CodeOpeningCoordinates.CopyCoordinates.frameIota,
    CodeOpeningCoordinates.CopyCoordinates.frameUnitCo, CodeOpeningCoordinates.CopyCoordinates.frameUnitC,
    CodeOpeningCoordinates.CopyCoordinates.physCopy, CodeOpeningCoordinates.frameUnitMat, conjTranspose_mul,
    CodeOpeningCoordinates.CopyCoordinates.iotaWord, Matrix.mul_one, Matrix.mul_assoc]

/-- The encoding at a vector of the reference, in the coordinates `Λ × (Unit × Y)`. -/
theorem kron_mul_ofEquiv_uniqueProd {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    (v : Matrix Λ Unit ℂ) :
    (v ⊗ₖ (1 : Matrix Y Y ℂ)) * (ofEquiv (Equiv.uniqueProd Y Unit))ᴴ = Odd.Record.refEnc (fun i => v i ()) Y := by
  ext ⟨i, y⟩ y₀
  simp only [Matrix.mul_apply, conjTranspose_apply, ofEquiv_apply, kroneckerMap_apply, Odd.Record.refEnc,
    Matrix.of_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply]
  by_cases h : y = y₀
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The encoder at the unit of the frame is the encoding at the unit.** -/
theorem frameEncoder_eq (X : FrameCat U) :
    frameEncoder X = Odd.Record.refEnc (fun i => frameUnitCol U i ()) (Word.Index U.F₁.dim (word X)) :=
  kron_mul_ofEquiv_uniqueProd (frameUnitCol U)

/-- **The encoders at the unit of the frame are monoidal**: on balanced classes the tensorator of the
realization of the frame category carries the product of the encoders of two words to the encoder of
their product (Theorem 43.9). -/
theorem frameEncoder_tensor (X Y : FrameCat U) :
    mat ((realization U).μ X Y).hom ⬝ (bc ((realization U).obj X) ((realization U).obj Y)).Eᴴ ⬝
        (frameEncoder X ⊗ₖ frameEncoder Y) = frameEncoder (X ⊗ Y) := by
  rw [frameEncoder_eq, frameEncoder_eq, frameEncoder_eq, frameUnitCol_eq]
  exact (congrArg (· ⬝ _) (OpenedCarrierData.mat_tensorIso_hom_mul_Eadj
    (U.B.frameCarrier U.D U.m (word X) U.hD) (U.B.frameCarrier U.D U.m (word Y) U.hD) _ _ _ _)).trans
    (OpenedCarrierData.tensorMap_mul_refEnc _ _)

/-- **The encoder of the empty word is the realized unit at the unit of the reference.** -/
theorem frameEncoder_unit :
    mat ((realization U).ε.hom) ⬝ refOne (refFrobenius U) =
      (frameEncoder (𝟙_ (FrameCat U))).submatrix id (Equiv.refl Unit) := by
  have h : mat ((realization U).ε.hom) = unitColumns (refFrobenius U)
      (U.B.frameCarrier U.D U.m .empty U.hD).letter.bim
      ((U.B.frameCarrier U.D U.m .empty U.hD).seedVec (1 : Matrix Unit Unit ℂ)) := rfl
  rw [h]
  refine (unitColumns_mul_refOne _ _).trans ?_
  ext ⟨i, u⟩ v
  cases u
  cases v
  show ((1 : Matrix (Fin U.N) (Fin U.N) ℂ)ᴴ * U.B.frameUnitCo U.D U.m) i () * (1 : Matrix Unit Unit ℂ) () () =
    ((frameUnitCol U ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (ofEquiv (Equiv.uniqueProd Unit Unit))ᴴ) (i, ()) ()
  rw [frameUnitCol_eq, conjTranspose_one, Matrix.one_mul]
  simp [Matrix.mul_apply, kroneckerMap_apply, ofEquiv_apply, conjTranspose_apply, Fintype.sum_prod_type]

end SymPlGH.Evaluation.Frames.FrameCat
