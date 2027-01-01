module

public import SymPlGH.Paper.Section15CutsNumberingAlgebra
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain
public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize
public import SymPlGH.Util.KernelRefl

/-!
# Lemma 15.72: the two readings of the algebra `𝒩` of numberings of one family

The algebra `𝒩` of numberings of a family of codes (paragraph after Lemma 15.67) is read on the regular frame of
coordinates of the family through a resolution of the frame. The regular frame is a code of the code diagrams on the
frame word, so two resolutions `R`, `R'` of one coordinates resolve one projection, and

* `numIota R R' = R.ιᴴ R'.ι` is a unitary (`numIota_conjTranspose_mul`, `numIota_mul_conjTranspose`), the identity at
  `R' = R` (`numIota_self`), and the readings compose (`numIota_mul_numIota`);
* it carries the product and the unit of `𝒩` at `R'` to those at `R` (`numIota_compMul`, `numIota_compUnit`), hence on
  the elements of `𝒩` the product, the unit, the left and right multiplications, the adjoint and the centre
  (`numIota_regAlg`);
* it carries the passage of the numbering through every carrier at `R'` to that at `R` (`numIota_carrierPass`);
* on a family on a sum `F ⊕ G`, it carries the chain `K` of the coarse numbering into `𝒩` at `R'` to that at `R`, with
  the same factor, and the realizations along the two chains correspond (`numIota_frameChainOf`);
* at a record datum whose frame is a resolution `R'` of the family (the bend datum, `numberingForm_15_72`), the reading
  of the record field followed by `numIota R R'` is a form over the record field of `𝒩` at every resolution `R`, with
  the product, the unit, the adjoint and the centre (`numIota_record_15_72`).

Paper: paragraph after Lemma 15.67; Lemma 15.72.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily
  SymPlGH.Evaluation.Odd.Record.RecordDatum SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

/-! ### Unitaries intertwining two regular algebras -/

section Intertwine

variable {Λ Λ' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Λ'] [DecidableEq Λ']

/-- The tensor of two vectors. -/
def numKv (x y : Λ → ℂ) : Λ × Λ → ℂ := fun p => x p.1 * y p.2

/-- The vector `x` before the identity. -/
def numLx (x : Λ → ℂ) : Matrix (Λ × Λ) Λ ℂ := Matrix.of fun p b => x p.1 * (1 : Matrix Λ Λ ℂ) p.2 b

/-- The identity before the vector `z`. -/
def numRx (z : Λ → ℂ) : Matrix (Λ × Λ) Λ ℂ := Matrix.of fun p a => (1 : Matrix Λ Λ ℂ) p.1 a * z p.2

variable (U : Matrix Λ Λ' ℂ)

theorem kron_mulVec_numKv (x y : Λ' → ℂ) : (U ⊗ₖ U) *ᵥ numKv x y = numKv (U *ᵥ x) (U *ᵥ y) := by
  funext ⟨c, d⟩
  simp only [numKv, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem kron_mul_numLx (x : Λ' → ℂ) : (U ⊗ₖ U) * numLx x = numLx (U *ᵥ x) * U := by
  ext ⟨c, d⟩ b
  simp only [numLx, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, kroneckerMap_apply, mulVec,
    dotProduct, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ite_mul, zero_mul, Finset.sum_ite_eq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem kron_mul_numRx (z : Λ' → ℂ) : (U ⊗ₖ U) * numRx z = numRx (U *ᵥ z) * U := by
  ext ⟨c, d⟩ b
  simp only [numRx, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, kroneckerMap_apply, mulVec,
    dotProduct, Matrix.one_apply]
  rw [Fintype.sum_eq_single b (fun x hx => Finset.sum_eq_zero fun y _ => by simp [hx]),
    Fintype.sum_eq_single c (fun x hx => by simp [Ne.symm hx])]
  simp only [↓reduceIte, one_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem regAlgProd_eq_mulVec (A : RegAlgebra Λ ℂ) (x y : Λ → ℂ) : regAlgProd A x y = A.mul *ᵥ numKv x y := by
  funext i
  simp only [regAlgProd, mulVec, dotProduct, numKv, Fintype.sum_prod_type, mul_assoc]

theorem leftMulR_eq_mul (A : RegAlgebra Λ ℂ) (x : Λ → ℂ) : leftMulR A x = A.mul * numLx x := by
  ext i b
  simp only [leftMulR, numLx, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem rightMulR_eq_mul (A : RegAlgebra Λ ℂ) (z : Λ → ℂ) : rightMulR A z = A.mul * numRx z := by
  ext i a
  simp only [rightMulR, numRx, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero]
  rw [Fintype.sum_eq_single a (fun x hx => Finset.sum_eq_zero fun _ _ => by simp [hx])]
  simp only [↓reduceIte]

theorem frobRight_eq_mul (m : Matrix Λ (Λ × Λ) ℂ) (b : Matrix Λ Unit ℂ) :
    Fine.frobRight m b = m * numRx (fun j => b j ()) := by
  ext i j
  simp only [Fine.frobRight, numRx, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Fintype.sum_eq_single j (fun x hx => Finset.sum_eq_zero fun _ _ => by simp [hx])]
  simp only [↓reduceIte]

variable {U} {A : RegAlgebra Λ ℂ} {B : RegAlgebra Λ' ℂ} (hm : U * B.mul = A.mul * (U ⊗ₖ U))

include hm

theorem mulVec_regAlgProd (x y : Λ' → ℂ) : U *ᵥ regAlgProd B x y = regAlgProd A (U *ᵥ x) (U *ᵥ y) := by
  rw [regAlgProd_eq_mulVec, regAlgProd_eq_mulVec, mulVec_mulVec, hm, ← mulVec_mulVec, kron_mulVec_numKv]

theorem mul_leftMulR (x : Λ' → ℂ) : U * leftMulR B x = leftMulR A (U *ᵥ x) * U := by
  rw [leftMulR_eq_mul, leftMulR_eq_mul, ← Matrix.mul_assoc, hm, Matrix.mul_assoc, kron_mul_numLx,
    ← Matrix.mul_assoc]

theorem mul_rightMulR (z : Λ' → ℂ) : U * rightMulR B z = rightMulR A (U *ᵥ z) * U := by
  rw [rightMulR_eq_mul, rightMulR_eq_mul, ← Matrix.mul_assoc, hm, Matrix.mul_assoc, kron_mul_numRx,
    ← Matrix.mul_assoc]

variable (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1)

include h2 in
theorem leftMulR_conj (x : Λ' → ℂ) : leftMulR A (U *ᵥ x) = U * leftMulR B x * Uᴴ := by
  rw [mul_leftMulR hm, Matrix.mul_assoc, h2, Matrix.mul_one]

include h2 in
theorem rightMulR_conj (z : Λ' → ℂ) : rightMulR A (U *ᵥ z) = U * rightMulR B z * Uᴴ := by
  rw [mul_rightMulR hm, Matrix.mul_assoc, h2, Matrix.mul_one]

include h1 h2 in
theorem mulVec_regAlgStar (hu : U *ᵥ B.unit = A.unit) (x : Λ' → ℂ) :
    U *ᵥ regAlgStar B x = regAlgStar A (U *ᵥ x) := by
  rw [regAlgStar, regAlgStar, leftMulR_conj hm h2, ← hu, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h1,
    Matrix.mul_one]

include h1 h2 in
theorem regAlgCentral_mulVec_iff (x : Λ' → ℂ) : RegAlgCentral A (U *ᵥ x) ↔ RegAlgCentral B x := by
  rw [RegAlgCentral, RegAlgCentral, leftMulR_conj hm h2, rightMulR_conj hm h2]
  constructor
  · intro h
    have e := congrArg (fun T => Uᴴ * T * U) h
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at e
    simpa only [Matrix.mul_assoc, h1, Matrix.mul_one] using e
  · intro h
    rw [h]

end Intertwine

section FrobRightIntertwine

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] {U : Matrix X X' ℂ}
  {m : Matrix X (X × X) ℂ} {m' : Matrix X' (X' × X') ℂ}

/-- A unitary intertwining two products carries the right multiplications. -/
theorem frobRight_mul_conj (hm : U * m' = m * (U ⊗ₖ U)) (h2 : U * Uᴴ = 1) (b : Matrix X' Unit ℂ) :
    Fine.frobRight m (U * b) = U * Fine.frobRight m' b * Uᴴ := by
  have hb : (fun j => (U * b) j ()) = U *ᵥ fun j => b j () := by
    funext j
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [frobRight_eq_mul, frobRight_eq_mul, hb, ← Matrix.mul_one (m * _), ← h2, ← Matrix.mul_assoc,
    Matrix.mul_assoc m, ← kron_mul_numRx, ← Matrix.mul_assoc, ← hm]
  simp only [Matrix.mul_assoc]

/-- **A unitary intertwining two products carries the induced maps along two chains related by it.** -/
theorem indMat_mul_conj (hm : U * m' = m * (U ⊗ₖ U)) (h2 : U * Uᴴ = 1) {Xr : Type} [Fintype Xr] [DecidableEq Xr]
    (η : Matrix Xr Unit ℂ) (K : Matrix X' Xr ℂ) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (f : Matrix (Xr × Z) (Xr × Y) ℂ) :
    Fine.indMat m η (U * K) f =
      (U ⊗ₖ (1 : Matrix Z Z ℂ)) * Fine.indMat m' η K f * (Uᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  simp only [Fine.indMat, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_assoc U K, frobRight_mul_conj hm h2, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

end FrobRightIntertwine

/-! ### Two resolutions of the regular frame -/

section Resolutions

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k k' k'' : ℕ}
  (R : C.FrameResolution k) (R' : C.FrameResolution k') (R'' : C.FrameResolution k'')

/-- **The reading `ι` of the numberings of one resolution in those of another**: `R.ιᴴ R'.ι`. -/
def numIota : Matrix (Fin k) (Fin k') ℂ := R.ιᴴ * R'.ι

theorem frameRes_conjTranspose_mul_P : R.ιᴴ * C.frameCode.P = R.ιᴴ := by
  rw [← R.range, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]

theorem frameRes_P_mul : C.frameCode.P * R.ι = R.ι := by
  rw [← R.range, Matrix.mul_assoc, R.iso, Matrix.mul_one]

theorem numIota_mul_numIota : numIota R R' * numIota R' R'' = numIota R R'' := by
  rw [numIota, numIota, numIota, Matrix.mul_assoc, ← Matrix.mul_assoc R'.ι, R'.range, ← Matrix.mul_assoc,
    frameRes_conjTranspose_mul_P]

theorem numIota_self : numIota R R = 1 := R.iso

theorem numIota_conjTranspose : (numIota R R')ᴴ = numIota R' R := by
  rw [numIota, numIota, conjTranspose_mul, conjTranspose_conjTranspose]

/-- `ι` is a unitary. -/
theorem numIota_conjTranspose_mul : (numIota R R')ᴴ * numIota R R' = 1 := by
  rw [numIota_conjTranspose, numIota_mul_numIota, numIota_self]

theorem numIota_mul_conjTranspose : numIota R R' * (numIota R R')ᴴ = 1 := by
  rw [numIota_conjTranspose, numIota_mul_numIota, numIota_self]

/-- **`ι` is multiplicative**: it carries the product of `𝒩` at `R'` to the product at `R`. -/
theorem numIota_compMul : numIota R R' * C.compMul R'.ι = C.compMul R.ι * (numIota R R' ⊗ₖ numIota R R') := by
  rw [numIota, Coords.compMul, Coords.compMul, Matrix.mul_assoc (R.ιᴴ * C.frameCode.m), ← mul_kronecker_mul, ← Matrix.mul_assoc R.ι, R.range, frameRes_P_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R'.ι R'.ιᴴ, R'.range, ← Matrix.mul_assoc R.ιᴴ C.frameCode.P,
    frameRes_conjTranspose_mul_P]

/-- **`ι` is unital.** -/
theorem numIota_compUnit : numIota R R' * C.compUnit R'.ι = C.compUnit R.ι := by
  rw [numIota, Coords.compUnit, Coords.compUnit, Matrix.mul_assoc, ← Matrix.mul_assoc R'.ι, R'.range, ← Matrix.mul_assoc,
    frameRes_conjTranspose_mul_P]

theorem numIota_frobRegAlg_mul : numIota R R' * (frobRegAlg R').mul = (frobRegAlg R).mul * (numIota R R' ⊗ₖ numIota R R') :=
  numIota_compMul R R'

theorem numIota_frobRegAlg_unit : numIota R R' *ᵥ (frobRegAlg R').unit = (frobRegAlg R).unit := by
  funext i
  have e := congrFun (congrFun (numIota_compUnit R R') i) ()
  simpa [Matrix.mul_apply, mulVec, dotProduct, frobRegAlg] using e

/-- **`ι : 𝒩(R') ≅ 𝒩(R)` as `*`-algebras**: a unitary carrying the product, the unit, the left and right
multiplications, the adjoint and the centre. -/
theorem numIota_regAlg :
    ((numIota R R')ᴴ * numIota R R' = 1 ∧ numIota R R' * (numIota R R')ᴴ = 1) ∧
    (∀ x y, numIota R R' *ᵥ regAlgProd (frobRegAlg R') x y =
      regAlgProd (frobRegAlg R) (numIota R R' *ᵥ x) (numIota R R' *ᵥ y)) ∧
    numIota R R' *ᵥ (frobRegAlg R').unit = (frobRegAlg R).unit ∧
    (∀ x, leftMulR (frobRegAlg R) (numIota R R' *ᵥ x) =
      numIota R R' * leftMulR (frobRegAlg R') x * (numIota R R')ᴴ) ∧
    (∀ z, rightMulR (frobRegAlg R) (numIota R R' *ᵥ z) =
      numIota R R' * rightMulR (frobRegAlg R') z * (numIota R R')ᴴ) ∧
    (∀ x, numIota R R' *ᵥ regAlgStar (frobRegAlg R') x = regAlgStar (frobRegAlg R) (numIota R R' *ᵥ x)) ∧
    (∀ x, RegAlgCentral (frobRegAlg R) (numIota R R' *ᵥ x) ↔ RegAlgCentral (frobRegAlg R') x) :=
  have hm := numIota_frobRegAlg_mul R R'
  have h1 := numIota_conjTranspose_mul R R'
  have h2 := numIota_mul_conjTranspose R R'
  ⟨⟨h1, h2⟩, mulVec_regAlgProd hm, numIota_frobRegAlg_unit R R', leftMulR_conj hm h2, rightMulR_conj hm h2,
    mulVec_regAlgStar hm h1 h2 (numIota_frobRegAlg_unit R R'), regAlgCentral_mulVec_iff hm h1 h2⟩

/-- **`ι` carries the passage of the numbering through a carrier at `R'` to that at `R`.** -/
theorem numIota_carrierPass {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) :
    R.carrierPass V * (numIota R R' ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ numIota R R') * R'.carrierPass V := by
  rw [Coords.FrameResolution.carrierPass, Coords.FrameResolution.carrierPass, Codes.passCompress, Codes.passCompress, numIota,
    Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc R.ι, R.range, frameRes_P_mul,
    ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ (R.ιᴴ * R'.ι)), ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ (R.ιᴴ * R'.ι)),
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc R.ιᴴ, R'.range, frameRes_conjTranspose_mul_P]

end Resolutions

/-! ### The chain of the coarse numbering -/

section Chain

open SymPlGH.Evaluation.Odd.Codes.FrameChain

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F) {k k' : ℕ} (R : C.FrameResolution k) (R' : C.FrameResolution k')

theorem numIota_chainK (b : List (σ ⊕ τ)) (π : Fin C.frameWord.length ≃ Fin (b ++ CopyFrame.oldWord τ O.sort).length)
    (hπ : ∀ i, (b ++ CopyFrame.oldWord τ O.sort).get (π i) = C.frameWord.get i) :
    numIota R R' * chainK F G M C O b π hπ R' = chainK F G M C O b π hπ R := by
  rw [chainK, chainK, Jw, Jw, numIota]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R'.ι R'.ιᴴ, R'.range, ← Matrix.mul_assoc R.ιᴴ C.frameCode.P,
    frameRes_conjTranspose_mul_P]

/-- **`ι` is compatible with the chains of the coarse numbering** (`Dc`, Lemma 15.67): it carries the chain `K` at
`R'` to the chain at `R`, the two chains have the same factor, and the realizations of every left-linear map along
them correspond under `ι`. -/
theorem numIota_frameChainOf :
    numIota R R' * (frameChainOf F G M C O R').K = (frameChainOf F G M C O R).K ∧
    (frameChainOf F G M C O R).c = (frameChainOf F G M C O R').c ∧
    ∀ {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
      (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ),
      (frameChainOf F G M C O R).realizeMat f =
        (numIota R R' ⊗ₖ (1 : Matrix Z Z ℂ)) * (frameChainOf F G M C O R').realizeMat f *
          ((numIota R R')ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hK : numIota R R' * (frameChainOf F G M C O R').K = (frameChainOf F G M C O R).K := by
    kernel_exact numIota_chainK F G M C O R R' (newWord F G M C) (places F G M C O) (places_get F G M C O)
  have hc : (frameChainOf F G M C O R).c = (frameChainOf F G M C O R').c := by kernel_refl
  refine ⟨hK, hc, fun f => ?_⟩
  rw [Fine.RefChain.realizeMat, Fine.RefChain.realizeMat, ← hK]
  exact indMat_mul_conj (numIota_compMul R R') (numIota_mul_conjTranspose R R') _ _ f

end Chain

/-! ### The record reading -/

section Record

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {ι : Type} [Fintype ι] [DecidableEq ι] {F : FrobCodeFamily ι} {Cd : F.Coords} {k k' : ℕ}
  (R : Cd.FrameResolution k) (R' : Cd.FrameResolution k') {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → ι}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k' × Fin qP) (Fin k' × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)

/-- **Lemma 15.72, the record reading of `𝒩`**: at a record datum whose frame is a resolution `R'` of the regular frame
of the family, the reading of the record field followed by `ι = numIota R R'` is, at every resolution `R` of the same
coordinates, an injective map, linear over the record field, onto a spanning set of `𝒩 = frobRegAlg R` (it takes the
coordinate vectors to the columns of the unitary `ι`), carrying the product, the unit, the adjoint and the centre of
the record datum to those of `𝒩`. -/
theorem numIota_record_15_72 :
    Function.Injective (fun z : (X.bendWireDatum E s).Reg → X.L.K => numIota R R' *ᵥ (X.bendWireDatum E s).vecC z) ∧
    (∀ (c : X.L.K) z, numIota R R' *ᵥ (X.bendWireDatum E s).vecC (c • z) =
      X.L.complexEmbedding c • (numIota R R' *ᵥ (X.bendWireDatum E s).vecC z)) ∧
    (∀ z z', numIota R R' *ᵥ (X.bendWireDatum E s).vecC (z + z') =
      numIota R R' *ᵥ (X.bendWireDatum E s).vecC z + numIota R R' *ᵥ (X.bendWireDatum E s).vecC z') ∧
    (∀ i, numIota R R' *ᵥ (X.bendWireDatum E s).vecC (Pi.single i 1) = fun j => numIota R R' j i) ∧
    (∀ z z', numIota R R' *ᵥ (X.bendWireDatum E s).vecC ((X.bendWireDatum E s).prod z z') =
      regAlgProd (frobRegAlg R) (numIota R R' *ᵥ (X.bendWireDatum E s).vecC z)
        (numIota R R' *ᵥ (X.bendWireDatum E s).vecC z')) ∧
    numIota R R' *ᵥ (X.bendWireDatum E s).vecC (X.bendWireDatum E s).unit = (frobRegAlg R).unit ∧
    (∀ z, numIota R R' *ᵥ (X.bendWireDatum E s).vecC ((X.bendWireDatum E s).star z) =
      regAlgStar (frobRegAlg R) (numIota R R' *ᵥ (X.bendWireDatum E s).vecC z)) ∧
    (∀ z, (X.bendWireDatum E s).IsCentral z ↔
      RegAlgCentral (frobRegAlg R) (numIota R R' *ᵥ (X.bendWireDatum E s).vecC z)) := by
  obtain ⟨hinj, hsmul, hadd, hsingle, hprod, hunit, hstar, hcent⟩ := numberingForm_15_72 R' X E s
  obtain ⟨⟨h1, -⟩, hmul, hu, -, -, hst, hc⟩ := numIota_regAlg R R'
  refine ⟨fun z z' h => hinj ?_, fun c z => ?_, fun z z' => ?_, fun i => ?_, fun z z' => ?_, ?_, fun z => ?_,
    fun z => ?_⟩
  · have e := congrArg (fun v => (numIota R R')ᴴ *ᵥ v) h
    simpa only [mulVec_mulVec, h1, one_mulVec] using e
  · rw [hsmul, mulVec_smul]
  · rw [hadd, mulVec_add]
  · rw [hsingle]
    funext j
    simp [mulVec, dotProduct, Pi.single_apply]
  · rw [hprod, hmul]
  · rw [hunit, hu]
  · rw [hstar, hst]
  · rw [hcent, hc]

end Record

end SymPlGH.Paper.Section15Steps
