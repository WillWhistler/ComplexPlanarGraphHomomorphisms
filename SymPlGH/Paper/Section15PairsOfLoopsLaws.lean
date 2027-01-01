module

public import SymPlGH.Paper.Section15PairsOfLoopsFineCut
public import SymPlGH.Paper.Section15PairsOfLoopsSideTwo
public import SymPlGH.Paper.Section15LoopsSwapPairs
public import SymPlGH.Paper.Section15CentreProduct
public import SymPlGH.Evaluation.Odd.Record.FineCutLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut

@[expose] public section

/-!
# Lemma 15.67 (CA4): the product of the pairs of loops

The product of pairs `v` (Lemma 15.65), cut on both sides by the projection `E_J = P₄ (Λ ⊗ Λ)` of the pairs of
loops, is associative: on the carriers of a fine cut it is the product of the comparison code between the range
projections. Read through an isometry `ι` onto the range of `E_J`, the compression `ι^* v (ι ⊗ ι)` is an
associative product with the two-sided unit `ι^* 𝟙`; for `J′` the compression is that of `J` through `(U ⊗ U)^* ι`.
Its Gram is a positive multiple `c` of the identity, so `c^{-1/2} ι^* v (ι ⊗ ι)` and `c^{1/2} ι^* 𝟙` form a special
dagger Frobenius algebra. On the juxtaposed string `v` is the passage of the first pair through the letter after
it followed by the two products of `𝖢`, a realisable map of `𝔉₁`.

* `assoc_submatrix`, `cJMulR_mat_assoc`, `pairLoopsProj_eq_cJRange`, `pairsMulCut_eq_cJMulR`;
* `pairsMulCut`, `pairsMulCut_assoc_true`: **the cut product of pairs on `J` is associative**;
* `compress_cut`, `compress_assoc`, `compress_left_unit`, `compress_right_unit`: compressions of products;
* `pairsMul₀`, `pairsUnit₀`, `pairsMul₀_false_eq`, `pairsMul₀_assoc`, `pairsMul₀_left_unit`,
  `pairsMul₀_right_unit`: **the product and the unit of `J` and of `J′`**;
* `pairsMulJ`, `pairsMulG_eq`, `bankMap_pairsMulJ`: the product of pairs on the juxtaposed string;
* `pairsMul₀_gram`, `pairs_laws`: **the normalised product and unit form a special dagger Frobenius algebra**;
* `pairsMulJ_fineMap`, `pairOnes_fineMap`, `compress_pairsMulJ`: the product and the unit as maps of `𝔉₁`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Reindexing -/

section Reindex

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

theorem kron_submatrix_self (A B : Matrix Y Y ℂ) (e : Y' ≃ Y) :
    A.submatrix e e ⊗ₖ B.submatrix e e = (A ⊗ₖ B).submatrix (e.prodCongr e) (e.prodCongr e) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rfl

theorem submatrix_id_eq_mul_permMatrix {A B C : Type} [Fintype B] [DecidableEq B] (N : Matrix C B ℂ) (e : A ≃ B) :
    N.submatrix id e = N * Coord.permMatrix e := by
  ext i a
  simp only [Matrix.submatrix_apply, id, Matrix.mul_apply, Coord.permMatrix, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Associativity is kept by a reindexing.** -/
theorem assoc_submatrix (m : Matrix Y (Y × Y) ℂ) (e : Y' ≃ Y)
    (h : m * multiplyFirstPair m = m * ((1 : Matrix Y Y ℂ) ⊗ₖ m)) :
    m.submatrix e (e.prodCongr e) * multiplyFirstPair (m.submatrix e (e.prodCongr e)) =
      m.submatrix e (e.prodCongr e) * ((1 : Matrix Y' Y' ℂ) ⊗ₖ m.submatrix e (e.prodCongr e)) := by
  set e3 : Y' × (Y' × Y') ≃ Y × (Y × Y) := e.prodCongr (e.prodCongr e)
  have h1 : multiplyFirstPair (m.submatrix e (e.prodCongr e)) =
      (multiplyFirstPair m).submatrix (e.prodCongr e) e3 := by
    ext ⟨a, b⟩ ⟨x, y, z⟩
    simp only [multiplyFirstPair, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, id, e3,
      Equiv.prodCongr_apply, Prod.map, Equiv.prodAssoc_symm_apply, e.apply_eq_iff_eq]
  have h2 : ((1 : Matrix Y' Y' ℂ) ⊗ₖ m.submatrix e (e.prodCongr e)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ m).submatrix (e.prodCongr e) e3 := by
    ext ⟨a, b⟩ ⟨x, y, z⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, e3, Equiv.prodCongr_apply,
      Prod.map, e.apply_eq_iff_eq]
  rw [h1, h2, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

end Reindex

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-! ### The product between the range projections on the carriers -/

section Carriers

variable {d} (c : FineCut d)

/-- **The product of the comparison code between the range projections is associative**, as a matrix. -/
theorem cJMulR_mat_assoc :
    PassedCarrier.mat c.cJMulR * multiplyFirstPair (PassedCarrier.mat c.cJMulR) =
      PassedCarrier.mat c.cJMulR * ((1 : Matrix (c.cHost ⊗ c.cHost).Y (c.cHost ⊗ c.cHost).Y ℂ) ⊗ₖ
        PassedCarrier.mat c.cJMulR) := by
  have h : PassedCarrier.mat c.cJMulR *
        (PassedCarrier.mat c.cJMulR ⊗ₖ (1 : Matrix (c.cHost ⊗ c.cHost).Y (c.cHost ⊗ c.cHost).Y ℂ)) =
      PassedCarrier.mat c.cJMulR * ((1 : Matrix (c.cHost ⊗ c.cHost).Y (c.cHost ⊗ c.cHost).Y ℂ) ⊗ₖ
        PassedCarrier.mat c.cJMulR) * Coord.permMatrix (Equiv.prodAssoc _ _ _) :=
    congrArg PassedCarrier.mat c.cPairMulRaw_assoc
  rw [multiplyFirstPair, submatrix_id_eq_mul_permMatrix, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
    Coord.permMatrix_mul_symm, Matrix.mul_one]

/-- **The projection of the pairs of loops is the range projection of the comparison code** on the carriers. -/
theorem pairLoopsProj_eq_cJRange :
    pairLoopsProj d true = (PassedCarrier.mat c.cJRange).submatrix (pairCoords d) (pairCoords d) := by
  have hL : loopPairProj d true = (hLoop c ⊗ₖ hLoop c).submatrix (pairCoords d) (pairCoords d) := by
    rw [loopPairProj, loopProj_eq_cLoop c]
    rfl
  have hQ : gradeZeroProj d (loopWord true ++ loopWord true) =
      (PassedCarrier.mat c.cTotalZero).submatrix (pairCoords d) (pairCoords d) :=
    gradeZeroProj_pairWord_eq c
  rw [pairLoopsProj, hQ, hL]
  exact Matrix.submatrix_mul_equiv _ _ _ _ _

end Carriers

/-! ### The cut product of pairs -/


/-- **The product of pairs cut by the projection of the pairs of loops**: `E_J v (E_J ⊗ E_J)`. -/
def pairsMulCut (b : Bool) :
    Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b) × stringWire d (pairWord b)) ℂ :=
  pairLoopsProj d b * pairsMul d b * (pairLoopsProj d b ⊗ₖ pairLoopsProj d b)

theorem pairsMulCut_eq_cJMulR (c : FineCut d) :
    pairsMulCut d true =
      (PassedCarrier.mat c.cJMulR).submatrix (pairCoords d) ((pairCoords d).prodCongr (pairCoords d)) := by
  have hv : pairsMul d true = (hPairMul c).submatrix (pairCoords d) ((pairCoords d).prodCongr (pairCoords d)) :=
    pairsMul_eq_cPairMulRaw c
  rw [pairsMulCut, pairLoopsProj_eq_cJRange c, hv]
  refine (congrArg (fun K => _ * K) (kron_submatrix_self (PassedCarrier.mat c.cJRange) (PassedCarrier.mat c.cJRange)
    (pairCoords d))).trans ?_
  exact (congrArg (· * _) (Matrix.submatrix_mul_equiv _ _ _ _ _)).trans (Matrix.submatrix_mul_equiv _ _ _ _ _)

/-- **The cut product of pairs on `J` is associative** (Lemma 15.67, (CA4)). -/
theorem pairsMulCut_assoc_true :
    pairsMulCut d true * multiplyFirstPair (pairsMulCut d true) =
      pairsMulCut d true * ((1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ) ⊗ₖ
        pairsMulCut d true) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  rw [pairsMulCut_eq_cJMulR d c]
  exact assoc_submatrix _ _ (cJMulR_mat_assoc c)


/-! ### Compressions -/

section Compress

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

theorem iso_mulVec_inj {κ : Matrix Y Z ℂ} (hκ : κᴴ * κ = 1) {x y : Z → ℂ} (h : κ *ᵥ x = κ *ᵥ y) : x = y := by
  have := congrArg (fun z => κᴴ *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, hκ, Matrix.one_mulVec] using this

/-- The compression `κ^* v (κ ⊗ κ)` of a product, read back through `κ`: `κ κ^* v (κ x ⊗ κ y)`. -/
theorem compress_mulVec_tv {v : Matrix Y (Y × Y) ℂ} {E : Matrix Y Y ℂ} {κ : Matrix Y Z ℂ} (hp : κ * κᴴ = E)
    (x y : Z → ℂ) : κ *ᵥ ((κᴴ * v * (κ ⊗ₖ κ)) *ᵥ tv x y) = E *ᵥ (v *ᵥ tv (κ *ᵥ x) (κ *ᵥ y)) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, loop_kron_mulVec_tv]

/-- **Cutting a product by the projection onto the range of an isometry does not change its compression.** -/
theorem compress_cut {v : Matrix Y (Y × Y) ℂ} {E : Matrix Y Y ℂ} {κ : Matrix Y Z ℂ} (hκ : κᴴ * κ = 1)
    (hp : κ * κᴴ = E) : κᴴ * (E * v * (E ⊗ₖ E)) * (κ ⊗ₖ κ) = κᴴ * v * (κ ⊗ₖ κ) := by
  have h1 : κᴴ * E = κᴴ := by rw [← hp, ← Matrix.mul_assoc, hκ, Matrix.one_mul]
  have h2 : E * κ = κ := by rw [← hp, Matrix.mul_assoc, hκ, Matrix.mul_one]
  calc κᴴ * (E * v * (E ⊗ₖ E)) * (κ ⊗ₖ κ) = κᴴ * E * v * ((E ⊗ₖ E) * (κ ⊗ₖ κ)) := by
        simp only [Matrix.mul_assoc]
    _ = κᴴ * v * (κ ⊗ₖ κ) := by rw [h1, ← Matrix.mul_kronecker_mul, h2]

/-- **The compression of an associative product kept by a projection is associative.** -/
theorem compress_assoc {N : Matrix Y (Y × Y) ℂ} {E : Matrix Y Y ℂ} {κ : Matrix Y Z ℂ} (hκ : κᴴ * κ = 1)
    (hp : κ * κᴴ = E) (hEN : E * N = N) (ha : N * multiplyFirstPair N = N * ((1 : Matrix Y Y ℂ) ⊗ₖ N)) :
    (κᴴ * N * (κ ⊗ₖ κ)) * multiplyFirstPair (κᴴ * N * (κ ⊗ₖ κ)) =
      (κᴴ * N * (κ ⊗ₖ κ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ (κᴴ * N * (κ ⊗ₖ κ))) := by
  have key : ∀ x y : Z → ℂ, κ *ᵥ ((κᴴ * N * (κ ⊗ₖ κ)) *ᵥ tv x y) = N *ᵥ tv (κ *ᵥ x) (κ *ᵥ y) := fun x y => by
    rw [compress_mulVec_tv hp, Matrix.mulVec_mulVec, hEN]
  refine assoc_of_tv _ fun u v w => iso_mulVec_inj hκ ?_
  rw [key, key, key, key, assoc_vec ha]

/-- **The compression of a product with a left unit `𝟙` fixed by the projection has the left unit `κ^* 𝟙`.** -/
theorem compress_left_unit {v : Matrix Y (Y × Y) ℂ} {E : Matrix Y Y ℂ} {κ : Matrix Y Z ℂ} (hκ : κᴴ * κ = 1)
    (hp : κ * κᴴ = E) {one : Y → ℂ} (hE1 : E *ᵥ one = one) (hl : ∀ y, v *ᵥ tv one y = y) :
    (κᴴ * v * (κ ⊗ₖ κ)) * insertLeftUnit (κᴴ * Matrix.of fun y (_ : Unit) => one y) = 1 := by
  have h2 : E * κ = κ := by rw [← hp, Matrix.mul_assoc, hκ, Matrix.mul_one]
  have hu : κ *ᵥ (fun x => (κᴴ * Matrix.of fun y (_ : Unit) => one y) x ()) = one := by
    have e : (fun x => (κᴴ * Matrix.of fun y (_ : Unit) => one y) x ()) = κᴴ *ᵥ one := by
      funext x
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [e, Matrix.mulVec_mulVec, hp, hE1]
  refine loop_matrix_ext_mulVec fun j => iso_mulVec_inj hκ ?_
  rw [← Matrix.mulVec_mulVec, insertLeftUnit_mulVec, compress_mulVec_tv hp, hu, hl, Matrix.mulVec_mulVec, h2,
    Matrix.one_mulVec]

/-- **The compression of a product with a right unit `𝟙` fixed by the projection has the right unit `κ^* 𝟙`.** -/
theorem compress_right_unit {v : Matrix Y (Y × Y) ℂ} {E : Matrix Y Y ℂ} {κ : Matrix Y Z ℂ} (hκ : κᴴ * κ = 1)
    (hp : κ * κᴴ = E) {one : Y → ℂ} (hE1 : E *ᵥ one = one) (hr : ∀ y, v *ᵥ tv y one = y) :
    (κᴴ * v * (κ ⊗ₖ κ)) * insertRightUnit (κᴴ * Matrix.of fun y (_ : Unit) => one y) = 1 := by
  have h2 : E * κ = κ := by rw [← hp, Matrix.mul_assoc, hκ, Matrix.mul_one]
  have hu : κ *ᵥ (fun x => (κᴴ * Matrix.of fun y (_ : Unit) => one y) x ()) = one := by
    have e : (fun x => (κᴴ * Matrix.of fun y (_ : Unit) => one y) x ()) = κᴴ *ᵥ one := by
      funext x
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [e, Matrix.mulVec_mulVec, hp, hE1]
  refine loop_matrix_ext_mulVec fun j => iso_mulVec_inj hκ ?_
  rw [← Matrix.mulVec_mulVec, insertRightUnit_mulVec, compress_mulVec_tv hp, hu, hr, Matrix.mulVec_mulVec, h2,
    Matrix.one_mulVec]

end Compress

/-! ### The compressed product of pairs and its unit -/

section Pairs

variable {d}

variable (d) in
/-- The vector `𝟙` of the string `𝖢 𝖢`, the unit of the product of pairs. -/
abbrev pairOnes (b : Bool) : Matrix (stringWire d (pairWord b)) Unit ℂ := Matrix.of fun _ _ => 1

theorem pairsMul_ones_left (b : Bool) (x : stringWire d (pairWord b) → ℂ) :
    pairsMul d b *ᵥ tv (fun _ => 1) x = x := by
  funext z
  rw [mulVec_tv_apply]
  simp only [one_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, pairsMul_left_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem pairsMul_ones_right (b : Bool) (x : stringWire d (pairWord b) → ℂ) :
    pairsMul d b *ᵥ tv x (fun _ => 1) = x := by
  funext z
  rw [mulVec_tv_apply]
  simp only [mul_one, ← Finset.sum_mul, pairsMul_right_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

variable (b : Bool) {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix (stringWire d (pairWord b)) Xo ℂ)

variable (d) in
/-- **The product of `J`** (`b = true`) **and of `J′`** (`b = false`), read through an isometry `ι` onto the range
of the projection of the pairs of loops: `ι^* v (ι ⊗ ι)`. -/
def pairsMul₀ : Matrix Xo (Xo × Xo) ℂ := ιᴴ * pairsMul d b * (ι ⊗ₖ ι)

variable (d) in
/-- **The unit of `J` and of `J′`**, `ι^* 𝟙`. -/
def pairsUnit₀ : Matrix Xo Unit ℂ := ιᴴ * pairOnes d b

variable {b ι}

theorem pairLoopsProj_mul_pairsMulCut (b : Bool) : pairLoopsProj d b * pairsMulCut d b = pairsMulCut d b := by
  rw [pairsMulCut, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (pairLoopsProj_spec d b).2.1]

/-- **The product of `J` is associative** (Lemma 15.67, (CA4)), for every isometry onto the range of `E_J`. -/
theorem pairsMul₀_assoc_true {ι : Matrix (stringWire d (pairWord true)) Xo ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = pairLoopsProj d true) :
    pairsMul₀ d true ι * multiplyFirstPair (pairsMul₀ d true ι) =
      pairsMul₀ d true ι * ((1 : Matrix Xo Xo ℂ) ⊗ₖ pairsMul₀ d true ι) := by
  rw [pairsMul₀, ← compress_cut hι hp]
  exact compress_assoc hι hp (pairLoopsProj_mul_pairsMulCut true) (pairsMulCut_assoc_true d)

/-- **The product of `J′` is the product of `J` read through `(U ⊗ U)^* ι`.** -/
theorem pairsMul₀_false_eq (ι : Matrix (stringWire d (pairWord false)) Xo ℂ) :
    pairsMul₀ d false ι = pairsMul₀ d true ((loopPairSwap d)ᴴ * ι) := by
  rw [pairsMul₀, pairsMul₀, loopPairSwap_pairsMul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_assoc]

theorem swap_iso_false {ι : Matrix (stringWire d (pairWord false)) Xo ℂ} (hι : ιᴴ * ι = 1) :
    ((loopPairSwap d)ᴴ * ι)ᴴ * ((loopPairSwap d)ᴴ * ι) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc
    (loopPairSwap d), loopPairSwap_coiso, Matrix.one_mul, hι]

theorem swap_proj_false {ι : Matrix (stringWire d (pairWord false)) Xo ℂ} (hp : ι * ιᴴ = pairLoopsProj d false) :
    ((loopPairSwap d)ᴴ * ι) * ((loopPairSwap d)ᴴ * ι)ᴴ = pairLoopsProj d true := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc ι,
    hp, loopPairSwap_pairLoopsProj]
  simp only [← Matrix.mul_assoc, loopPairSwap_iso, Matrix.one_mul]
  rw [Matrix.mul_assoc, loopPairSwap_iso, Matrix.mul_one]

/-- **The product of `J` and of `J′` is associative** (Lemma 15.67, (CA4)). -/
theorem pairsMul₀_assoc (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) :
    pairsMul₀ d b ι * multiplyFirstPair (pairsMul₀ d b ι) =
      pairsMul₀ d b ι * ((1 : Matrix Xo Xo ℂ) ⊗ₖ pairsMul₀ d b ι) := by
  cases b with
  | true => exact pairsMul₀_assoc_true hι hp
  | false =>
      rw [pairsMul₀_false_eq]
      exact pairsMul₀_assoc_true (swap_iso_false hι) (swap_proj_false hp)

/-- **`ι^* 𝟙` is a left unit of the product of `J` and of `J′`.** -/
theorem pairsMul₀_left_unit (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) :
    pairsMul₀ d b ι * insertLeftUnit (pairsUnit₀ d b ι) = 1 :=
  compress_left_unit hι hp (pairLoopsProj_spec d b).2.2.2.2 (pairsMul_ones_left b)

/-- **`ι^* 𝟙` is a right unit of the product of `J` and of `J′`.** -/
theorem pairsMul₀_right_unit (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) :
    pairsMul₀ d b ι * insertRightUnit (pairsUnit₀ d b ι) = 1 :=
  compress_right_unit hι hp (pairLoopsProj_spec d b).2.2.2.2 (pairsMul_ones_right b)

end Pairs


/-! ### The product of pairs on the juxtaposed string -/

section Strings

variable {d}

variable (d) in
/-- **The product of pairs, read on the string `𝖢 𝖢 𝖢 𝖢`.** -/
def pairsMulJ (b : Bool) : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b ++ pairWord b)) ℂ :=
  (pairsMul d b).submatrix id (stringAppendEquiv d (pairWord b) (pairWord b))

variable (d) in
/-- The passage of the first pair through the letter after it, `c_{𝖢𝖢,𝖢} ⊗ 1`, on `𝖢 𝖢 𝖢 𝖢`. -/
def pairsMulG1 (b : Bool) :
    Matrix (stringWire d (pairWord b ++ pairWord b)) (stringWire d (pairWord b ++ pairWord b)) ℂ :=
  (crossX d (pairWord b) (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix
    (stringAppendEquiv d (loopWord b ++ pairWord b) (loopWord b))
    (stringAppendEquiv d (pairWord b ++ loopWord b) (loopWord b))

variable (d) in
/-- The two products of `𝖢`, `m ⊗ m`, on `𝖢 𝖢 𝖢 𝖢`. -/
def pairsMulG2 (b : Bool) : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b ++ pairWord b)) ℂ :=
  (loopMulJ d b ⊗ₖ loopMulJ d b).submatrix (stringAppendEquiv d (loopWord b) (loopWord b))
    (stringAppendEquiv d (pairWord b) (pairWord b))

variable (d) in
/-- The coordinates of `𝖢 𝖢 𝖢 𝖢` as two pairs. -/
abbrev pairJuxtSplit (b : Bool) : stringWire d (pairWord b ++ pairWord b) ≃
    (stringWire d (loopWord b) × stringWire d (loopWord b)) × (stringWire d (loopWord b) × stringWire d (loopWord b)) :=
  (stringAppendEquiv d (pairWord b) (pairWord b)).trans ((pairSplit d b).prodCongr (pairSplit d b))

variable (d) in
/-- The coordinates of `𝖢 𝖢 𝖢 𝖢` after the passage: a letter, a pair, a letter. -/
abbrev pairPassedSplit (b : Bool) : stringWire d (pairWord b ++ pairWord b) ≃
    (stringWire d (loopWord b) × stringWire d (pairWord b)) × stringWire d (loopWord b) :=
  (stringAppendEquiv d (loopWord b ++ pairWord b) (loopWord b)).trans
    ((stringAppendEquiv d (loopWord b) (pairWord b)).prodCongr (Equiv.refl _))

variable (d) in
/-- The coordinates of `𝖢 𝖢 𝖢 𝖢` before the passage: a pair, a letter, a letter. -/
abbrev pairPassingSplit (b : Bool) : stringWire d (pairWord b ++ pairWord b) ≃
    (stringWire d (pairWord b) × stringWire d (loopWord b)) × stringWire d (loopWord b) :=
  (stringAppendEquiv d (pairWord b ++ loopWord b) (loopWord b)).trans
    ((stringAppendEquiv d (pairWord b) (loopWord b)).prodCongr (Equiv.refl _))

theorem pairsMulG1_eq (b : Bool) :
    pairsMulG1 d b = (stringCross d (pairWord b) (loopWord b) ⊗ₖ
      (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix (pairPassedSplit d b)
        (pairPassingSplit d b) := by
  ext x y
  rfl

theorem pairsMulG2_eq (b : Bool) :
    pairsMulG2 d b = (loopMul d b ⊗ₖ loopMul d b).submatrix (pairSplit d b) (pairJuxtSplit d b) := by
  ext x y
  rfl

theorem pairsMulJ_eq (b : Bool) :
    pairsMulJ d b = ((loopMul d b ⊗ₖ loopMul d b) *
      (pairCrossSplit d b ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix
        (pairRegroupOut _) (pairRegroupIn _)).submatrix (pairSplit d b) (pairJuxtSplit d b) := by
  rw [pairsMulJ, pairsMul_eq_compose, loopPairCompose_eq]
  rfl

theorem pairCross_regroup (b : Bool) :
    (stringCross d (pairWord b) (loopWord b) ⊗ₖ
      (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix (pairPassedSplit d b)
        (pairPassingSplit d b) =
    ((pairCrossSplit d b ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix
        (pairRegroupOut _) (pairRegroupIn _)).submatrix (pairJuxtSplit d b) (pairJuxtSplit d b) := by
  ext ⟨x1, x2, x3, x4, x5, x6, x7, x8, ⟨⟩⟩ ⟨y1, y2, y3, y4, y5, y6, y7, y8, ⟨⟩⟩
  rfl

/-- **The product of pairs on `𝖢 𝖢 𝖢 𝖢` is the passage of the first pair through the letter after it, followed by
the two products of `𝖢`.** -/
theorem pairsMulG_eq (b : Bool) : pairsMulG2 d b * pairsMulG1 d b = pairsMulJ d b := by
  rw [pairsMulG1_eq, pairsMulG2_eq, pairsMulJ_eq, pairCross_regroup]
  exact Matrix.submatrix_mul_equiv _ _ _ _ _

/-- **The product of pairs is realisable.** -/
theorem bankMap_pairsMulJ (b : Bool) :
    BankMap (BankWire.string d (pairWord b ++ pairWord b)) (BankWire.string d (pairWord b)) (pairsMulJ d b) := by
  rw [← pairsMulG_eq]
  have h0 : BankMap ((BankWire.string d (pairWord b)).tens (BankWire.string d (loopWord b)))
      ((BankWire.string d (loopWord b)).tens (BankWire.string d (pairWord b)))
      (stringCross d (pairWord b) (loopWord b)) :=
    BankMap.of_mem ((stringWireA d (loopWord b)).stringPass_mem (pairWord b))
  have hc : BankMap (BankWire.string d (pairWord b ++ loopWord b)) (BankWire.string d (loopWord b ++ pairWord b))
      (crossX d (pairWord b) (loopWord b)) :=
    (bankMap_toPair d (bankMap_ofPair d h0)).congr rfl
  have h1' := bankMap_juxt d hc (BankMap.id (BankWire.string d (loopWord b)))
  have h1 : BankMap (BankWire.string d (pairWord b ++ pairWord b)) (BankWire.string d (pairWord b ++ pairWord b))
      (pairsMulG1 d b) := h1'
  have h2 : BankMap (BankWire.string d (pairWord b ++ pairWord b)) (BankWire.string d (pairWord b))
      (pairsMulG2 d b) :=
    bankMap_juxt d (bankMap_loopMulJ d b) (bankMap_loopMulJ d b)
  exact h1.comp h2

end Strings


/-! ### The Gram of the product and the laws of `J` and `J′` -/

section Special

variable {d}

theorem pairsMulJ_sandwich (b : Bool) (E : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ) :
    pairsMulJ d b * (E ⊗ₖ E).submatrix (stringAppendEquiv d (pairWord b) (pairWord b))
        (stringAppendEquiv d (pairWord b) (pairWord b)) * (pairsMulJ d b)ᴴ =
      pairsMul d b * (E ⊗ₖ E) * (pairsMul d b)ᴴ := by
  rw [pairsMulJ, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

variable {b : Bool} {r : ℕ} {ι : Matrix (stringWire d (pairWord b)) (Fin r) ℂ}

/-- **The Gram of the product of `J` and of `J′` is a positive multiple of the identity**, by finite type: it is a
positive map of finite type, invertible since the product has a right inverse. -/
theorem pairsMul₀_gram (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) :
    ∃ c : ℝ, 0 < c ∧ pairsMul₀ d b ι * (pairsMul₀ d b ι)ᴴ = (c : ℂ) • 1 := by
  set m0 := pairsMul₀ d b ι with hm0
  set Tm := m0 * m0ᴴ with hTm
  have hR := pairsMul₀_right_unit hι hp
  set R := insertRightUnit (pairsUnit₀ d b ι)
  have psd : Tm.PosSemidef := by
    have : Tm = (m0ᴴ)ᴴ * m0ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [this]
    exact posSemidef_conjTranspose_mul_self _
  have hZ := pairLoopsProj_spec d b
  have hZb : BankMap (BankWire.string d (pairWord b)) (BankWire.string d (pairWord b)) (pairLoopsProj d b) :=
    BankMap.of_mem hZ.2.2.2.1
  set H := pairLoopsProj d b * pairsMul d b * (pairLoopsProj d b ⊗ₖ pairLoopsProj d b) * (pairsMul d b)ᴴ *
    pairLoopsProj d b with hH
  have hHb : BankMap (BankWire.string d (pairWord b)) (BankWire.string d (pairWord b)) H := by
    have h := (((hZb.comp (bankMap_pairsMulJ b).adj).comp (bankMap_juxt d hZb hZb)).comp
      (bankMap_pairsMulJ b)).comp hZb
    refine h.congr ?_
    calc _ = pairLoopsProj d b * (pairsMulJ d b * (pairLoopsProj d b ⊗ₖ pairLoopsProj d b).submatrix
          (stringAppendEquiv d (pairWord b) (pairWord b)) (stringAppendEquiv d (pairWord b) (pairWord b)) *
          (pairsMulJ d b)ᴴ) * pairLoopsProj d b := by simp only [Matrix.mul_assoc]
      _ = pairLoopsProj d b * (pairsMul d b * (pairLoopsProj d b ⊗ₖ pairLoopsProj d b) * (pairsMul d b)ᴴ) *
          pairLoopsProj d b := by rw [pairsMulJ_sandwich]
      _ = H := by simp only [hH, Matrix.mul_assoc]
  have hfin : SymPlGH.Evaluation.Frames.FinitePowerRays H := finitePowerRays_of_bankMap d hHb
  have hZι : pairLoopsProj d b * ι = ι := by rw [← hp, Matrix.mul_assoc, hι, Matrix.mul_one]
  have hιZ : ιᴴ * pairLoopsProj d b = ιᴴ := by
    have := congrArg Matrix.conjTranspose hZι
    rwa [Matrix.conjTranspose_mul, hZ.1] at this
  have hZZ : pairLoopsProj d b * pairLoopsProj d b = pairLoopsProj d b := hZ.2.1
  have hcomm : H * (ι * ιᴴ) = ι * ιᴴ * H := by
    rw [hp]
    simp only [hH, Matrix.mul_assoc, hZZ]
    rw [← Matrix.mul_assoc (pairLoopsProj d b) (pairLoopsProj d b), hZZ]
  have hT : Tm = ιᴴ * H * ι := by
    rw [hTm, hm0, pairsMul₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose]
    simp only [hH, Matrix.mul_assoc]
    rw [hZι, ← Matrix.mul_assoc ιᴴ (pairLoopsProj d b), hιZ, ← hp, Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  have hfinT : SymPlGH.Evaluation.Frames.FinitePowerRays Tm := by
    rw [hT]
    exact SymPlGH.Evaluation.Ordinary.finitePowerRays_compress hfin ι hι hcomm
  have hRm : m0 * R = 1 := hR
  rcases SymPlGH.Evaluation.Frames.powers_rule psd hfinT with h0 | ⟨c, hc, P, hP, hcP⟩
  · have hm : m0ᴴ = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [Matrix.conjTranspose_conjTranspose]
      exact h0
    have h1 : (1 : Matrix (Fin r) (Fin r) ℂ) = 0 := by
      have := congrArg Matrix.conjTranspose hRm
      rw [Matrix.conjTranspose_mul, hm, Matrix.mul_zero, Matrix.conjTranspose_one] at this
      exact this.symm
    refine ⟨1, one_pos, ?_⟩
    rw [h0, h1, smul_zero]
  · refine ⟨c, hc, ?_⟩
    have hg : ((m0ᴴ * (1 - P))ᴴ * (m0ᴴ * (1 - P))) = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc m0, ← hTm, hcP, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.hermitian,
        Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, hP.idempotent, sub_self, smul_zero, Matrix.mul_zero]
    have h0 : m0ᴴ * (1 - P) = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hg
    have hP1 : P = 1 := by
      have e : (1 : Matrix (Fin r) (Fin r) ℂ) - P = Rᴴ * (m0ᴴ * (1 - P)) := by
        rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hRm, Matrix.conjTranspose_one, Matrix.one_mul]
      rw [h0, Matrix.mul_zero, sub_eq_zero] at e
      exact e.symm
    rw [hcP, hP1]

/-- **The normalised product of `J` and of `J′` has the laws of a special dagger Frobenius algebra** (Lemma 15.67,
(CA4)): for the positive number `c` of its Gram, `c^{-1/2} ι^* v (ι ⊗ ι)` with the unit `c^{1/2} ι^* 𝟙`. -/
theorem pairs_laws (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) {c : ℝ} (hc : 0 < c)
    (hg : pairsMul₀ d b ι * (pairsMul₀ d b ι)ᴴ = (c : ℂ) • 1) :
    SpecialDaggerFrobeniusMatrix ((((Real.sqrt c : ℝ) : ℂ))⁻¹ • pairsMul₀ d b ι)
      (((Real.sqrt c : ℝ) : ℂ) • pairsUnit₀ d b ι) 1 := by
  set s : ℂ := ((Real.sqrt c : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have hss : s⁻¹ * star s⁻¹ * (c : ℂ) = 1 := by
    rw [hs, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hc.le, inv_mul_cancel₀ (by exact_mod_cast hc.ne')]
  refine specialDaggerFrobenius_of_assoc_unit_special _ _ ?_ ?_ ?_ ?_
  · rw [insertLeftUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul,
      pairsMul₀_left_unit hι hp]
  · rw [insertRightUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul,
      pairsMul₀_right_unit hι hp]
  · rw [multiplyFirstPair_smul, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, pairsMul₀_assoc hι hp]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hg, smul_smul, smul_smul, hss, one_smul]

end Special

/-! ### The product and the unit of pairs as maps of `𝔉₁` -/

section Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The product of pairs, read on the juxtaposed string, is a map of `𝔉₁`**: the passage of the first pair through
the letter after it, followed by the two products of `𝖢`. -/
theorem pairsMulJ_fineMap (b : Bool) :
    FineMap M d sort pc FP (pairWord b ++ pairWord b) (pairWord b) (pairsMulJ d b) := by
  rw [← pairsMulG_eq]
  have h1' := FineMap.juxt (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP)
    (fineMap_crossX (pairWord b) (loopWord b)) (FineMap.id (loopWord b))
  have h1 : FineMap M d sort pc FP (pairWord b ++ pairWord b) (pairWord b ++ pairWord b) (pairsMulG1 d b) := h1'
  have h2' := FineMap.juxt (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP)
    (loopMulJ_fineMap b) (loopMulJ_fineMap b)
  have h2 : FineMap M d sort pc FP (pairWord b ++ pairWord b) (pairWord b) (pairsMulG2 d b) := h2'
  exact FineMap.comp h1 h2

/-- **The unit `𝟙` of pairs is a map of `𝔉₁`**: the juxtaposition of the units of the two letters. -/
theorem pairOnes_fineMap (b : Bool) : FineMap M d sort pc FP [] (pairWord b) (pairOnes d b) := by
  have h := FineMap.juxt (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (loopOnes_fineMap b)
    (loopOnes_fineMap b)
  refine (congrArg (FineMap M d sort pc FP [] (pairWord b)) ?_).mp h
  ext z u
  show (1 : ℂ) * 1 = 1
  rw [mul_one]

/-- The compression of the product of pairs, read on the juxtaposed string, is `ι^* v (ι ⊗ ι)`. -/
theorem compress_pairsMulJ {b : Bool} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (ι : Matrix (stringWire d (pairWord b)) Xo ℂ) :
    ιᴴ * pairsMulJ d b * (ι ⊗ₖ ι).submatrix (stringAppendEquiv d (pairWord b) (pairWord b)) id =
      pairsMul₀ d b ι := by
  rw [pairsMulJ, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, ← Matrix.mul_assoc]
  rfl

end Fine

end SymPlGH.Paper.Section15Steps
