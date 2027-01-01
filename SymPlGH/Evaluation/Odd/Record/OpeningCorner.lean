module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorIso
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjoint
public import SymPlGH.Evaluation.Odd.Chains.CornerInflate
public import SymPlGH.Evaluation.Odd.Fine.CarrierBim

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opening by the record reference restricted to one central summand (Lemma 15.17)

Lemmas 13.19, 15.16 and 15.17 (the opening `F(Y) = K ⊗ Y`), Section 15.

Let `R` be a record datum whose product, read in `ℂ`, is a special dagger Frobenius product `m`
(entrywise, `hm`). Then:

* `RecordDatum.mem_refAlgebra_iff`: the reference of the record in `ℂ` (the span of the left
  multiplications) is the algebra `regularAlg m` of matrices commuting with the right
  multiplications. A left multiplication commutes with right multiplications by associativity; a
  matrix `T` commuting with them is the left multiplication by `T 1`
  (`eq_sum_leftMulC_of_mem_regularAlg`), by the unit law.
* `RecordDatum.openingStarHom`: for a central projection `p = V Vᴴ` of the reference with
  orthonormal coordinates `V`, the compression `a ↦ Vᴴ a V` onto the corner, a surjective unital
  star homomorphism (`openingStarHom_surjective`) with central support `p`
  (`openingSupport`: both normalized traces are matrix traces, and the corner trace is the trace
  cut by `p`). So the pullback of `BimPullback`, `BimPullbackUnit` carries bimodules over the corner
  to bimodules over the record reference, with unitary tensorators and an isometric unit comparison
  onto `p R`.
* `RecordDatum.openedRight_eq_submatrix`: the record right action on a one-letter opened word is the
  right action `cᴴ (1 ⊗ R_(a η)) c` of the opened carrier whose passage is the record passage of the
  letter, in the coordinates of the word.
* `RecordDatum.openingWire`: the opened carrier at the component `p`, pulled back to the record
  reference, maps into the opened letter of the record by `V ⊗ 1`, a bimodule map
  (left and right actions intertwined), isometric (`openingWire_isometry`) with range projection
  `p ⊗ 1` (`mat_openingWire_range`): the opened wire is the `p`-summand of the opened letter.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {m : Matrix R.Reg (R.Reg × R.Reg) ℂ} {η : Matrix R.Reg Unit ℂ}
  (lawsC : SpecialDaggerFrobeniusMatrix m η 1)
  (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b))

section Reference

include hm in
/-- Entries of complex left multiplication are sums of the regular product against the image of `x`.
-/
theorem leftMulC_apply_of (x : R.Reg → L.K) (i b : R.Reg) :
    R.leftMulC x i b = ∑ a, m i (a, b) * L.complexEmbedding (x a) := by
  simp [leftMulC, leftMul, map_sum, map_mul, hm]

include laws hm in
/-- Associativity of the regular product `m`, in entries. -/
theorem mul_assoc_of (i a b c : R.Reg) :
    ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c) := by
  have h := congrArg L.complexEmbedding (laws.mul_assoc i a b c)
  simpa [map_sum, map_mul, hm] using h

include laws hm in
/-- The unit vector is a left unit for the regular product `m`, in entries. -/
theorem unit_mul_of (i b : R.Reg) :
    ∑ a, R.unitVecC a * m i (a, b) = if i = b then 1 else 0 := by
  have h := congrArg L.complexEmbedding (laws.unit_mul i b)
  simp only [map_sum, map_mul, apply_ite L.complexEmbedding, map_one, map_zero, hm] at h
  exact h

include laws hm in
/-- **A left multiplication commutes with the right multiplications.** -/
theorem leftMulC_mem_regularAlg (x : R.Reg → L.K) : R.leftMulC x ∈ regularAlg m lawsC := by
  rw [mem_regularAlg]
  ext i ⟨a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, leftMulC_apply_of hm]
  have e : ∀ c, ∑ t, m i (c, t) * m t (a, b) = ∑ s, m i (s, b) * m s (c, a) :=
    fun c => (mul_assoc_of laws hm i c a b).symm
  calc ∑ t, (∑ c, m i (c, t) * L.complexEmbedding (x c)) * m t (a, b)
      = ∑ c, L.complexEmbedding (x c) * ∑ t, m i (c, t) * m t (a, b) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c, L.complexEmbedding (x c) * ∑ s, m i (s, b) * m s (c, a) := by simp_rw [e]
    _ = ∑ s, m i (s, b) * ∑ c, m s (c, a) * L.complexEmbedding (x c) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include laws hm in
/-- **A matrix commuting with the right multiplications is a left multiplication**, by its value
at the unit. -/
theorem eq_sum_leftMulC_of_mem_regularAlg {T : Matrix R.Reg R.Reg ℂ} (hT : T ∈ regularAlg m lawsC) :
    T = ∑ s, (T *ᵥ R.unitVecC) s • R.leftMulC (Pi.single s 1) := by
  rw [mem_regularAlg] at hT
  have h : ∀ i a b, ∑ t, T i t * m t (a, b) = ∑ s, m i (s, b) * T s a := by
    intro i a b
    have h := congrFun (congrFun hT i) (a, b)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  ext i b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, leftMulC_apply_of hm, Matrix.mulVec,
    dotProduct]
  have hs : ∀ s, ∑ a, m i (a, b) * L.complexEmbedding ((Pi.single s (1 : L.K) : R.Reg → L.K) a) =
      m i (s, b) := by
    intro s
    rw [Finset.sum_eq_single s]
    · simp
    · intro c _ hc
      simp [Pi.single_eq_of_ne hc]
    · simp
  simp only [hs]
  calc T i b = ∑ t, T i t * ∑ a, R.unitVecC a * m t (a, b) := by
        simp only [unit_mul_of laws hm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
    _ = ∑ a, R.unitVecC a * ∑ t, T i t * m t (a, b) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, R.unitVecC a * ∑ s, m i (s, b) * T s a := by simp_rw [h]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include hm in
/-- **The record reference in `ℂ` is the algebra of matrices commuting with right
multiplications.** -/
theorem mem_refAlgebra_iff {T : Matrix R.Reg R.Reg ℂ} :
    T ∈ R.refAlgebra laws ↔ T ∈ regularAlg m lawsC := by
  constructor
  · intro hT
    change T ∈ Submodule.span ℂ (Set.range R.leftMulC) at hT
    induction hT using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      exact leftMulC_mem_regularAlg laws lawsC hm x
    | zero => exact (regularAlg m lawsC).zero_mem
    | add y z _ _ h1 h2 => exact (regularAlg m lawsC).add_mem h1 h2
    | smul c y _ h1 => exact (regularAlg m lawsC).smul_mem h1 c
  · intro hT
    rw [eq_sum_leftMulC_of_mem_regularAlg laws lawsC hm hT]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

include hm in
/-- The reference algebra is contained in the regular algebra of `m`. -/
theorem refAlgebra_le : R.refAlgebra laws ≤ regularAlg m lawsC :=
  fun _ h => (mem_refAlgebra_iff laws lawsC hm).1 h

end Reference

section Corner

variable {r : ℕ} {V : Matrix R.Reg (Fin r) ℂ} (hV : CornerData (regularAlg m lawsC) V)

/-- **The compression of the record reference onto the corner** at the central projection
`V Vᴴ`. -/
def openingStarHom : R.refAlgebra laws →⋆ₐ[ℂ] cornerAlg hV :=
  (cornerStarHom hV).comp (StarSubalgebra.inclusion (refAlgebra_le laws lawsC hm))

/-- The opening star homomorphism is surjective. -/
theorem openingStarHom_surjective : Function.Surjective (openingStarHom laws lawsC hm hV) := by
  intro x
  obtain ⟨T, hT⟩ := cornerStarHom_surjective hV x
  exact ⟨⟨T, (mem_refAlgebra_iff laws lawsC hm).2 T.2⟩, hT⟩

/-- **The central support of the compression is the projection `V Vᴴ`.** -/
def openingSupport (hp : V * Vᴴ ∈ regularAlg m lawsC) :
    PullSupport (R.refFrobenius laws) (cornerRefFrobenius hV) (openingStarHom laws lawsC hm hV) where
  p := ⟨V * Vᴴ, (mem_refAlgebra_iff laws lawsC hm).2 hp⟩
  central a := Subtype.ext (hV.central a (refAlgebra_le laws lawsC hm a.2))
  map_p := BimCat.cornerLin_pA (hV := hV) (hp := hp)
  tau a := by
    have h := BimCat.tau_pA (F := matrixRefFrobenius (regularAlg m lawsC))
      (Fo := cornerRefFrobenius hV) (hp := hp)
      (StarSubalgebra.inclusion (refAlgebra_le laws lawsC hm) a)
    rw [regular_tau lawsC] at h
    rw [refFrobenius_tau]
    exact h

end Corner

section Wire

variable {lawsC}
variable {r : ℕ} {V : Matrix R.Reg (Fin r) ℂ} {hV : CornerData (regularAlg m lawsC) V}
  {hp : V * Vᴴ ∈ regularAlg m lawsC} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  (D : OpenedCarrierData lawsC std hV hp) (w : Fin R.letters) (e : Fin (R.letterDim w) ≃ D.Y)

/-- The coordinates of the one-letter word, as the carrier of the opened carrier. -/
def wordCarrierEquiv : WordIdx R.letterDim [w] ≃ D.Y := (Equiv.prodPUnit _).trans e

/-- The coordinates of the opened one-letter word, as those of the opened carrier. -/
def openedWordEquiv : R.Reg × WordIdx R.letterDim [w] ≃ R.Reg × D.Y :=
  Equiv.prodCongr (Equiv.refl _) (wordCarrierEquiv D w e)

/-- The coordinates of the passage of the one-letter word. -/
def passWordEquiv : WordIdx R.letterDim [w] × R.Reg ≃ D.Y × R.Reg :=
  Equiv.prodCongr (wordCarrierEquiv D w e) (Equiv.refl _)

variable {D w e}
variable (hpass : ∀ y' v u y, L.complexEmbedding (R.passage w (y', v) (u, y)) = D.c (e y', v) (u, e y))
  (hη : ∀ i, η i () = R.unitVecC i)

include hpass in
/-- The passage matrix of a one-letter word is the chart's passage reindexed. -/
theorem wordPassC_c_eq : (R.wordPassC laws [w]).c = D.c.submatrix (passWordEquiv D w e) (openedWordEquiv D w e) := by
  ext ⟨⟨y, ⟨⟩⟩, v⟩ ⟨u, ⟨z, ⟨⟩⟩⟩
  change L.complexEmbedding (((R.refPassage laws w).cable (RefPassage.trivial R.Reg L.K)).c
    ((y, ()), v) (u, (z, ()))) = D.c (e y, v) (u, e z)
  rw [RefPassage.cable_c_apply]
  simp only [RefPassage.trivial, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact hpass y v u z

/-- The inverse passage of a one-letter word is the conjugate transpose of its passage. -/
theorem wordPassC_cinv_eq : (R.wordPassC laws [w]).cinv = ((R.wordPassC laws [w]).c)ᴴ := by
  change (wordPassage (R.refPassage laws) [w]).cinv.map L.complexEmbedding =
    ((wordPassage (R.refPassage laws) [w]).c.map L.complexEmbedding)ᴴ
  rw [R.unitary_word laws [w], laws.map_adj]

include hm in
/-- Right multiplication in the complex regular algebra is the Frobenius right multiplication by the
column of `z`. -/
theorem rightMulR_regC_eq (z : R.Reg → ℂ) :
    rightMulR (R.regC laws) z = frobRight m (Matrix.of fun k (_ : Unit) => z k) := by
  ext i a
  simp [rightMulR, frobRight, RegAlgebra.mapRing, regAlgebra, hm]

/-- The Kronecker product with the identity of the word is the Kronecker product with the identity
of the carrier, in the coordinates of the word. -/
theorem kron_one_word_eq {n : Type} [Fintype n] [DecidableEq n] (a : Matrix R.Reg n ℂ) :
    a ⊗ₖ (1 : Matrix (WordIdx R.letterDim [w]) (WordIdx R.letterDim [w]) ℂ) =
      (a ⊗ₖ (1 : Matrix D.Y D.Y ℂ)).submatrix (openedWordEquiv D w e)
        (Equiv.prodCongr (Equiv.refl n) (wordCarrierEquiv D w e)) := by
  ext ⟨i, ⟨y, ⟨⟩⟩⟩ ⟨j, ⟨y', ⟨⟩⟩⟩
  simp [openedWordEquiv, wordCarrierEquiv, Matrix.one_apply, e.injective.eq_iff]

/-- The identity of a one-letter word tensored with `X` is the chart's identity tensored with `X`,
reindexed. -/
theorem one_kron_word_eq (X : Matrix R.Reg R.Reg ℂ) :
    (1 : Matrix (WordIdx R.letterDim [w]) (WordIdx R.letterDim [w]) ℂ) ⊗ₖ X =
      ((1 : Matrix D.Y D.Y ℂ) ⊗ₖ X).submatrix (passWordEquiv D w e) (passWordEquiv D w e) := by
  ext ⟨⟨y, ⟨⟩⟩, i⟩ ⟨⟨y', ⟨⟩⟩, j⟩
  simp [passWordEquiv, wordCarrierEquiv, Matrix.one_apply, e.injective.eq_iff]

include hm hpass hη in
/-- **The record right action on the opened letter is that of the opened carrier**, in the
coordinates of the word. -/
theorem openedRight_eq_submatrix (a : Matrix R.Reg R.Reg ℂ) :
    R.openedRight laws [w] a =
      (Fine.openedRight m η D.c a).submatrix (openedWordEquiv D w e) (openedWordEquiv D w e) := by
  have hz : (Matrix.of fun k (_ : Unit) => (a *ᵥ R.unitVecC) k) = a * η := by
    ext k u
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, hη]
  change (R.wordPassC laws [w]).cinv * ((1 : Matrix _ _ ℂ) ⊗ₖ rightMulR (R.regC laws) (a *ᵥ R.unitVecC)) *
    (R.wordPassC laws [w]).c = _
  rw [wordPassC_cinv_eq laws, wordPassC_c_eq laws hpass, rightMulR_regC_eq laws hm, hz,
    one_kron_word_eq, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

end Wire

section WireMap

variable {lawsC}
variable {r : ℕ} {V : Matrix R.Reg (Fin r) ℂ} {hV : CornerData (regularAlg m lawsC) V}
  {hp : V * Vᴴ ∈ regularAlg m lawsC} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {D : OpenedCarrierData lawsC std hV hp} {w : Fin R.letters} {e : Fin (R.letterDim w) ≃ D.Y}

variable (D w e) in
/-- The matrix of the inclusion of the opened carrier at the component into the opened letter:
`V ⊗ 1` in the coordinates of the word. -/
def openingWireMat : Matrix (R.Reg × WordIdx R.letterDim [w]) (Fin r × D.Y) ℂ :=
  (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)).submatrix (openedWordEquiv D w e) id

include hp in
/-- The range projection `V Vᴴ ⊗ 1` commutes with the opened right action. -/
theorem proj_kron_openedRight_comm (S : Matrix R.Reg R.Reg ℂ) :
    ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * Fine.openedRight m η D.c S =
      Fine.openedRight m η D.c S * ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
  rw [openedRight_eq_rightActM D.cu D.cu' D.passMul]
  exact kron_comm_rightActM lawsC hp _ _

/-- The range projection `V Vᴴ ⊗ 1` fixes `V ⊗ 1`. -/
theorem proj_kron_V : ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) =
    V ⊗ₖ (1 : Matrix D.Y D.Y ℂ) := by
  rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hV.iso, Matrix.mul_one]

/-- The right action of a corner element on the opened carrier, composed with `V ⊗ 1`, depends
only on the element: a preimage `T` and the element `a` of the reference give the same map. -/
theorem openedRight_corner_eq {T a : Matrix R.Reg R.Reg ℂ} (hT : T ∈ regularAlg m lawsC)
    (ha : a ∈ regularAlg m lawsC) (h : Vᴴ * T * V = Vᴴ * a * V) :
    ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * Fine.openedRight m η D.c T * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) =
      Fine.openedRight m η D.c a * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
  have hTa : T * (V * Vᴴ) = a * (V * Vᴴ) := by
    have e := Supported.mul_pA_eq (hV := hV) (hp := hp) ⟨T, hT⟩ ⟨a, ha⟩ (by
      change Vᴴ * T * V = Vᴴ * a * V; exact h)
    exact congrArg Subtype.val e
  have hpass : Fine.openedRight m η D.c (V * Vᴴ) = (V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) := D.pass
  have e1 : ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * Fine.openedRight m η D.c T =
      Fine.openedRight m η D.c (T * (V * Vᴴ)) := by
    rw [Fine.openedRight_mul lawsC D.cu' hT, hpass]
  have e2 : ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * Fine.openedRight m η D.c a =
      Fine.openedRight m η D.c (a * (V * Vᴴ)) := by
    rw [Fine.openedRight_mul lawsC D.cu' ha, hpass]
  rw [e1, hTa, ← e2, proj_kron_openedRight_comm a, Matrix.mul_assoc, proj_kron_V]

private theorem submatrix_id_mul' {a b c d : Type*} [Fintype b] (A : Matrix a b ℂ) (B : Matrix b c ℂ) (f : d → a) :
    A.submatrix f id * B = (A * B).submatrix f id := by
  ext i j
  simp [Matrix.mul_apply]

include hV in
/-- The opening wire matrix intertwines the left actions of the reference and of the corner. -/
theorem openingWireMat_left {T a : Matrix R.Reg R.Reg ℂ} (ha : a ∈ regularAlg m lawsC)
    (h : Vᴴ * T * V = Vᴴ * a * V) :
    openingWireMat D w e * ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) =
      (a ⊗ₖ (1 : Matrix (WordIdx R.letterDim [w]) (WordIdx R.letterDim [w]) ℂ)) * openingWireMat D w e := by
  rw [h, kron_one_word_eq (D := D) (e := e),
    show (Equiv.refl R.Reg).prodCongr (wordCarrierEquiv D w e) = openedWordEquiv D w e from rfl,
    openingWireMat, submatrix_id_mul',
    Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
  congr 2
  rw [show V * (Vᴴ * a * V) = V * Vᴴ * a * V by simp only [Matrix.mul_assoc], hV.central _ ha]
  simp only [Matrix.mul_assoc]
  rw [hV.iso, Matrix.mul_one]

include hm in
/-- The opening wire matrix intertwines the opened right actions of the reference and of the corner.
-/
theorem openingWireMat_right
    (hpass : ∀ y' v u y, L.complexEmbedding (R.passage w (y', v) (u, y)) = D.c (e y', v) (u, e y))
    (hη : ∀ i, η i () = R.unitVecC i) {T a : Matrix R.Reg R.Reg ℂ} (hT : T ∈ regularAlg m lawsC)
    (ha : a ∈ regularAlg m lawsC) (h : Vᴴ * T * V = Vᴴ * a * V) :
    openingWireMat D w e * ((Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * Fine.openedRight m η D.c T *
        (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ))) =
      R.openedRight laws [w] a * openingWireMat D w e := by
  rw [openedRight_eq_submatrix laws hm hpass hη, openingWireMat, submatrix_id_mul',
    Matrix.submatrix_mul_equiv]
  congr 1
  rw [← openedRight_corner_eq (D := D) hT ha h,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

variable (lawsC D w e) in
/-- **The opened wire at the component inside the opened letter** (Lemma 15.16): the
opened carrier at `V Vᴴ`, pulled back to the record reference, maps into the opened one-letter word
by `V ⊗ 1`, a map of bimodules. -/
def openingWire
    (hpass : ∀ y' v u y, L.complexEmbedding (R.passage w (y', v) (u, y)) = D.c (e y', v) (u, e y))
    (hη : ∀ i, η i () = R.unitVecC i) :
    BimCat.pullObj (openingStarHom laws lawsC hm hV) D.letter ⟶ R.openedObj laws [w] :=
  ⟨openingWireMat D w e, fun a =>
      openingWireMat_left (D := D) (e := e) (refAlgebra_le laws lawsC hm a.2)
        (Supported.pre_spec (hV := hV) (openingStarHom laws lawsC hm hV a)),
    fun b =>
      openingWireMat_right laws hm hpass hη
        (Supported.pre (hV := hV) (openingStarHom laws lawsC hm hV (unop b))).2
        (refAlgebra_le laws lawsC hm (unop b).2)
        (Supported.pre_spec (hV := hV) (openingStarHom laws lawsC hm hV (unop b)))⟩

variable (hpass : ∀ y' v u y, L.complexEmbedding (R.passage w (y', v) (u, y)) = D.c (e y', v) (u, e y))
  (hη : ∀ i, η i () = R.unitVecC i)

private theorem submatrix_mul_id' {a b c d f : Type*} [Fintype b] (A : Matrix a b ℂ) (B : Matrix b c ℂ) (u : d → a)
    (v : f → c) : A.submatrix u id * B.submatrix id v = (A * B).submatrix u v := by
  ext i j
  simp [Matrix.mul_apply]

/-- **The inclusion of the opened wire is isometric.** -/
theorem openingWire_isometry :
    openingWire laws lawsC hm D w e hpass hη ≫ BimCat.adj (openingWire laws lawsC hm D w e hpass hη) = 𝟙 _ := by
  apply BimHom.ext
  change (openingWireMat D w e)ᴴ * openingWireMat D w e = 1
  rw [openingWireMat, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, hV.iso, one_kronecker_one,
    Matrix.submatrix_id_id]

/-- **Its range is the summand cut by the central projection**: the range projection is the left
action of `V Vᴴ` on the opened letter. -/
theorem mat_openingWire_range :
    (BimCat.mat (BimCat.adj (openingWire laws lawsC hm D w e hpass hη) ≫
        openingWire laws lawsC hm D w e hpass hη) :
      Matrix (R.Reg × WordIdx R.letterDim [w]) (R.Reg × WordIdx R.letterDim [w]) ℂ) =
      (V * Vᴴ) ⊗ₖ (1 : Matrix (WordIdx R.letterDim [w]) (WordIdx R.letterDim [w]) ℂ) := by
  change openingWireMat D w e * (openingWireMat D w e)ᴴ = _
  rw [openingWireMat, conjTranspose_submatrix, submatrix_mul_id',
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
    kron_one_word_eq (D := D) (e := e)]
  rfl

end WireMap

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
