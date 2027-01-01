module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorCoherence

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit of the opened tensor product (Lemma 13.19 and Section 43)

Lemma 13.19 (the reference is a special dagger Frobenius algebra in orthonormal coordinates; its
unit functional is the regular trace), Section 43 (the regular bimodule is the unit of the balanced
product).

* `unitVec_trace`: `⟨1, a 1⟩ = Tr a` for every element `a` of the reference (`frobForm_eq_trace`).
* `openedUnitIso : unitObj ≅ F([])`: the Frobenius basis `b_l` sent to `b_l 1`, a unitary map of bimodules: the
  coordinates of the reference are orthonormal for the regular trace, which is the Frobenius trace
  (`refFrobenius_tau`).
* `openedTensorIso_leftUnitor`, `openedTensorIso_rightUnitor`: the opened tensor product is coherent with the
  unitors of `BimCat`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix CategoryTheory MonoidalCategory OrderedCoordinateMatrix MulOpposite
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Generic

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Right multiplication by `z` is the combination of the right multiplications by the basis
vectors. -/
theorem rightMulR_eq_sum (A : RegAlgebra Λ 𝕜) (z : Λ → 𝕜) :
    rightMulR A z = ∑ t, z t • rightMulR A (Pi.single t 1) := by
  ext i a
  simp only [rightMulR, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t]
  · simp [mul_comm]
  · intro b _ hb; simp [hb]
  · simp

/-- The right action through a passage at `z` is the combination of the right actions at the basis
vectors. -/
theorem passRightAct_eq_sum (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (z : Λ → 𝕜) :
    passRightAct A P z = ∑ t, z t • passRightAct A P (Pi.single t 1) := by
  unfold passRightAct
  rw [rightMulR_eq_sum, kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The multiplication map into a word followed by the empty word, after a column of the reference. -/
theorem jt_unit_mul_kron (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) {k : Type} [Fintype k]
    (Φ : Matrix (Λ × Unit) k 𝕜) :
    jt A P Unit * ((1 : Matrix (Λ × Y) (Λ × Y) 𝕜) ⊗ₖ Φ) =
      Matrix.of fun q c => passRightAct A P (fun t => Φ (t, ()) c.2) (q.1, q.2.1) c.1 := by
  ext ⟨i, y, s⟩ ⟨⟨p, x⟩, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (p, x)]
  · rw [Matrix.of_apply, passRightAct_eq_sum, Matrix.sum_apply, Fintype.sum_prod_type]
    simp only [jt, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.smul_apply,
      smul_eq_mul, Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [mul_comm]
  · intro b _ hb
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [kroneckerMap_apply, Matrix.one_apply_ne hb, zero_mul, mul_zero]
  · simp

/-- In a regular algebra over `ℂ`, left multiplication by `y` applied to `v` equals right
multiplication by `v` applied to `y`. -/
theorem leftMulR_mulVec_eq (A : RegAlgebra Λ ℂ) (y v : Λ → ℂ) : leftMulR A y *ᵥ v = rightMulR A v *ᵥ y := by
  ext i
  simp only [leftMulR, rightMulR, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The unit functional is the trace**: `⟨1, a 1⟩ = Tr a` on the reference. -/
theorem unitVec_trace {a : Matrix R.Reg R.Reg ℂ} (ha : a ∈ R.refAlgebra laws) :
    Star.star R.unitVecC ⬝ᵥ (a *ᵥ R.unitVecC) = a.trace := by
  change a ∈ Submodule.span ℂ (Set.range R.leftMulC) at ha
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    rw [leftMulC_mulVec_unit laws, leftMulC, ← frobForm_eq_trace laws, frobForm]
    simp [dotProduct, map_sum, map_mul, laws.conj_embedding, vecC]
  | zero => simp
  | add y z _ _ h1 h2 => rw [Matrix.add_mulVec, dotProduct_add, h1, h2, Matrix.trace_add]
  | smul c y _ h1 => rw [Matrix.smul_mulVec, dotProduct_smul, h1, Matrix.trace_smul]

/-- The Frobenius basis sent to the coordinates of its value at the unit. -/
def openedUnitColumns : Matrix (R.openedObj laws []).bim.ι (Fin (R.refFrobenius laws).k) ℂ :=
  Matrix.of fun p l => (((R.refFrobenius laws).b l : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC) p.1

/-- The opened right action on the empty word is right multiplication by the image of the unit
vector. -/
theorem openedRight_nil_apply (a : Matrix R.Reg R.Reg ℂ) (p q : R.Reg) (s s' : Unit) :
    R.openedRight laws [] a (p, s) (q, s') = rightMulR (R.regC laws) (a *ᵥ R.unitVecC) p q := by
  rw [openedRight, rightAct_apply]
  simp [wordPassC, RefPassage.mapRing, wordPassage, RefPassage.trivial]

/-- Expanding an element of the reference in the Frobenius basis, read at the unit. -/
theorem expand_mulVec (y : R.refAlgebra laws) (p : R.Reg) :
    ((y : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC) p =
      ∑ i, (R.refFrobenius laws).τ ((R.refFrobenius laws).b i * y) *
        (((R.refFrobenius laws).b i : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC) p := by
  have e := congrArg (fun z : R.refAlgebra laws => ((z : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC) p)
    ((R.refFrobenius laws).expand y)
  rw [← e]
  simp [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec]

/-- The coercion of a product in the reference algebra acts on the unit vector as the composite. -/
theorem coe_mul_mulVec (a b : R.refAlgebra laws) :
    ((a * b : R.refAlgebra laws) : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC =
      (a : Matrix R.Reg R.Reg ℂ) *ᵥ ((b : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC) := by
  rw [MulMemClass.coe_mul, Matrix.mulVec_mulVec]

/-- The opened unit columns intertwine the left actions on the reference and on the empty word. -/
theorem openedUnitColumns_left (a : R.refAlgebra laws) :
    R.openedUnitColumns laws * (Chains.BimCat.unitObj (R.refFrobenius laws)).bim.left a =
      (R.openedObj laws []).bim.left a * R.openedUnitColumns laws := by
  ext ⟨p, ⟨⟩⟩ j
  have h := R.expand_mulVec laws (a * (R.refFrobenius laws).b j) p
  rw [coe_mul_mulVec] at h
  change ∑ i, (((R.refFrobenius laws).b i : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC) p *
      (R.refFrobenius laws).τ ((R.refFrobenius laws).b i * (a * (R.refFrobenius laws).b j)) =
    ∑ q : R.Reg × Unit, ((a : Matrix R.Reg R.Reg ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) (p, ()) q *
      (((R.refFrobenius laws).b j : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC) q.1
  rw [Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Finset.univ_unique, Finset.sum_singleton]
  rw [show ∑ x, (a : Matrix R.Reg R.Reg ℂ) p x * (((R.refFrobenius laws).b j : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC) x =
      ((a : Matrix R.Reg R.Reg ℂ) *ᵥ (((R.refFrobenius laws).b j : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC)) p from rfl, h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The opened unit columns intertwine the right actions on the reference and on the empty word. -/
theorem openedUnitColumns_right (c : (R.refAlgebra laws)ᵐᵒᵖ) :
    R.openedUnitColumns laws * (Chains.BimCat.unitObj (R.refFrobenius laws)).bim.right c =
      (R.openedObj laws []).bim.right c * R.openedUnitColumns laws := by
  ext ⟨p, ⟨⟩⟩ j
  have h := R.expand_mulVec laws ((R.refFrobenius laws).b j * unop c) p
  rw [coe_mul_mulVec] at h
  have hb := R.refAlgebra_eq_leftMulR laws ((R.refFrobenius laws).b j).2
  set cm : Matrix R.Reg R.Reg ℂ := ((unop c : R.refAlgebra laws) : Matrix R.Reg R.Reg ℂ)
  set bm : Matrix R.Reg R.Reg ℂ := ((R.refFrobenius laws).b j : Matrix R.Reg R.Reg ℂ)
  change ∑ i, (((R.refFrobenius laws).b i : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC) p *
      (R.refFrobenius laws).τ ((R.refFrobenius laws).b i * ((R.refFrobenius laws).b j * unop c)) =
    ∑ q : R.Reg × Unit, R.openedRight laws [] cm (p, ()) q * (bm *ᵥ R.unitVecC) q.1
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have e1 : ∑ x, rightMulR (R.regC laws) (cm *ᵥ R.unitVecC) p x * (bm *ᵥ R.unitVecC) x =
      (bm *ᵥ (cm *ᵥ R.unitVecC)) p := by
    change (rightMulR (R.regC laws) (cm *ᵥ R.unitVecC) *ᵥ (bm *ᵥ R.unitVecC)) p = _
    rw [← leftMulR_mulVec_eq, ← hb]
  have hx : ∀ x : R.Reg, R.openedRight laws [] cm (p, ()) (x, ()) = rightMulR (R.regC laws) (cm *ᵥ R.unitVecC) p x :=
    fun x => R.openedRight_nil_apply laws cm p x () ()
  calc _ = (bm *ᵥ (cm *ᵥ R.unitVecC)) p := by
        rw [h]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = ∑ x, rightMulR (R.regC laws) (cm *ᵥ R.unitVecC) p x * (bm *ᵥ R.unitVecC) x := e1.symm
    _ = _ := Finset.sum_congr rfl fun x _ => congrArg (fun z => z * (bm *ᵥ R.unitVecC) x) (hx x).symm

/-- The opened unit columns form an isometry. -/
theorem openedUnitColumns_iso : (R.openedUnitColumns laws)ᴴ * R.openedUnitColumns laws = 1 := by
  ext l m
  have hdot : (R.openedUnitColumns laws)ᴴ * R.openedUnitColumns laws = Matrix.of fun l m =>
      Star.star ((((R.refFrobenius laws).b l : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC)) ⬝ᵥ
        (((R.refFrobenius laws).b m : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC) := by
    ext l' m'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct, Pi.star_apply]
    change ∑ j : R.Reg × Unit, Star.star (R.openedUnitColumns laws j l') * R.openedUnitColumns laws j m' = _
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rfl
  rw [hdot, Matrix.of_apply, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hsa : ((R.refFrobenius laws).b l : Matrix R.Reg R.Reg ℂ)ᴴ = ((R.refFrobenius laws).b l : Matrix R.Reg R.Reg ℂ) := by
    have := congrArg (fun z : R.refAlgebra laws => (z : Matrix R.Reg R.Reg ℂ)) ((R.refFrobenius laws).sa l)
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [hsa, ← MulMemClass.coe_mul, R.unitVec_trace laws (SetLike.coe_mem _), ← refFrobenius_tau,
    (R.refFrobenius laws).orthonormal, Matrix.one_apply]

/-- The reference Frobenius algebra has as many basis elements as the register. -/
theorem card_openedUnitColumns : Fintype.card (Fin (R.refFrobenius laws).k) = Fintype.card (R.Reg × Unit) := by
  have e : R.refAlgebra laws ≃ₗ[ℂ] (R.Reg → ℂ) :=
    LinearEquiv.ofBijective
      { toFun := fun a : R.refAlgebra laws => (a : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC
        map_add' := fun a b => by
          change ((a : Matrix R.Reg R.Reg ℂ) + (b : Matrix R.Reg R.Reg ℂ)) *ᵥ R.unitVecC = _
          rw [Matrix.add_mulVec]
        map_smul' := fun c a => by
          change (c • (a : Matrix R.Reg R.Reg ℂ)) *ᵥ R.unitVecC = _
          rw [Matrix.smul_mulVec]; rfl }
      (R.refAlgebra_bijective laws)
  have h1 := Module.finrank_eq_card_basis (R.refFrobenius laws).basis
  have h2 := e.finrank_eq
  rw [Module.finrank_fin_fun] at h2
  rw [Fintype.card_prod, Fintype.card_unit, Nat.mul_one, ← h1, h2]
  exact (Fintype.card_fin _).symm

/-- The opened unit columns form a coisometry. -/
theorem openedUnitColumns_coiso : R.openedUnitColumns laws * (R.openedUnitColumns laws)ᴴ = 1 :=
  (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (R.card_openedUnitColumns laws))).mp (R.openedUnitColumns_iso laws)

/-- **The unit of the reference is the opened empty word**: the Frobenius basis sent to its value at the
unit, a unitary map of bimodules. -/
def openedUnitIso : Chains.BimCat.unitObj (R.refFrobenius laws) ≅ R.openedObj laws [] where
  hom := ⟨R.openedUnitColumns laws, fun a => R.openedUnitColumns_left laws a, fun c => R.openedUnitColumns_right laws c⟩
  inv := Chains.BimCat.adj ⟨R.openedUnitColumns laws, fun a => R.openedUnitColumns_left laws a,
    fun c => R.openedUnitColumns_right laws c⟩
  hom_inv_id := Chains.BimHom.ext (R.openedUnitColumns_iso laws)
  inv_hom_id := Chains.BimHom.ext (R.openedUnitColumns_coiso laws)

/-- The word tensorator of the empty word and `u` is the regular product times the Kronecker delta
on word indices. -/
theorem wordJt_nil_apply (u : List (Fin R.letters)) (i p t : R.Reg) (s : Unit) (w x : WordIdx R.letterDim u) :
    wordJt laws [] u (i, w) ((p, s), (t, x)) = R.mul i (p, t) * (if w = x then 1 else 0) := by
  simp only [wordJt, jt, Matrix.submatrix_apply, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id]
  rw [appendEquiv_nil_apply]
  change passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (Pi.single t 1) (i, ()) (p, s) * _ = _
  rw [R.passRightAct_trivial laws, rightMulR_single]
  rfl

/-- The unit columns on the coordinates `R × Unit`. -/
def openedUnitColumnsR : Matrix (R.Reg × Unit) (Fin (R.refFrobenius laws).k) ℂ := R.openedUnitColumns laws

/-- **`wordJt [] u` after the unit columns is the left action of the Frobenius basis.** -/
theorem wordJtC_nil_unitColumns (u : List (Fin R.letters)) :
    R.wordJtC laws [] u * (R.openedUnitColumnsR laws ⊗ₖ
      (1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ)) =
    Matrix.of fun (q : R.Reg × WordIdx R.letterDim u) (c : Fin (R.refFrobenius laws).k × (R.Reg × WordIdx R.letterDim u)) =>
      (((R.refFrobenius laws).b c.1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) q c.2 := by
  ext ⟨i, w⟩ ⟨l, ⟨t, x⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Matrix.of_apply]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, wordJtC, Matrix.map_apply, R.wordJt_nil_apply laws,
    map_mul, openedUnitColumnsR]
  have hb := congrFun (congrFun (R.refAlgebra_eq_leftMulR laws ((R.refFrobenius laws).b l).2) i) t
  rw [hb]
  simp only [leftMulR, Matrix.of_apply, regC, RegAlgebra.mapRing, Matrix.map_apply]
  by_cases hw : w = x
  · simp only [hw, ite_true, map_one, mul_one]
    exact Finset.sum_congr rfl fun a _ => rfl
  · simp only [hw, ite_false, map_zero, mul_zero, zero_mul, Finset.sum_const_zero]

/-- **(d4) The opened tensor product is coherent with the left unitor.** -/
theorem openedTensorIso_leftUnitor (u : List (Fin R.letters)) :
    ((R.openedUnitIso laws).hom ▷ R.openedObj laws u) ≫ (R.openedTensorIso laws [] u).hom =
      (λ_ (R.openedObj laws u)).hom := by
  rw [openedTensorIso_hom]
  exact Chains.BimCat.leftUnitor_homOfBalanced _ _ _ _ _ (R.wordJtC_nil_unitColumns laws u)

/-- The unit columns on the coordinates of the empty word. -/
def openedUnitColumnsW : Matrix (R.Reg × WordIdx R.letterDim []) (Fin (R.refFrobenius laws).k) ℂ := R.openedUnitColumns laws

/-- **`wordJt u []` after the unit columns is the right action of the Frobenius basis.** -/
theorem wordJtC_unitColumns_nil (u : List (Fin R.letters)) :
    R.wordJtC laws u [] * ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) ⊗ₖ
      R.openedUnitColumnsW laws) =
    Matrix.of fun (q : R.Reg × WordIdx R.letterDim (u ++ [])) (c : (R.Reg × WordIdx R.letterDim u) ×
        Fin (R.refFrobenius laws).k) =>
      R.openedRight laws u ((R.refFrobenius laws).b c.2 : Matrix R.Reg R.Reg ℂ)
        (q.1, nilIdx R.letterDim u q.2) c.1 := by
  have hJ : R.wordJtC laws u [] = (jt (R.regC laws) (R.wordPassC laws u) Unit).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u [])) id := by
    rw [wordJtC, wordJt, ← Matrix.submatrix_map, jt_mapRing]
  have h := jt_unit_mul_kron (R.regC laws) (R.wordPassC laws u) (R.openedUnitColumnsW laws)
  rw [hJ, show (jt (R.regC laws) (R.wordPassC laws u) Unit).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u [])) id =
      (jt (R.regC laws) (R.wordPassC laws u) Unit).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u [])) (Equiv.refl _) from rfl]
  have e1 : ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) ⊗ₖ
      R.openedUnitColumnsW laws) = ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) ⊗ₖ
      R.openedUnitColumnsW laws).submatrix (Equiv.refl _) (Equiv.refl _) := (Matrix.submatrix_id_id _).symm
  rw [e1, Matrix.submatrix_mul_equiv, h]
  ext ⟨i, w⟩ ⟨⟨p, x⟩, l⟩
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id]
  have hw : (appendEquiv R.letterDim u [] w).1 = nilIdx R.letterDim u w := by rw [appendEquiv_nil_right]
  exact congrArg (fun a => R.openedRight laws u ((R.refFrobenius laws).b l : Matrix R.Reg R.Reg ℂ) (i, a) (p, x)) hw

/-- **(d4) The opened tensor product is coherent with the right unitor.** -/
theorem openedTensorIso_rightUnitor (u : List (Fin R.letters)) :
    (R.openedObj laws u ◁ (R.openedUnitIso laws).hom) ≫ (R.openedTensorIso laws u []).hom ≫
        eqToHom (congrArg (R.openedObj laws) (List.append_nil u)) = (ρ_ (R.openedObj laws u)).hom := by
  rw [openedTensorIso_hom]
  refine Chains.BimCat.rightUnitor_homOfBalanced _ _ _ _ _ _ ?_
  rw [mat_eqToHom_openedObj laws (List.append_nil u)]
  have h := R.wordJtC_unitColumns_nil laws u
  change (ofEquiv (Equiv.prodCongr (Equiv.refl R.Reg)
    (Equiv.cast (congrArg (WordIdx R.letterDim) (List.append_nil u)))) :
      Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim (u ++ [])) ℂ) *
    R.wordJtC laws u [] * ((1 : Matrix (R.Reg × WordIdx R.letterDim u)
    (R.Reg × WordIdx R.letterDim u) ℂ) ⊗ₖ R.openedUnitColumnsW laws) = _
  rw [Matrix.mul_assoc, h, ofEquiv_mul]
  ext ⟨i, w⟩ ⟨⟨p, x⟩, l⟩
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id]
  have hn : nilIdx R.letterDim u ((Equiv.cast (congrArg (WordIdx R.letterDim) (List.append_nil u))).symm w) = w := by
    change nilIdx R.letterDim u (cast (congrArg (WordIdx R.letterDim) (List.append_nil u)).symm w) = w
    rw [← cast_nil_eq R.letterDim u (List.append_nil u), cast_cast, cast_eq]
  exact congrArg (fun a => R.openedRight laws u ((R.refFrobenius laws).b l : Matrix R.Reg R.Reg ℂ) (i, a) (p, x)) hn

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
