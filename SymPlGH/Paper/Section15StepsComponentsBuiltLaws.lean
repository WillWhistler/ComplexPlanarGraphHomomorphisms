module

public import SymPlGH.Paper.Section15StepsComponentsClosure
public import SymPlGH.Evaluation.Frames.CarrierHom
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# Lemma 15.27(v): the laws behind the closures of built maps

Over an algebra of numberings `N` (`NumAlg`), the generic steps of the proof of Lemma 15.27(v):

* passages of strings: a map natural for two unitary passages has a natural adjoint
  (`natural_adjoint`); tensor products of natural maps are natural for the successive passages
  (`natural_kron`); the associator is natural (`natural_assoc`);
* `pn_rimg_slot`: the passage of the list wire through a wire `Z` carries the right multiplication
  by `γ^{(i)}_j(e_a)` to `∑_b (1 ⊗ r_{γ^{(i)}_j(e_b)}) P (1 ⊗ B_{ba})`, `B` the blocks of the
  passage of `L_i` through `Z`;
* `carried_Theta`: **a numbered part is carried past a wire** `Z` whose passage keeps its label: a
  numbered wire keeps its number when it passes a wire;
* `cupCarried_of_checkerboard`: a passage with checkerboard blocks carries the cup and its adjoint
  across, by the passage through the dual (`dualPass`);
* `commutes_comp`, `commutes_add`, `commutes_smul`: maps that commute with both actions are closed
  under composition, sums and scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Passages of strings -/

section Strings

variable {Z U V U' V' : Type} [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] [Fintype U'] [DecidableEq U'] [Fintype V'] [DecidableEq V']

/-- **A map natural for two unitary passages has a natural adjoint.** -/
theorem natural_adjoint {s : Matrix (Z × U) (U × Z) ℂ} {t : Matrix (Z × V) (V × Z) ℂ}
    {M : Matrix V U ℂ} (h : MatrixPassNatural s t M) (siso : sᴴ * s = 1) (scoiso : s * sᴴ = 1)
    (tiso : tᴴ * t = 1) :
    MatrixPassNatural t s Mᴴ := by
  unfold MatrixPassNatural at *
  have e := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at e
  calc s * (Mᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) = s * (Mᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (tᴴ * t) := by
        rw [tiso, Matrix.mul_one]
    _ = s * ((Mᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * tᴴ) * t := by simp only [Matrix.mul_assoc]
    _ = s * (sᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Mᴴ)) * t := by rw [e]
    _ = _ := by rw [← Matrix.mul_assoc, scoiso, Matrix.one_mul]

/-- **Tensor products of natural maps are natural for the successive passages.** -/
theorem natural_kron {s : Matrix (Z × U) (U × Z) ℂ} {t : Matrix (Z × V) (V × Z) ℂ}
    {s' : Matrix (Z × U') (U' × Z) ℂ} {t' : Matrix (Z × V') (V' × Z) ℂ}
    {M : Matrix V U ℂ} {M' : Matrix V' U' ℂ} (h : MatrixPassNatural s t M)
    (h' : MatrixPassNatural s' t' M') :
    MatrixPassNatural (successiveCablePassage s s') (successiveCablePassage t t') (M ⊗ₖ M') := by
  rw [matrixPassNatural_iff_block] at *
  rintro ⟨v, v'⟩ ⟨u, u'⟩
  simp only [passageBlock_successiveCablePassage, kroneckerMap_apply, Fintype.sum_prod_type]
  have e1 := h v u
  have e2 := h' v' u'
  calc ∑ w, ∑ w', (M w u * M' w' u') • (passageBlock t v w * passageBlock t' v' w')
      = (∑ w, M w u • passageBlock t v w) * ∑ w', M' w' u' • passageBlock t' v' w' := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = (∑ w, M v w • passageBlock s w u) * ∑ w', M' v' w' • passageBlock s' w' u' := by rw [e1, e2]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- **The associator is natural for the successive passages.** -/
theorem natural_assoc {X₁ X₂ X₃ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    [Fintype X₃] [DecidableEq X₃] (c₁ : Matrix (Z × X₁) (X₁ × Z) ℂ) (c₂ : Matrix (Z × X₂) (X₂ × Z) ℂ)
    (c₃ : Matrix (Z × X₃) (X₃ × Z) ℂ) :
    MatrixPassNatural (successiveCablePassage c₁ (successiveCablePassage c₂ c₃))
      (successiveCablePassage (successiveCablePassage c₁ c₂) c₃)
      (SymPlGH.Evaluation.Frames.CodeFamily.Carrier.assocMat X₁ X₂ X₃) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨⟨v₁, v₂⟩, v₃⟩ ⟨u₁, ⟨u₂, u₃⟩⟩
  rw [Finset.sum_eq_single ((u₁, u₂), u₃), Finset.sum_eq_single (v₁, (v₂, v₃))]
  · simp [SymPlGH.Evaluation.Frames.CodeFamily.Carrier.assocMat, passageBlock_successiveCablePassage,
      Matrix.mul_assoc]
  · rintro ⟨w₁, ⟨w₂, w₃⟩⟩ _ hw
    simp only [SymPlGH.Evaluation.Frames.CodeFamily.Carrier.assocMat, Matrix.of_apply]
    rw [if_neg, zero_smul]
    rintro ⟨rfl, rfl, rfl⟩
    exact hw rfl
  · simp
  · rintro ⟨⟨w₁, w₂⟩, w₃⟩ _ hw
    simp only [SymPlGH.Evaluation.Frames.CodeFamily.Carrier.assocMat, Matrix.of_apply]
    rw [if_neg, zero_smul]
    rintro ⟨rfl, rfl, rfl⟩
    exact hw rfl
  · simp

end Strings

/-! ### A numbered part passes a wire -/

variable {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K}
  {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {W : NumWires A ι X J}
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The passage of the list wire through `Z` and a right multiplication by a label**:
`P (r_{γ(e_a)} ⊗ 1) = ∑_b (1 ⊗ r_{γ(e_b)}) P (1 ⊗ B_{ba})`, `B` the blocks of the passage of `L_i`
through `Z`: the label passes `Z` first, then `N`. -/
theorem pn_rimg_slot (L : ListPass A W id (fun _ => Equiv.refl _) (fun _ j => j) Z) (iw : ι)
    (j : J iw) (a : X iw) :
    L.Pn * (W.rimg iw j a ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ∑ b, ((1 : Matrix Z Z ℂ) ⊗ₖ W.rimg iw j b) * L.Pn *
        ((1 : Matrix K K ℂ) ⊗ₖ passageBlock (L.listWirePass iw) b a) := by
  have slot := (matrixPassNatural_iff_block _ _ _).1 (L.slide_mat iw j)
  set Pn := L.Pn with hPn
  have slotE : ∀ (v : K) (x : X iw) (y' y : Z), ∑ w, W.Gam iw j w x * Pn (y', v) (w, y) =
      ∑ x', W.Gam iw j v x' * L.listWirePass iw (y', x') (x, y) := by
    intro v x y' y
    have e := congrFun (congrFun (slot v x) y') y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock] at e
    exact e
  ext ⟨y', v⟩ ⟨η, y⟩
  have lhs : (Pn * (W.rimg iw j a ⊗ₖ (1 : Matrix Z Z ℂ))) (y', v) (η, y) =
      ∑ t, Pn (y', v) (t, y) * ∑ c, A.m t (η, c) * W.Gam iw j c a := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single y]
    · simp [NumWires.rimg, rightMulM, NumWires.Gam]
    · intro b _ hb; simp [hb]
    · simp
  have rhs : ∀ b, (((1 : Matrix Z Z ℂ) ⊗ₖ W.rimg iw j b) * Pn *
      ((1 : Matrix K K ℂ) ⊗ₖ passageBlock (L.listWirePass iw) b a)) (y', v) (η, y) =
      ∑ t, (∑ s, A.m v (t, s) * W.Gam iw j s b) * ∑ y₁, Pn (y', t) (η, y₁) *
        L.listWirePass iw (y₁, b) (a, y) := by
    intro b
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, passageBlock,
      NumWires.rimg, rightMulM, NumWires.Gam, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  rw [lhs, Matrix.sum_apply]
  simp only [rhs]
  calc ∑ t, Pn (y', v) (t, y) * ∑ c, A.m t (η, c) * W.Gam iw j c a
      = ∑ c, W.Gam iw j c a * ∑ t, Pn (y', v) (t, y) * A.m t (η, c) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c, W.Gam iw j c a * ∑ y₁, ∑ s', ∑ t, Pn (y₁, s') (c, y) * Pn (y', t) (η, y₁) * A.m v (t, s') := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hPn, L.mul]
    _ = ∑ y₁, ∑ s', ∑ t, (∑ c, W.Gam iw j c a * Pn (y₁, s') (c, y)) * Pn (y', t) (η, y₁) *
          A.m v (t, s') := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y₁, ∑ s', ∑ t, (∑ b, W.Gam iw j s' b * L.listWirePass iw (y₁, b) (a, y)) *
          Pn (y', t) (η, y₁) * A.m v (t, s') := by simp only [slotE]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1),
          fun q => (q.2.2.1, q.2.2.2, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- **A numbered part is carried past a wire** `Z` (Lemma 15.27(iv), a numbered wire keeps its number
when it passes a wire): if the passage `c` of `Y` through `Z` carries the parts `Q_a` of the
decomposition to `∑_y B_{ya}^* ⊗ Q_y`, `B` the checkerboard blocks of the passage of `L_i` through `Z`,
then the passage of `N ⊗ Y` through `Z` carries `Θ_j` across. -/
theorem carried_Theta (L : ListPass A W id (fun _ => Equiv.refl _) (fun _ j => j) Z) (iw : ι)
    (θ : Matrix Y (X iw × Y) ℂ) (j : J iw) (c : Matrix (Z × Y) (Y × Z) ℂ)
    (pm : CheckerboardBlockProjections (L.listWirePass iw))
    (hc : ∀ a, c * (NumWires.decQ θ a ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (∑ y, (passageBlock (L.listWirePass iw) y a)ᴴ ⊗ₖ NumWires.decQ θ y) * c) :
    Carried L.Pn c c (W.Theta θ j) := by
  set Pn := L.Pn with hPn
  set B := fun b a => passageBlock (L.listWirePass iw) b a with hB
  set M := fun b => ((1 : Matrix Z Z ℂ) ⊗ₖ W.rimg iw j b) * Pn with hM
  have hG : ∀ a z' k' k z₁, ∑ k₁, Pn (z', k') (k₁, z₁) * W.rimg iw j a k₁ k =
      ∑ b, ∑ z₂, M b (z', k') (k, z₂) * B b a z₂ z₁ := by
    intro a z' k' k z₁
    have e := congrFun (congrFun (pn_rimg_slot L iw j a) (z', k')) (k, z₁)
    rw [← hPn] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.sum_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    rw [e]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    simp only [hM, hB, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_mul]
  have hH : ∀ a z₁ y' y z, ∑ y₁, c (z₁, y') (y₁, z) * NumWires.decQ θ a y₁ y =
      ∑ x, ∑ z₃, ∑ y₂, B x a z₁ z₃ * NumWires.decQ θ x y' y₂ * c (z₃, y₂) (y, z) := by
    intro a z₁ y' y z
    have e := congrFun (congrFun (hc a) (z₁, y')) (y, z)
    simp only [fun x => (pm.hermitian x a).eq] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.sum_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_mul] at e
    rw [e]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun p => (p.2.2, p.1, p.2.1), fun q => (q.2.1, q.2.2, q.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)
  have kernel : ∀ b x z₂ z₃, ∑ a, ∑ z₁, B b a z₂ z₁ * B x a z₁ z₃ =
      if b = x then (1 : Matrix Z Z ℂ) z₂ z₃ else 0 := by
    intro b x z₂ z₃
    have e : ∀ a, ∑ z₁, B b a z₂ z₁ * B x a z₁ z₃ = (if b = x then B b a else 0) z₂ z₃ := by
      intro a
      rw [← pm.columnProduct a b x, Matrix.mul_apply]
    simp only [e]
    by_cases h : b = x
    · subst h
      simp only [ite_true]
      rw [← Matrix.sum_apply, ← pm.rowSum b]
    · simp [h]
  unfold Carried
  ext ⟨z', k', y'⟩ ⟨⟨k, y⟩, z⟩
  have lhs : (pairPassage Pn c * (W.Theta θ j ⊗ₖ (1 : Matrix Z Z ℂ))) (z', (k', y')) ((k, y), z) =
      ∑ a, ∑ z₁, (∑ k₁, Pn (z', k') (k₁, z₁) * W.rimg iw j a k₁ k) *
        ∑ y₁, c (z₁, y') (y₁, z) * NumWires.decQ θ a y₁ y := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pairPassage,
      Matrix.of_apply, NumWires.Theta, Matrix.sum_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1),
      fun q => (q.2.2.2, q.2.2.1, q.1, q.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
      (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  have rhs : (((1 : Matrix Z Z ℂ) ⊗ₖ W.Theta θ j) * pairPassage Pn c) (z', (k', y')) ((k, y), z) =
      ∑ x, ∑ z₂, ∑ y₂, M x (z', k') (k, z₂) * NumWires.decQ θ x y' y₂ * c (z₂, y₂) (y, z) := by
    simp only [hM, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, pairPassage,
      Matrix.of_apply, NumWires.Theta, Matrix.sum_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun p => (p.2.2.2, p.2.2.1, p.2.1, p.1),
      fun q => (q.2.2.2, q.2.2.1, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩ _ _
      (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  rw [lhs, rhs]
  simp only [hG, hH]
  calc ∑ a, ∑ z₁, (∑ b, ∑ z₂, M b (z', k') (k, z₂) * B b a z₂ z₁) *
        ∑ x, ∑ z₃, ∑ y₂, B x a z₁ z₃ * NumWires.decQ θ x y' y₂ * c (z₃, y₂) (y, z)
      = ∑ b, ∑ x, ∑ z₂, ∑ z₃, ∑ y₂, M b (z', k') (k, z₂) * NumWires.decQ θ x y' y₂ * c (z₃, y₂) (y, z) *
          ∑ a, ∑ z₁, B b a z₂ z₁ * B x a z₁ z₃ := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.1, p.2.2.1.1, p.2.2.2.2, p.2.2.1.2.1, p.2.2.1.2.2, p.1, p.2.1),
          fun q => (q.2.2.2.2.2.1, q.2.2.2.2.2.2, (q.2.1, q.2.2.2.1, q.2.2.2.2.1), (q.1, q.2.2.1)),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        simp only [kernel, mul_ite, mul_zero, Matrix.one_apply, mul_one]
        simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **The label kept on the first letter of a string**: if the passage `c₁` of `Y₁` through `Z`
carries the parts `Q_a` to `∑_y E_{ya} ⊗ Q_y`, then the successive passage of `Y₁ ⊗ Y₂` carries
`Q_a ⊗ 1` to `∑_y E_{ya} ⊗ (Q_y ⊗ 1)`. -/
theorem succ_keeps_label {U Y₁ Y₂ : Type} [Fintype U] [DecidableEq U] [Fintype Y₁] [DecidableEq Y₁]
    [Fintype Y₂] [DecidableEq Y₂] (c₁ : Matrix (Z × Y₁) (Y₁ × Z) ℂ) (c₂ : Matrix (Z × Y₂) (Y₂ × Z) ℂ)
    (Q : U → Matrix Y₁ Y₁ ℂ) (E : U → U → Matrix Z Z ℂ)
    (h : ∀ a, c₁ * (Q a ⊗ₖ (1 : Matrix Z Z ℂ)) = (∑ y, E y a ⊗ₖ Q y) * c₁) (a : U) :
    successiveCablePassage c₁ c₂ * ((Q a ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (∑ y, E y a ⊗ₖ (Q y ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) * successiveCablePassage c₁ c₂ := by
  have H : ∀ z u v z'', ∑ v', c₁ (z, u) (v', z'') * Q a v' v =
      ∑ y, ∑ z₀, ∑ u₀, E y a z z₀ * Q y u u₀ * c₁ (z₀, u₀) (v, z'') := by
    intro z u v z''
    have e := congrFun (congrFun (h a) (z, u)) (v, z'')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.sum_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_mul] at e
    rw [e]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun p => (p.2.2, p.1, p.2.1), fun q => (q.2.1, q.2.2, q.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)
  ext ⟨z, u, s⟩ ⟨⟨v, t⟩, z'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    successiveCablePassage, passageBlock]
  calc ∑ v', (∑ z'', c₁ (z, u) (v', z'') * c₂ (z'', s) (t, z')) * Q a v' v
      = ∑ z'', (∑ v', c₁ (z, u) (v', z'') * Q a v' v) * c₂ (z'', s) (t, z') := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [H, Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1),
          fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-! ### The cup of a wire carried across by the passage through the dual -/

/-- **The passage through the dual**: the partial conjugate transpose of the passage `c` of `Y`
through `Z`, the passage of `Z` through the second copy of `Y` in the cup. -/
def dualPass (c : Matrix (Z × Y) (Y × Z) ℂ) : Matrix (Z × Y) (Y × Z) ℂ :=
  Matrix.of fun p q => star (c (q.2, p.2) (q.1, p.1))

/-- **A passage with checkerboard blocks carries the cup across**, with the passage through the dual
on the second copy: `Q (Ω ⊗ 1) = 1 ⊗ Ω` and `(1 ⊗ Ω^*) Q = Ω^* ⊗ 1`. -/
theorem cupCarried_of_checkerboard {c : Matrix (Z × Y) (Y × Z) ℂ}
    (hc : CheckerboardBlockProjections c) (coiso : c * cᴴ = 1) : CupCarried c (dualPass c) := by
  refine ⟨fun z' y₁ y₂ z => ?_, fun z' y₁ y₂ z => ?_⟩
  · have e := congrFun (congrFun coiso (z', y₁)) (z, y₂)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
    simp only [dualPass, Matrix.of_apply]
    rw [e]
    by_cases h1 : y₁ = y₂ <;> by_cases h2 : z' = z <;> simp [h1, h2]
  · have e : ∀ y, ∑ z₁, c (z', y) (y₁, z₁) * dualPass c (z₁, y) (y₂, z) =
        (passageBlock c y y₁ * passageBlock c y y₂) z' z := by
      intro y
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      have hh : star (c (z, y) (y₂, z₁)) = c (z₁, y) (y₂, z) := by
        have := congrFun (congrFun (hc.hermitian y y₂).eq z₁) z
        simpa only [Matrix.conjTranspose_apply, passageBlock] using this
      simp only [dualPass, Matrix.of_apply, passageBlock]
      rw [hh]
    simp only [e, hc.rowProduct]
    by_cases h : y₁ = y₂
    · subst h
      simp only [ite_true]
      rw [← Matrix.sum_apply, hc.columnSum, Matrix.one_apply]
      by_cases h2 : z' = z <;> simp [h2]
    · simp [h]

/-! ### Maps that commute with both actions -/

section Commutes

variable {Y₁ Y₂ Y₃ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₃]
  [DecidableEq Y₃] {P₁ : Matrix (Y₁ × K) (K × Y₁) ℂ} {P₂ : Matrix (Y₂ × K) (K × Y₂) ℂ}
  {P₃ : Matrix (Y₃ × K) (K × Y₃) ℂ}

theorem commutes_comp {U : Matrix (K × Y₃) (K × Y₂) ℂ} {T : Matrix (K × Y₂) (K × Y₁) ℂ}
    (hU : A.Commutes P₂ P₃ U) (hT : A.Commutes P₁ P₂ T) : A.Commutes P₁ P₃ (U * T) := by
  refine ⟨⟨by rw [← Matrix.mul_assoc, hU.1.1], by rw [Matrix.mul_assoc, hT.1.2]⟩, fun w hw => ⟨?_, ?_⟩⟩
  · rw [Matrix.mul_assoc, (hT.2 w hw).1, ← Matrix.mul_assoc, (hU.2 w hw).1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, (hT.2 w hw).2, ← Matrix.mul_assoc, (hU.2 w hw).2, Matrix.mul_assoc]

theorem commutes_add {T T' : Matrix (K × Y₂) (K × Y₁) ℂ} (hT : A.Commutes P₁ P₂ T)
    (hT' : A.Commutes P₁ P₂ T') : A.Commutes P₁ P₂ (T + T') := by
  refine ⟨⟨by rw [Matrix.mul_add, hT.1.1, hT'.1.1], by rw [Matrix.add_mul, hT.1.2, hT'.1.2]⟩,
    fun w hw => ⟨?_, ?_⟩⟩
  · rw [Matrix.add_mul, Matrix.mul_add, (hT.2 w hw).1, (hT'.2 w hw).1]
  · rw [Matrix.add_mul, Matrix.mul_add, (hT.2 w hw).2, (hT'.2 w hw).2]

theorem commutes_smul (a : ℂ) {T : Matrix (K × Y₂) (K × Y₁) ℂ} (hT : A.Commutes P₁ P₂ T) :
    A.Commutes P₁ P₂ (a • T) := by
  refine ⟨⟨by rw [Matrix.mul_smul, hT.1.1], by rw [Matrix.smul_mul, hT.1.2]⟩, fun w hw => ⟨?_, ?_⟩⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hT.2 w hw).1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hT.2 w hw).2]

end Commutes

end SymPlGH.Paper.Section15Steps
