module

public import SymPlGH.Paper.Section15StepsStringsTransfer

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.36 (7e): the embedding of the transfer wire

The right action of a projection `p = γ_𝔯(e_c)` at one number on a wire with lists adjoined is graded by
the right multiplications `R_x = R_{γ_𝔯(e_x)}` of the list algebra, which are idempotents with pairwise
products zero adding up to the identity: `r(p) = ∑_x R_x ⊗ B(c, x)^*`, `B` the passage of the code of `𝔯`
through the wire. Products of such graded maps are computed summand by summand (`gradMat_mul`).

* `adjRight_grad`, `adjLeft_grad`: the two actions of `p` in graded form.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Graded

variable (F : CodeFamily Bool) {N : ℕ} (sort : Fin N → Bool) (r : Fin N)

/-- The right multiplication `R_x` by `γ_𝔯(e_x)`. -/
abbrev gradR (x : F.X (sort r)) : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  listRight F sort (listGamma F sort r x)

/-- **A graded map** `∑_x R_x ⊗ T_x` on a wire with lists adjoined. -/
def gradMat {W W' : Type} [Fintype W] [Fintype W'] (T : F.X (sort r) → Matrix W W' ℂ) :
    Matrix (F.Tup sort × W) (F.Tup sort × W') ℂ :=
  ∑ x, gradR F sort r x ⊗ₖ T x

theorem listRight_zero : listRight F sort (0 : F.Tup sort → ℂ) = 0 := by
  ext z w; simp [listRight, rightMulM]

theorem listRight_sum {ι : Type} (s : Finset ι) (η : ι → F.Tup sort → ℂ) :
    listRight F sort (∑ i ∈ s, η i) = ∑ i ∈ s, listRight F sort (η i) := by
  ext z w
  simp only [listRight, rightMulM, Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem gradR_mul (x y : F.X (sort r)) :
    gradR F sort r x * gradR F sort r y = if x = y then gradR F sort r x else 0 := by
  rw [gradR, gradR, ← listRight_mul, listGamma_mul]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), listRight_zero]

theorem sum_gradR : ∑ x, gradR F sort r x = 1 := by
  rw [← listRight_sum, sum_listGamma, listRight_unit]

theorem ite_kronecker' {A B C E : Type} (p : Prop) [Decidable p] (X : Matrix A B ℂ) (Y : Matrix C E ℂ) :
    (if p then X else 0) ⊗ₖ Y = if p then X ⊗ₖ Y else 0 := by
  split_ifs <;> simp

theorem kronecker_ite' {A B C E : Type} (p : Prop) [Decidable p] (X : Matrix A B ℂ) (Y : Matrix C E ℂ) :
    X ⊗ₖ (if p then Y else 0) = if p then X ⊗ₖ Y else 0 := by
  split_ifs <;> simp

variable {W W' W'' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype W'']
  [DecidableEq W'']

theorem gradMat_mul (T : F.X (sort r) → Matrix W W' ℂ) (T' : F.X (sort r) → Matrix W' W'' ℂ) :
    gradMat F sort r T * gradMat F sort r T' = gradMat F sort r (fun x => T x * T' x) := by
  unfold gradMat
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sum]
  simp only [← mul_kronecker_mul, gradR_mul, ite_kronecker', zero_kronecker]
  rw [Finset.sum_ite_eq]; simp

theorem gradMat_const (T : Matrix W W' ℂ) :
    gradMat F sort r (fun _ => T) = (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ T := by
  rw [gradMat, ← sum_gradR F sort r]
  ext a b
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem gradMat_add (T T' : F.X (sort r) → Matrix W W' ℂ) :
    gradMat F sort r (fun x => T x + T' x) = gradMat F sort r T + gradMat F sort r T' := by
  simp only [gradMat, kronecker_add, Finset.sum_add_distrib]

/-- **The right action of `p = γ_𝔯(e_c)` in graded form**: `r(p) = ∑_x R_x ⊗ B(c, x)^*`. -/
theorem adjRight_grad (P : F.Carrier W) (c : F.X (sort r)) :
    adjRight F sort P (placeOne F sort r c) =
      gradMat F sort r (fun x => (passageBlock (P.pass (sort r)) c x)ᴴ) :=
  FrameChain.rightActM_slotPoint F sort P r c

/-- **The left action of `p = γ_𝔯(e_c)` in graded form**, at a point carried by the point flips:
`l(p) = R_c ⊗ 1`. -/
theorem adjLeft_grad (c : F.X (sort r)) (flips : F.PointFlips (sort r) c) :
    adjLeft (Y := W) F sort (placeOne F sort r c) =
      gradMat F sort r (fun x => if x = c then (1 : Matrix W W ℂ) else 0) := by
  simp only [gradMat, kronecker_ite', kronecker_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [adjLeft, placeOne_central F sort r c flips]

/-- **The right action of `p` is self-adjoint** at a point carried by the point flips. -/
theorem adjRight_selfAdjoint (P : F.Carrier W) (c : F.X (sort r)) (flips : F.PointFlips (sort r) c) :
    (adjRight F sort P (placeOne F sort r c))ᴴ = adjRight F sort P (placeOne F sort r c) := by
  rw [adjRight_eq_conj, ← placeOne_central F sort r c flips, placeOne_listLeft F sort r c flips]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    diagonal_conjTranspose, Matrix.mul_assoc]
  have e : (star fun z : F.Tup sort => if z r = c then (1 : ℂ) else 0) = fun z => if z r = c then 1 else 0 := by
    funext z; simp only [Pi.star_apply]; split_ifs <;> simp
  rw [e]

end Graded


section PassageTools

open SymPlGH.Paper.StepsDualYB (mate mateCup)

variable {D X Y Z W : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **The product of two transparent vectors is transparent** for the passage through the product. -/
theorem Transparent.successive {c1 : Matrix (X × D) (D × X) ℂ} {c2 : Matrix (Y × D) (D × Y) ℂ}
    {v1 : X → ℂ} {v2 : Y → ℂ} (h1 : Transparent c1 v1) (h2 : Transparent c2 v2) :
    Transparent (successiveCarrierPassage c1 c2) (Evaluation.Frames.tensorVec v1 v2) := by
  intro a b
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mulVec]
  have e : ∀ h, (passageBlock c1 h b ⊗ₖ passageBlock c2 a h) *ᵥ Evaluation.Frames.tensorVec v1 v2 =
      if h = b ∧ a = h then Evaluation.Frames.tensorVec v1 v2 else 0 := by
    intro h
    rw [kronecker_mulVec_tensorVec, h1 h b, h2 a h]
    by_cases hb : h = b
    · subst hb
      by_cases ha : a = h
      · subst ha; simp
      · funext p; simp [ha, Evaluation.Frames.tensorVec]
    · funext p; simp [hb, Evaluation.Frames.tensorVec]
  simp only [e]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a (fun h _ hh => by simp [hh]) (by simp)]
    simp
  · rw [if_neg hab]
    exact Finset.sum_eq_zero fun h _ => by
      rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hab rfl

/-- **A unitary passage that compresses to a unitary passage keeps the range of the compression**: for an
isometry `V`, if `A = (V^* ⊗ 1) U (1 ⊗ V)` is an isometry and so is `U`, then `U (1 ⊗ V) = (V ⊗ 1) A`. -/
theorem commutesPass_of_compress {U : Matrix (Z × D) (D × Z) ℂ} {A : Matrix (W × D) (D × W) ℂ}
    {V : Matrix Z W ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hA : Aᴴ * A = 1)
    (hc : (Vᴴ ⊗ₖ (1 : Matrix D D ℂ)) * U * ((1 : Matrix D D ℂ) ⊗ₖ V) = A) : CommutesPass A U V := by
  unfold CommutesPass
  set E := U * ((1 : Matrix D D ℂ) ⊗ₖ V) - (V ⊗ₖ (1 : Matrix D D ℂ)) * A
  have t1 : (U * ((1 : Matrix D D ℂ) ⊗ₖ V))ᴴ * (U * ((1 : Matrix D D ℂ) ⊗ₖ V)) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hV, Matrix.one_kronecker_one]
  have t2 : (U * ((1 : Matrix D D ℂ) ⊗ₖ V))ᴴ * ((V ⊗ₖ (1 : Matrix D D ℂ)) * A) = Aᴴ * A := by
    rw [← hc]
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have t3 : ((V ⊗ₖ (1 : Matrix D D ℂ)) * A)ᴴ * (U * ((1 : Matrix D D ℂ) ⊗ₖ V)) = Aᴴ * A := by
    rw [← hc]
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have t4 : ((V ⊗ₖ (1 : Matrix D D ℂ)) * A)ᴴ * ((V ⊗ₖ (1 : Matrix D D ℂ)) * A) = Aᴴ * A := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (V ⊗ₖ _), conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hV, Matrix.one_kronecker_one, Matrix.one_mul]
  have hE : Eᴴ * E = 0 := by
    simp only [E, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, t1, t2, t3, t4, hA]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hE)

theorem checkerboardMate_twice (c : Matrix (X × D) (D × X) ℂ) :
    checkerboardMatePassage (checkerboardMatePassage c) = c := by
  ext ⟨i, a⟩ ⟨b, j⟩; rfl

theorem checkerboardMate_eq_mate (c : Matrix (X × D) (D × X) ℂ)
    (herm : ∀ a x, (passageBlock c a x).IsHermitian) : checkerboardMatePassage c = mate c := by
  ext ⟨i, a⟩ ⟨b, j⟩
  have h := congrFun (congrFun (herm b a).eq j) i
  simp only [Matrix.conjTranspose_apply] at h
  simp only [checkerboardMatePassage, mate, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [← h]; rfl

end PassageTools

section PassageTools2

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

theorem assocMat_mulVec_apply (u : X × (Y × Z) → ℂ) (x : X) (y : Y) (z : Z) :
    (Carrier.assocMat X Y Z *ᵥ u) ((x, y), z) = u (x, (y, z)) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (x, (y, z))]
  · simp [Carrier.assocMat]
  · rintro ⟨x', y', z'⟩ _ h
    simp only [Carrier.assocMat, Matrix.of_apply]
    rw [if_neg, zero_mul]
    rintro ⟨rfl, rfl, rfl⟩; exact h rfl
  · simp

theorem assocMat_conjTranspose_mulVec_apply (u : (X × Y) × Z → ℂ) (x : X) (y : Y) (z : Z) :
    ((Carrier.assocMat X Y Z)ᴴ *ᵥ u) (x, (y, z)) = u ((x, y), z) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((x, y), z)]
  · simp [Carrier.assocMat]
  · rintro ⟨⟨x', y'⟩, z'⟩ _ h
    simp only [Carrier.assocMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [if_neg, star_zero, zero_mul]
    rintro ⟨rfl, rfl, rfl⟩; exact h rfl
  · simp

theorem one_kronecker_mulVec_apply (A : Matrix Y Z ℂ) (u : X × Z → ℂ) (x : X) (y : Y) :
    (((1 : Matrix X X ℂ) ⊗ₖ A) *ᵥ u) (x, y) = (A *ᵥ fun w => u (x, w)) y := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

end PassageTools2

section PassageTools3

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The entries of a passage at one output add up to the identity: the passage carries the vector `𝟙` of the
label wire across. -/
def RowUnit (p : Matrix (X × D) (D × X) ℂ) : Prop := ∀ a, ∑ b, passageBlock p a b = 1

theorem RowUnit.successive {p1 : Matrix (X × D) (D × X) ℂ} {p2 : Matrix (Y × D) (D × Y) ℂ}
    (h1 : RowUnit p1) (h2 : RowUnit p2) : RowUnit (successiveCarrierPassage p1 p2) := by
  intro a
  simp only [passageBlock_successiveCarrierPassage]
  have hl : ∀ h, ∑ b, passageBlock p1 h b ⊗ₖ passageBlock p2 a h = (1 : Matrix X X ℂ) ⊗ₖ passageBlock p2 a h := by
    intro h; rw [← h1 h]; ext; simp [Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun h _ => hl h), ← kronecker_sum_right, h2,
    Matrix.one_kronecker_one]

/-- **A passage carries `𝟙` across**: `p (𝟙 ⊗ v) = v ⊗ 𝟙`. -/
theorem RowUnit.carries {p : Matrix (X × D) (D × X) ℂ} (h : RowUnit p) (v : X → ℂ) :
    p *ᵥ Evaluation.Frames.tensorVec (fun _ => 1) v = Evaluation.Frames.tensorVec v (fun _ => 1) := by
  funext ⟨y, a⟩
  have e := congrFun (congrArg (fun A : Matrix X X ℂ => A *ᵥ v) (h a)) y
  simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.one_mulVec] at e
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Evaluation.Frames.tensorVec, one_mul, mul_one] at e ⊢
  rw [← e]
  rfl

theorem rowUnit_of_unit {p : Matrix (Y × X) (X × Y) ℂ}
    (h : p * ((SymPlGH.Evaluation.Odd.Fine.onesCol X ⊗ₖ (1 : Matrix Y Y ℂ)) * (Carrier.leftUnitorMat Y)ᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ SymPlGH.Evaluation.Odd.Fine.onesCol X) * (Carrier.rightUnitorMat Y)ᴴ) : RowUnit p := by
  intro a
  ext y' y
  have e := congrArg (fun A : Matrix (Y × X) Y ℂ => A (y', a) y) h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.conjTranspose_apply,
    Carrier.leftUnitorMat, Carrier.rightUnitorMat, SymPlGH.Evaluation.Odd.Fine.onesCol, Matrix.of_apply,
    Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.univ_unique, Finset.sum_singleton] at e
  simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
  simpa using e

/-- An isometric passage is unitary. -/
theorem passage_coiso {p : Matrix (X × D) (D × X) ℂ} (h : pᴴ * p = 1) : p * pᴴ = 1 := by
  let e := Equiv.prodComm X D
  have sq : (p.submatrix id e)ᴴ * p.submatrix id e = 1 := by
    rw [Matrix.conjTranspose_submatrix]
    change (pᴴ).submatrix e (Equiv.refl _) * p.submatrix (Equiv.refl _) e = 1
    rw [Matrix.submatrix_mul_equiv, h]
    exact Matrix.submatrix_one_equiv _
  have sq' := mul_eq_one_comm.mp sq
  rw [Matrix.conjTranspose_submatrix] at sq'
  change p.submatrix (Equiv.refl _) e * (pᴴ).submatrix e (Equiv.refl _) = 1 at sq'
  rw [Matrix.submatrix_mul_equiv] at sq'
  simpa using sq'

/-- A vector transparent for a passage is carried across it with every vector of the label wire. -/
theorem Transparent.anchor {p : Matrix (X × D) (D × X) ℂ} {v : X → ℂ} (h : Transparent p v) (x : D → ℂ) :
    p *ᵥ Evaluation.Frames.tensorVec x v = Evaluation.Frames.tensorVec v x := by
  funext ⟨y, a⟩
  have e : ∀ b, ∑ y', p (y, a) (b, y') * v y' = if a = b then v y else 0 := by
    intro b
    have := congrFun (h a b) y
    simp only [Matrix.mulVec, dotProduct, passageBlock] at this
    rw [this]; split_ifs <;> rfl
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Evaluation.Frames.tensorVec]
  simp only [mul_left_comm _ (x _), ← Finset.mul_sum, e, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  ring

end PassageTools3

section PassageTools4

variable {D X X' Y Y' : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype X'] [Fintype Y]
  [Fintype Y']

/-- A vector carried across with every vector of the label wire is transparent. -/
theorem transparent_of_anchor {p : Matrix (X × D) (D × X) ℂ} {v : X → ℂ}
    (h : ∀ x : D → ℂ, p *ᵥ Evaluation.Frames.tensorVec x v = Evaluation.Frames.tensorVec v x) : Transparent p v := by
  intro a b
  funext y
  have e := congrFun (h (Pi.single b 1)) (y, a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Evaluation.Frames.tensorVec, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, mul_ite, mul_one, mul_zero] at e
  simp only [Matrix.mulVec, dotProduct, passageBlock]
  convert e using 1
  split_ifs <;> rfl

theorem kronecker_mulVec_tensorVec' (A : Matrix X X' ℂ) (B : Matrix Y Y' ℂ) (u : X' → ℂ) (v : Y' → ℂ) :
    (A ⊗ₖ B) *ᵥ Evaluation.Frames.tensorVec u v = Evaluation.Frames.tensorVec (A *ᵥ u) (B *ᵥ v) := by
  funext ij
  simp only [Matrix.mulVec, dotProduct, Evaluation.Frames.tensorVec, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end PassageTools4

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- The reference class `csup` of the coarse classes of columns, as a label of the code `true`. -/
abbrev refC : (outerCodeFamily _ _ M.hL M.hR).X true := charts.right.referenceClass

/-- The entries `B_V(a, b)` of the passage of the coarse classes of columns through `Vᵛ`. -/
abbrev blockV (a b : (outerCodeFamily _ _ M.hL M.hR).X true) : Matrix (Fin q) (Fin q) ℂ :=
  passageBlock (M.Lv.pass true) a b

/-- The entries `B_1(a, b)` of the passage of the coarse classes of columns through `V`. -/
abbrev block1 (a b : (outerCodeFamily _ _ M.hL M.hR).X true) : Matrix (Fin q) (Fin q) ℂ :=
  passageBlock (M.L1.pass true) a b

/-- The graded summand of `r₁(p)`. -/
abbrev junction1Part (x : (outerCodeFamily _ _ M.hL M.hR).X true) :
    Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ :=
  (blockV M (refC M) x)ᴴ ⊗ₖ (1 : Matrix (Fin q × (Fin q × Fin q)) _ ℂ)

/-- The graded summand of `r₃(p)`. -/
def junction3Part (x : (outerCodeFamily _ _ M.hL M.hR).X true) :
    Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ :=
  Matrix.of fun a b => (passageBlock ((M.Lv.tensor (M.L1.tensor M.Lv)).pass true) (refC M) x)ᴴ
      (a.1, (a.2.1, a.2.2.1)) (b.1, (b.2.1, b.2.2.1)) * (if a.2.2.2 = b.2.2.2 then 1 else 0)

/-- The copying `δ ⊗ δ : A ⊗ A → Vᵛ V Vᵛ V`. -/
def deltaTwo : Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × Fin q) ℂ :=
  Matrix.of fun a j => deltaMat q (a.1, a.2.1) j.1 * deltaMat q (a.2.2.1, a.2.2.2) j.2

theorem junction1_grad (k : ℕ) (r : Fin k) :
    junction1 M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r (junction1Part M) := by
  ext a b
  rw [junction1, Matrix.of_apply, adjRight_grad (outerCodeFamily _ _ M.hL M.hR) (listR k) r M.Lv
    (refC M)]
  simp only [gradMat, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, Matrix.one_apply, mul_assoc]

theorem junction3_grad (k : ℕ) (r : Fin k) :
    junction3 M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r (junction3Part M) := by
  ext a b
  rw [junction3, Matrix.of_apply, adjRight_grad (outerCodeFamily _ _ M.hL M.hR) (listR k) r
    (M.Lv.tensor (M.L1.tensor M.Lv)) (refC M)]
  simp only [gradMat, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, junction3Part, Matrix.of_apply,
    mul_assoc]

theorem delta_grad (k : ℕ) (r : Fin k) :
    (Matrix.of fun (a : AmbCoord M k) (j : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) =>
      (if a.1 = j.1 then (1 : ℂ) else 0) * deltaMat q (a.2.1, a.2.2.1) j.2.1 *
        deltaMat q (a.2.2.2.1, a.2.2.2.2) j.2.2) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r (fun _ => deltaTwo (q := q)) := by
  rw [gradMat_const]
  ext a j
  simp [deltaTwo, Matrix.one_apply, mul_assoc]

theorem iota_grad (k : ℕ) (r : Fin k) :
    transferIota M k r = gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
      (fun x => junction1Part M x * junction3Part M x * deltaTwo (q := q)) := by
  rw [transferIota, junction1_grad, junction3_grad, delta_grad M k r, gradMat_mul]
  erw [gradMat_mul]

include M in
theorem blockV_star (a b : (outerCodeFamily _ _ M.hL M.hR).X true) (i j : Fin q) :
    star (blockV M a b i j) = blockV M a b j i := by
  have h := congrFun (congrFun ((M.Lv.magic true).hermitian a b).eq j) i
  simpa [Matrix.conjTranspose_apply] using h

include M in
theorem block1_star (a b : (outerCodeFamily _ _ M.hL M.hR).X true) (i j : Fin q) :
    star (block1 M a b i j) = block1 M a b j i := by
  have h := congrFun (congrFun ((M.L1.magic true).hermitian a b).eq j) i
  simpa [Matrix.conjTranspose_apply] using h

theorem blockV_herm (a b : (outerCodeFamily _ _ M.hL M.hR).X true) : (blockV M a b)ᴴ = blockV M a b :=
  ((M.Lv.magic true).hermitian a b).eq

/-- `r₃(p)` summand by summand: `∑_{h, h'} B_V(h, x) ⊗ B_1(h', h) ⊗ B_V(c, h') ⊗ 1`. -/
theorem junction3Part_eq (x : (outerCodeFamily _ _ M.hL M.hR).X true) :
    junction3Part M x = ∑ h, ∑ h', blockV M h x ⊗ₖ (block1 M h' h ⊗ₖ
      (blockV M (refC M) h' ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) := by
  ext a b
  simp only [junction3Part, Matrix.of_apply, Matrix.conjTranspose_apply, Carrier.tensor_pass,
    passageBlock_successiveCarrierPassage, Matrix.sum_apply, kroneckerMap_apply, star_sum, star_mul',
    Matrix.one_apply, Finset.sum_mul]
  have sV : ∀ a b i j, star (passageBlock (M.Lv.pass true) a b i j) = passageBlock (M.Lv.pass true) a b j i :=
    blockV_star M
  have s1 : ∀ a b i j, star (passageBlock (M.L1.pass true) a b i j) = passageBlock (M.L1.pass true) a b j i :=
    block1_star M
  simp only [sV, s1, Finset.sum_mul, Finset.mul_sum, blockV, block1]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => by ring

/-- The product `r₁(p) r₃(p)` summand by summand. -/
abbrev midPart (x : (outerCodeFamily _ _ M.hL M.hR).X true) :
    Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ :=
  ∑ h', blockV M (refC M) x ⊗ₖ (block1 M h' (refC M) ⊗ₖ
      (blockV M (refC M) h' ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))

theorem one_four : (1 : Matrix (Fin q × (Fin q × Fin q)) (Fin q × (Fin q × Fin q)) ℂ) =
    (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  simp

theorem junction13 (x : (outerCodeFamily _ _ M.hL M.hR).X true) :
    junction1Part M x * junction3Part M x = midPart M x := by
  rw [junction3Part_eq, junction1Part, blockV_herm, one_four, Matrix.mul_sum]
  simp only [Matrix.mul_sum, ← mul_kronecker_mul, Matrix.one_mul, (M.Lv.magic true).columnProduct,
    ite_kronecker', zero_kronecker]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_ite_eq]; simp

theorem junction31 (x : (outerCodeFamily _ _ M.hL M.hR).X true) :
    junction3Part M x * junction1Part M x = midPart M x := by
  rw [junction3Part_eq, junction1Part, blockV_herm, one_four, Matrix.sum_mul]
  simp only [Matrix.sum_mul, ← mul_kronecker_mul, Matrix.mul_one, (M.Lv.magic true).columnProduct,
    ite_kronecker', zero_kronecker]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_ite_eq']; simp

theorem midPart_idem (x : (outerCodeFamily _ _ M.hL M.hR).X true) : midPart M x * midPart M x = midPart M x := by
  simp only [midPart, Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul, Matrix.mul_one,
    (M.Lv.magic true).rowProduct, (M.L1.magic true).columnProduct, ite_kronecker', kronecker_ite',
    zero_kronecker, kronecker_zero, if_true]
  refine Finset.sum_congr rfl fun h' _ => ?_
  simp

theorem deltaTwo_apply (a : Fin q × (Fin q × (Fin q × Fin q))) (j : Fin q × Fin q) :
    (deltaTwo (q := q)) a j = if a = (j.1, (j.1, (j.2, j.2))) then 1 else 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨j1, j2⟩ := j
  simp only [deltaTwo, Matrix.of_apply, deltaMat, coordinateCopy, Prod.mk.injEq]
  by_cases h1 : a1 = j1 <;> by_cases h2 : a2 = j1 <;> by_cases h3 : a3 = j2 <;> by_cases h4 : a4 = j2 <;>
    simp [h1, h2, h3, h4]

theorem deltaTwo_sandwich
    (X : Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ) (j j' : Fin q × Fin q) :
    ((deltaTwo (q := q))ᴴ * X * (deltaTwo (q := q))) j j' =
      X (j.1, (j.1, (j.2, j.2))) (j'.1, (j'.1, (j'.2, j'.2))) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, deltaTwo_apply, apply_ite star, star_one, star_zero,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem transferIota_eq (k : ℕ) (r : Fin k) :
    transferIota M k r =
      junction1 M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)) *
        junction3 M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)) *
        (Matrix.of fun (a : AmbCoord M k) (j : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) =>
          (if a.1 = j.1 then (1 : ℂ) else 0) * deltaMat q (a.2.1, a.2.2.1) j.2.1 *
            deltaMat q (a.2.2.2.1, a.2.2.2.2) j.2.2) := rfl

/-- **`r₁(p)` is self-adjoint.** -/
theorem junction1_selfAdjoint (k : ℕ) (r : Fin k) :
    (junction1 M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)))ᴴ =
      junction1 M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)) := by
  have h := adjRight_selfAdjoint (outerCodeFamily _ _ M.hL M.hR) (listR k) r M.Lv (refC M) M.flipsR
  ext a b
  have e := congrFun (congrFun h (a.1, a.2.1)) (b.1, b.2.1)
  rw [Matrix.conjTranspose_apply] at e ⊢
  simp only [junction1, Matrix.of_apply, star_mul', ← e]
  by_cases hab : a.2.2 = b.2.2
  · simp [hab]
  · simp [hab, Ne.symm hab]

/-- **`r₃(p)` is self-adjoint.** -/
theorem junction3_selfAdjoint (k : ℕ) (r : Fin k) :
    (junction3 M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)))ᴴ =
      junction3 M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)) := by
  have h := adjRight_selfAdjoint (outerCodeFamily _ _ M.hL M.hR) (listR k) r (M.Lv.tensor (M.L1.tensor M.Lv))
    (refC M) M.flipsR
  ext a b
  have e := congrFun (congrFun h (a.1, (a.2.1, (a.2.2.1, a.2.2.2.1)))) (b.1, (b.2.1, (b.2.2.1, b.2.2.2.1)))
  rw [Matrix.conjTranspose_apply] at e ⊢
  simp only [junction3, Matrix.of_apply, star_mul', ← e]
  by_cases hab : a.2.2.2.2 = b.2.2.2.2
  · simp [hab]
  · simp [hab, Ne.symm hab]

/-- The scalar `|S|/q = 1/n_R`. -/
abbrev transferScale : ℂ := (pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹

theorem delta_midPart_delta (x : (outerCodeFamily _ _ M.hL M.hR).X true) :
    (deltaTwo (q := q))ᴴ * midPart M x * deltaTwo (q := q) = (transferScale (pair := pair) (q := q)) ^ 2 • 1 := by
  ext ⟨j1, j2⟩ ⟨j1', j2'⟩
  rw [deltaTwo_sandwich]
  have hd : ∀ h' (y : Fin q), blockV M (refC M) h' y y = transferScale (pair := pair) (q := q) :=
    fun h' y => M.Lv_rightBlock_out_diag h' y
  have hs := congrFun (congrFun ((M.L1.magic true).columnSum (refC M)) j1) j1'
  simp only [Matrix.sum_apply] at hs
  simp only [midPart, Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h2 : j2 = j2'
  · subst h2
    simp only [hd, Matrix.one_apply_eq, mul_one]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hs]
    by_cases h1 : j1 = j1'
    · subst h1; simp [hd, sq]
    · simp [h1]
  · simp [h2]

/-- **`ι^* ι = (|S|/q)² = n_R^{-2}`** (Lemma 15.36): `n_R ι` is an isometry. -/
theorem iota_isometry (k : ℕ) (r : Fin k) :
    (transferIota M k r)ᴴ * transferIota M k r = (transferScale (pair := pair) (q := q)) ^ 2 • 1 := by
  have hstar : (transferIota M k r)ᴴ = gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
      (fun x => (deltaTwo (q := q))ᴴ * (junction3Part M x * junction1Part M x)) := by
    rw [transferIota_eq, conjTranspose_mul, conjTranspose_mul, junction1_selfAdjoint, junction3_selfAdjoint,
      delta_grad M k r, gradMat_const, conjTranspose_kronecker, conjTranspose_one, ← gradMat_const,
      junction1_grad, junction3_grad, gradMat_mul]
    erw [gradMat_mul]
  rw [hstar, iota_grad]
  erw [gradMat_mul]
  have e : ∀ x, (deltaTwo (q := q))ᴴ * (junction3Part M x * junction1Part M x) *
      (junction1Part M x * junction3Part M x * deltaTwo (q := q)) = (transferScale (pair := pair) (q := q)) ^ 2 • 1 := by
    intro x
    rw [junction31, ← Matrix.mul_assoc, junction13,
      Matrix.mul_assoc ((deltaTwo (q := q))ᴴ) (midPart M x) (midPart M x), midPart_idem, delta_midPart_delta]
  simp only [e, gradMat_const, Matrix.kronecker_smul, Matrix.one_kronecker_one]

/-- The regrouping of the string `Vᵛ V Vᵛ V` into two strings `Vᵛ V`. -/
def regroupTwo : Fin q × (Fin q × (Fin q × Fin q)) ≃ (Fin q × Fin q) × (Fin q × Fin q) where
  toFun a := ((a.1, a.2.1), (a.2.2.1, a.2.2.2))
  invFun b := (b.1.1, (b.1.2, (b.2.1, b.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem deltaTwo_eq : (deltaTwo (q := q)) = (deltaMat q ⊗ₖ deltaMat q).submatrix (regroupTwo (q := q)) id := by
  ext a j; rfl

/-- The entry `B(c, c)` of the passage of the coarse classes of columns through `(Vᵛ V)(Vᵛ V)`, regrouped. -/
abbrev blockFour : Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ :=
  (passageBlock (((M.Lv.tensor M.L1).tensor (M.Lv.tensor M.L1)).pass true) (refC M) (refC M)).submatrix
    (regroupTwo (q := q)) (regroupTwo (q := q))

/-- **`δ ⊗ δ` is natural**: `(δ ⊗ δ) B_{AA}(c, c) = B_{(VᵛV)(VᵛV)}(c, c) (δ ⊗ δ)`. -/
theorem deltaTwo_block :
    (deltaTwo (q := q)) * passageBlock ((M.AL.tensor M.AL).pass true) (refC M) (refC M) =
      blockFour M * deltaTwo (q := q) := by
  have h := (Carrier.Hom.kron M.AL_diagR M.AL_diagR) true (refC M) (refC M)
  ext a j
  have e := congrFun (congrFun h (regroupTwo a)) j
  rw [deltaTwo_eq, blockFour, Matrix.submatrix_mul_equiv _ _ _ (regroupTwo (q := q)) id]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at e ⊢
  exact e.symm

/-- `B_{(VᵛV)(VᵛV)}(c, c) = ∑_{g, h₁, h₃} B_V(h₁, c) ⊗ B_1(g, h₁) ⊗ B_V(h₃, g) ⊗ B_1(c, h₃)`. -/
theorem blockFour_eq :
    blockFour M = ∑ g, ∑ h1, ∑ h3, blockV M h1 (refC M) ⊗ₖ (block1 M g h1 ⊗ₖ
      (blockV M h3 g ⊗ₖ block1 M (refC M) h3)) := by
  ext a b
  simp only [blockFour, Matrix.submatrix_apply, regroupTwo, Equiv.coe_fn_mk, Carrier.tensor_pass,
    passageBlock_successiveCarrierPassage, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h3 _ => by ring

/-- The summand of `ι` on `𝒥`: `B_V(c, c) ⊗ ∑_{h'} B_1(h', c) ⊗ B_V(c, h') ⊗ B_1(c, c)`. -/
abbrev cutPart : Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ :=
  ∑ h', blockV M (refC M) (refC M) ⊗ₖ (block1 M h' (refC M) ⊗ₖ
      (blockV M (refC M) h' ⊗ₖ block1 M (refC M) (refC M)))

theorem midPart_blockFour : midPart M (refC M) * blockFour M = cutPart M := by
  rw [blockFour_eq]
  have cV : ∀ a b x : (outerCodeFamily _ _ M.hL M.hR).X true,
      passageBlock (M.Lv.pass true) a x * passageBlock (M.Lv.pass true) b x =
        if a = b then passageBlock (M.Lv.pass true) a x else 0 :=
    fun a b x => (M.Lv.magic true).columnProduct x a b
  have c1 : ∀ a b x : (outerCodeFamily _ _ M.hL M.hR).X true,
      passageBlock (M.L1.pass true) a x * passageBlock (M.L1.pass true) b x =
        if a = b then passageBlock (M.L1.pass true) a x else 0 :=
    fun a b x => (M.L1.magic true).columnProduct x a b
  simp only [midPart, cutPart, blockV, block1, Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul, Matrix.one_mul,
    cV, c1, ite_kronecker', kronecker_ite',
    zero_kronecker, kronecker_zero]
  refine Finset.sum_congr rfl fun h' _ => ?_
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, cV, c1, ite_kronecker', kronecker_ite']

theorem transferProj_grad (k : ℕ) (r : Fin k) :
    transferProj M k r = gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
      (fun x => if x = refC M then passageBlock ((M.AL.tensor M.AL).pass true) (refC M) (refC M) else 0) := by
  rw [transferProj, returnProj, adjLeft_grad (W := Fin q × Fin q) (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M) M.flipsR,
    adjRight_grad (outerCodeFamily _ _ M.hL M.hR) (listR k) r (M.AL.tensor M.AL) (refC M)]
  erw [gradMat_mul]
  congr 1
  funext x
  by_cases hx : x = refC M
  · subst hx
    rw [if_pos rfl, if_pos rfl, Matrix.one_mul]
    exact ((M.AL.tensor M.AL).magic true).hermitian _ _
  · rw [if_neg hx, if_neg hx, Matrix.zero_mul]

theorem transferIotaJ_eq (k : ℕ) (r : Fin k) :
    transferIotaJ M k r = transferIota M k r * transferProj M k r := rfl

/-- **`ι` on the transfer wire**: `ι l(p) r(p) = R_c ⊗ (B_V(c,c) ⊗ ∑_{h'} B_1(h',c) ⊗ B_V(c,h') ⊗ B_1(c,c)) (δ ⊗ δ)`. -/
theorem iotaJ_grad (k : ℕ) (r : Fin k) :
    transferIotaJ M k r = gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
      (fun x => if x = refC M then cutPart M * deltaTwo (q := q) else 0) := by
  rw [transferIotaJ_eq, iota_grad, transferProj_grad]
  erw [gradMat_mul]
  congr 1
  funext x
  by_cases hx : x = refC M
  · subst hx
    rw [if_pos rfl, if_pos rfl, junction13, Matrix.mul_assoc, deltaTwo_block, ← Matrix.mul_assoc,
      midPart_blockFour]
  · rw [if_neg hx, if_neg hx, Matrix.mul_zero]

/-! ### The host in the coordinates of `V Vᵛ` -/

/-- The chart `G_L` of the host. -/
abbrev hostG : Matrix (Fin q × Fin q) (pair.rightSupport × Fin q) ℂ := hostZChart charts

/-- The entry `B(c, c)` of the passage of the coarse classes of columns through `V Vᵛ`. -/
abbrev blockHost : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  passageBlock ((M.L1.tensor M.Lv).pass true) (refC M) (refC M)

theorem blockHost_trace : (blockHost M).trace = (Fintype.card (pair.rightSupport × Fin q) : ℂ) := by
  have h : (blockHost M).trace = (pair.rightSupport.card : ℂ) * Fintype.card (Fin q) := by
    rw [blockHost, CodeFamily.Carrier.tensor_pass, M.L1_true, M.Lv_true]
    exact charts.rightForm.trace_tensorMate_block M.hadamard C.entryPositive
      (pair.outerChargedPassage_dualLaws C finite charts).2.2.1 _ _
  exact h.trans (by simp [Fintype.card_prod, Fintype.card_coe])

/-- **`B_{V Vᵛ}(c, c) = G_L G_L^*`**: the entry at `(csup, csup)` of the passage of the coarse classes of columns
through `V Vᵛ` is the projection onto the host `Z`. -/
theorem blockHost_eq : blockHost M = hostG (charts := charts) * (hostG (charts := charts))ᴴ := by
  set B := blockHost M
  set G := hostG (charts := charts)
  have hBG : B * G = G := by
    have h := M.chart_hom true (refC M) (refC M)
    rw [M.host_point (refC M), if_pos rfl, Matrix.mul_one] at h
    exact h
  have hBh : Bᴴ = B := ((M.L1.tensor M.Lv).magic true).hermitian _ _
  have hBB : B * B = B := (((M.L1.tensor M.Lv).magic true).rowProduct _ _ _).trans (if_pos rfl)
  have hGG : Gᴴ * G = 1 := M.chart_iso
  set Pm := G * Gᴴ
  have hBP : B * Pm = Pm := by rw [← Matrix.mul_assoc, hBG]
  have hPB : Pm * B = Pm := by
    have := congrArg conjTranspose hBP
    rwa [conjTranspose_mul, hBh, show Pmᴴ = Pm by simp [Pm, conjTranspose_mul]] at this
  have hPh : Pmᴴ = Pm := by simp [Pm, conjTranspose_mul]
  have hPP : Pm * Pm = Pm := by
    rw [show Pm * Pm = G * (Gᴴ * G) * Gᴴ by simp only [Pm, Matrix.mul_assoc], hGG, Matrix.mul_one]
  have hD : (B - Pm) * (B - Pm) = B - Pm := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hBB, hBP, hPB, hPP]; abel
  have hDh : (B - Pm)ᴴ = B - Pm := by rw [conjTranspose_sub, hBh, hPh]
  have htr : (B - Pm).trace = 0 := by
    rw [trace_sub, blockHost_trace, trace_mul_comm, hGG, trace_one, sub_self]
  have hz : B - Pm = 0 := by
    apply (trace_conjTranspose_mul_self_eq_zero_iff).mp
    rw [hDh, hD, htr]
  exact sub_eq_zero.mp hz

/-- **`(V Vᵛ)^p = p𝒩 ⊗ Z`** (15.hostp, Lemma 15.35), in the coordinates of `V Vᵛ`: with the lists of `C_R` adjoined,
the projection of the string `V Vᵛ` returning to `p` is `L_p ⊗ G_L G_L^*`. -/
theorem host_returnProj (k : ℕ) (r : Fin k) :
    returnProj (outerCodeFamily _ _ M.hL M.hR) (listR k) (M.L1.tensor M.Lv)
        (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)) =
      listLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)) ⊗ₖ
        (hostG (charts := charts) * (hostG (charts := charts))ᴴ) := by
  rw [returnProj_place (listR k) (M.L1.tensor M.Lv) r (refC M) M.flipsR]
  congr 1
  rw [((M.L1.tensor M.Lv).magic true).hermitian _ _ |>.eq]
  exact blockHost_eq M

/-! ### The range of `ι` lies in `𝒱` -/

/-- The regrouped tensor product `X ⊗ Y` of a matrix on `V Vᵛ` and one on `V`, on `V Vᵛ V`. -/
def regroupKron (X : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (Y : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin q × (Fin q × Fin q)) (Fin q × (Fin q × Fin q)) ℂ :=
  Matrix.of fun a b => X (a.1, a.2.1) (b.1, b.2.1) * Y a.2.2 b.2.2

theorem cutPart_eq : cutPart M = blockV M (refC M) (refC M) ⊗ₖ regroupKron (blockHost M) (block1 M (refC M) (refC M)) := by
  ext a b
  simp only [cutPart, regroupKron, blockHost, Carrier.tensor_pass, passageBlock_successiveCarrierPassage,
    Matrix.sum_apply, kroneckerMap_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- The projection `Ξ Ξ^*` onto `𝒱` in the string `Vᵛ V Vᵛ V`: `1 ⊗ Z₀ᵀ ⊗ G_L G_L^* ⊗ Z₀`. -/
theorem ambEmbed_mul_conjTranspose (k : ℕ) :
    ambEmbed M k * (ambEmbed M k)ᴴ = (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
      ((cornerZ charts)ᵀ ⊗ₖ regroupKron (hostG (charts := charts) * (hostG (charts := charts))ᴴ) (cornerZ charts)) := by
  ext a b
  simp only [ambEmbed, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, kroneckerMap_apply,
    regroupKron, cornerZ, Matrix.transpose_apply, Fintype.sum_prod_type, Matrix.one_apply, star_mul', star_star,
    apply_ite star, star_one, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  rcases eq_or_ne a.1 b.1 with h | h
  · rw [if_pos h, Finset.sum_eq_single b.1]
    · simp only [if_true, h]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      conv_rhs => enter [2, x]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x3 _ => by
        ring
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ =>
      Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x3 _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.trans h1.symm) h
    · rfl
    · rfl

/-- **`Ξ Ξ^* = 1 ⊗ (B_V(c,c) ⊗ ∑_{h'} B_1(h',c) ⊗ B_V(c,h') ⊗ B_1(c,c))`**: the projection onto `𝒱` is the summand of
`ι` on `𝒥`. -/
theorem ambEmbed_proj (k : ℕ) :
    ambEmbed M k * (ambEmbed M k)ᴴ =
      (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ cutPart M := by
  rw [ambEmbed_mul_conjTranspose, cutPart_eq, ← blockHost_eq M]
  have e1 : blockV M (refC M) (refC M) = (cornerZ charts)ᵀ := (cornerProj_block_dual M).1
  have e2 : block1 M (refC M) (refC M) = cornerZ charts := (cornerProj_block M).1
  rw [e1, e2]

theorem cutPart_idem : cutPart M * cutPart M = cutPart M := by
  have rV : ∀ a x z : (outerCodeFamily _ _ M.hL M.hR).X true,
      passageBlock (M.Lv.pass true) a x * passageBlock (M.Lv.pass true) a z =
        if x = z then passageBlock (M.Lv.pass true) a x else 0 :=
    fun a x z => (M.Lv.magic true).rowProduct a x z
  have r1 : ∀ a x z : (outerCodeFamily _ _ M.hL M.hR).X true,
      passageBlock (M.L1.pass true) a x * passageBlock (M.L1.pass true) a z =
        if x = z then passageBlock (M.L1.pass true) a x else 0 :=
    fun a x z => (M.L1.magic true).rowProduct a x z
  have c1 : ∀ a b x : (outerCodeFamily _ _ M.hL M.hR).X true,
      passageBlock (M.L1.pass true) a x * passageBlock (M.L1.pass true) b x =
        if a = b then passageBlock (M.L1.pass true) a x else 0 :=
    fun a b x => (M.L1.magic true).columnProduct x a b
  simp only [cutPart, blockV, block1, Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul, rV, r1, c1,
    ite_kronecker', kronecker_ite', zero_kronecker, kronecker_zero, if_true]
  refine Finset.sum_congr rfl fun h' _ => ?_
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', rV, r1, c1, ite_kronecker', kronecker_ite']

/-- **`ι` maps `𝒥` into `𝒱`**: `Ξ Ξ^* ι l(p) r(p) = ι l(p) r(p)` (Lemma 15.36). -/
theorem ambEmbed_iotaJ (k : ℕ) (r : Fin k) :
    ambEmbed M k * ((ambEmbed M k)ᴴ * transferIotaJ M k r) = transferIotaJ M k r := by
  rw [← Matrix.mul_assoc, ambEmbed_proj, ← gradMat_const (outerCodeFamily _ _ M.hL M.hR) (listR k) r, iotaJ_grad]
  erw [gradMat_mul]
  congr 1
  funext x
  split_ifs
  · rw [← Matrix.mul_assoc, cutPart_idem]
  · rw [Matrix.mul_zero]

/-! ### The passage through `𝒱` keeps the range of `ι` -/

open SymPlGH.Paper.StepsDualYB (mate mateCup)

/-- The passage `ĉ = (c ⊗ c̄)` of the fine classes of rows through `End(Y) = Y ⊗ Ȳ`. -/
abbrev hatPass : Matrix ((pair.rightSupport × pair.rightSupport) × pair.rightSupport)
    (pair.rightSupport × (pair.rightSupport × pair.rightSupport)) ℂ :=
  reverseEndPassage (checkerboardMatePassage (cornerPass M))

theorem hatPass_eq : hatPass M = successiveCarrierPassage (cornerPass M) (mate (cornerPass M)) := by
  rw [hatPass, reverseEndPassage, checkerboardMate_twice,
    checkerboardMate_eq_mate _ (cornerPass_laws M).1.hermitian]

include M in
theorem cornerPass_isPassage : SymPlGH.Paper.StepsDualYB.IsPassage (cornerPass M) := by
  obtain ⟨hmagic, -, -, -, -⟩ := cornerPass_laws M
  exact (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries (cornerPass M)).2
    ⟨hmagic.hermitian, hmagic.idempotent, hmagic.rowSum, hmagic.columnSum⟩

theorem hatPass_unitary : (hatPass M)ᴴ * hatPass M = 1 ∧ hatPass M * (hatPass M)ᴴ = 1 := by
  have hm := SymPlGH.Paper.StepsDualYB.mate_isPassage (cornerPass_isPassage M)
  have hc := cornerPass_isPassage M
  rw [hatPass_eq]
  exact successiveCarrierPassage_unitary _ _ hc.1 hc.2.1 hm.1 hm.2.1

/-- **On the matrices of the corner wire the passage of the host is `ĉ`**: `c_Z (1 ⊗ K^*) = (K^* ⊗ 1) ĉ`, the
chart `K^*` of `End(Y)` in the host commutes with the passages (Lemma 15.35). -/
theorem host_corner_comm : CommutesPass (hatPass M) (hostZPass M) (cornerSourceK charts)ᴴ := by
  have hK : cornerSourceK charts * (cornerSourceK charts)ᴴ = 1 := M.X.hostChart_coisometry charts.right charts.rightForm
  have hZ := (host_algebra_core M 1 0).2.2.2.1
  have hc := (host_algebra_core M 1 0).2.2.2.2.2
  refine commutesPass_of_compress hZ (by rwa [conjTranspose_conjTranspose]) (hatPass_unitary M).1 ?_
  rw [conjTranspose_conjTranspose]
  exact hc

/-- The two cups `Ω ⊗ Ω` of `Ȳ ⊗ (Y ⊗ Ȳ) ⊗ Y`, in the coordinates `S`. -/
def twoCupsS : pair.rightSupport × ((pair.rightSupport × pair.rightSupport) × pair.rightSupport) → ℂ :=
  fun v => if v.1 = v.2.1.1 ∧ v.2.1.2 = v.2.2 then 1 else 0

/-- **The two cups are transparent** for the passage through `Ȳ`, `Y`, `Ȳ` and `Y` by `c̄` and `c` alternately. -/
theorem twoCupsS_transparent :
    Transparent (successiveCarrierPassage (mate (cornerPass M))
      (successiveCarrierPassage (hatPass M) (cornerPass M))) (twoCupsS (pair := pair)) := by
  obtain ⟨hmagic, -, -, -, -⟩ := cornerPass_laws M
  set c := cornerPass M
  set m := mate c
  have hcup := SymPlGH.Paper.Section15Steps.cup_transparent_mate_left hmagic
  have T1 := Transparent.successive hcup hcup
  have s1 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage m c) (successiveCarrierPassage m c))
      (successiveCarrierPassage m (successiveCarrierPassage c (successiveCarrierPassage m c)))
      (Carrier.assocMat pair.rightSupport pair.rightSupport (pair.rightSupport × pair.rightSupport))ᴴ :=
    (commutesPass_assoc m c (successiveCarrierPassage m c)).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have s2 : CommutesPass (successiveCarrierPassage m (successiveCarrierPassage c (successiveCarrierPassage m c)))
      (successiveCarrierPassage m (successiveCarrierPassage (successiveCarrierPassage c m) c))
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
        Carrier.assocMat pair.rightSupport pair.rightSupport pair.rightSupport) :=
    CommutesPass.passOne.passKron (commutesPass_assoc c m c)
  have T2 := (T1.map s1).map s2
  rw [hatPass_eq]
  convert T2 using 1
  funext ⟨s1', ⟨⟨s2', s3'⟩, s4'⟩⟩
  rw [one_kronecker_mulVec_apply, assocMat_mulVec_apply]
  rw [assocMat_conjTranspose_mulVec_apply]
  simp only [twoCupsS, Evaluation.Frames.tensorVec, mateCup, Matrix.of_apply, ite_and]
  by_cases h1 : s1' = s2' <;> simp [h1]

/-- The chart `1 ⊗ K^* ⊗ 1` of `Ȳ ⊗ End(Y) ⊗ Y` in `Ȳ ⊗ Z ⊗ Y`. -/
abbrev cornerChartV : Matrix (pair.rightSupport × ((pair.rightSupport × Fin q) × pair.rightSupport))
    (pair.rightSupport × ((pair.rightSupport × pair.rightSupport) × pair.rightSupport)) ℂ :=
  (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ ((cornerSourceK charts)ᴴ ⊗ₖ
    (1 : Matrix pair.rightSupport pair.rightSupport ℂ))

/-- **The anchor of the range step**: `p ⊗ Ω ⊗ Ω` in the coordinates of `𝒱`. -/
def transferAnchor (k : ℕ) (r : Fin k) : VCoord M k → ℂ :=
  Evaluation.Frames.tensorVec (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M))
    (cornerChartV (charts := charts) *ᵥ twoCupsS (pair := pair))

/-- **The anchor `p ⊗ Ω ⊗ Ω` is transparent** for the passage `c_𝒱` of the fine classes of rows through `𝒱`. -/
theorem transferAnchor_transparent (k : ℕ) (r : Fin k) :
    Transparent (transferAmbPass M k) (transferAnchor M k r) := by
  have hin : Transparent (successiveCarrierPassage (mate (cornerPass M))
      (successiveCarrierPassage (hostZPass M) (cornerPass M))) (cornerChartV (charts := charts) *ᵥ twoCupsS (pair := pair)) :=
    (twoCupsS_transparent M).map (CommutesPass.passOne.passKron ((host_corner_comm M).passKron CommutesPass.passOne))
  have hlist : Transparent (coordinateCodeExchange (D := pair.rightSupport)
      (X := (outerCodeFamily _ _ M.hL M.hR).Tup (listR k)))
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M)) := by
    intro a b
    rw [coordinateCodeExchange_block]
    split_ifs <;> simp
  exact hlist.successive hin

/-! ### The anchor lies in the range of `ι` -/

/-- The regrouping of `𝒩 ⊗ Vᵛ V Vᵛ V` with `V Vᵛ` in the middle. -/
def ambRegroup (k : ℕ) : AmbCoord M k ≃
    (outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × ((Fin q × Fin q) × Fin q)) where
  toFun a := (a.1, (a.2.1, ((a.2.2.1, a.2.2.2.1), a.2.2.2.2)))
  invFun b := (b.1, (b.2.1, (b.2.2.1.1, (b.2.2.1.2, b.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

theorem ambEmbed_eq (k : ℕ) : ambEmbed M k =
    ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ (charts.right.maskedSource.map star ⊗ₖ
      (hostZChart charts ⊗ₖ charts.right.maskedSource))).submatrix (ambRegroup M k) id := by
  ext a v
  simp [ambEmbed, ambRegroup, Matrix.one_apply, mul_assoc]

/-- **`Ξ` is an isometry.** -/
theorem ambEmbed_conj_mul_self (k : ℕ) : (ambEmbed M k)ᴴ * ambEmbed M k = 1 := by
  have hU := (maskedSource_laws M).1
  have hUb : (charts.right.maskedSource.map star)ᴴ * charts.right.maskedSource.map star = 1 := by
    ext i j
    have h := congrArg (fun A : Matrix pair.rightSupport pair.rightSupport ℂ => star (A i j)) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Matrix.map_apply,
      Matrix.one_apply, apply_ite star, star_one, star_zero] at h ⊢
    rw [← h]
  rw [ambEmbed_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (ambRegroup M k) id]
  simp only [Matrix.submatrix_id_id, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, hU, hUb, M.chart_iso, Matrix.one_kronecker_one]

theorem ambEmbed_conj_cut (k : ℕ) :
    (ambEmbed M k)ᴴ * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ cutPart M) =
      (ambEmbed M k)ᴴ := by
  rw [← ambEmbed_proj, ← Matrix.mul_assoc, ambEmbed_conj_mul_self, Matrix.one_mul]

theorem gradMat_ite {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] (k : ℕ) (r : Fin k)
    (T : Matrix W W' ℂ) :
    gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r (fun x => if x = refC M then T else 0) =
      gradR (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M) ⊗ₖ T := by
  simp only [gradMat, kronecker_ite', kronecker_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **`ι : 𝒥 → 𝒱` in the coordinates of `𝒱`**: `Ξ^* ι l(p) r(p) = Ξ^* (R_c ⊗ (δ ⊗ δ))`. -/
theorem iotaV_eq (k : ℕ) (r : Fin k) :
    transferIotaV M k r = (ambEmbed M k)ᴴ *
      (gradR (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M) ⊗ₖ deltaTwo (q := q)) := by
  rw [transferIotaV, iotaJ_grad]
  have e := ambEmbed_conj_cut M k
  have h2 : gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
      (fun x => if x = refC M then cutPart M * deltaTwo (q := q) else 0) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r (fun _ => cutPart M) *
        gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r (fun x => if x = refC M then deltaTwo (q := q) else 0) := by
    erw [gradMat_mul]
    congr 1; funext x; split_ifs <;> simp
  rw [← gradMat_ite, h2, gradMat_const, ← Matrix.mul_assoc, e, gradMat_ite]

theorem gradR_ref (k : ℕ) (r : Fin k) :
    gradR (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M) =
      Matrix.diagonal fun z => if z r = refC M then 1 else 0 := by
  rw [gradR, ← placeOne_central _ _ r _ M.flipsR, placeOne_listLeft _ _ r _ M.flipsR]

theorem deltaTwo_rowSum (a : Fin q × (Fin q × (Fin q × Fin q))) :
    ∑ j, (deltaTwo (q := q)) a j = if a.1 = a.2.1 ∧ a.2.2.1 = a.2.2.2 then 1 else 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  rw [Finset.sum_eq_single (a1, a3)]
  · rw [deltaTwo_apply]
    by_cases h1 : a1 = a2 <;> by_cases h2 : a3 = a4 <;> simp [h1, h2, Prod.ext_iff, eq_comm]
  · intro j _ hj
    rw [deltaTwo_apply, if_neg]
    intro h
    simp only [Prod.mk.injEq] at h
    exact hj (Prod.ext h.1.symm h.2.2.1.symm)
  · simp

/-- **`ι(w̃_𝒥) = p ⊗ Ω ⊗ Ω`** (15.twocups), read in the coordinates of `𝒱`: the image of the vector
`𝟙 ⊗ 𝟙 ⊗ 𝟙` (whose cut by `l(p) r(p)` is `w̃_𝒥`) is the anchor. -/
theorem iotaV_ones (k : ℕ) (r : Fin k) : transferIotaV M k r *ᵥ (fun _ => 1) = transferAnchor M k r := by
  rw [iotaV_eq, ← Matrix.mulVec_mulVec, gradR_ref]
  have h1 : (Matrix.diagonal (fun z : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k) => if z r = refC M then (1 : ℂ) else 0)
      ⊗ₖ deltaTwo (q := q)) *ᵥ (fun _ => 1) = Evaluation.Frames.tensorVec
        (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M))
        (fun a => if a.1 = a.2.1 ∧ a.2.2.1 = a.2.2.2 then 1 else 0) := by
    funext ⟨z, a⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.diagonal_apply,
      mul_one, Evaluation.Frames.tensorVec, ite_mul, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Fintype.sum_prod_type', deltaTwo_rowSum]
    simp only [placeOne, listGamma, slotPoint]
    split_ifs <;> simp
  rw [h1]
  funext ⟨z, ⟨s1, ⟨w, s4⟩⟩⟩
  simp only [transferAnchor, ambEmbed, cornerChartV, twoCupsS, cornerSourceK, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply,
    Evaluation.Frames.tensorVec, Matrix.mul_apply, Matrix.map_apply, star_mul', star_star, apply_ite star,
    star_one, star_zero, star_sum, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring

/-! ### `Q_ι` is a projection fixing the anchor -/

theorem transferProj_eq (k : ℕ) (r : Fin k) :
    transferProj M k r = gradR (outerCodeFamily _ _ M.hL M.hR) (listR k) r (refC M) ⊗ₖ
      passageBlock ((M.AL.tensor M.AL).pass true) (refC M) (refC M) := by
  rw [transferProj_grad, gradMat_ite]

theorem transferProj_selfAdjoint (k : ℕ) (r : Fin k) : (transferProj M k r)ᴴ = transferProj M k r := by
  rw [transferProj_eq, conjTranspose_kronecker, ((M.AL.tensor M.AL).magic true).hermitian _ _ |>.eq, gradR_ref,
    diagonal_conjTranspose]
  congr 2
  funext z
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem transferProj_idem (k : ℕ) (r : Fin k) : transferProj M k r * transferProj M k r = transferProj M k r := by
  rw [transferProj_eq, ← mul_kronecker_mul, gradR_mul, if_pos rfl,
    (((M.AL.tensor M.AL).magic true).rowProduct _ _ _).trans (if_pos rfl)]

theorem iotaJ_proj (k : ℕ) (r : Fin k) : transferIotaJ M k r * transferProj M k r = transferIotaJ M k r := by
  rw [transferIotaJ_eq, Matrix.mul_assoc, transferProj_idem]

theorem transferScale_ne_zero : transferScale (pair := pair) (q := q) ≠ 0 := by
  obtain ⟨s⟩ := (inferInstance : Nonempty pair.rightSupport)
  have hq : (q : ℂ) ≠ 0 := by
    have : 0 < q := lt_of_le_of_lt (Nat.zero_le _) s.1.isLt
    exact_mod_cast this.ne'
  have hS : (pair.rightSupport.card : ℂ) ≠ 0 := by
    have : 0 < pair.rightSupport.card := Finset.card_pos.mpr ⟨s.1, s.2⟩
    exact_mod_cast this.ne'
  exact mul_ne_zero hS (inv_ne_zero hq)

/-- **`n_R ι` is an isometry on `𝒥`**: `ι_𝒱^* ι_𝒱 = (|S|/q)² l(p) r(p)`. -/
theorem iotaV_isometry (k : ℕ) (r : Fin k) :
    (transferIotaV M k r)ᴴ * transferIotaV M k r = (transferScale (pair := pair) (q := q)) ^ 2 • transferProj M k r := by
  have h1 : (transferIotaV M k r)ᴴ * transferIotaV M k r = (transferIotaJ M k r)ᴴ * transferIotaJ M k r := by
    rw [transferIotaV, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ambEmbed_iotaJ]
  rw [h1, transferIotaJ_eq, conjTranspose_mul, transferProj_selfAdjoint, Matrix.mul_assoc,
    ← Matrix.mul_assoc (transferIota M k r)ᴴ, iota_isometry, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    transferProj_idem]

theorem iotaV_proj (k : ℕ) (r : Fin k) : transferIotaV M k r * transferProj M k r = transferIotaV M k r := by
  rw [transferIotaV, Matrix.mul_assoc, iotaJ_proj]

theorem rangeProj_mul_iotaV (k : ℕ) (r : Fin k) :
    transferRangeProj M k r * transferIotaV M k r = transferIotaV M k r := by
  have hk := transferScale_ne_zero (pair := pair) (q := q)
  have e : ((q : ℂ) * (pair.rightSupport.card : ℂ)⁻¹) = (transferScale (pair := pair) (q := q))⁻¹ := by
    rw [transferScale, mul_inv, inv_inv, mul_comm]
  rw [transferRangeProj, e, Matrix.smul_mul, Matrix.mul_assoc, iotaV_isometry, Matrix.mul_smul, iotaV_proj,
    smul_smul, ← mul_pow, inv_mul_cancel₀ hk, one_pow, one_smul]

/-- **`Q_ι = n_R² ι ι^*` is an orthogonal projection.** -/
theorem rangeProj_isOrthProjection (k : ℕ) (r : Fin k) : IsOrthProjection (transferRangeProj M k r) := by
  refine ⟨?_, ?_⟩
  · nth_rewrite 2 [transferRangeProj]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, rangeProj_mul_iotaV]
    rfl
  · rw [transferRangeProj, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1
    simp [star_pow, star_mul', Complex.conj_natCast]

/-- **`Q_ι` fixes the anchor `p ⊗ Ω ⊗ Ω`.** -/
theorem rangeProj_fixes (k : ℕ) (r : Fin k) :
    transferRangeProj M k r *ᵥ transferAnchor M k r = transferAnchor M k r := by
  rw [← iotaV_ones, Matrix.mulVec_mulVec, rangeProj_mul_iotaV]

/-! ### The range step -/

local instance vCoordDecEq (k : ℕ) : DecidableEq (VCoord M k) :=
  inferInstanceAs (DecidableEq ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) ×
    (pair.rightSupport × ((pair.rightSupport × Fin q) × pair.rightSupport))))

theorem exchange_isPassage {T : Type} [Fintype T] [DecidableEq T] :
    SymPlGH.Paper.StepsDualYB.IsPassage (coordinateCodeExchange (D := pair.rightSupport) (X := T)) := by
  refine (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries _).2 ⟨?_, ?_, ?_, ?_⟩
  · intro a x; rw [coordinateCodeExchange_block]; split_ifs <;> simp [Matrix.IsHermitian]
  · intro a x; rw [coordinateCodeExchange_block]; split_ifs <;> simp [IsIdempotentElem]
  · intro a; simp only [coordinateCodeExchange_block]; simp
  · intro x; simp only [coordinateCodeExchange_block]; simp

theorem hostZPass_unitary : (hostZPass M)ᴴ * hostZPass M = 1 ∧ hostZPass M * (hostZPass M)ᴴ = 1 :=
  ⟨(host_algebra_core M 1 0).2.2.2.1, passage_coiso (host_algebra_core M 1 0).2.2.2.1⟩

theorem transferAmbPass_eq (k : ℕ) : transferAmbPass M k =
    successiveCarrierPassage (coordinateCodeExchange (D := pair.rightSupport)
      (X := (outerCodeFamily _ _ M.hL M.hR).Tup (listR k)))
      (successiveCarrierPassage (mate (cornerPass M)) (successiveCarrierPassage (hostZPass M) (cornerPass M))) := rfl

/-- **`c_𝒱` is unitary.** -/
theorem transferAmbPass_unitary (k : ℕ) :
    (transferAmbPass M k)ᴴ * transferAmbPass M k = 1 ∧ transferAmbPass M k * (transferAmbPass M k)ᴴ = 1 := by
  have hc := cornerPass_isPassage M
  have hm := SymPlGH.Paper.StepsDualYB.mate_isPassage hc
  have hx := exchange_isPassage (pair := pair) (T := (outerCodeFamily _ _ M.hL M.hR).Tup (listR k))
  have hz := hostZPass_unitary M
  have h1 := successiveCarrierPassage_unitary _ _ hz.1 hz.2 hc.1 hc.2.1
  have h2 := successiveCarrierPassage_unitary _ _ hm.1 hm.2.1 h1.1 h1.2
  rw [transferAmbPass_eq]
  exact successiveCarrierPassage_unitary _ _ hx.1 hx.2.1 h2.1 h2.2

/-- **`c_𝒱` carries the vector `𝟙` of the fine classes of rows across.** -/
theorem transferAmbPass_rowUnit (k : ℕ) : RowUnit (transferAmbPass M k) := by
  have hc := cornerPass_isPassage M
  have hm := SymPlGH.Paper.StepsDualYB.mate_isPassage hc
  have hx := exchange_isPassage (pair := pair) (T := (outerCodeFamily _ _ M.hL M.hR).Tup (listR k))
  have hσ : RowUnit (fineSelf M) := rowUnit_of_unit M.shostLaws.r_unit
  have hS : RowUnit (fourCycleS charts.right charts.rightForm M.hadamard) := rowUnit_of_unit M.shostLaws.s_unit
  rw [transferAmbPass_eq, hostPass_eq_successive]
  exact RowUnit.successive hx.2.2.2 (RowUnit.successive hm.2.2.2
    (RowUnit.successive (RowUnit.successive hσ hS) hc.2.2.2))

theorem chartV_twoCups_apply (s1 s4 : pair.rightSupport) (w : pair.rightSupport × Fin q) :
    (cornerChartV (charts := charts) *ᵥ twoCupsS (pair := pair)) (s1, (w, s4)) =
      star (cornerSourceK charts (s1, s4) w) := by
  simp only [cornerChartV, twoCupsS, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, ite_and, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem transferAnchor_ne_zero (k : ℕ) (r : Fin k) : transferAnchor M k r ≠ 0 := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty pair.rightSupport)
  have hK : cornerSourceK charts * (cornerSourceK charts)ᴴ = 1 := M.X.hostChart_coisometry charts.right charts.rightForm
  obtain ⟨w, hw⟩ : ∃ w, cornerSourceK charts (s0, s0) w ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have e := congrArg (fun A : Matrix (pair.rightSupport × pair.rightSupport) _ ℂ => A (s0, s0) (s0, s0)) hK
    simp [Matrix.mul_apply, hcon] at e
  intro h0
  have e := congrFun h0 ((fun _ => refC M), (s0, (w, s0)))
  simp only [transferAnchor, Evaluation.Frames.tensorVec, chartV_twoCups_apply, Pi.zero_apply, placeOne, listGamma,
    slotPoint, if_true, one_mul] at e
  exact hw (star_eq_zero.mp e)

/-- **Lemma 15.36, the range step**: the passage `c_𝒱` of the fine classes of rows through `𝒱` commutes with the
projection `Q_ι` onto the range of `ι`, `c_𝒱 (1 ⊗ Q_ι) = (Q_ι ⊗ 1) c_𝒱`. It is Lemma 13.3 with the transparent
anchor `p ⊗ Ω ⊗ Ω` and the second anchor `𝟙`; its finite-type input is that the powers of the transported
projection lie on finitely many lines. -/
theorem transfer_range_step (k : ℕ) (r : Fin k)
    (finite : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r))) :
    CommutesPass (transferAmbPass M k) (transferAmbPass M k) (transferRangeProj M k r) := by
  have hu := transferAmbPass_unitary M k
  have T : RangeTransport (transferAmbPass M k) (transferAnchor M k r) (transferAnchor M k r)
      (transferRangeProj M k r) :=
    ⟨hu.1, hu.2, fun x => (transferAnchor_transparent M k r).anchor x, rangeProj_isOrthProjection M k r,
      rangeProj_fixes M k r⟩
  have hη := transferAnchor_ne_zero M k r
  have hξ : (fun _ => (1 : ℂ) : pair.rightSupport → ℂ) ≠ 0 := by
    obtain ⟨s0⟩ := (inferInstance : Nonempty pair.rightSupport)
    intro h; have := congrFun h s0; simp at this
  have hP := T.projection_eq_of_anchor hη finite hξ (fun a => (transferAmbPass_rowUnit M k).carries a)
  have hR := T.range_eq_kronecker hη finite
  rw [hP] at hR
  unfold transportedRange at hR
  unfold CommutesPass
  calc transferAmbPass M k * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ transferRangeProj M k r)
      = transferAmbPass M k * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ transferRangeProj M k r) *
          ((transferAmbPass M k)ᴴ * transferAmbPass M k) := by rw [hu.1, Matrix.mul_one]
    _ = (transferRangeProj M k r ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * transferAmbPass M k := by
        rw [← Matrix.mul_assoc, hR]

/-! ### The passage through the transfer wire -/

theorem transferScale_inv_sq :
    ((q : ℂ) * (pair.rightSupport.card : ℂ)⁻¹) ^ 2 = ((transferScale (pair := pair) (q := q)) ^ 2)⁻¹ := by
  rw [transferScale, ← inv_pow, mul_inv, inv_inv, mul_comm]

theorem star_transferScale_inv_sq :
    star (((transferScale (pair := pair) (q := q)) ^ 2)⁻¹) = ((transferScale (pair := pair) (q := q)) ^ 2)⁻¹ := by
  simp [transferScale, star_pow]

/-- The unscaled compression `(ι^* ⊗ 1) c_𝒱 (1 ⊗ ι)`. -/
abbrev transferCompress (k : ℕ) (r : Fin k) :
    Matrix (((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) × pair.rightSupport)
      (pair.rightSupport × ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q))) ℂ :=
  ((transferIotaV M k r)ᴴ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * transferAmbPass M k *
    ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ transferIotaV M k r)

theorem transferPass_eq (k : ℕ) (r : Fin k) :
    transferPass M k r = ((transferScale (pair := pair) (q := q)) ^ 2)⁻¹ • transferCompress M k r := by
  rw [transferPass, transferScale_inv_sq]

theorem rangeProj_eq (k : ℕ) (r : Fin k) :
    transferIotaV M k r * (transferIotaV M k r)ᴴ = (transferScale (pair := pair) (q := q)) ^ 2 • transferRangeProj M k r := by
  have hk2 : (transferScale (pair := pair) (q := q)) ^ 2 ≠ 0 := pow_ne_zero 2 (transferScale_ne_zero (pair := pair) (q := q))
  rw [transferRangeProj, transferScale_inv_sq, smul_smul, mul_inv_cancel₀ hk2, one_smul]

theorem iotaV_conj_rangeProj (k : ℕ) (r : Fin k) :
    (transferIotaV M k r)ᴴ * transferRangeProj M k r = (transferIotaV M k r)ᴴ := by
  have h := congrArg conjTranspose (rangeProj_mul_iotaV M k r)
  rwa [conjTranspose_mul, (rangeProj_isOrthProjection M k r).hermitian] at h

/-- **`ι` commutes with the passages** (Lemma 15.36): `c_𝒱 (1 ⊗ ι) = (ι ⊗ 1) c_𝒥`. -/
theorem iota_commutesPass (k : ℕ) (r : Fin k)
    (finite : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r))) :
    CommutesPass (transferPass M k r) (transferAmbPass M k) (transferIotaV M k r) := by
  have hR := transfer_range_step M k r finite
  have hk2 : (transferScale (pair := pair) (q := q)) ^ 2 ≠ 0 := pow_ne_zero 2 (transferScale_ne_zero (pair := pair) (q := q))
  unfold CommutesPass at hR ⊢
  have e1 : (transferIotaV M k r ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * transferCompress M k r =
      ((transferIotaV M k r * (transferIotaV M k r)ᴴ) ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        transferAmbPass M k * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ transferIotaV M k r) := by
    simp only [transferCompress, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  symm
  rw [transferPass_eq, Matrix.mul_smul, e1, rangeProj_eq, smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hk2, one_smul, ← hR, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    rangeProj_mul_iotaV]

/-- **`c_𝒥` is a passage through `𝒥`** (Lemma 15.36): `c_𝒥^* c_𝒥 = 1 ⊗ l(p) r(p)` and
`c_𝒥 c_𝒥^* = l(p) r(p) ⊗ 1`. -/
theorem transferPass_laws (k : ℕ) (r : Fin k)
    (finite : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r))) :
    (transferPass M k r)ᴴ * transferPass M k r =
        (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ transferProj M k r ∧
      transferPass M k r * (transferPass M k r)ᴴ =
        transferProj M k r ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ) := by
  have hR := transfer_range_step M k r finite
  have hu := transferAmbPass_unitary M k
  have hk2 : (transferScale (pair := pair) (q := q)) ^ 2 ≠ 0 := pow_ne_zero 2 (transferScale_ne_zero (pair := pair) (q := q))
  unfold CommutesPass at hR
  set ι := transferIotaV M k r
  set c := transferAmbPass M k
  set Q := transferRangeProj M k r
  set κ2 := (transferScale (pair := pair) (q := q)) ^ 2
  have hR1 : cᴴ * (Q ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * c =
      (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Q := by
    rw [Matrix.mul_assoc, ← hR, ← Matrix.mul_assoc, hu.1, Matrix.one_mul]
  have hR2 : c * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Q) * cᴴ =
      Q ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ) := by
    rw [hR, Matrix.mul_assoc, hu.2, Matrix.mul_one]
  have hιι : ιᴴ * ι = κ2 • transferProj M k r := iotaV_isometry M k r
  have hQ : ι * ιᴴ = κ2 • Q := rangeProj_eq M k r
  have hιQι : ιᴴ * Q * ι = κ2 • transferProj M k r := by rw [iotaV_conj_rangeProj, hιι]
  constructor
  · have e : (transferCompress M k r)ᴴ * transferCompress M k r =
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ ιᴴ) * (cᴴ * ((ι * ιᴴ) ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * c) * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ ι) := by
      rw [show (ι * ιᴴ) ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ) = (ι ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) by simp only [← mul_kronecker_mul, Matrix.mul_one]]
      simp only [transferCompress, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
      all_goals rfl
    rw [transferPass_eq, conjTranspose_smul, star_transferScale_inv_sq, Matrix.smul_mul, Matrix.mul_smul, e, hQ,
      smul_kronecker]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hR1, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hιQι, kronecker_smul,
      smul_smul, smul_smul, smul_smul]
    have hs : ((transferScale (pair := pair) (q := q)) ^ 2)⁻¹ * ((transferScale (pair := pair) (q := q)) ^ 2)⁻¹ *
        κ2 * κ2 = 1 := by
      calc _ = (κ2⁻¹ * κ2) * (κ2⁻¹ * κ2) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hk2, one_mul]
    rw [hs, one_smul]
  · have e : transferCompress M k r * (transferCompress M k r)ᴴ =
        (ιᴴ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * (c * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (ι * ιᴴ)) * cᴴ) * (ι ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) := by
      rw [show (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (ι * ιᴴ) = ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ ι) * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ ιᴴ) by simp only [← mul_kronecker_mul, Matrix.mul_one]]
      simp only [transferCompress, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
      all_goals rfl
    rw [transferPass_eq, conjTranspose_smul, star_transferScale_inv_sq, Matrix.smul_mul, Matrix.mul_smul, e, hQ,
      kronecker_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hR2, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hιQι, smul_kronecker,
      smul_smul, smul_smul, smul_smul]
    have hs : ((transferScale (pair := pair) (q := q)) ^ 2)⁻¹ * ((transferScale (pair := pair) (q := q)) ^ 2)⁻¹ *
        κ2 * κ2 = 1 := by
      calc _ = (κ2⁻¹ * κ2) * (κ2⁻¹ * κ2) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hk2, one_mul]
    rw [hs, one_smul]

/-- **The seed `w̃_𝒥 = l(p) r(p) (𝟙 ⊗ 𝟙 ⊗ 𝟙)` is transparent for `c_𝒥`** (Lemma 15.36). -/
theorem transferSeed_transparent (k : ℕ) (r : Fin k) :
    Transparent (transferPass M k r) (transferProj M k r *ᵥ fun _ => 1) := by
  have hk2 : (transferScale (pair := pair) (q := q)) ^ 2 ≠ 0 := pow_ne_zero 2 (transferScale_ne_zero (pair := pair) (q := q))
  have hA := transferAnchor_transparent M k r
  have h1 : transferIotaV M k r *ᵥ (transferProj M k r *ᵥ fun _ => 1) = transferAnchor M k r := by
    rw [Matrix.mulVec_mulVec, iotaV_proj, iotaV_ones]
  have h2 : (transferIotaV M k r)ᴴ *ᵥ transferAnchor M k r =
      (transferScale (pair := pair) (q := q)) ^ 2 • (transferProj M k r *ᵥ fun _ => 1) := by
    rw [← iotaV_ones, Matrix.mulVec_mulVec, iotaV_isometry, Matrix.smul_mulVec]
  refine transparent_of_anchor fun x => ?_
  rw [transferPass_eq, Matrix.smul_mulVec, transferCompress, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, h1, hA.anchor, kronecker_mulVec_tensorVec', Matrix.one_mulVec, h2]
  funext p
  simp only [Pi.smul_apply, Evaluation.Frames.tensorVec, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hk2, one_mul]

end Corner

end SymPlGH.Paper.Section15Steps
