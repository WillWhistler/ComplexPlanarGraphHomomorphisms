module

public import SymPlGH.Paper.Section15StepsStringPassagesProofBase
public import SymPlGH.Paper.Section15StepsCornerDual
public import SymPlGH.Paper.Section15StepsTransferActions

/-!
# Section 15.11, Lemma 15.38 (7g) (ii) for one letter

The actions of the fine classes of rows on the first and the last letter of a string commute with the
passages. For one letter they are the actions `ȷ(d)` on the corner wire (Lemma 15.34, the squares), carried
by the lists and across `Θ_b`.

* `listActLeft`, `listActRight`: an action of `D` on `X` beside the lists; `listPass_actLeft`,
  `listPass_actRight`: the squares pass to the lists.
* `ThetaData.first_letter`, `ThetaData.last_letter`: an action intertwined by `Θ` commutes with the carried
  passage.
* `legPass_first`, `legPass_last`: 7g (ii) for one letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {D X Y W : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W]

/-- The successive passage is linear in its second passage. -/
theorem successive_smul_right (σ : Matrix (D × D) (D × D) ℂ) (t : ℂ) (c : Matrix (Y × D) (D × Y) ℂ) :
    successiveCarrierPassage σ (t • c) = t • successiveCarrierPassage σ c := by
  ext ⟨⟨x, y⟩, u⟩ ⟨v, ⟨x', y'⟩⟩
  simp only [successiveCarrierPassage_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The successive passage is linear in its first passage. -/
theorem successive_smul_left (σ : Matrix (D × D) (D × D) ℂ) (t : ℂ) (c : Matrix (Y × D) (D × Y) ℂ) :
    successiveCarrierPassage (t • c) σ = t • successiveCarrierPassage c σ := by
  ext ⟨⟨x, y⟩, u⟩ ⟨v, ⟨x', y'⟩⟩
  simp only [successiveCarrierPassage_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem passage_ext_blocks {Z : Type} {A B : Matrix (Z × D) (D × Z) ℂ} (h : ∀ a b, passageBlock A a b = passageBlock B a b) :
    A = B := by
  ext ⟨z, a⟩ ⟨b, z'⟩
  exact congrFun (congrFun (h a b) z) z'

/-- **A map conjugating the second passage conjugates the successive passage.** -/
theorem successive_conj_right (σ : Matrix (D × D) (D × D) ℂ) (A : Matrix Y W ℂ) (c : Matrix (W × D) (D × W) ℂ)
    (B : Matrix W Y ℂ) :
    successiveCarrierPassage σ ((A ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ B)) =
      (((1 : Matrix D D ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage σ c *
        ((1 : Matrix D D ℂ) ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ B)) := by
  refine passage_ext_blocks fun a b => ?_
  rw [passageBlock_sandwich, passageBlock_successiveCarrierPassage]
  change _ = ((1 : Matrix D D ℂ) ⊗ₖ A) * passageBlock (successiveCarrierPassage σ c) a b * ((1 : Matrix D D ℂ) ⊗ₖ B)
  rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, passageBlock_sandwich]
  rfl

/-- **A map conjugating the first passage conjugates the successive passage.** -/
theorem successive_conj_left (σ : Matrix (D × D) (D × D) ℂ) (A : Matrix Y W ℂ) (c : Matrix (W × D) (D × W) ℂ)
    (B : Matrix W Y ℂ) :
    successiveCarrierPassage ((A ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ B)) σ =
      ((A ⊗ₖ (1 : Matrix D D ℂ)) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage c σ *
        ((1 : Matrix D D ℂ) ⊗ₖ (B ⊗ₖ (1 : Matrix D D ℂ))) := by
  refine passage_ext_blocks fun a b => ?_
  rw [passageBlock_sandwich, passageBlock_successiveCarrierPassage]
  change _ = (A ⊗ₖ (1 : Matrix D D ℂ)) * passageBlock (successiveCarrierPassage c σ) a b * (B ⊗ₖ (1 : Matrix D D ℂ))
  rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, passageBlock_sandwich]
  rfl

end Generic

namespace ThetaData

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {κ : ℂ} {Θ : Matrix Y X ℂ} {Q : Matrix Y Y ℂ} {E P : Matrix X X ℂ} (h : ThetaData κ Θ Q E P)
  {c : Matrix (X × D) (D × X) ℂ} (σ : Matrix (D × D) (D × D) ℂ)
include h

/-- **An action on the first letter intertwined by `Θ` commutes with the carried passage**: if
`a (1 ⊗ Θ) = Θ a_X`, `Θ^* a = a_X (1 ⊗ Θ^*)` and `c (1 ⊗ a_X) = (a_X ⊗ 1) c_{DX}`, then
`c' (1 ⊗ a) = (a ⊗ 1) c'_{DY}`. -/
theorem first_letter {a : Matrix Y (D × Y) ℂ} {aX : Matrix X (D × X) ℂ}
    (ha : a * ((1 : Matrix D D ℂ) ⊗ₖ Θ) = Θ * aX) (ha' : Θᴴ * a = aX * ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ))
    (hc : c * ((1 : Matrix D D ℂ) ⊗ₖ aX) = (aX ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage σ c) :
    thetaPass κ Θ c * ((1 : Matrix D D ℂ) ⊗ₖ a) =
      (a ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage σ (thetaPass κ Θ c) := by
  rw [thetaPass, successive_smul_right σ, successive_conj_right σ Θ c Θᴴ, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.mul_assoc, oneKron_mul_oneKron, ha', ← oneKron_mul_oneKron, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ c, hc, ← Matrix.mul_assoc, kronOne_mul_kronOne, ← ha, ← kronOne_mul_kronOne]
  simp only [Matrix.mul_assoc]

/-- **An action on the last letter intertwined by `Θ` commutes with the carried passage.** -/
theorem last_letter {a : Matrix Y (Y × D) ℂ} {aX : Matrix X (X × D) ℂ}
    (ha : a * (Θ ⊗ₖ (1 : Matrix D D ℂ)) = Θ * aX) (ha' : Θᴴ * a = aX * (Θᴴ ⊗ₖ (1 : Matrix D D ℂ)))
    (hc : c * ((1 : Matrix D D ℂ) ⊗ₖ aX) = (aX ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage c σ) :
    thetaPass κ Θ c * ((1 : Matrix D D ℂ) ⊗ₖ a) =
      (a ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage (thetaPass κ Θ c) σ := by
  rw [thetaPass, successive_smul_left σ, successive_conj_left σ Θ c Θᴴ, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.mul_assoc, oneKron_mul_oneKron, ha', ← oneKron_mul_oneKron, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ c, hc, ← Matrix.mul_assoc, kronOne_mul_kronOne, ← ha, ← kronOne_mul_kronOne]
  simp only [Matrix.mul_assoc]

end ThetaData

section Lists

variable {D X G : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]

/-- **An action of `D` on `X` beside the lists**, on the first letter: `a(d ⊗ (l ⊗ x)) = l ⊗ J(d) x`. -/
def listActLeft (J : D → Matrix X X ℂ) : Matrix (G × X) (D × (G × X)) ℂ :=
  Matrix.of fun z w => (if z.1 = w.2.1 then 1 else 0) * J w.1 z.2 w.2.2

/-- **An action of `D` on `X` beside the lists**, on the last letter: `a'((l ⊗ x) ⊗ d) = l ⊗ J(d) x`. -/
def listActRight (J : D → Matrix X X ℂ) : Matrix (G × X) ((G × X) × D) ℂ :=
  Matrix.of fun z w => (if z.1 = w.1.1 then 1 else 0) * J w.2 z.2 w.1.2

variable {W : Type} [Fintype W] [DecidableEq W]

theorem listActLeft_kron (L : Matrix G G ℂ) (V : Matrix X W ℂ) (J : D → Matrix X X ℂ) (J' : D → Matrix W W ℂ)
    (h : ∀ φ, J φ * V = V * J' φ) :
    listActLeft J * ((1 : Matrix D D ℂ) ⊗ₖ (L ⊗ₖ V)) = (L ⊗ₖ V) * listActLeft J' := by
  ext ⟨z, x⟩ ⟨φ, l, w⟩
  have e := congrFun (congrFun (h φ) x) w
  simp only [Matrix.mul_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, listActLeft, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  calc ∑ x', J φ x x' * (L z l * V x' w) = L z l * ∑ x', J φ x x' * V x' w := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = L z l * ∑ w', V x w' * J' φ w' w := by rw [e]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem listActRight_kron (L : Matrix G G ℂ) (V : Matrix X W ℂ) (J : D → Matrix X X ℂ) (J' : D → Matrix W W ℂ)
    (h : ∀ φ, J φ * V = V * J' φ) :
    listActRight J * ((L ⊗ₖ V) ⊗ₖ (1 : Matrix D D ℂ)) = (L ⊗ₖ V) * listActRight J' := by
  ext ⟨z, x⟩ ⟨⟨l, w⟩, φ⟩
  have e := congrFun (congrFun (h φ) x) w
  simp only [Matrix.mul_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, listActRight, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  calc ∑ x', J φ x x' * (L z l * V x' w) = L z l * ∑ x', J φ x x' * V x' w := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = L z l * ∑ w', V x w' * J' φ w' w := by rw [e]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

end Lists

section ListSquares

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] (F : CodeFamily σ') {N : ℕ} (sort : Fin N → σ')
  {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

theorem listPass_apply (c : Matrix (X × D) (D × X) ℂ) (l l' : F.Tup sort) (x x' : X) (d d' : D) :
    listPass F sort c ((l, x), d) (d', (l', x')) = (if l = l' then 1 else 0) * c (x, d) (d', x') := by
  have e := congrFun (congrFun (passageBlock_listPass F sort c d d') (l, x)) (l', x')
  simpa [passageBlock, Matrix.kroneckerMap_apply, Matrix.one_apply] using e

/-- **The first square passes to the lists.** -/
theorem listPass_actLeft {c : Matrix (X × D) (D × X) ℂ} {σ : Matrix (D × D) (D × D) ℂ} {J : D → Matrix X X ℂ}
    (h : CommutesPass (successiveCarrierPassage σ c) c (actLeft J)) :
    CommutesPass (successiveCarrierPassage σ (listPass F sort c)) (listPass F sort c)
      (listActLeft (G := F.Tup sort) J) := by
  unfold CommutesPass at h ⊢
  ext ⟨⟨l, x⟩, u⟩ ⟨v, ⟨d, ⟨l', x'⟩⟩⟩
  have e := congrFun (congrFun h (x, u)) (v, (d, x'))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, actLeft,
    Matrix.of_apply, successiveCarrierPassage_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, listActLeft,
    Matrix.of_apply, successiveCarrierPassage_apply, listPass_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases hl : l = l'
  · subst hl
    simp only [if_true]
    convert e using 1
    all_goals first
      | rfl
      | exact Finset.sum_congr rfl fun _ _ => by ring
      | (simp only [Finset.mul_sum, Finset.sum_mul]
         exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · simp [hl]

/-- **The second square passes to the lists.** -/
theorem listPass_actRight {c : Matrix (X × D) (D × X) ℂ} {σ : Matrix (D × D) (D × D) ℂ} {J : D → Matrix X X ℂ}
    (h : CommutesPass (successiveCarrierPassage c σ) c (actRight J)) :
    CommutesPass (successiveCarrierPassage (listPass F sort c) σ) (listPass F sort c)
      (listActRight (G := F.Tup sort) J) := by
  unfold CommutesPass at h ⊢
  ext ⟨⟨l, x⟩, u⟩ ⟨v, ⟨⟨l', x'⟩, d⟩⟩
  have e := congrFun (congrFun h (x, u)) (v, (x', d))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, actRight,
    Matrix.of_apply, successiveCarrierPassage_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, listActRight,
    Matrix.of_apply, successiveCarrierPassage_apply, listPass_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases hl : l = l'
  · subst hl
    simp only [if_true]
    convert e using 1
    all_goals first
      | rfl
      | exact Finset.sum_congr rfl fun _ _ => by ring
      | (simp only [Finset.mul_sum, Finset.sum_mul]
         exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · simp [hl]

end ListSquares

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "S" => pair.rightSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- The action of a fine class of rows on the corner wire of the letter `b`: `ȷ(e_φ)` on `Y`, `ȷ(e_φ)‾` on `Ȳ`. -/
def legJ (b : Bool) (φ : S) : Matrix S S ℂ := cond b (cornerJ charts φ) (cornerJDual (charts := charts) φ)

theorem legJ_eq (b : Bool) (φ : S) :
    legJ (charts := charts) b φ = (legU (charts := charts) b)ᴴ * legRowAction (charts := charts) φ *
      legU (charts := charts) b := by
  cases b
  · ext s t
    simp only [legJ, cond_false, cornerJDual, cornerJ, MaskedHadamardClassNumbering.fineSourceCorner,
      MaskedHadamardClassNumbering.classDiagonal, legU, legRowAction, Matrix.map_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_sum, star_mul', star_star, apply_ite star,
      star_one, star_zero]
  · rfl

include M in
theorem legRowAction_legZ (b : Bool) (φ : S) :
    legRowAction (charts := charts) φ * legZ (charts := charts) b =
      legZ (charts := charts) b * legRowAction (charts := charts) φ := by
  cases b
  · have h := legRowAction_comm_Lv M charts.right.referenceClass charts.right.referenceClass φ
    rw [(cornerProj_block_dual M).1] at h
    exact h.symm
  · have h := legRowAction_comm_L1 M charts.right.referenceClass charts.right.referenceClass φ
    rw [(cornerProj_block M).1] at h
    exact h.symm

include M in
/-- **The fine class acts on the corner wire through `U_b`**: `P_φ U_b = U_b ȷ_b(φ)`. -/
theorem legRowAction_legU (b : Bool) (φ : S) :
    legRowAction (charts := charts) φ * legU (charts := charts) b =
      legU (charts := charts) b * legJ (charts := charts) b φ := by
  rw [legJ_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, legU_coiso, ← legRowAction_legZ M, Matrix.mul_assoc,
    legZ_U M]

include M in
theorem legU_adj_legRowAction (b : Bool) (φ : S) :
    (legU (charts := charts) b)ᴴ * legRowAction (charts := charts) φ =
      legJ (charts := charts) b φ * (legU (charts := charts) b)ᴴ := by
  have hZ : (legU (charts := charts) b)ᴴ * legZ (charts := charts) b = (legU (charts := charts) b)ᴴ := by
    rw [← legU_coiso, ← Matrix.mul_assoc, legU_iso M, Matrix.one_mul]
  calc (legU (charts := charts) b)ᴴ * legRowAction (charts := charts) φ
      = (legU (charts := charts) b)ᴴ * legZ (charts := charts) b * legRowAction (charts := charts) φ := by rw [hZ]
    _ = (legU (charts := charts) b)ᴴ * (legRowAction (charts := charts) φ * legZ (charts := charts) b) := by
        rw [legRowAction_legZ M, Matrix.mul_assoc]
    _ = _ := by rw [legJ_eq, ← legU_coiso]; simp only [Matrix.mul_assoc]

theorem legC_first (b : Bool) :
    CommutesPass (successiveCarrierPassage (fineSelf M) (listPass (OF) (listR k) (legC M b)))
      (listPass (OF) (listR k) (legC M b)) (listActLeft (G := (OF).Tup (listR k)) (legJ (charts := charts) b)) := by
  cases b
  · exact listPass_actLeft _ _ (dual_actions_commutesPass M).1
  · exact listPass_actLeft _ _ (corner_actions_commutesPass M).1

theorem legC_last (b : Bool) :
    CommutesPass (successiveCarrierPassage (listPass (OF) (listR k) (legC M b)) (fineSelf M))
      (listPass (OF) (listR k) (legC M b)) (listActRight (G := (OF).Tup (listR k)) (legJ (charts := charts) b)) := by
  cases b
  · exact listPass_actRight _ _ (dual_actions_commutesPass M).2
  · exact listPass_actRight _ _ (corner_actions_commutesPass M).2

/-- The action of a fine class of rows on a letter, read on `V ⊗ ℂ`. -/
abbrev legRowUnit (φ : S) : Matrix (Fin q × Unit) (Fin q × Unit) ℂ :=
  strRightUnit (Fin q) * legRowAction (charts := charts) φ * (strRightUnit (Fin q))ᴴ

theorem legRowUnit_apply (φ : S) (y y' : Fin q) (u u' : Unit) :
    legRowUnit (charts := charts) φ (y, u) (y', u') =
      if y = y' then (if (charts.right.row y).2 = φ then 1 else 0) else 0 := by
  cases u; cases u'
  simp [legRowUnit, strRightUnit, legRowAction, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : y = y' <;> simp [h]

theorem firstLetterAction_nil (b : Bool) :
    firstLetterAction M k b [] = listActLeft (G := (OF).Tup (listR k)) (legRowUnit (charts := charts)) := by
  ext ⟨z, y, u⟩ ⟨φ, l, y', u'⟩
  cases u; cases u'
  simp [firstLetterAction, legRowUnit, strRightUnit, legRowAction, Matrix.mul_apply,
    Matrix.diagonal_apply, Fintype.sum_prod_type]
  rw [listActLeft]
  erw [Matrix.of_apply, legRowUnit_apply]
  by_cases h1 : z = l <;> by_cases h2 : y = y' <;> by_cases h3 : (charts.right.row y).2 = φ <;>
    simp_all <;> rfl

/-- The action on the last letter of a string of one letter. -/
def lastAct1 (b : Bool) : Matrix ((OF).Tup (listR k) × strType q [b]) (((OF).Tup (listR k) × strType q [b]) × S) ℂ :=
  lastLetterAction M k [] b

theorem lastLetterAction_nil (b : Bool) :
    lastAct1 M k b = listActRight (G := (OF).Tup (listR k)) (legRowUnit (charts := charts)) := by
  ext ⟨z, y, u⟩ ⟨⟨l, y', u'⟩, φ⟩
  cases u; cases u'
  change (if z = l then 1 else 0) * (if (() : Unit) = () then 1 else 0) * legRowAction (charts := charts) φ y y' = _
  rw [listActRight]
  erw [Matrix.of_apply, legRowUnit_apply]
  simp only [legRowAction, Matrix.diagonal_apply]
  by_cases h1 : z = l <;> by_cases h2 : y = y' <;> by_cases h3 : (charts.right.row y).2 = φ <;>
    simp_all

include M in
theorem legRowUnit_theta (b : Bool) (φ : S) :
    legRowUnit (charts := charts) φ * (strRightUnit (Fin q) * legU (charts := charts) b) =
      (strRightUnit (Fin q) * legU (charts := charts) b) * legJ (charts := charts) b φ := by
  rw [legRowUnit, Matrix.mul_assoc, ← Matrix.mul_assoc (strRightUnit (Fin q))ᴴ, strRightUnit_iso, Matrix.one_mul,
    Matrix.mul_assoc, legRowAction_legU M, ← Matrix.mul_assoc]

include M in
theorem legRowUnit_theta_adj (b : Bool) (φ : S) :
    legJ (charts := charts) b φ * (strRightUnit (Fin q) * legU (charts := charts) b)ᴴ =
      (strRightUnit (Fin q) * legU (charts := charts) b)ᴴ * legRowUnit (charts := charts) φ := by
  calc legJ (charts := charts) b φ * (strRightUnit (Fin q) * legU (charts := charts) b)ᴴ
      = legJ (charts := charts) b φ * (legU (charts := charts) b)ᴴ * (strRightUnit (Fin q))ᴴ := by
        rw [conjTranspose_mul, Matrix.mul_assoc]
    _ = (legU (charts := charts) b)ᴴ * legRowAction (charts := charts) φ * (strRightUnit (Fin q))ᴴ := by
        rw [← legU_adj_legRowAction M]
    _ = (legU (charts := charts) b)ᴴ * ((strRightUnit (Fin q))ᴴ * strRightUnit (Fin q)) *
          legRowAction (charts := charts) φ * (strRightUnit (Fin q))ᴴ := by
        rw [strRightUnit_iso, Matrix.mul_one]
    _ = _ := by rw [legRowUnit, conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem legTheta_adj_eq (b : Bool) :
    (legTheta M k r b)ᴴ = listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b)ᴴ := by
  have e := conjTranspose_kronecker (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass)) (strRightUnit (Fin q) * legU (charts := charts) b)
  rw [listLeft_pR_herm M k r] at e
  exact e

/-- **7g (ii) for one letter, the first letter**: `c_b (1 ⊗ a) = (a ⊗ 1) c_{D b}`. -/
theorem legPass_first (b : Bool) :
    legPass M k r b * ((1 : Matrix S S ℂ) ⊗ₖ firstLetterAction M k b []) =
      (firstLetterAction M k b [] ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (fineSelf M) (legPass M k r b) := by
  have ha : firstLetterAction M k b [] * ((1 : Matrix S S ℂ) ⊗ₖ legTheta M k r b) =
      legTheta M k r b * listActLeft (G := (OF).Tup (listR k)) (legJ (charts := charts) b) := by
    rw [firstLetterAction_nil]
    exact listActLeft_kron _ _ _ _ (legRowUnit_theta M b)
  have ha' : (legTheta M k r b)ᴴ * firstLetterAction M k b [] =
      listActLeft (G := (OF).Tup (listR k)) (legJ (charts := charts) b) *
        ((1 : Matrix S S ℂ) ⊗ₖ (legTheta M k r b)ᴴ) := by
    rw [firstLetterAction_nil, legTheta_adj_eq]
    exact (listActLeft_kron _ _ _ _ (legRowUnit_theta_adj M b)).symm
  exact (legTheta_data M k r b).first_letter (fineSelf M) ha ha' (legC_first M k b)

/-- **7g (ii) for one letter, the last letter**: `c_b (1 ⊗ a') = (a' ⊗ 1) c_{b D}`. -/
theorem legPass_last (b : Bool) :
    legPass M k r b * ((1 : Matrix S S ℂ) ⊗ₖ lastAct1 M k b) =
      (lastAct1 M k b ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (legPass M k r b) (fineSelf M) := by
  have ha : lastAct1 M k b * (legTheta M k r b ⊗ₖ (1 : Matrix S S ℂ)) =
      legTheta M k r b * listActRight (G := (OF).Tup (listR k)) (legJ (charts := charts) b) := by
    rw [lastLetterAction_nil]
    exact listActRight_kron _ _ _ _ (legRowUnit_theta M b)
  have ha' : (legTheta M k r b)ᴴ * lastAct1 M k b =
      listActRight (G := (OF).Tup (listR k)) (legJ (charts := charts) b) *
        ((legTheta M k r b)ᴴ ⊗ₖ (1 : Matrix S S ℂ)) := by
    rw [lastLetterAction_nil, legTheta_adj_eq]
    exact (listActRight_kron _ _ _ _ (legRowUnit_theta_adj M b)).symm
  exact (legTheta_data M k r b).last_letter (fineSelf M) ha ha' (legC_last M k b)

end Corner

end SymPlGH.Paper.Section15Steps
