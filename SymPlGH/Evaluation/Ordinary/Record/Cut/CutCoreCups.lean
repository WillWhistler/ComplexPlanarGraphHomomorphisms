module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeFibre
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZLineCups
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsA
public import SymPlGH.Evaluation.Ordinary.Palette.StateCornerLaws
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCorner
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterTrivialGauge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cups of the letters of the assembly at the cut

Theorem 17.23 (the pair of mutually dual fibre bases is identified by the standard pairing of
Lemma 17.16. The dual basis
may be taken as the basis on a reversed wire, and the nested pair cup `Σ_{b,D}(b, D, D, b)` is inserted first),
Lemmas 17.16 and 17.19.

The fields `hcupStd`, `hC2` and `hC3` of the inputs of the records assembly at the cut.

* Standard cups (`cutCup_standard`): the cups of the letters at the cut are the cups of the letter bends of the record
  palette at refined tags, standard where the COPY cup of the strand is.
* The cap is the adjoint of the cup (`cutCap_adjoint`). In every regular fibre the snake of two cups `ω : 1 → X ⊗ Y`
  and `ω' : 1 → Y ⊗ X` in the palette (`cupSnake`) gives the snake of their components (`cupComp_snake`); with `ω`
  standard the components of `ω'` are the transposed components of `ω` (`cupComp_snake_transpose`). The snake of two
  cups is a product of their matrices (`cupSnake_val`), and it holds for the cups of a letter and of its dual on the
  two letters (`cupTrim`, `cutCup_snakeMat`): on `A` the COPY cup is `Σ_i e_i ⊗ e_i` (`stateCupA_cupMat`), on an odd
  letter the pure bend of the whole pair pairs mutually reversed pairs of coordinates (`statePairCup_trim_cupMat`,
  `pairPerm_snake`), and on a line the cup has one coordinate and entry one (`cutTrim_line_ones`, `ones_snake`). The
  cup of the dual letter is then the transposed cup of the letter (`cupComp_dual_of_snake`).
* The tags of `A` slide through the cup of `A` to the transposed partner tags (`cutCup_tagSlide`). A morphism sliding
  through a read cup moves its fibre to the transposed fibre of its mate (`cupComp_slide_mor`); the cup of `A` at the
  cut is the record COPY cup, identified with the COPY cup of the strand by the unitary inclusion of the range of `A`
  (`cutTrimA_heq`, `cutCupA_slide_at`). On the strand a left multiplication on the first leg of the COPY cup is the
  right multiplication on the second (`cupA_lmulA_rmulA`), a self-adjoint right multiplication the left multiplication
  (`cupA_rmulA_lmulA`), a grade factor the grade factor of the inverse grade (`cupA_grade_slide`), so the tag of
  `(g, (i, j))` slides to the tag of `(g⁻¹, (j, i))` (`cupA_tagShape_slide`, `tagA_cup_slide`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker BigOperators

section Snake

variable {L : Type} {F : Alphabet L}

/-- **The snake of two cups** `ω : 1 → X ⊗ Y` and `ω' : 1 → Y ⊗ X` on `Y`: the inverse right unitor, the cup `ω` beside
`Y`, the inverse associator, the adjoint of `ω'` beside `Y` and the left unitor. -/
def cupSnake {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (ω' : F.homSpan .empty (.tensor Y X)) :
    F.homSpan Y Y :=
  spanComp (spanComp (spanComp (spanComp (spanAdj (spanUnitR Y)) (spanTensor (spanId Y) ω))
    (spanAdj (spanAssoc Y X Y))) (spanTensor (spanAdj ω') (spanId Y))) (spanUnitL Y)

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- A permutation matrix keeps the matrix with all entries one. -/
theorem ofEquiv_mul_ones {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) :
    ofEquiv e * (Matrix.of fun (_ : α) (_ : γ) => (1 : ℂ)) = Matrix.of fun _ _ => 1 := by
  ext y z
  simp only [Matrix.mul_apply, ofEquiv_apply, Matrix.of_apply, mul_one]
  rw [Fintype.sum_equiv e (fun x => if y = e x then (1 : ℂ) else 0) (fun b => if y = b then 1 else 0)
    (fun x => rfl)]
  simp

/-- A permutation matrix is an isometry. -/
alias ofEquiv_isometry := SymPlGH.OrderedCoordinateMatrix.ofEquiv_adj_mul

/-- The inverse right unitor on a fibre vector is the tensor structure on the vector and the unit point. -/
theorem map_unitRInv_mulVec (Y : Word L) (a b : Lab) (y : R.Idx Y a b → ℂ) :
    R.map (spanAdj (spanUnitR Y)) a b *ᵥ y = R.J Y .empty a b *ᵥ relTensorVec b y (Pi.single (R.unitPt b) 1) := by
  have h := R.J_unitR Y a b y
  have hiso := map_isometry R (spanUnitR Y) (ofEquiv_isometry _) a b
  conv_lhs => rw [← h]
  rw [R.map_adjoint (spanUnitR Y), Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]

/-- The inverse associator on pure tensors: `x ⊗ (y ⊗ z) ↦ (x ⊗ y) ⊗ z`. -/
theorem map_assocInv_mulVec (X Y Z : Word L) (a b c e : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ)
    (z : R.Idx Z c e → ℂ) :
    R.map (spanAdj (spanAssoc X Y Z)) a e *ᵥ (R.J X (.tensor Y Z) a e *ᵥ relTensorVec b x (R.J Y Z b e *ᵥ
        relTensorVec c y z)) =
      R.J (.tensor X Y) Z a e *ᵥ relTensorVec c (R.J X Y a c *ᵥ relTensorVec b x y) z := by
  have h := R.J_assoc X Y Z a b c e x y z
  have hiso := map_isometry R (spanAssoc X Y Z) (ofEquiv_isometry _) a e
  rw [← h, R.map_adjoint (spanAssoc X Y Z), Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]

/-- **The adjoint of a cup on a fibre vector at equal labels** is the pairing of the vector with the vector of the cup,
at the unit point. -/
theorem map_capAdj_mulVec {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (a : Lab)
    (w : R.Idx (.tensor X Y) a a → ℂ) :
    R.map (spanAdj ω) a a *ᵥ w = (star (cupVec R ω a) ⬝ᵥ ((R.J X Y a a)ᴴ *ᵥ w)) • Pi.single (R.unitPt a) 1 := by
  funext u
  rw [unitPt_eq a u]
  have hc : ∀ t, R.map ω a a t (R.unitPt a) = (R.J X Y a a *ᵥ cupVec R ω a) t := fun t => by
    rw [← map_mulVec_unitPt]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  rw [R.map_adjoint ω, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply, hc]

/-- A vector on the unit fibre at two different labels is zero. -/
theorem unit_vec_ne {a m : Lab} (h : a ≠ m) (v : R.Idx .empty a m → ℂ) : v = 0 := by
  have hc : Fintype.card (R.Idx .empty a m) = 0 := by rw [R.unit_dim]; simp [h]
  have := Fintype.card_eq_zero_iff.mp hc
  funext i
  exact isEmptyElim i

/-- A vector is the sum of its coordinates on the standard basis. -/
theorem vec_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    v = ∑ s, v s • Pi.single s 1 := by
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The matrix of a cup**: its entries between the coordinates of its two legs. -/
def cupMat {L' : Type} {D : L' → ℕ} {X Y : Word L'} (N : Mat D .empty (.tensor X Y)) :
    Matrix (Index D X) (Index D Y) ℂ :=
  Matrix.of fun p q => N (p, q) ()

set_option linter.unusedSimpArgs false in
/-- **The snake of two cups in coordinates**: the transposed product of the conjugated matrix of the second cup with
the matrix of the first. -/
theorem cupSnake_val {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (ω' : F.homSpan .empty (.tensor Y X)) :
    (cupSnake ω ω').1 = ((cupMat ω'.1).map star * cupMat ω.1)ᵀ := by
  ext q j
  simp only [cupSnake, spanComp, spanTensor, spanAdj, spanUnitR, spanUnitL, spanAssoc, spanId, ofEquiv_adj,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, ofEquiv_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Matrix.transpose_apply, Matrix.map_apply, cupMat, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    Equiv.uniqueProd_apply, Equiv.prodUnique_symm_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, and_true, ite_and]
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ q) h)]
  simp [PUnit.default_eq_unit]

/-- **The snake from the matrices of two cups.** -/
theorem cupSnake_eq_one {X Y : Word L} {ω : F.homSpan .empty (.tensor X Y)} {ω' : F.homSpan .empty (.tensor Y X)}
    (h : (cupMat ω'.1).map star * cupMat ω.1 = 1) : (cupSnake ω ω').1 = 1 := by
  rw [cupSnake_val, h, Matrix.transpose_one]

/-- **The snake of two cups moves along equalities of their letters**: if two pairs of cups agree with a second pair
up to the identification of their letters, the snake of their matrices holds for the first pair when it holds for the
second. -/
theorem snakeMat_transport {L' : Type} {D : L' → ℕ} {a b a₀ b₀ : L'} (ha : a = a₀) (hb : b = b₀)
    {N : Mat D .empty (.tensor (.letter a) (.letter b))} {N' : Mat D .empty (.tensor (.letter b) (.letter a))}
    {N₀ : Mat D .empty (.tensor (.letter a₀) (.letter b₀))} {N₀' : Mat D .empty (.tensor (.letter b₀) (.letter a₀))}
    (h1 : HEq N N₀) (h2 : HEq N' N₀') (hs : (cupMat N₀').map star * cupMat N₀ = 1) :
    (cupMat N').map star * cupMat N = 1 := by
  subst ha hb
  obtain rfl := eq_of_heq h1
  obtain rfl := eq_of_heq h2
  exact hs

/-- The matrix of a cup trimmed by the right unitor on its second leg. -/
theorem unitR_trim_apply {L' : Type} {D : L' → ℕ} {a b : L'}
    (Y : Mat D .empty (.tensor (.letter a) (.tensor (.letter b) .empty))) (p : Index D (.letter a))
    (q : Index D (.letter b)) :
    (((1 : Mat D (.letter a) (.letter a)) ⊗ₖ ofEquiv (Equiv.prodUnique (Index D (.letter b)) Unit)) * Y) (p, q) () =
      Y (p, (q, ())) () := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply, ofEquiv_apply]
  simp
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ q) h)]
  simp

/-- Trimming two cups agreeing up to their words gives cups agreeing up to their letters. -/
theorem heq_unitR_mul {L' : Type} {D : L' → ℕ} {a b a' b' : L'} (ha : a = a') (hb : b = b')
    (Y : Mat D .empty (.tensor (.letter a) (.tensor (.letter b) .empty)))
    (Y' : Mat D .empty (.tensor (.letter a') (.tensor (.letter b') .empty))) (hY : HEq Y' Y) :
    HEq (((1 : Mat D (.letter a') (.letter a')) ⊗ₖ ofEquiv (Equiv.prodUnique (Index D (.letter b')) Unit)) * Y')
      (((1 : Mat D (.letter a) (.letter a)) ⊗ₖ ofEquiv (Equiv.prodUnique (Index D (.letter b)) Unit)) * Y) := by
  subst ha hb
  obtain rfl := eq_of_heq hY
  rfl

/-- **Two cups with all entries one on legs of one coordinate satisfy the snake.** -/
theorem ones_snake {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (hI : Fintype.card I = 1)
    (hJ : Fintype.card J = 1) (M : Matrix I J ℂ) (M' : Matrix J I ℂ) (hM : ∀ i j, M i j = 1)
    (hM' : ∀ j i, M' j i = 1) : M'.map star * M = 1 := by
  have hs : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp hJ.le
  ext j j'
  rw [Subsingleton.elim j' j]
  simp [Matrix.mul_apply, hM, hM', hI]

/-- **Two pairings by mutually reversed coordinates satisfy the snake** (Theorem 17.23, with the nested pair cup
`Σ_{b,D}(b, D, D, b)`). -/
theorem pairPerm_snake {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n : ℕ}
    (e₁ : I ≃ Fin n × Fin n) (e₂ : J ≃ Fin n × Fin n) :
    (Matrix.of fun (y : J) (x : I) => if (e₂ y).2 = (e₁ x).1 ∧ (e₂ y).1 = (e₁ x).2 then (1 : ℂ) else 0).map star *
        Matrix.of (fun (x : I) (y : J) => if (e₁ x).2 = (e₂ y).1 ∧ (e₁ x).1 = (e₂ y).2 then (1 : ℂ) else 0) = 1 := by
  ext y y'
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e₁.symm ((e₂ y).2, (e₂ y).1))]
  · simp only [Equiv.apply_symm_apply, and_self, ite_true, star_one, one_mul]
    by_cases h : y = y'
    · subst h
      simp
    · have hne : ¬ ((e₂ y).1 = (e₂ y').1 ∧ (e₂ y).2 = (e₂ y').2) := fun ⟨h1, h2⟩ =>
        h (e₂.injective (Prod.ext h1 h2))
      simp [hne, h]
  · intro x _ hx
    have hne : ¬ ((e₂ y).2 = (e₁ x).1 ∧ (e₂ y).1 = (e₁ x).2) := fun ⟨h1, h2⟩ =>
      hx (e₁.injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext h1.symm h2.symm))
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A word identification keeps a matrix with all entries one. -/
theorem cast_ones {L' : Type} {D : L' → ℕ} {a a' b : L'} (e : a' = a)
    (M : Mat D .empty (.tensor (.letter a') (.letter b))) (hM : ∀ p q, M (p, q) () = 1) (p q) :
    (e ▸ M : Mat D .empty (.tensor (.letter a) (.letter b))) (p, q) () = 1 := by
  subst e
  exact hM p q

/-- A word identification keeps the reading of a diagram with all entries one. -/
theorem read'_cast_ones {L' : Type} {F : Alphabet L'} {Y Y' : Word L'} (e : Y = Y') (Dg : Diagram F.Gen .empty Y)
    (h : ∀ i, F.read' Dg i () = 1) (i) : F.read' (e ▸ Dg : Diagram F.Gen .empty Y') i () = 1 := by
  subst e
  exact h i

/-- **The snake on a basis vector** at `(a, b)`: the conjugated components of `ω'` at `(a, b)` against those of `ω`
at `(b, a)`. -/
theorem map_cupSnake_single {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (ω' : F.homSpan .empty (.tensor Y X))
    (a b : Lab) (j : R.Idx Y a b) :
    R.map (cupSnake ω ω') a b *ᵥ Pi.single j 1 =
      ∑ p : R.Idx X b a, ∑ q : R.Idx Y a b,
        (star (cupComp R ω' a b j p) * cupComp R ω b a p q) • Pi.single q 1 := by
  unfold cupSnake
  simp only [R.map_comp]
  simp only [← Matrix.mulVec_mulVec]
  rw [map_unitRInv_mulVec, R.j_natural, R.map_one, Matrix.one_mulVec, map_mulVec_unitPt,
    vec_eq_sum_single (cupVec R ω b)]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, RegularFermionFibre.relTensorVec_sum_right,
    RegularFermionFibre.relTensorVec_smul_right, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have h1 : R.map (spanAdj (spanAssoc Y X Y)) a b *ᵥ (R.J Y (.tensor X Y) a b *ᵥ
        relTensorVec b (Pi.single j 1) (R.J X Y b b *ᵥ Pi.single (⟨a, (p, q)⟩ : Σ m, R.Idx X b m × R.Idx Y m b) 1)) =
        R.J (.tensor Y X) Y a b *ᵥ relTensorVec a
          (R.J Y X a a *ᵥ Pi.single (⟨b, (j, p)⟩ : Σ m, R.Idx Y a m × R.Idx X m a) 1) (Pi.single q 1) := by
      rw [← regRelTensorVec_single R a p q, map_assocInv_mulVec, regRelTensorVec_single]
    have h2 : R.map (spanAdj ω') a a *ᵥ (R.J Y X a a *ᵥ Pi.single (⟨b, (j, p)⟩ : Σ m, R.Idx Y a m × R.Idx X m a) 1) =
        star (cupComp R ω' a b j p) • Pi.single (R.unitPt a) 1 := by
      rw [map_capAdj_mulVec, Matrix.mulVec_mulVec, (R.j_unitary Y X a a).1, Matrix.one_mulVec, dotProduct_single,
        mul_one]
      rfl
    rw [h1, R.j_natural, h2, RegularFermionFibre.relTensorVec_smul_left, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [R.map_one, Matrix.one_mulVec]
    rw [R.J_unitL, smul_smul, mul_comm]
    rfl
  · intro m _ hm
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [← regRelTensorVec_single R m p q, map_assocInv_mulVec, R.j_natural,
      unit_vec_ne R (Ne.symm hm) (R.map (spanAdj ω') a m *ᵥ _), RegularFermionFibre.relTensorVec_zero_left,
      Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The snake equation of two cups in the palette gives the snake of their components in every regular fibre**:
the conjugated components of `ω'` at `(a, b)` are a left inverse of the components of `ω` at `(b, a)`. -/
theorem cupComp_snake {X Y : Word L} {ω : F.homSpan .empty (.tensor X Y)} {ω' : F.homSpan .empty (.tensor Y X)}
    (hS : (cupSnake ω ω').1 = 1) (a b : Lab) :
    (cupComp R ω' a b).map star * cupComp R ω b a = 1 := by
  ext j j'
  have hv : R.map (cupSnake ω ω') a b *ᵥ Pi.single j 1 = Pi.single j 1 := by
    rw [show cupSnake ω ω' = spanId Y from Subtype.ext hS, R.map_one, Matrix.one_mulVec]
  have e := congrFun ((map_cupSnake_single R ω ω' a b j).symm.trans hv) j'
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.map_apply]
  rw [e]
  exact if_congr eq_comm rfl rfl

/-- **The cup of the dual is the transposed cup**: with the snake equation and a standard cup `ω`, the components of
`ω'` at `(a, b)` are the transposed components of `ω` at `(b, a)`. -/
theorem cupComp_snake_transpose {X Y : Word L} {ω : F.homSpan .empty (.tensor X Y)}
    {ω' : F.homSpan .empty (.tensor Y X)} (hS : (cupSnake ω ω').1 = 1) (hω : CupStandard R ω) (a b : Lab) :
    cupComp R ω' a b = (cupComp R ω b a)ᵀ := by
  have h := cupComp_snake R hS a b
  have hu := (hω b a).1
  have e : (cupComp R ω' a b).map star = (cupComp R ω b a)ᴴ := by
    calc (cupComp R ω' a b).map star = (cupComp R ω' a b).map star * (cupComp R ω b a * (cupComp R ω b a)ᴴ) := by
          rw [hu, Matrix.mul_one]
      _ = (cupComp R ω b a)ᴴ := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  ext i j
  have := congrFun (congrFun e i) j
  simp only [Matrix.map_apply, Matrix.conjTranspose_apply] at this
  rw [Matrix.transpose_apply]
  have := congrArg star this
  simpa only [star_star] using this

/-- **The cup of the dual from the snake**: with the snake of the matrices of `ω` and of `ω'` carried to the letter of
`ω`, and `ω` standard, the components of `ω'` are the transposed components of `ω`, through the identification of the
letters. -/
theorem cupComp_dual_of_snake {a b b' : L} (h : b' = b) (ω : F.homSpan .empty (.tensor (.letter a) (.letter b)))
    (ω' : F.homSpan .empty (.tensor (.letter b') (.letter a)))
    (hS : (cupMat (h ▸ ω'.1 : Mat F.dim .empty (.tensor (.letter b) (.letter a)))).map star * cupMat ω.1 = 1)
    (hω : CupStandard R ω) (l m : Lab) (i : R.Idx (.letter b) m l) (i' : R.Idx (.letter a) l m) :
    cupComp R ω' m l ((Equiv.cast (congrArg (fun z => R.Idx (.letter z) m l) h)).symm i) i' =
      cupComp R ω l m i' i := by
  subst h
  rw [cupComp_snake_transpose R (cupSnake_eq_one hS) hω m l]
  rfl

/-- **A cup carried along its words and trimmed by the right unitor is the cup on the two letters**: after the
inverse right unitor on its second leg and an identification of the words of its letters, the right unitor recovers
the cup. -/
theorem heq_unitR_trim {L' : Type} {D : L' → ℕ} {a b a' b' : L'} (ha : a = a') (hb : b = b')
    (N0 : Mat D .empty (.tensor (.letter a) (.letter b)))
    (Y' : Mat D .empty (.tensor (.letter a') (.tensor (.letter b') .empty)))
    (hY : HEq Y' (((1 : Mat D (.letter a) (.letter a)) ⊗ₖ
      (ofEquiv (Equiv.prodUnique (Index D (.letter b)) Unit))ᴴ) * N0)) :
    HEq (((1 : Mat D (.letter a') (.letter a')) ⊗ₖ ofEquiv (Equiv.prodUnique (Index D (.letter b')) Unit)) * Y')
      N0 := by
  subst ha hb
  obtain rfl := eq_of_heq hY
  refine heq_of_eq ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Symmetric.ofEquiv_mul_adj_self,
    Matrix.one_kronecker_one, Matrix.one_mul]

end Snake

section Slide

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Symmetric

universe u' v'

variable {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab)

/-- **The fibre of a morphism between the objects of two words in the regular fibre of the reading**, on the
coordinates of the regular fibre. -/
def regFibreMor {X Y : Word L} (u : Rd.w X ⟶ Rd.w Y) (a b : Lab) :
    Matrix ((Rd.regularFibre Pl).Idx Y a b) ((Rd.regularFibre Pl).Idx X a b) ℂ :=
  Rd.fibreMor Pl u a b

/-- The regular fibre of the identity is the identity. -/
theorem regFibreMor_id (X : Word L) (a b : Lab) : regFibreMor Rd Pl (𝟙 (Rd.w X)) a b = 1 :=
  Rd.fibreMor_id Pl X a b

/-- The regular fibre of a composite is the product of the fibres. -/
theorem regFibreMor_comp {X Y Z : Word L} (u : Rd.w X ⟶ Rd.w Y) (w : Rd.w Y ⟶ Rd.w Z) (a b : Lab) :
    regFibreMor Rd Pl (u ≫ w) a b = regFibreMor Rd Pl w a b * regFibreMor Rd Pl u a b :=
  Rd.fibreMor_comp Pl u w a b

/-- **The fibre of a tensor product of two morphisms against the tensor structure** is the tensor structure against
the relative tensor product of their fibres. -/
theorem fibreMor_tensorHom_mul_regJ {X Y : Word L} (f : Rd.w X ⟶ Rd.w X) (g : Rd.w Y ⟶ Rd.w Y) (a c : Lab) :
    regFibreMor Rd Pl ((Rd.e X Y).hom ≫ (f ⊗ₘ g) ≫ (Rd.e X Y).inv) a c * (Rd.regularFibre Pl).J X Y a c =
      (Rd.regularFibre Pl).J X Y a c *
        regRelKron (Rd.regularFibre Pl) (fun a b => regFibreMor Rd Pl f a b)
          (fun a b => regFibreMor Rd Pl g a b) a c := by
  ext p q
  obtain ⟨b, i, j⟩ := q
  have e := congrFun (Rd.fibreJ_natural_mor Pl f g a c b (Pi.single i 1) (Pi.single j 1)) p
  have h1 := regRelTensorVec_single (Rd.regularFibre Pl) b i j
  have h2 := regRelKron_mulVec_single (Rd.regularFibre Pl) (fun a b => regFibreMor Rd Pl f a b)
    (fun a b => regFibreMor Rd Pl g a b) b i j
  change (regFibreMor Rd Pl ((Rd.e X Y).hom ≫ (f ⊗ₘ g) ≫ (Rd.e X Y).inv) a c *ᵥ
    ((Rd.regularFibre Pl).J X Y a c *ᵥ relTensorVec b (Pi.single i 1) (Pi.single j 1))) p =
      ((Rd.regularFibre Pl).J X Y a c *ᵥ relTensorVec b (regFibreMor Rd Pl f a b *ᵥ Pi.single i 1)
        (regFibreMor Rd Pl g b c *ᵥ Pi.single j 1)) p at e
  rw [h1, ← h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mulVec_single_one, mulVec_single_one] at e
  exact e

/-- **The vector of a cup moved by morphisms on its legs**, entry by entry: the components of the cup between the
fibres of the two morphisms. -/
theorem cupVec_mor_apply {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (f : Rd.w X ⟶ Rd.w X)
    (g : Rd.w Y ⟶ Rd.w Y) (l m : Lab) (i : (Rd.regularFibre Pl).Idx X l m) (j : (Rd.regularFibre Pl).Idx Y m l) :
    (((Rd.regularFibre Pl).J X Y l l)ᴴ *ᵥ (regFibreMor Rd Pl ((Rd.e X Y).hom ≫ (f ⊗ₘ g) ≫ (Rd.e X Y).inv) l l *ᵥ
        ((Rd.regularFibre Pl).J X Y l l *ᵥ cupVec (Rd.regularFibre Pl) ω l))) ⟨m, (i, j)⟩ =
      ∑ i', ∑ j', regFibreMor Rd Pl f l m i i' * cupComp (Rd.regularFibre Pl) ω l m i' j' *
        regFibreMor Rd Pl g m l j j' := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, fibreMor_tensorHom_mul_regJ, ← Matrix.mul_assoc,
    ((Rd.regularFibre Pl).j_unitary X Y l l).1, Matrix.one_mul, regRelKron, blockDiagonal'_mulVec_apply]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, cupComp_apply]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  ring

/-- **A morphism sliding through a cup moves its fibre to the transposed fibre of its mate** (Lemma 17.27): if the read
cup followed by `u` on the first leg is the read cup followed by `w` on the second, then at every pair of labels
`F(u)_(l,m) C = C F(w)_(m,l)ᵀ` on the components of the cup. -/
theorem cupComp_slide_mor {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (u : Rd.w X ⟶ Rd.w X)
    (w : Rd.w Y ⟶ Rd.w Y)
    (hsl : Rd.G ω ≫ (Rd.e X Y).hom ≫ (u ⊗ₘ 𝟙 _) ≫ (Rd.e X Y).inv =
      Rd.G ω ≫ (Rd.e X Y).hom ≫ (𝟙 _ ⊗ₘ w) ≫ (Rd.e X Y).inv) (l m : Lab) :
    regFibreMor Rd Pl u l m * cupComp (Rd.regularFibre Pl) ω l m =
      cupComp (Rd.regularFibre Pl) ω l m * (regFibreMor Rd Pl w m l)ᵀ := by
  have hv : ∀ (f : Rd.w X ⟶ Rd.w X) (g : Rd.w Y ⟶ Rd.w Y),
      regFibreMor Rd Pl (Rd.G ω ≫ (Rd.e X Y).hom ≫ (f ⊗ₘ g) ≫ (Rd.e X Y).inv) l l *ᵥ
          Pi.single ((Rd.regularFibre Pl).unitPt l) 1 =
        regFibreMor Rd Pl ((Rd.e X Y).hom ≫ (f ⊗ₘ g) ≫ (Rd.e X Y).inv) l l *ᵥ
          ((Rd.regularFibre Pl).J X Y l l *ᵥ cupVec (Rd.regularFibre Pl) ω l) := fun f g => by
    rw [regFibreMor_comp, ← Matrix.mulVec_mulVec]
    exact congrArg (_ *ᵥ ·) (map_mulVec_unitPt (R := Rd.regularFibre Pl) ω l)
  ext i j
  have e := congrFun (congrArg (((Rd.regularFibre Pl).J X Y l l)ᴴ *ᵥ ·)
    (((hv u (𝟙 _)).symm.trans (congrArg (fun z => regFibreMor Rd Pl z l l *ᵥ
      Pi.single ((Rd.regularFibre Pl).unitPt l) 1) hsl)).trans (hv (𝟙 _) w))) ⟨m, (i, j)⟩
  simp only [cupVec_mor_apply, regFibreMor_id, Matrix.one_apply] at e
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at e
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  exact e

end Slide


end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

section CupSlides

open OrderedCoordinateMatrix
open scoped Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The record COPY cup is the COPY cup of the strand**: on the compiled letters the record chart is the identity. -/
theorem recordZCupA_val [NeZero L.period] (Z : ZChart P words) : (recordZCupA Z).1 = (stateCupA P words).1 := by
  have hc := zChartL_compress_compiled Z (X := .empty) (Y := .tensor αA αA) trivial
    ⟨Option.some_ne_none _, Option.some_ne_none _⟩ (stateCupA P words).1
  ext i j
  exact (congrFun (congrFun hc i) j).trans rfl

/-- **The matrix of the COPY cup of the strand is the identity** (Lemma 17.27, `Σ_i e_i ⊗ e_i`). -/
theorem stateCupA_cupMat : cupMat (stateCupA P words).1 = 1 := by
  ext a b
  rw [Matrix.one_apply]
  exact cupMatrix_apply (wordPaletteIdx P words αA) a b ()

/-- **The COPY cup of the strand satisfies the snake with itself.** -/
theorem stateCupA_snake : (cupMat (stateCupA P words).1).map star * cupMat (stateCupA P words).1 = 1 := by
  rw [stateCupA_cupMat]
  simp

/-- **The matrix of the pure bend of the whole pair of an odd letter, trimmed by the right unitor**: the pairing of
mutually reversed pairs of coordinates. -/
theorem statePairCup_trim_cupMat [NeZero L.period] (o : Bool) :
    cupMat (((1 : Mat (statePalette P words).dim (.letter (some (CompiledLetter.dualL (.odd o))))
        (.letter (some (CompiledLetter.dualL (.odd o))))) ⊗ₖ
      ofEquiv (Equiv.prodUnique (Index (statePalette P words).dim (.letter (some (.odd o)))) Unit)) *
        @id (Mat (statePalette P words).dim .empty (.tensor (.letter (some (CompiledLetter.dualL (.odd o))))
          (.tensor (.letter (some (.odd o))) .empty))) (statePairCup P words o).1) =
      Matrix.of fun x y =>
        if (wordPaletteIdx P words (.letter (some (CompiledLetter.dualL (.odd o)))) x).2 =
            (wordPaletteIdx P words (.letter (some (.odd o))) y).1 ∧
          (wordPaletteIdx P words (.letter (some (CompiledLetter.dualL (.odd o)))) x).1 =
            (wordPaletteIdx P words (.letter (some (.odd o))) y).2 then 1 else 0 := by
  ext x y
  simp only [cupMat, Matrix.of_apply]
  rw [unitR_trim_apply]
  have h := pairCupMatrix_apply (wordPaletteIdx P words (.letter (some (CompiledLetter.dualL (.odd o)))))
    (wordPaletteIdx P words (.letter (some (.odd o)))) x y () ()
  rw [← statePairCupMat_eq P words o] at h
  exact h

/-- Two permutation matrices keep the matrix with all entries one, entrywise. -/
private theorem ofEquiv_mul_ofEquiv_mul_ones_apply {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]
    [DecidableEq γ] (e₁ : β ≃ γ) (e₂ : α ≃ β) (i : γ) (j : δ) :
    (ofEquiv e₁ * (ofEquiv e₂ * Matrix.of fun (_ : α) (_ : δ) => (1 : ℂ))) i j = 1 := by
  rw [ofEquiv_mul_ones, ofEquiv_mul_ones]; rfl

/-- **The cup diagram of a line reads with all entries one.** -/
theorem recordLineCupDiag_ones (r : Fin L.period) (d : Bool) (i) :
    (recordPalette P words).read' (Diagram.comp (.gen (.pal (.lineCup (-r, !d))))
      (.comp (.adjoint (.unitR _)) (.assoc _ _ _))) i () = 1 := by
  have hg : (recordPalette P words).read (.pal (.lineCup (-r, !d))) = (stateLineCup P words (-r) (!d)).1 := rfl
  simp only [Alphabet.read', hg, stateLineCup_eq]
  erw [Matrix.mul_assoc, ofEquiv_adj]
  exact ofEquiv_mul_ofEquiv_mul_ones_apply _ _ i ()

/-- **A left multiplication on the first leg of the COPY cup of the strand is the right multiplication on the
second.** -/
theorem cupA_lmulA_rmulA (y : 𝟙_ Q ⟶ R.w αA) :
    (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (lmulA P words R y ▷ R.w αA) =
      (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (R.w αA ◁ rmulA P words R y) :=
  (cupA_lmulA P words R y).trans (cupA_rmulA P words R y).symm

/-- **A self-adjoint right multiplication on the first leg of the COPY cup of the strand is the left multiplication
on the second**, when that is self-adjoint too. -/
theorem cupA_rmulA_lmulA (y : 𝟙_ Q ⟶ R.w αA) (hR : d.adjoint (rmulA P words R y) = rmulA P words R y)
    (hL : d.adjoint (lmulA P words R y) = lmulA P words R y) :
    (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (rmulA P words R y ▷ R.w αA) =
      (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (R.w αA ◁ lmulA P words R y) := by
  have h := comulA_middle P words R y
  rw [hR, hL] at h
  simp only [Category.assoc]
  rw [h]

/-- **The adjoint of a tensor product of self-adjoint morphisms.** -/
theorem adjoint_tensorHom_self {X Y : Q} (f : X ⟶ X) (g : Y ⟶ Y) (hf : d.adjoint f = f) (hg : d.adjoint g = g) :
    d.adjoint (f ⊗ₘ g) = f ⊗ₘ g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hf, hg,
    whisker_exchange, ← MonoidalCategory.tensorHom_def]

/-- **A grade factor on the first leg of the COPY cup of the strand is the grade factor of the inverse grade on the
second** (Lemma 17.19): the unit has the unit grade and the copy splits a grade into pairs of grades with that
product. -/
theorem cupA_grade_slide {D : ℕ} (gr : Fin D → (R.w αA ⟶ R.w αA)) (mulIdx : Fin D → Fin D → Fin D) (t₀ : Fin D)
    (inv : Fin D → Fin D) (hadj : ∀ t, d.adjoint (gr t) = gr t) (horth : ∀ t s, t ≠ s → gr t ≫ gr s = 0)
    (htot : ∑ t, gr t = 𝟙 _) (hgm : GradedMulR P words R gr mulIdx)
    (hη : unitReadA P words R ≫ gr t₀ = unitReadA P words R) (hinv : ∀ h k, mulIdx h k = t₀ ↔ inv h = k)
    (hinvol : Function.Involutive inv) (t : Fin D) :
    (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (gr t ▷ R.w αA) =
      (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (R.w αA ◁ gr (inv t)) := by
  have key : ∀ h k, mulIdx h k ≠ t₀ →
      (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (gr h ⊗ₘ gr k) = 0 := by
    intro h k hk
    have ha : gr (mulIdx h k) ≫ d.adjoint (mulReadA P words R) ≫ (gr h ⊗ₘ gr k) =
        d.adjoint (mulReadA P words R) ≫ (gr h ⊗ₘ gr k) := by
      have e := congrArg d.adjoint (hgm h k)
      simp only [d.adjoint_comp, adjoint_tensorHom_self (gr h) (gr k) (hadj h) (hadj k), hadj,
        Category.assoc] at e
      exact e
    rw [Category.assoc, ← ha, ← hη, Category.assoc, reassoc_of% (horth t₀ _ (Ne.symm hk)), Limits.zero_comp,
      Limits.comp_zero]
  have hL : (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (gr t ▷ R.w αA) =
      (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (gr t ⊗ₘ gr (inv t)) := by
    rw [← tensorHom_id, ← htot, CategoryTheory.tensor_sum, Preadditive.comp_sum,
      Finset.sum_eq_single (inv t)]
    · intro k _ hk
      exact key t k fun h => hk ((hinv t k).mp h).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (R.w αA ◁ gr (inv t)) =
      (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (gr t ⊗ₘ gr (inv t)) := by
    rw [← id_tensorHom, ← htot, CategoryTheory.sum_tensor, Preadditive.comp_sum, Finset.sum_eq_single t]
    · intro h _ hh
      exact key h (inv t) fun e => hh (hinvol.injective ((hinv h (inv t)).mp e))
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

/-- **A tag shape slides through the COPY cup of the strand** (Lemma 17.19 and Theorem 17.23): a
grade factor followed by
the left multiplication by `a` and the right multiplication by `b`, on the first leg, is the grade factor of the
inverse grade followed by the left multiplication by `b` and the right multiplication by `a`, on the second. -/
theorem cupA_tagShape_slide {D : ℕ} (gr : Fin D → (R.w αA ⟶ R.w αA)) (mulIdx : Fin D → Fin D → Fin D)
    (t₀ : Fin D) (inv : Fin D → Fin D) (hadj : ∀ t, d.adjoint (gr t) = gr t)
    (horth : ∀ t s, t ≠ s → gr t ≫ gr s = 0) (htot : ∑ t, gr t = 𝟙 _) (hgm : GradedMulR P words R gr mulIdx)
    (hη : unitReadA P words R ≫ gr t₀ = unitReadA P words R) (hinv : ∀ h k, mulIdx h k = t₀ ↔ inv h = k)
    (hinvol : Function.Involutive inv) (t : Fin D) (a b : 𝟙_ Q ⟶ R.w αA)
    (hbR : d.adjoint (rmulA P words R b) = rmulA P words R b)
    (hbL : d.adjoint (lmulA P words R b) = lmulA P words R b)
    (hGL : gr (inv t) ≫ lmulA P words R b = lmulA P words R b ≫ gr (inv t))
    (hGR : gr (inv t) ≫ rmulA P words R a = rmulA P words R a ≫ gr (inv t)) :
    (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫
        ((gr t ≫ lmulA P words R a ≫ rmulA P words R b) ▷ R.w αA) =
      (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫
        (R.w αA ◁ (gr (inv t) ≫ lmulA P words R b ≫ rmulA P words R a)) := by
  have hG := cupA_grade_slide P words R gr mulIdx t₀ inv hadj horth htot hgm hη hinv hinvol t
  have hA := cupA_lmulA_rmulA P words R a
  have hB := cupA_rmulA_lmulA P words R b hbR hbL
  have e : gr (inv t) ≫ lmulA P words R b ≫ rmulA P words R a =
      lmulA P words R b ≫ rmulA P words R a ≫ gr (inv t) := by
    rw [reassoc_of% hGL, hGR]
  rw [e]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  generalize unitReadA P words R ≫ d.adjoint (mulReadA P words R) = S at hG hA hB ⊢
  rw [reassoc_of% hG, whisker_exchange_assoc, whisker_exchange, reassoc_of% hA, whisker_exchange_assoc,
    reassoc_of% hB]

end CupSlides

section TagSlide

open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words)} {D : ℕ}
  {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D}
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {cg : ℂ}
  (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab}
  (HF : GradeFactorsA P words R (fun t => cg • statePinA P words R O t))
  {shift : Fin D → Lab → Lab} (HG : GradeTagsA P words R Pl (fun t => cg • statePinA P words R O t) shift)
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA P words R O t₀) (mulReadA P words R))
  (hNunit : unitReadA P words R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA P words R)

include horth hmul hunit HF hgm hl hr hP0 hNunit in
/-- **The tags of the strand slide through its COPY cup to the partner tags** (Lemma 17.19 and
Theorem 17.23): the tag of
`(g, (i, j))` on the first leg is the tag of `(g⁻¹, (j, i))` on the second, for an inverse of the grades of the graded
product. -/
theorem tagA_cup_slide_ofF (hsN : sN ≠ 0) (inv : Fin D → Fin D) (hinv : ∀ h k, mulIdx h k = t₀ ↔ inv h = k)
    (hinvol : Function.Involutive inv) (w w' : Fin (D * (Zb.r * Zb.r)))
    (h1 : (finProdFinEquiv.symm w').1 = inv (finProdFinEquiv.symm w).1)
    (h2 : finProdFinEquiv.symm (finProdFinEquiv.symm w').2 = (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).swap) :
    (unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA P words R)) ≫
        (tagA R O u laws hn Zb cg w ▷ R.w αA) =
      (unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA P words R)) ≫
        (R.w αA ◁ tagA R O u laws hn Zb cg w') := by
  have hN := neutral_mul_closed hgm hl hP0
  have hcomm := neutral_comm_proj_ofF horth HF hgm hl hr hP0
  have hη : unitReadA P words R ≫ (cg • statePinA P words R O t₀) = unitReadA P words R := by
    exact hP0.of_proj hNunit
  unfold tagA
  rw [h1, h2]
  exact cupA_tagShape_slide P words R (fun t => cg • statePinA P words R O t) mulIdx t₀ inv HF.adj HF.orth HF.total
    hgm hη hinv hinvol _ _ _
    (rmulA_blockState_adjoint horth hmul hunit hN hNunit laws hn Zb hcomm hsN _)
    (lmulA_blockState_adjoint horth hmul hunit hN hNunit laws hn Zb hcomm hsN _)
    (centreBlockState_comm_grade_ofF laws hn Zb horth HF hgm hl hr hP0 _ _).1
    (centreBlockState_comm_grade_ofF laws hn Zb horth HF hgm hl hr hP0 _ _).2

include horth hmul hunit HG hgm hl hr hP0 hNunit in
/-- The same with grade factors carrying label supports. -/
theorem tagA_cup_slide (hsN : sN ≠ 0) (inv : Fin D → Fin D) (hinv : ∀ h k, mulIdx h k = t₀ ↔ inv h = k)
    (hinvol : Function.Involutive inv) (w w' : Fin (D * (Zb.r * Zb.r)))
    (h1 : (finProdFinEquiv.symm w').1 = inv (finProdFinEquiv.symm w).1)
    (h2 : finProdFinEquiv.symm (finProdFinEquiv.symm w').2 = (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).swap) :
    (unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA P words R)) ≫
        (tagA R O u laws hn Zb cg w ▷ R.w αA) =
      (unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA P words R)) ≫
        (R.w αA ◁ tagA R O u laws hn Zb cg w') :=
  tagA_cup_slide_ofF (HF := HG.factors) (hsN := hsN) (inv := inv) (hinv := hinv) (hinvol := hinvol) (w := w)
      (w' := w') (h1 := h1) (h2 := h2) (horth := horth) (hmul := hmul) (hunit := hunit) (hgm := hgm) (hl := hl)
      (hr := hr) (hP0 := hP0) (hNunit := hNunit) (P := P) (R := R) (Zb := Zb) (hn := hn) (laws := laws) (words := words)

end TagSlide

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

section Trim

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) {σ' : Fin T.letters → ι}
  (B : LetterBends ρ F σ')

/-- **The cup of a letter on the two letters**: the cup followed by the right unitor on its second leg. -/
abbrev cupTrim (x : CompiledLetter N) :
    F.homSpan .empty (.tensor (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x))))
      (.letter (someL σ' (ρ.letter x)))) :=
  cupTensorComp ⟨B.cupF x, (B.cupF_real x).mem⟩ (spanId _) ⟨_, mem_unitR' (.letter (someL σ' (ρ.letter x)))⟩

omit [NeZero N] in
/-- **The block of the cup of a letter is the component of the cup on the two letters.** -/
theorem cupKB_eq_cupTrim (x : CompiledLetter N) (l m : J₀) :
    cupKB ρ P.fibre σ' B x l m = cupComp R (cupTrim ρ B x) l m := by
  rw [cupKB_eq_cupComp ρ P B x l m, cupTrim, cupComp_tensor_comp, R.map_one, Matrix.one_mul]
  congr 1
  have h := map_unitR_eq_oneIso P.fibre (someL σ') (ρ.letter x) m l
  ext i j
  have e := congrFun (congrFun h j) i
  simp only [Matrix.conjTranspose_apply] at e
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  exact e.symm

end Trim

section Cut

open OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

/-- **The cups of the letters are standard in the fibre at the cut** where the COPY cup of the strand is standard in
the fibre of the reading. -/
theorem cutCup_standard
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (x : CompiledLetter Lf.period) :
    CupStandard (cutFibre pd R Pl) ⟨(cutPalB pd).read' (.gen ⟨.cup x, rfl, rfl⟩), (cutPalB pd).read_mem _⟩ :=
  Palette.recordZ_bendCup_standard_all (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Pl (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z R hA x


local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

set_option quotPrecheck false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option quotPrecheck false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

/-- **The cup of `A` at the cut on the two letters is the record COPY cup** (Lemmas 17.27 and 17.19). -/
theorem cutTrimA_heq (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) :
    HEq (cupTrim (physRoles T Rf) (cutLB (pd := pd) T Rf) .even).1 (Palette.recordZCupA pd.Z).1 := by
  have hX := Palette.recordZLetterBends_cupF_even (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z
  have e := Palette.stateLetterCupWord_eq (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x)
    (CompiledLetter.even : CompiledLetter Lf.period)
  simp only [Palette.roleWord, ofList, someL] at e
  injection e with ha e2
  injection e2 with hb _
  injection ha with ha
  injection hb with hb
  refine heq_unitR_trim ha hb _ _ ?_
  refine (heq_of_eq hX).trans ?_
  exact eqRec_heq_iff.mpr HEq.rfl

/-- **The cups of the letters on the two letters are standard in the fibre at the cut.** -/
theorem cutTrim_standard
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA PD PW))
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
    (x : CompiledLetter Lf.period) :
    CupStandard (cutFibre pd R Pl) (cupTrim (physRoles T Rf) (cutLB (pd := pd) T Rf) x) := by
  have h := cutCup_standard pd R Pl hA x
  exact h.unitary_comp (spanId _) ⟨_, mem_unitR' _⟩ (by simp only [Matrix.conjTranspose_one, Matrix.one_mul])
    (by simp only [Matrix.conjTranspose_one, Matrix.one_mul]) (ofEquiv_isometry _)
    (Symmetric.ofEquiv_mul_adj_self _)

/-- **The cup of an odd letter at the cut on the two letters is the trimmed pure bend of the whole pair.** -/
theorem cutTrim_odd_heq (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (o : Bool) :
    HEq (cupTrim (physRoles T Rf) (cutLB (pd := pd) T Rf) (.odd o)).1
      (((1 : Mat (statePalette PD PW).dim (.letter (some (CompiledLetter.dualL (.odd o))))
          (.letter (some (CompiledLetter.dualL (.odd o))))) ⊗ₖ
        ofEquiv (Equiv.prodUnique (Index (statePalette PD PW).dim (.letter (some (.odd o)))) Unit)) *
          @id (Mat (statePalette PD PW).dim .empty (.tensor (.letter (some (CompiledLetter.dualL (.odd o))))
            (.tensor (.letter (some (.odd o))) .empty))) (Palette.statePairCup PD PW o).1) := by
  have hX := Palette.recordZLetterBends_cupF_odd (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z o
  have e := Palette.stateLetterCupWord_eq (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x)
    (CompiledLetter.odd o : CompiledLetter Lf.period)
  simp only [Palette.roleWord, ofList, someL] at e
  injection e with ha e2
  injection e2 with hb _
  injection ha with ha
  injection hb with hb
  refine heq_unitR_mul ha hb _ _ ?_
  refine (heq_of_eq hX).trans ?_
  exact eqRec_heq_iff.mpr HEq.rfl

/-- **The cup of a line at the cut on the two letters has all entries one.** -/
theorem cutTrim_line_ones (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (r : Fin Lf.period) (b : Bool) (p q) :
    (cupTrim (physRoles T Rf) (cutLB (pd := pd) T Rf) (.line r b)).1 (p, q) () = 1 := by
  have hX := Palette.recordZLetterBends_cupF (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z
    (.line r b) (fun o h => by cases h)
  rw [show (cupTrim (physRoles T Rf) (cutLB (pd := pd) T Rf) (.line r b)).1 (p, q) () =
      (cutLB (pd := pd) T Rf).cupF (.line r b) (p, (q, ())) () from unitR_trim_apply _ p q]
  rw [show (cutLB (pd := pd) T Rf).cupF (.line r b) = (Palette.recordZLetterBends (cutRoles₀ Lf hdiag scale frt hr₀
      hrh₀ hW₀) (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x)
      pd.Z).cupF (.line r b) from rfl, hX]
  exact read'_cast_ones _ _ (read'_cast_ones _ _ (Palette.recordLineCupDiag_ones PD PW r b)) _

/-- A letter of the tables on a line has one coordinate. -/
theorem cutLine_card (r : Fin Lf.period) (b : Bool) :
    Fintype.card (Index (cutPalB pd).dim
      (.letter (some ((compiledLetterIdx Lf.period).symm (compiledLetterIdx Lf.period (.line r b)))))) = 1 := by
  rw [Equiv.symm_apply_apply]
  exact Fintype.card_fin _

/-- **The snake of the cups of a letter and of its dual at the cut**, on the matrices of the cups on the two letters
Lemma 17.27: on `A` the COPY cup `Σ_i e_i ⊗ e_i`, on an odd letter the pairing of mutually reversed pairs, on a line
the cup with one coordinate and entry one. -/
theorem cutCup_snakeMat (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (x : CompiledLetter Lf.period) :
    (cupMat ((congrArg (someL (physLetterT T Rf)) (congrArg (physRoles T Rf).letter
      (CompiledLetter.dualL_dualL x))) ▸ (cupTrim (physRoles T Rf) (cutLB (pd := pd) T Rf)
        (CompiledLetter.dualL x)).1 : Mat (cutPalB pd).dim .empty
          (.tensor (.letter (someL (physLetterT T Rf) ((physRoles T Rf).letter x)))
            (.letter (someL (physLetterT T Rf) ((physRoles T Rf).letter (CompiledLetter.dualL x))))))).map star *
      cupMat (cupTrim (physRoles T Rf) (cutLB (pd := pd) T Rf) x).1 = 1 := by
  cases x with
  | even =>
    exact snakeMat_transport (congrArg some (Equiv.symm_apply_apply _ _))
      (congrArg some (Equiv.symm_apply_apply _ _))
      ((cutTrimA_heq pd T Rf).trans (heq_of_eq (Palette.recordZCupA_val PD PW pd.Z)))
      ((cutTrimA_heq pd T Rf).trans (heq_of_eq (Palette.recordZCupA_val PD PW pd.Z)))
      (Palette.stateCupA_snake PD PW)
  | odd o =>
    cases o
    · refine snakeMat_transport (congrArg some (Equiv.symm_apply_apply _ _))
        (congrArg some (Equiv.symm_apply_apply _ _)) (cutTrim_odd_heq pd T Rf false)
        (cutTrim_odd_heq pd T Rf true) ?_
      erw [Palette.statePairCup_trim_cupMat PD PW false]
      exact pairPerm_snake _ _
    · refine snakeMat_transport (congrArg some (Equiv.symm_apply_apply _ _))
        (congrArg some (Equiv.symm_apply_apply _ _)) (cutTrim_odd_heq pd T Rf true)
        (cutTrim_odd_heq pd T Rf false) ?_
      erw [Palette.statePairCup_trim_cupMat PD PW true]
      exact pairPerm_snake _ _
  | line r b =>
    exact ones_snake (cutLine_card pd (-r) (!b)) (cutLine_card pd r b) _ _
      (fun p q => cutTrim_line_ones pd T Rf r b p q)
      (fun q p => cast_ones _ _ (fun p' q' => cutTrim_line_ones pd T Rf (-r) (!b) p' q') q p)

/-- **The cap of every letter is the adjoint of its cup in the fibre at the cut** (Theorem 17.23: the pair of
mutually dual fibre bases is identified by the standard pairing): the field `hC2`. The cup of the
dual letter is the transposed cup
of the letter, by the snake of the two cups and the standard cups. -/
theorem cutCap_adjoint
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA PD PW))
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
    (x : CompiledLetter Lf.period) (l m : Lab) :
    capKB (physRoles T Rf) (cutPlain pd R Pl).fibre (physLetterT T Rf) (cutLB T Rf) x m l =
      (cupKB (physRoles T Rf) (cutPlain pd R Pl).fibre (physLetterT T Rf) (cutLB T Rf) x l m)ᴴ := by
  ext i i'
  rw [capKB_eq_star_cupKB (physRoles T Rf) (cutPlain pd R Pl).fibre (physLetterT T Rf) (cutLB T Rf) x m l i i',
    Matrix.conjTranspose_apply]
  congr 1
  rw [cupKB_eq_cupTrim (physRoles T Rf) (cutPlain pd R Pl) (cutLB T Rf) _ m l,
    cupKB_eq_cupTrim (physRoles T Rf) (cutPlain pd R Pl) (cutLB T Rf) x l m]
  exact cupComp_dual_of_snake (cutFibre pd R Pl)
    (congrArg (someL (physLetterT T Rf)) (congrArg (physRoles T Rf).letter (CompiledLetter.dualL_dualL x)))
    (cupTrim (physRoles T Rf) (cutLB T Rf) x) (cupTrim (physRoles T Rf) (cutLB T Rf) (CompiledLetter.dualL x))
    (cutCup_snakeMat pd T Rf x) (cutTrim_standard pd R Pl hA T Rf x) l m i i'

/-- **A slide through the COPY cup of the strand is a slide through the cup of `A` at the cut**, at every letter
`some c` with `c = A`: the cup of `A` at the cut is the record COPY cup, identified with the COPY cup of the strand by
the unitary inclusion of the range of `A`. -/
theorem cutCupA_slide_at (c : CompiledLetter Lf.period) (hc : c = .even)
    (M : Mat (cutPalB pd).dim .empty (.tensor (.letter (some c)) (.letter (some c))))
    (hM : M ∈ (cutPalB pd).homSpan .empty (.tensor (.letter (some c)) (.letter (some c))))
    (hMe : HEq M (Palette.recordZCupA pd.Z).1) (f f' : R.w αA ⟶ R.w αA)
    (hsl : (Palette.unitReadA PD PW R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (Palette.mulReadA PD PW R)) ≫
        (f ▷ R.w αA) =
      (Palette.unitReadA PD PW R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (Palette.mulReadA PD PW R)) ≫
        (R.w αA ◁ f')) :
    (cutReadingB pd R).G ⟨M, hM⟩ ≫ ((cutReadingB pd R).e _ _).hom ≫ (strandConjAt pd R c hc f ⊗ₘ 𝟙 _) ≫
        ((cutReadingB pd R).e _ _).inv =
      (cutReadingB pd R).G ⟨M, hM⟩ ≫ ((cutReadingB pd R).e _ _).hom ≫ (𝟙 _ ⊗ₘ strandConjAt pd R c hc f') ≫
        ((cutReadingB pd R).e _ _).inv := by
  subst hc
  obtain rfl := eq_of_heq hMe
  have hUV : cutIncl pd R .even ≫ cutOut pd R .even = 𝟙 _ := Palette.rangeInclA_outA pd.Z (R := R)
  have hVU : cutOut pd R .even ≫ cutIncl pd R .even = 𝟙 _ := Palette.rangeOutA_inclA pd.Z (R := R)
  have hK : ((cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G ⟨_, hM⟩ ≫ ((cutReadingB pd R).e αA αA).hom) ≫
      (cutIncl pd R .even ⊗ₘ cutIncl pd R .even) =
        Palette.unitReadA PD PW R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (Palette.mulReadA PD PW R) :=
    (Palette.recordZ_cupState pd.Z R).trans (Palette.stateCupA_read PD PW R)
  have hsl2 : ∀ (Z : DaggerKaroubi d.toComplexDagger) (h : R.w αA ⊗ R.w αA ⟶ Z),
      Palette.unitReadA PD PW R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (Palette.mulReadA PD PW R) ≫
          (f ⊗ₘ 𝟙 _) ≫ h =
        Palette.unitReadA PD PW R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (Palette.mulReadA PD PW R) ≫
          (𝟙 _ ⊗ₘ f') ≫ h := fun Z h => by
    simpa only [Category.assoc, tensorHom_id, id_tensorHom] using congrArg (· ≫ h) hsl
  have hKS : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G ⟨_, hM⟩ ≫ ((cutReadingB pd R).e αA αA).hom =
      (Palette.unitReadA PD PW R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (Palette.mulReadA PD PW R)) ≫
        (cutOut pd R .even ⊗ₘ cutOut pd R .even) := by
    rw [← hK, Category.assoc (_ ≫ _ ≫ _), tensorHom_comp_tensorHom, hUV, id_tensorHom_id, Category.comp_id]
  have hKey : ((cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G ⟨_, hM⟩ ≫ ((cutReadingB pd R).e αA αA).hom) ≫
      ((cutIncl pd R .even ≫ f ≫ cutOut pd R .even) ⊗ₘ 𝟙 _) =
      ((cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G ⟨_, hM⟩ ≫ ((cutReadingB pd R).e αA αA).hom) ≫
        (𝟙 _ ⊗ₘ (cutIncl pd R .even ≫ f' ≫ cutOut pd R .even)) := by
    rw [hKS]
    simp only [Category.assoc, tensorHom_comp_tensorHom, reassoc_of% hVU, Category.comp_id]
    have h1 : (f ≫ cutOut pd R .even) ⊗ₘ cutOut pd R .even =
        (f ⊗ₘ 𝟙 _) ≫ (cutOut pd R .even ⊗ₘ cutOut pd R .even) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have h2 : cutOut pd R .even ⊗ₘ (f' ≫ cutOut pd R .even) =
        (𝟙 _ ⊗ₘ f') ≫ (cutOut pd R .even ⊗ₘ cutOut pd R .even) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    rw [h1, h2]
    exact hsl2 _ _
  have e := congrArg (fun t => (cutReadingB pd R).e₀.hom ≫ t ≫ ((cutReadingB pd R).e αA αA).inv) hKey
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at e
  exact e

/-- **The tags of `A` slide through the cup of `A` to the transposed partner tags** in the fibre at
the cut (Theorem 17.23 and Lemma 17.19): for tags whose fibres are those of endomorphisms `tA g` of
the strand moved into the
range of `A`, and whose morphisms slide through the COPY cup of the strand to those of the partner tags, the
field `hC3`. -/
theorem cutCup_tagSlide (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) {Gy : Type}
    (Tf : Gy → ∀ a b : Lab, Matrix ((cutFibre pd R Pl).Idx (.letter (cutA T Rf)) a b)
      ((cutFibre pd R Pl).Idx (.letter (cutA T Rf)) a b) ℂ) (ιA : Gy → Gy) (tA : Gy → (R.w αA ⟶ R.w αA))
    (hT : ∀ g a b, Tf g a b = (cutReadingB pd R).fibreMor Pl (strandConj pd R (tA g)) a b)
    (hslide : ∀ g,
      (Palette.unitReadA PD PW R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (Palette.mulReadA PD PW R)) ≫
          (tA g ▷ R.w αA) =
        (Palette.unitReadA PD PW R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (Palette.mulReadA PD PW R)) ≫
          (R.w αA ◁ tA (ιA g)))
    (g : Gy) (l m : Lab) :
    Tf g l m * cupKBA (physRoles T Rf) (cutPlain pd R Pl).fibre (physLetterT T Rf) (cutLB T Rf) l m =
      cupKBA (physRoles T Rf) (cutPlain pd R Pl).fibre (physLetterT T Rf) (cutLB T Rf) l m *
        (Tf (ιA g) m l)ᵀ := by
  rw [cupKBA, cupKB_eq_cupTrim (physRoles T Rf) (cutPlain pd R Pl) (cutLB T Rf) .even l m, hT, hT]
  refine cupComp_slide_mor (cutReadingB pd R) Pl _ _ _ ?_ l m
  exact cutCupA_slide_at pd R _ cutL_even_eq _ _ (cutTrimA_heq pd T Rf) (tA g) (tA (ιA g)) (hslide g)

end Cut

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
