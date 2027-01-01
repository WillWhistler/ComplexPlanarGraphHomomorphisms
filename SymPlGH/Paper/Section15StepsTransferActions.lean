module

public import SymPlGH.Paper.Section15StepsStringsTransferIota
public import SymPlGH.Paper.Section15StepsCornerDual
public import SymPlGH.Paper.Section15StepsStringPassages

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.36 (7e): the actions of the fine classes on the transfer wire

A function that is constant on the fine classes of rows commutes with the entries of the passage of the
coarse classes of columns through a leg of the left side (15.leftblocks): the indicator of a fine class is
transparent for the passage through `A`, and the legs `V`, `Vᵛ` and `A` carry their pointwise products
naturally.

* `legRowAction_comm_AL`, `legRowAction_comm_L1`, `legRowAction_comm_Lv`: the multiplication by the
  indicator of a fine class commutes with the entries of the passages of `C_R` through `A`, `V`, `Vᵛ`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem mul_diagonal_comm {X : Type} [Fintype X] [DecidableEq X] (B : Matrix X X ℂ) (f : X → ℂ)
    (h : ∀ x a, B x a * f a = f x * B x a) : B * Matrix.diagonal f = Matrix.diagonal f * B := by
  ext x a
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, h]

section ActionLifts

variable {D X Y T : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype T] [DecidableEq T]

/-- **An action on the first letter commutes with the passage through a longer string** when it commutes with
the passage through the first letter. -/
theorem actLeft_suffix {σ : Matrix (D × D) (D × D) ℂ} {c1 : Matrix (X × D) (D × X) ℂ}
    {c2 : Matrix (Y × D) (D × Y) ℂ} {J : D → Matrix X X ℂ}
    (h : CommutesPass (successiveCarrierPassage σ c1) c1 (actLeft J)) :
    CommutesPass (successiveCarrierPassage σ (successiveCarrierPassage c1 c2)) (successiveCarrierPassage c1 c2)
      (actLeft fun φ => J φ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have s := (commutesPass_assoc σ c1 c2).passComp (h.passKron CommutesPass.passOne)
  have e : (actLeft J ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat D X Y =
      actLeft fun φ => J φ ⊗ₖ (1 : Matrix Y Y ℂ) := by
    ext ⟨x, y⟩ ⟨φ, ⟨x', y'⟩⟩
    rw [Carrier.mul_assocMat_apply]
    simp [actLeft, kroneckerMap_apply]
  rwa [e] at s

/-- **An action on the last letter commutes with the passage through a longer string** when it commutes with
the passage through the last letter. -/
theorem actRight_prefix {σ : Matrix (D × D) (D × D) ℂ} {cA : Matrix (Y × D) (D × Y) ℂ}
    {cX : Matrix (X × D) (D × X) ℂ} {J : D → Matrix X X ℂ}
    (h : CommutesPass (successiveCarrierPassage cX σ) cX (actRight J)) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cA cX) σ) (successiveCarrierPassage cA cX)
      (actRight fun φ => (1 : Matrix Y Y ℂ) ⊗ₖ J φ) := by
  have s := ((commutesPass_assoc cA cX σ).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2).passComp
    (CommutesPass.passOne.passKron h)
  have e : ((1 : Matrix Y Y ℂ) ⊗ₖ actRight J) * (Carrier.assocMat Y X D)ᴴ =
      actRight fun φ => (1 : Matrix Y Y ℂ) ⊗ₖ J φ := by
    ext ⟨a, x⟩ ⟨⟨a', x'⟩, φ⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (a', (x', φ))]
    · simp [actRight, kroneckerMap_apply, Carrier.assocMat, Matrix.conjTranspose_apply]
    · rintro ⟨a'', ⟨x'', φ''⟩⟩ _ hne
      simp only [Matrix.conjTranspose_apply, Carrier.assocMat, Matrix.of_apply]
      rw [if_neg, star_zero, mul_zero]
      rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    · simp
  rwa [e] at s

/-- The exchange of the first two letters, `D ⊗ T ⊗ X → T ⊗ D ⊗ X`. -/
def swapFirst : Matrix (T × (D × X)) (D × (T × X)) ℂ :=
  Matrix.of fun a b => if a.1 = b.2.1 ∧ a.2.1 = b.1 ∧ a.2.2 = b.2.2 then 1 else 0

/-- **An action on the first letter commutes with the passage through a string with lists in front**, the lists
being passed by the exchange. -/
theorem actLeft_prefix_exchange {σ : Matrix (D × D) (D × D) ℂ} {c' : Matrix (X × D) (D × X) ℂ}
    {J : D → Matrix X X ℂ} (h : CommutesPass (successiveCarrierPassage σ c') c' (actLeft J)) :
    CommutesPass (successiveCarrierPassage σ (successiveCarrierPassage (coordinateCodeExchange (D := D) (X := T)) c'))
      (successiveCarrierPassage (coordinateCodeExchange (D := D) (X := T)) c')
      (actLeft fun φ => (1 : Matrix T T ℂ) ⊗ₖ J φ) := by
  have sw : CommutesPass (successiveCarrierPassage σ (successiveCarrierPassage (coordinateCodeExchange (D := D) (X := T)) c'))
      (successiveCarrierPassage (coordinateCodeExchange (D := D) (X := T)) (successiveCarrierPassage σ c'))
      (swapFirst (D := D) (T := T) (X := X)) := by
    unfold CommutesPass
    ext ⟨⟨t, ⟨e, x⟩⟩, a⟩ ⟨b, ⟨e', ⟨t', x'⟩⟩⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, swapFirst,
      Matrix.of_apply, successiveCarrierPassage_apply, coordinateCodeExchange, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id, Matrix.one_apply,
      Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have s := sw.passComp (CommutesPass.passOne.passKron h)
  have e : ((1 : Matrix T T ℂ) ⊗ₖ actLeft J) * swapFirst (D := D) (T := T) (X := X) =
      actLeft fun φ => (1 : Matrix T T ℂ) ⊗ₖ J φ := by
    ext ⟨t, x⟩ ⟨φ, ⟨t', x'⟩⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (t, (φ, x'))]
    · simp [actLeft, kroneckerMap_apply, swapFirst, Matrix.one_apply]
    · rintro ⟨t'', ⟨φ'', x''⟩⟩ _ hne
      simp only [swapFirst, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, actLeft]
      by_cases ht : t = t''
      · subst ht
        rw [if_pos rfl, one_mul]
        rw [if_neg, mul_zero]
        rintro ⟨h1, h2, h3⟩
        subst h2; subst h3
        exact hne (by rw [h1])
      · rw [if_neg ht, zero_mul, zero_mul]
    · simp
  rwa [e] at s

end ActionLifts

section Intertwine

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A map that intertwines two families of matrices intertwines their left actions. -/
theorem actLeft_intertwine (A : Matrix Y X ℂ) (F : D → Matrix X X ℂ) (F' : D → Matrix Y Y ℂ)
    (h : ∀ φ, A * F φ = F' φ * A) :
    A * actLeft F = actLeft F' * ((1 : Matrix D D ℂ) ⊗ₖ A) := by
  ext y ⟨φ, x⟩
  have e := congrArg (fun M : Matrix Y X ℂ => M y x) (h φ)
  simp only [Matrix.mul_apply] at e
  simp only [Matrix.mul_apply, actLeft, Matrix.of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact e

/-- A map that intertwines two families of matrices intertwines their right actions. -/
theorem actRight_intertwine (A : Matrix Y X ℂ) (F : D → Matrix X X ℂ) (F' : D → Matrix Y Y ℂ)
    (h : ∀ φ, A * F φ = F' φ * A) :
    A * actRight F = actRight F' * (A ⊗ₖ (1 : Matrix D D ℂ)) := by
  ext y ⟨x, φ⟩
  have e := congrArg (fun M : Matrix Y X ℂ => M y x) (h φ)
  simp only [Matrix.mul_apply] at e
  simp only [Matrix.mul_apply, actRight, Matrix.of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact e

end Intertwine

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- The indicator of a fine class of rows, a function on the rows. -/
abbrev rowIndicator (φ : pair.rightSupport) : Fin q → ℂ := fun x => if (charts.right.row x).2 = φ then 1 else 0

theorem legRowAction_eq (φ : pair.rightSupport) :
    legRowAction (charts := charts) φ = Matrix.diagonal (rowIndicator (charts := charts) φ) := rfl

include M in
/-- **The indicator of a fine class of rows is transparent** for the passage of `C_R` through `A`. -/
theorem rowIndicator_transparent (a b : (outerCodeFamily _ _ M.hL M.hR).X true) (φ : pair.rightSupport) :
    passageBlock (M.AL.pass true) a b *ᵥ rowIndicator (charts := charts) φ =
      if a = b then rowIndicator (charts := charts) φ else 0 := by
  have h := M.fine_hom true a b
  have hb : passageBlock (M.DL.pass true) a b = if a = b then 1 else 0 := by
    rw [M.DL_true]; exact coordinateCodeExchange_block a b
  rw [hb] at h
  have hs : hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ≠ 0 := by
    haveI : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
    exact hadamardClassScale_ne_zero' _
  have hf : rowIndicator (charts := charts) φ =
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))⁻¹ •
        (fun x => fineIncidence charts.right x φ) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, fineIncidence_apply]
    split_ifs
    · rw [inv_mul_cancel₀ hs]
    · simp
  have hcol : passageBlock (M.AL.pass true) a b *ᵥ (fun x => fineIncidence charts.right x φ) =
      if a = b then (fun x => fineIncidence charts.right x φ) else 0 := by
    funext x
    have e := congrFun (congrFun h x) φ
    simp only [Matrix.mul_apply] at e
    simp only [Matrix.mulVec, dotProduct]
    rw [e]
    split_ifs <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rw [hf, Matrix.mulVec_smul, hcol]
  split_ifs <;> simp

include M in
theorem legRowAction_comm_AL (a b : (outerCodeFamily _ _ M.hL M.hR).X true) (φ : pair.rightSupport) :
    passageBlock (M.AL.pass true) a b * legRowAction (charts := charts) φ =
      legRowAction (charts := charts) φ * passageBlock (M.AL.pass true) a b := by
  rw [legRowAction_eq]
  refine mul_diagonal_comm _ _ fun x y => ?_
  set f := rowIndicator (charts := charts) φ
  have ht : ∀ v, ∑ c, passageBlock (M.AL.pass true) a v x c * f c = if a = v then f x else 0 := by
    intro v
    have := congrFun (rowIndicator_transparent M a v φ) x
    simp only [Matrix.mulVec, dotProduct] at this
    rw [this]; split_ifs <;> rfl
  calc passageBlock (M.AL.pass true) a b x y * f y
      = ∑ c, (if y = c then passageBlock (M.AL.pass true) a b x y else 0) * f c := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ c, (∑ v, passageBlock (M.AL.pass true) v b x y * passageBlock (M.AL.pass true) a v x c) * f c :=
        Finset.sum_congr rfl fun c _ => by rw [M.AL_magic true b a x y c]
    _ = ∑ v, passageBlock (M.AL.pass true) v b x y * ∑ c, passageBlock (M.AL.pass true) a v x c * f c := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
    _ = ∑ v, passageBlock (M.AL.pass true) v b x y * (if a = v then f x else 0) :=
        Finset.sum_congr rfl fun v _ => by rw [ht v]
    _ = f x * passageBlock (M.AL.pass true) a b x y := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring

include M in
theorem legRowAction_comm_L1 (a b : (outerCodeFamily _ _ M.hL M.hR).X true) (φ : pair.rightSupport) :
    passageBlock (M.L1.pass true) a b * legRowAction (charts := charts) φ =
      legRowAction (charts := charts) φ * passageBlock (M.L1.pass true) a b := by
  rw [legRowAction_eq]
  refine mul_diagonal_comm _ _ fun x y => ?_
  set f := rowIndicator (charts := charts) φ
  have ht : ∀ v, ∑ c, passageBlock (M.AL.pass true) a v x c * f c = if a = v then f x else 0 := by
    intro v
    have := congrFun (rowIndicator_transparent M a v φ) x
    simp only [Matrix.mulVec, dotProduct] at this
    rw [this]; split_ifs <;> rfl
  have hom : ∀ z, (if y = z then passageBlock (M.L1.pass true) a b x y else 0) =
      ∑ h, passageBlock (M.L1.pass true) h b x y * passageBlock (M.AL.pass true) a h x z := by
    intro z
    have e := congrArg (fun A : Matrix (Fin q) (Fin q × Fin q) ℂ => A x (y, z)) (M.rightAct_hom true a b)
    simp only [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.mul_apply, Matrix.sum_apply,
      kroneckerMap_apply, Matrix.conjTranspose_apply, coordinateCopy, Fintype.sum_prod_type, Prod.mk.injEq,
      apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at e
    rw [← e]
    by_cases hyz : y = z
    · subst hyz; simp
    · simp [hyz, Ne.symm hyz]
  calc passageBlock (M.L1.pass true) a b x y * f y
      = ∑ c, (if y = c then passageBlock (M.L1.pass true) a b x y else 0) * f c := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ c, (∑ v, passageBlock (M.L1.pass true) v b x y * passageBlock (M.AL.pass true) a v x c) * f c :=
        Finset.sum_congr rfl fun c _ => by rw [hom c]
    _ = ∑ v, passageBlock (M.L1.pass true) v b x y * ∑ c, passageBlock (M.AL.pass true) a v x c * f c := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
    _ = ∑ v, passageBlock (M.L1.pass true) v b x y * (if a = v then f x else 0) :=
        Finset.sum_congr rfl fun v _ => by rw [ht v]
    _ = f x * passageBlock (M.L1.pass true) a b x y := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring

include M in
theorem legRowAction_comm_Lv (a b : (outerCodeFamily _ _ M.hL M.hR).X true) (φ : pair.rightSupport) :
    passageBlock (M.Lv.pass true) a b * legRowAction (charts := charts) φ =
      legRowAction (charts := charts) φ * passageBlock (M.Lv.pass true) a b := by
  have hd : (legRowAction (charts := charts) φ)ᵀ = legRowAction (charts := charts) φ := by
    rw [legRowAction_eq, Matrix.diagonal_transpose]
  haveI := M.nonemptyT
  rw [M.Lv_mate true a b]
  have e := congrArg Matrix.transpose (legRowAction_comm_L1 M b a φ)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hd] at e
  exact e.symm

/-! ### `ι` carries the actions on the transfer wire to the actions on `𝒱` -/

include M in
theorem source_classDiagonal (φ : pair.rightSupport) :
    charts.right.maskedSourceᴴ * legRowAction (charts := charts) φ =
      cornerJ charts φ * charts.right.maskedSourceᴴ := by
  have hc := charts.right.classDiagonal_mul_source charts.rightForm M.hadamard φ
  have hU := (maskedSource_laws M).1
  have e : legRowAction (charts := charts) φ = charts.right.classDiagonal φ := rfl
  rw [e]
  symm
  calc cornerJ charts φ * charts.right.maskedSourceᴴ
      = charts.right.maskedSourceᴴ * (charts.right.classDiagonal φ *
          (charts.right.maskedSource * charts.right.maskedSourceᴴ)) := by
        rw [cornerJ, MaskedHadamardClassNumbering.fineSourceCorner]
        simp only [Matrix.mul_assoc]
        rfl
    _ = charts.right.maskedSourceᴴ * ((charts.right.maskedSource * charts.right.maskedSourceᴴ) *
          charts.right.classDiagonal φ) := by rw [hc]
    _ = charts.right.maskedSourceᴴ * charts.right.classDiagonal φ := by
        simp only [← Matrix.mul_assoc]; rw [hU, Matrix.one_mul]

include M in
theorem sourceBar_classDiagonal (φ : pair.rightSupport) :
    (charts.right.maskedSource.map star)ᴴ * legRowAction (charts := charts) φ =
      cornerJDual (charts := charts) φ * (charts.right.maskedSource.map star)ᴴ := by
  have h := source_classDiagonal M φ
  ext i j
  have e := congrArg (fun A : Matrix pair.rightSupport (Fin q) ℂ => star (A i j)) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Matrix.map_apply,
    cornerJDual] at e ⊢
  rw [← e]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [legRowAction_eq, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem deltaTwo_first (B : Matrix (Fin q) (Fin q) ℂ) (hB : ∀ x y, x ≠ y → B x y = 0) :
    (deltaTwo (q := q)) * (B ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      (B ⊗ₖ (1 : Matrix (Fin q × (Fin q × Fin q)) _ ℂ)) * deltaTwo (q := q) := by
  ext ⟨a1, a2, a3, a4⟩ ⟨j1, j2⟩
  erw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, deltaTwo_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h12 : a1 = a2
  · subst h12; by_cases h : a1 = j1
    · subst h; simp
    · simp [h, hB _ _ h, hB _ _ (Ne.symm h)]
  · by_cases h1 : a2 = j1
    · subst h1; simp [h12, hB _ _ h12]
    · first | simp [h12, h1, Ne.symm h12] | simp_all | skip

theorem deltaTwo_last (B : Matrix (Fin q) (Fin q) ℂ) (hB : ∀ x y, x ≠ y → B x y = 0) :
    (deltaTwo (q := q)) * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ B) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ B))) * deltaTwo (q := q) := by
  ext ⟨a1, a2, a3, a4⟩ ⟨j1, j2⟩
  erw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, deltaTwo_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h1 : a1 = j1 <;> by_cases h2 : a2 = j1 <;> by_cases h3 : a3 = j2 <;> by_cases h4 : a4 = j2 <;>
    simp_all [eq_comm]

theorem legRowAction_offDiag (φ : pair.rightSupport) (x y : Fin q) (h : x ≠ y) :
    legRowAction (charts := charts) φ x y = 0 := by
  rw [legRowAction_eq, Matrix.diagonal_apply_ne _ h]

/-- **`ι` carries the action on the first letter of `𝒥` to the action on the letter `Ȳ` of `𝒱`.** -/
theorem iotaV_first (φ : pair.rightSupport) (k : ℕ) (r : Fin k) :
    transferIotaV M k r * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
        (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ (cornerJDual (charts := charts) φ ⊗ₖ
        (1 : Matrix ((pair.rightSupport × Fin q) × pair.rightSupport) _ ℂ))) * transferIotaV M k r := by
  set P := legRowAction (charts := charts) φ
  have hD' : gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
        (fun x => if x = refC M then deltaTwo (q := q) else 0) *
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r (fun _ => P ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
        (fun _ => P ⊗ₖ (1 : Matrix (Fin q × (Fin q × Fin q)) _ ℂ)) *
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
        (fun x => if x = refC M then deltaTwo (q := q) else 0) := by
    erw [gradMat_mul, gradMat_mul]
    congr 1
    funext x
    split_ifs
    · exact deltaTwo_first P (legRowAction_offDiag φ)
    · simp
  rw [gradMat_ite, gradMat_const, gradMat_const] at hD'
  have hX : (ambEmbed M k)ᴴ * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
        (P ⊗ₖ (1 : Matrix (Fin q × (Fin q × Fin q)) _ ℂ))) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ (cornerJDual (charts := charts) φ ⊗ₖ
        (1 : Matrix ((pair.rightSupport × Fin q) × pair.rightSupport) _ ℂ))) * (ambEmbed M k)ᴴ := by
    have hb := sourceBar_classDiagonal M φ
    ext v a
    have e := congrArg (fun A : Matrix pair.rightSupport (Fin q) ℂ => A v.2.1 a.2.1) hb
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_star] at e
    erw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ambEmbed, Matrix.of_apply, kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, star_mul', apply_ite star, star_one, star_zero, star_star,
      ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h1 : a.1 = v.1
    · rw [if_pos h1, if_pos h1.symm]
      have e2 : ∑ x, charts.right.maskedSource x v.2.1 * P x a.2.1 =
          ∑ x, cornerJDual (charts := charts) φ v.2.1 x * charts.right.maskedSource a.2.1 x := e
      calc ∑ x, charts.right.maskedSource x v.2.1 * star (hostZChart charts (a.2.2.1, a.2.2.2.1) v.2.2.1) *
            star (charts.right.maskedSource a.2.2.2.2 v.2.2.2) * P x a.2.1
          = (∑ x, charts.right.maskedSource x v.2.1 * P x a.2.1) *
              (star (hostZChart charts (a.2.2.1, a.2.2.2.1) v.2.2.1) *
                star (charts.right.maskedSource a.2.2.2.2 v.2.2.2)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by
            rw [e2, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    · rw [if_neg h1, if_neg (Ne.symm h1)]
  rw [iotaV_eq, Matrix.mul_assoc, hD']
  refine ((Matrix.mul_assoc _ _ _).symm).trans ?_
  rw [hX]
  exact Matrix.mul_assoc _ _ _

/-- **`ι` carries the action on the second letter of `𝒥` to the action on the letter `Y` of `𝒱`.** -/
theorem iotaV_last (φ : pair.rightSupport) (k : ℕ) (r : Fin k) :
    transferIotaV M k r * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legRowAction (charts := charts) φ)) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ ((1 : Matrix pair.rightSupport _ ℂ) ⊗ₖ
        ((1 : Matrix (pair.rightSupport × Fin q) _ ℂ) ⊗ₖ cornerJ charts φ))) * transferIotaV M k r := by
  set P := legRowAction (charts := charts) φ
  have hD' : gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
        (fun x => if x = refC M then deltaTwo (q := q) else 0) *
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r (fun _ => (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ P) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
        (fun _ => (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
          ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ P))) *
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listR k) r
        (fun x => if x = refC M then deltaTwo (q := q) else 0) := by
    erw [gradMat_mul, gradMat_mul]
    congr 1
    funext x
    split_ifs
    · exact deltaTwo_last P (legRowAction_offDiag φ)
    · simp
  rw [gradMat_ite, gradMat_const, gradMat_const] at hD'
  have hX : (ambEmbed M k)ᴴ * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
          ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ P)))) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ ((1 : Matrix pair.rightSupport _ ℂ) ⊗ₖ
        ((1 : Matrix (pair.rightSupport × Fin q) _ ℂ) ⊗ₖ cornerJ charts φ))) * (ambEmbed M k)ᴴ := by
    have hb := source_classDiagonal M φ
    ext v a
    have e := congrArg (fun A : Matrix pair.rightSupport (Fin q) ℂ => A v.2.2.2 a.2.2.2.2) hb
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at e
    erw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, ambEmbed, Matrix.of_apply, kroneckerMap_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Fintype.sum_prod_type, star_mul', apply_ite star, star_one, star_zero, star_star,
      ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.mk.injEq, ite_and]
    by_cases h1 : a.1 = v.1
    · rw [if_pos h1, if_pos h1.symm]
      have e2 : ∑ x, star (charts.right.maskedSource x v.2.2.2) * P x a.2.2.2.2 =
          ∑ x, cornerJ charts φ v.2.2.2 x * star (charts.right.maskedSource a.2.2.2.2 x) := e
      calc ∑ x, charts.right.maskedSource a.2.1 v.2.1 * star (hostZChart charts (a.2.2.1, a.2.2.2.1) v.2.2.1) *
            star (charts.right.maskedSource x v.2.2.2) * P x a.2.2.2.2
          = (∑ x, star (charts.right.maskedSource x v.2.2.2) * P x a.2.2.2.2) *
              (charts.right.maskedSource a.2.1 v.2.1 * star (hostZChart charts (a.2.2.1, a.2.2.2.1) v.2.2.1)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by
            rw [e2, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    · rw [if_neg h1, if_neg (Ne.symm h1)]
  rw [iotaV_eq, Matrix.mul_assoc, hD']
  refine ((Matrix.mul_assoc _ _ _).symm).trans ?_
  rw [hX]
  exact Matrix.mul_assoc _ _ _

/-! ### The statements of the actions on the transfer wire -/

variable (k : ℕ) (r : Fin k)

/-- **The action of the fine classes of rows on the first letter of the transfer wire**, `D ⊗ 𝒥 → 𝒥`: the
multiplication of the first letter `A` by the indicator of the class. -/
def transferFirstAction :
    Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q))
      (pair.rightSupport × ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q))) ℂ :=
  Matrix.of fun z w => (if z.1 = w.2.1 then 1 else 0) * legRowAction (charts := charts) w.1 z.2.1 w.2.2.1 *
    (if z.2.2 = w.2.2.2 then 1 else 0)

/-- **The action of the fine classes of rows on the second letter of the transfer wire**, `𝒥 ⊗ D → 𝒥`. -/
def transferLastAction :
    Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q))
      (((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) × pair.rightSupport) ℂ :=
  Matrix.of fun z w => (if z.1 = w.1.1 then 1 else 0) * (if z.2.1 = w.1.2.1 then 1 else 0) *
    legRowAction (charts := charts) w.2 z.2.2 w.1.2.2

/-- **Lemma 15.36, the passage `c_𝒥` commutes with the two actions of the list algebra** on `𝒩 ⊗ A ⊗ A`, the right
action through the carrier `A ⊗ A`. -/
def transferPass_actions_statement : Prop :=
  ∀ (η : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k) → ℂ) (a b : pair.rightSupport),
    passageBlock (transferPass M k r) a b * adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η =
        adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η * passageBlock (transferPass M k r) a b ∧
      passageBlock (transferPass M k r) a b * adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) (M.AL.tensor M.AL) η =
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) (M.AL.tensor M.AL) η * passageBlock (transferPass M k r) a b

/-- **Lemma 15.36, the actions of the fine classes of rows on the two letters of the transfer wire commute with
the passages** (the passage of `D` through `D` being the self-passage `σ`), in the form of 7g (ii). -/
def transferPass_letters_statement : Prop :=
  transferPass M k r * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ transferFirstAction M k) =
      (transferFirstAction M k ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        successiveCarrierPassage (fineSelf M) (transferPass M k r) ∧
    transferPass M k r * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ transferLastAction M k) =
      (transferLastAction M k ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        successiveCarrierPassage (transferPass M k r) (fineSelf M)

end Corner

end SymPlGH.Paper.Section15Steps
