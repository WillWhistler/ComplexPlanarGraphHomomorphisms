module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumn
public import SymPlGH.Paper.Section15StepsBothSidesColumnStrip

/-!
# Section 15.11, Lemma 15.42 (8a) for the passages of the fine classes of columns at one number of rows

The edge `F_T` carries the mirror string `T` to the string `T` of legs (Lemma 15.39), letter by letter, `U` on `V`
and `Ū` on `Vᵛ`. It is natural for the concatenation, and `Ū ⊗ U` keeps the cap of `Vᵛ V` since `U^* U = 1`; so the
edge carries the contraction `ε_{S,S'}` of the mirror strings to the contraction of the strings of legs. A unitary map
carries a contraction passed by passages to one passed by the carried passages, and (8a) for the passages through the
mirror strings at one number of rows gives (8a) for the carried passages.

* `edgeStr_append`, `strConcatTo_edge`, `capJunction_edge`, `capConcatTo_edge`;
* `passesHostMap_carry`;
* `colCut_capConcat`: **(8a) for the carried passages at one number of rows**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section CarryGeneric

variable {D X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type} [Fintype D] [DecidableEq D] [Fintype X₁] [DecidableEq X₁]
  [Fintype X₂] [DecidableEq X₂] [Fintype X₃] [DecidableEq X₃] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₃] [DecidableEq Y₃]

/-- **Unitary maps carry a contraction passed by passages** to a contraction passed by the carried passages. -/
theorem passesHostMap_carry {E₁ : Matrix Y₁ X₁ ℂ} {E₂ : Matrix Y₂ X₂ ℂ} {E₃ : Matrix Y₃ X₃ ℂ}
    (h₁ : E₁ᴴ * E₁ = 1 ∧ E₁ * E₁ᴴ = 1) (h₂ : E₂ᴴ * E₂ = 1 ∧ E₂ * E₂ᴴ = 1) (h₃ : E₃ᴴ * E₃ = 1)
    {c₁ : Matrix (X₁ × D) (D × X₁) ℂ} {c₂ : Matrix (X₂ × D) (D × X₂) ℂ} {c₃ : Matrix (X₃ × D) (D × X₃) ℂ}
    {ε : Matrix X₃ (X₁ × X₂) ℂ} (h : PassesHostMap c₁ c₂ c₃ ε) :
    PassesHostMap (carryPass E₁ c₁) (carryPass E₂ c₂) (carryPass E₃ c₃) (E₃ * ε * (E₁ ⊗ₖ E₂)ᴴ) := by
  have ht : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (E : Matrix Y X ℂ)
      (c : Matrix (X × D) (D × X) ℂ), carryPass E c = thetaPass 1 E c := by
    intro X Y _ _ _ _ E c
    rw [thetaPass, inv_one, one_smul]
    rfl
  have hΘ : CommutesPass c₃ (carryPass E₃ c₃) E₃ := by
    change carryPass E₃ c₃ * ((1 : Matrix D D ℂ) ⊗ₖ E₃) = (E₃ ⊗ₖ (1 : Matrix D D ℂ)) * c₃
    rw [carryPass, Matrix.mul_assoc, ← mul_kronecker_mul, h₃, Matrix.mul_one, one_kronecker_one, Matrix.mul_one]
  have hεQ : E₃ * ε * (E₁ ⊗ₖ E₂)ᴴ * ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) = E₃ * ε * (E₁ ⊗ₖ E₂)ᴴ := by
    rw [one_kronecker_one, Matrix.mul_one]
  have hid : E₃ * ε * (E₁ ⊗ₖ E₂)ᴴ * (E₁ ⊗ₖ E₂) = E₃ * ε := by
    rw [Matrix.mul_assoc, conjTranspose_kronecker, ← mul_kronecker_mul, h₁.1, h₂.1, one_kronecker_one,
      Matrix.mul_one]
  have hΘ' : CommutesPass c₃ (thetaPass 1 E₃ c₃) E₃ := by rw [← ht]; exact hΘ
  rw [ht E₁, ht E₂, ht E₃]
  exact Corner.passesHostMap_of_contraction one_ne_zero one_ne_zero (by rw [h₁.2, one_smul]) (by rw [h₂.2, one_smul])
    hΘ' hεQ hid ((passesHostMap_iff_commutesPass c₁ c₂ c₃ ε).1 h)

/-- The sum of the cap against `Ū ⊗ U` on the two middle letters. -/
theorem sum_cap_aux {α β : Type} [Fintype α] [Fintype β] {q : ℕ} (f : α → ℂ) (g : β → ℂ)
    (Ub Uu : Matrix (Fin q) (Fin q) ℂ) (hU : ∀ u u', ∑ x, Ub x u * Uu x u' = if u = u' then 1 else 0)
    (Z : α → Fin q → Fin q → β → ℂ) :
    ∑ x : Fin q, ∑ u₁, ∑ u₂, ∑ u₃, ∑ u₄, f u₁ * (Ub x u₂ * (Uu x u₃ * g u₄)) * Z u₁ u₂ u₃ u₄ =
      ∑ v₁, ∑ v₄, f v₁ * g v₄ * ∑ x, Z v₁ x x v₄ := by
  calc _ = ∑ u₁, ∑ u₂, ∑ u₃, ∑ u₄, (∑ x : Fin q, Ub x u₂ * Uu x u₃) * (f u₁ * g u₄ * Z u₁ u₂ u₃ u₄) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₃ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₄ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = ∑ u₁, ∑ u₂, ∑ u₄, f u₁ * g u₄ * Z u₁ u₂ u₂ u₄ := by
        refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
        rw [Finset.sum_comm]
        simp only [hU, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₄ _ => ?_
        rw [Finset.mul_sum]

theorem sum_cap_letters {α β : Type} [Fintype α] [Fintype β] {q : ℕ} (f : α → ℂ) (G : β → β → ℂ) (b : β)
    (Ub Uu : Matrix (Fin q) (Fin q) ℂ) (hU : ∀ u u', ∑ x, Ub x u * Uu x u' = if u = u' then 1 else 0)
    (E : Matrix (Fin q × (Fin q × β)) (Fin q × (Fin q × β)) ℂ)
    (hE : ∀ x u₂ u₃ u₄, E (x, (x, b)) (u₂, (u₃, u₄)) = Ub x u₂ * (Uu x u₃ * G b u₄))
    (Z : α → Fin q × (Fin q × β) → ℂ) :
    ∑ x : Fin q, ∑ v₁, ∑ v₂, f v₁ * E (x, (x, b)) v₂ * Z v₁ v₂ =
      ∑ v₁, ∑ v₄, f v₁ * G b v₄ * ∑ x, Z v₁ (x, (x, v₄)) := by
  simp only [Fintype.sum_prod_type, hE]
  exact sum_cap_aux f (G b) Ub Uu hU (fun u₁ u₂ u₃ u₄ => Z u₁ (u₂, (u₃, u₄)))

end CarryGeneric

namespace Corner

section Edge

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The edge on a concatenated string** is the Kronecker product of the edges on the two strings. -/
theorem edgeStr_append : ∀ A B : List Bool,
    edgeStr (q := q) D (A ++ B) = (edgeStr D A ⊗ₖ edgeStr D B).submatrix (strAppendEquiv A B) (strAppendEquiv A B)
  | [], B => by
    ext x y
    change edgeStr D B x y = ((1 : Matrix Unit Unit ℂ) ⊗ₖ edgeStr D B) ((), x) ((), y)
    simp
  | b :: A, B => by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    change (edgeLeg D b ⊗ₖ edgeStr D (A ++ B)) (x₁, x₂) (y₁, y₂) = _
    rw [edgeStr_append A B]
    change edgeLeg D b x₁ y₁ * ((edgeStr D A ⊗ₖ edgeStr D B) (strAppendEquiv A B x₂) (strAppendEquiv A B y₂)) =
      ((edgeLeg D b ⊗ₖ edgeStr D A) ⊗ₖ edgeStr D B) ((x₁, (strAppendEquiv A B x₂).1), (strAppendEquiv A B x₂).2)
        ((y₁, (strAppendEquiv A B y₂).1), (strAppendEquiv A B y₂).2)
    simp only [kroneckerMap_apply, mul_assoc]

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The edge is natural for the concatenation**: `ε_{A,B} (F_A ⊗ F_B) = F_{A B} ε'_{A,B}`, the concatenation of
the strings of legs read through the edges on the concatenation of the mirror strings. -/
theorem strConcatTo_edge {N : ℕ} (sort : Fin N → Bool) (A B U : List Bool) (h : A ++ B = U) :
    strConcatTo (shoreKindCharts M) sort A B U h * (edgeList M sort A ⊗ₖ edgeList M sort B) =
      edgeList M sort U * strConcatTo (mirrorKindCharts M) sort A B U h := by
  subst h
  have hc := strConcatTo_chart sort (shoreKindCharts M) A B (mirrorStr M A) (edgeStr D A) (edgeStr_hom M A)
    (edgeStr D B)
  have hsub : ∀ {Aa Bb Cc : Type} [Fintype Bb] (Mx : Matrix Aa Bb ℂ) (Nx : Matrix Bb Cc ℂ) {A' : Type}
      (e : A' → Aa), Mx.submatrix e id * Nx = (Mx * Nx).submatrix e id := by
    intro _ _ _ _ Mx Nx _ e; ext i j; simp [Matrix.mul_apply]
  have hk : edgeList M sort (A ++ B) =
      ((1 : Matrix ((OF).Tup sort) ((OF).Tup sort) ℂ) ⊗ₖ (edgeStr D A ⊗ₖ edgeStr D B)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (strAppendEquiv A B)) (Equiv.prodCongr (Equiv.refl _) (strAppendEquiv A B)) := by
    rw [edgeList, edgeStr_append]
    ext ⟨a, b⟩ ⟨c, d⟩
    rfl
  have hk2 : ((1 : Matrix ((OF).Tup sort) ((OF).Tup sort) ℂ) ⊗ₖ
      ((edgeStr D A ⊗ₖ edgeStr D B).submatrix (strAppendEquiv A B) id)) =
      ((1 : Matrix ((OF).Tup sort) ((OF).Tup sort) ℂ) ⊗ₖ (edgeStr D A ⊗ₖ edgeStr D B)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (strAppendEquiv A B)) id := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rfl
  rw [hc, strConcatTo_eq_concatGen, mirror_strCarrier, hk, hk2, hsub]
  exact (Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.refl _) (strAppendEquiv A B)) id).symm

theorem edgeList_mulVec_apply {N : ℕ} (sort : Fin N → Bool) (T : List Bool) (W : (OF).Tup sort × strType q T → ℂ)
    (g : (OF).Tup sort) (t : strType q T) :
    (edgeList M sort T *ᵥ W) (g, t) = ∑ t', edgeStr D T t t' * W (g, t') := by
  simp only [edgeList, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single g (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

include M in
theorem edgeLeg_cap (u u' : Fin q) :
    ∑ x : Fin q, edgeLeg D false x u * edgeLeg D true x u' = if u = u' then 1 else 0 := by
  have h := congrFun₂ (edgeLeg_unitary M (D := D) true).1 u u'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  rw [← h]
  rfl

theorem edgeList_append_mulVec_apply {N : ℕ} (sort : Fin N → Bool) (A B : List Bool)
    (W : (OF).Tup sort × strType q (A ++ B) → ℂ) (g : (OF).Tup sort) (a : strType q A) (b : strType q B) :
    (edgeList M sort (A ++ B) *ᵥ W) (g, (strAppendEquiv A B).symm (a, b)) =
      ∑ v₁, ∑ v₂, edgeStr D A a v₁ * edgeStr D B b v₂ * W (g, (strAppendEquiv A B).symm (v₁, v₂)) := by
  rw [edgeList_mulVec_apply, edgeStr_append, ← (strAppendEquiv A B).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply]

/-- **`Ū ⊗ U` keeps the cap of `Vᵛ V`**: the cap at the junction is natural for the edges. -/
theorem capJunction_edge (k : ℕ) (A B U : List Bool) (h : A ++ B = U) :
    capJunction M (listL k) A B U h * edgeList M (listL k) (A ++ (false :: true :: B)) =
      edgeList M (listL k) U * capJunction M (listL k) A B U h := by
  subst h
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  generalize (Pi.single i 1 : ListTupC M k × strType q (A ++ (false :: true :: B)) → ℂ) = Z
  funext ⟨g, y⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (strAppendEquiv A B).symm.surjective y
  rw [capJunction_mulVec_apply, edgeList_append_mulVec_apply]
  simp only [Equiv.apply_symm_apply, edgeList_append_mulVec_apply, capJunction_mulVec_apply]
  have hL : ∀ x : Fin q, (edgeList M (listL k) (A ++ (false :: true :: B)) *ᵥ Z)
      (g, (strAppendEquiv A (false :: true :: B)).symm (a, (x, (x, b)))) =
      ∑ v₁, ∑ v₂, edgeStr D A a v₁ * edgeStr D (false :: true :: B) (x, (x, b)) v₂ *
        Z (g, (strAppendEquiv A (false :: true :: B)).symm (v₁, v₂)) :=
    fun x => edgeList_append_mulVec_apply M (listL k) A (false :: true :: B) Z g a (x, (x, b))
  try rw [Finset.sum_congr rfl fun x _ => hL x]
  exact sum_cap_letters (edgeStr D A a) (edgeStr D B) b (edgeLeg D false) (edgeLeg D true) (edgeLeg_cap M)
    (edgeStr D (false :: true :: B)) (fun _ _ _ _ => rfl)
    (fun v₁ v₂ => Z (g, (strAppendEquiv A (false :: true :: B)).symm (v₁, v₂)))

/-- **The edge carries the contraction of the mirror strings to the contraction of the strings of legs**:
`ε_{S,S'} = F_{S S'} ε'_{S,S'} (F_{S Vᵛ} ⊗ F_{V S'})^*`. -/
theorem capConcatTo_edge (k : ℕ) (pc : ListTupC M k → ℂ) (A B U : List Bool) (h : A ++ B = U) :
    capConcatTo M (shoreKindCharts M) (listL k) pc A B U h =
      edgeList M (listL k) U * capConcatTo M (mirrorKindCharts M) (listL k) pc A B U h *
        (edgeList M (listL k) (A ++ [false]) ⊗ₖ edgeList M (listL k) (true :: B))ᴴ := by
  have hm : ∀ T, returning (shoreKindCharts M) (listL k) pc T =
      edgeList M (listL k) T * returning (mirrorKindCharts M) (listL k) pc T * (edgeList M (listL k) T)ᴴ := by
    intro T
    rw [returning_edge M (listL k) pc T, returning, mirror_strCarrier]
  have hu := (edgeList_unitary M (listL k) U).1
  have h2 := strConcatTo_edge M (listL k) (A ++ [false]) (true :: B) (A ++ (false :: true :: B))
    (append_cap_junction A B)
  have h3 := capJunction_edge M k A B U h
  have hk : (edgeList M (listL k) (A ++ [false]) * returning (mirrorKindCharts M) (listL k) pc (A ++ [false]) *
        (edgeList M (listL k) (A ++ [false]))ᴴ) ⊗ₖ
      (edgeList M (listL k) (true :: B) * returning (mirrorKindCharts M) (listL k) pc (true :: B) *
        (edgeList M (listL k) (true :: B))ᴴ) =
      (edgeList M (listL k) (A ++ [false]) ⊗ₖ edgeList M (listL k) (true :: B)) *
        ((returning (mirrorKindCharts M) (listL k) pc (A ++ [false]) ⊗ₖ
          returning (mirrorKindCharts M) (listL k) pc (true :: B)) *
          (edgeList M (listL k) (A ++ [false]) ⊗ₖ edgeList M (listL k) (true :: B))ᴴ) := by
    rw [Matrix.conjTranspose_kronecker (edgeList M (listL k) (A ++ [false])) (edgeList M (listL k) (true :: B)),
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [capConcatTo, capConcatTo, hm U, hm (A ++ [false]), hm (true :: B), hk]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (edgeList M (listL k) (A ++ [false]) ⊗ₖ edgeList M (listL k) (true :: B)), h2,
    Matrix.mul_assoc, ← Matrix.mul_assoc (capJunction M (listL k) A B U h), h3, Matrix.mul_assoc,
    ← Matrix.mul_assoc (edgeList M (listL k) U)ᴴ, hu, Matrix.one_mul]

end Edge

section OneRow

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

/-- **(8a) for the passages of the fine classes of columns at one number of rows** (Lemma 15.42): the passages
through the mirror strings returning to the place, carried by the edge to the strings of legs, pass the contraction
`ε_{S,S'}` for all nonempty strings `S`, `S'`. -/
theorem colCut_capConcat
    (hfinC : FinitePowerRays (transportedProjection (transferAmbPassC M 1) (transferRangeProjC M 1 0))) :
    CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M) := by
  intro A B U h hA hB
  have h1 := stringPass_capConcatColumn M 1 0 hfinC Nat.one_pos A B U h hA hB
  rw [capConcatTo_edge M 1 (p1C M) A B U h]
  exact passesHostMap_carry (edgeList_unitary M (listL 1) (A ++ [false]))
    (edgeList_unitary M (listL 1) (true :: B)) (edgeList_unitary M (listL 1) U).1 h1

end OneRow

end Corner

end SymPlGH.Paper.Section15Steps
