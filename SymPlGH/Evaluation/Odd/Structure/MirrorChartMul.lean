module

public import SymPlGH.Evaluation.Odd.Structure.MirrorFineSlide
public import SymPlGH.Evaluation.Odd.Fine.FineNatural
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightSide

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fine host in the S-host of the mirror shore (Lemma 15.16)

Lemma 15.16 (`P_λ` the sum of the `P_x` over the class `λ`, through `J_L`; the S-host of the mirror shore, with
the product of `D_R ⊗ A_L` twisted by the mirror four-cycle).

* `openedMul_copyAdj_apply`: the entries `[a = a₁][b = b₂] c((a, b), (b₁, a₂))` of the product of a host of two COPY
  algebras twisted by a passage `c`;
* `openedMul_copyAdj_incl`: **an inclusion `1 ⊗ J` of hosts twisted by passages that slide `J` is multiplicative up to
  the scale of `J`**: if `u (J ⊗ 1) = (1 ⊗ J) τ` and the columns of `J` are disjoint multiples `α` of projections, then
  `μ_u ((1 ⊗ J) ⊗ (1 ⊗ J)) = α (1 ⊗ J) μ_τ`;
* `mirrorHost_incl`: the instance at the fine data: the host `D_R ⊗ D_L` with the product through the mixed exchange
  `τ = conj W` maps into the host `D_R ⊗ A_L` of the mirror S-host, with the product through the adjoint of the mirror
  four-cycle, by `1 ⊗ J_L`, multiplicatively up to `h_L^(-1/2)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Generic

variable {T X S : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

/-- The entries of the product of a host of two COPY algebras twisted by a passage `c`. -/
theorem openedMul_copyAdj_apply (c : Matrix (T × X) (X × T) ℂ) (a a₁ a₂ : T) (b b₁ b₂ : X) :
    openedMul (coordinateCopy (C := T))ᴴ c (coordinateCopy (C := X))ᴴ (a, b) ((a₁, b₁), (a₂, b₂)) =
      if a = a₁ ∧ b = b₂ then c (a, b) (b₁, a₂) else 0 := by
  simp only [openedMul, of_apply, FineCodeData.copyAdj_apply]
  rw [Fintype.sum_eq_single a (fun s hs => Finset.sum_eq_zero fun y' _ => by simp [hs])]
  rw [Fintype.sum_eq_single b (fun y' hy => by simp [hy])]
  by_cases h₁ : a = a₁
  · subst h₁
    by_cases h₂ : b = b₂
    · subst h₂
      simp
    · simp [h₂, Ne.symm h₂]
  · simp [h₁, Ne.symm h₁]

/-- **An inclusion of twisted hosts through a sliding map is multiplicative up to its scale**: if
`u (J ⊗ 1) = (1 ⊗ J) τ` and `J x s J x s' = [s = s'] α J x s`, then `μ_u ((1 ⊗ J) ⊗ (1 ⊗ J)) = α (1 ⊗ J) μ_τ`. -/
theorem openedMul_copyAdj_incl (u : Matrix (T × X) (X × T) ℂ) (J : Matrix X S ℂ) (τ : Matrix (T × S) (S × T) ℂ)
    (α : ℂ) (hslide : u * (J ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ J) * τ)
    (hJ : ∀ x s s', J x s * J x s' = if s = s' then α * J x s else 0) :
    openedMul (coordinateCopy (C := T))ᴴ u (coordinateCopy (C := X))ᴴ *
        (((1 : Matrix T T ℂ) ⊗ₖ J) ⊗ₖ ((1 : Matrix T T ℂ) ⊗ₖ J)) =
      α • (((1 : Matrix T T ℂ) ⊗ₖ J) * openedMul (coordinateCopy (C := T))ᴴ τ (coordinateCopy (C := S))ᴴ) := by
  ext ⟨t, x⟩ ⟨⟨t₁, s₁⟩, ⟨t₂, s₂⟩⟩
  have hs : ∑ x₁, u (t, x) (x₁, t₂) * J x₁ s₁ = ∑ s, J x s * τ (t, s) (s₁, t₂) := by
    have h := congrFun (congrFun hslide (t, x)) (s₁, t₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul,
      mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, openedMul_copyAdj_apply, ite_mul, mul_ite,
    one_mul, zero_mul, mul_zero, ite_and, smul_eq_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases ht : t = t₁
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true ht)]
    calc ∑ x₁, u (t, x) (x₁, t₂) * (J x₁ s₁ * J x s₂) = (∑ x₁, u (t, x) (x₁, t₂) * J x₁ s₁) * J x s₂ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ s, J x s * J x s₂ * τ (t, s) (s₁, t₂) := by
          rw [hs, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = α * (J x s₂ * τ (t, s₂) (s₁, t₂)) := by
          simp only [hJ, ite_mul, zero_mul, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ite_true]
          ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false ht), mul_zero]

end Generic

section Instance

/-- The columns of a fine incidence are disjoint multiples of the class projections. -/
theorem fineIncidence_mul_apply {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
    (C : MaskedHadamardClassNumbering H S) (x : I) (s s' : S) :
    fineIncidence C x s * fineIncidence C x s' =
      if s = s' then hadamardClassScale (Fin (Fintype.card I / S.card)) * fineIncidence C x s else 0 := by
  simp only [fineIncidence, submatrix_apply, hadamardClassIncidence, of_apply, Equiv.refl_apply]
  by_cases h : (C.row x).2 = s
  · subst h
    by_cases h' : (C.row x).2 = s'
    · subst h'
      simp
    · simp [h']
  · by_cases h' : s = s'
    · subst h'
      simp [h]
    · simp [h, h']

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The twist of the mirror S-host slides the left fine inclusion through the mixed exchange** (Lemma 15.16):
`u' (J_L ⊗ 1) = (1 ⊗ J_L) τ`, `u'` the adjoint of the mirror four-cycle and `τ` the mixed exchange of the family. -/
theorem mirror_u_slide :
    M.rightSide.u * (fineIncidence charts.right ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) =
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ fineIncidence charts.right) *
        (M.family.exchange false true).exchange := by
  have h := mirrorFourCycle_slide charts.right charts.rightForm charts.left charts.leftForm M.hadamard
  rw [fineFourCycle_eq_fourCycleS charts.left charts.leftForm M.hadamard.transpose] at h
  rw [M.family_twist]
  exact h

/-- **The fine host `D_R ⊗ D_L` in the host of the mirror S-host** (Lemma 15.16): `1 ⊗ J_L` carries the product
`(μ_(D_R) ⊗ μ_(D_L))(1 ⊗ τ ⊗ 1)` of the fine host to `h_L^(1/2)` times the product of `D_R ⊗ A_L` twisted by `u'`. -/
theorem mirrorHost_incl :
    openedMul (coordinateCopy (C := pair.leftSupport))ᴴ M.rightSide.u (coordinateCopy (C := Fin q))ᴴ *
        (((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ fineIncidence charts.right) ⊗ₖ
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ fineIncidence charts.right)) =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        (((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ fineIncidence charts.right) *
          openedMul (coordinateCopy (C := pair.leftSupport))ᴴ (M.family.exchange false true).exchange
            (coordinateCopy (C := pair.rightSupport))ᴴ) :=
  openedMul_copyAdj_incl _ _ _ _ M.mirror_u_slide (fineIncidence_mul_apply charts.right)

end OddSupportPair.ShoreMatrices

end Instance

end SymPlGH.Evaluation.Odd
