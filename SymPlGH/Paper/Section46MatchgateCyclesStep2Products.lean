module

public import SymPlGH.Paper.Section46MatchgateCyclesStep2

/-!
# Lemma 46.7, step 2: finite ordered products

The class `𝒢` contains `1`, is closed under transposition and under finite ordered products, and
so contains every product of finitely many matrices each of which is `A_Γ`, `Rev A_Γ Rev`, or the
transpose of one of these, for a function `Γ` of `2l` bits satisfying (27.mgi)
(`list_prod_mem_matchgateClass`); these are the matrices `B` of Lemma 46.7.

For Corollary 46.8 (iii): with `Θ°(ξ, η) = Θ(η, ξ)` (the two blocks exchanged),
`A_{Θ°} = Rev A_Θᵀ Rev` (`gammaMatrix_blockSwap`); the matrices of the cycle
`Φ, Θ, Φ', Θ°` are `A_Φ A_Θ A_{Φ'} Rev A_Θᵀ Rev` for the plane joining and
`A_Φ Rev A_Θ Rev A_{Φ'} A_Θᵀ` for the direct joining (`direct_blockSwap_eq`), and both are
products of factors of Lemma 46.7 (`blockSwap_cycle_factors`).
-/

@[expose] public section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset SymPlGH.Bridge
open scoped Kronecker symmDiff

variable {l : ℕ}

/-! ## Transposes, the unit and lists -/

theorem matchgateClass_transpose_mem {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hA : A ∈ matchgateClass l) : Aᵀ ∈ matchgateClass l := by
  refine ⟨?_, (commute_iff_entries _).2 fun α α' β β' => ?_⟩
  · obtain ⟨e, he, hv⟩ := (hasParity_iff A).1 hA.1
    refine (hasParity_iff _).2 ⟨e, he, fun x y => ?_⟩
    simpa only [Matrix.transpose_apply, mul_comm (setSign y) (setSign x)] using hv y x
  · simpa only [rowExpr, colExpr, Matrix.transpose_apply] using
      ((commute_iff_entries A).1 hA.2 β β' α α').symm

theorem one_mem_matchgateClass : (1 : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) ∈
    matchgateClass l := by
  refine ⟨Or.inl ?_, ?_⟩
  · rw [Matrix.mul_one, parityOp_mul_parityOp]
  · rw [one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

theorem list_prod_mem_matchgateClass_of_forall
    (L : List (Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ))
    (hL : ∀ M ∈ L, M ∈ matchgateClass l) : L.prod ∈ matchgateClass l := by
  induction L with
  | nil => exact one_mem_matchgateClass
  | cons M L ih =>
    rw [List.prod_cons]
    exact matchgateClass_mul_mem (hL M List.mem_cons_self)
      (ih fun N hN => hL N (List.mem_cons_of_mem M hN))

/-! ## The factors of the lemma -/

/-- A factor of Lemma 46.7: `A_Γ`, `Rev A_Γ Rev`, or the transpose of one of these, for a function
`Γ` of `2l` bits that satisfies (27.mgi). -/
def IsMatchgateFactor (l : ℕ) (M : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) : Prop :=
  ∃ Γ : Finset (Fin (2 * l)) → ℂ, CaiFuMatchgateIdentities Γ ∧
    (M = gammaMatrix l Γ ∨ M = revOp l * gammaMatrix l Γ * revOp l ∨
      M = (gammaMatrix l Γ)ᵀ ∨ M = (revOp l * gammaMatrix l Γ * revOp l)ᵀ)

theorem IsMatchgateFactor.mem {M : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hM : IsMatchgateFactor l M) : M ∈ matchgateClass l := by
  obtain ⟨Γ, hΓ, h | h | h | h⟩ := hM <;> subst h
  · exact (matchgateIdentities_iff_mem_matchgateClass Γ).1 hΓ
  · exact matchgateClass_revOp_conj_mem ((matchgateIdentities_iff_mem_matchgateClass Γ).1 hΓ)
  · exact matchgateClass_transpose_mem ((matchgateIdentities_iff_mem_matchgateClass Γ).1 hΓ)
  · exact matchgateClass_transpose_mem
      (matchgateClass_revOp_conj_mem ((matchgateIdentities_iff_mem_matchgateClass Γ).1 hΓ))

/-- **Lemma 46.7, step 2.** A product of finitely many factors, each `A_Γ`, `Rev A_Γ Rev` or the
transpose of one of these with `Γ` satisfying (27.mgi), lies in `𝒢`. -/
theorem list_prod_mem_matchgateClass (L : List (Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ))
    (hL : ∀ M ∈ L, IsMatchgateFactor l M) : L.prod ∈ matchgateClass l :=
  list_prod_mem_matchgateClass_of_forall L fun M hM => (hL M hM).mem

/-! ## Exchanging the two blocks -/

theorem revOp_mul_revOp : revOp l * revOp l = 1 := by
  ext x y
  rw [show revOp l * revOp l = revOp l * 1 * revOp l by rw [Matrix.mul_one], revOp_conj_apply,
    Matrix.one_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    apply h
    rw [← revSet_revSet x, h', revSet_revSet]

/-- The place of a bit after the two blocks are exchanged: `i ↦ i + l` on the first block and
`i ↦ i - l` on the second. -/
def blockSwapPlace (l : ℕ) (i : Fin (2 * l)) : Fin (2 * l) :=
  if h : (i : ℕ) < l then ⟨i + l, by omega⟩ else ⟨i - l, by omega⟩

theorem blockSwapPlace_val (i : Fin (2 * l)) :
    (blockSwapPlace l i : ℕ) = if (i : ℕ) < l then (i : ℕ) + l else (i : ℕ) - l := by
  unfold blockSwapPlace
  split_ifs <;> rfl

theorem blockSwapPlace_involutive (l : ℕ) : Function.Involutive (blockSwapPlace l) := by
  intro i
  apply Fin.ext
  rw [blockSwapPlace_val, blockSwapPlace_val]
  have := i.isLt
  split_ifs <;> omega

/-- The exchange of the two blocks as a permutation of the `2l` places. -/
def blockSwapPerm (l : ℕ) : Equiv.Perm (Fin (2 * l)) := (blockSwapPlace_involutive l).toPerm

/-- `Θ°(ξ, η) = Θ(η, ξ)`: the function with its two blocks exchanged. -/
def blockSwap (l : ℕ) (Θ : Finset (Fin (2 * l)) → ℂ) : Finset (Fin (2 * l)) → ℂ :=
  fun T => Θ (T.map (blockSwapPerm l).toEmbedding)

theorem blockSwapPlace_rowPlace (i : Fin l) : blockSwapPlace l (rowPlace l i) =
    colPlace l (Fin.rev i) := by
  apply Fin.ext
  rw [blockSwapPlace_val, rowPlace_val, colPlace_val, Fin.val_rev]
  have := i.isLt
  split_ifs
  omega

theorem blockSwapPlace_colPlace (i : Fin l) : blockSwapPlace l (colPlace l i) =
    rowPlace l (Fin.rev i) := by
  apply Fin.ext
  rw [blockSwapPlace_val, rowPlace_val, colPlace_val, Fin.val_rev]
  have := i.isLt
  split_ifs <;> omega

theorem blockSwapPerm_symm_apply (i : Fin (2 * l)) :
    (blockSwapPerm l).symm i = blockSwapPlace l i := rfl

theorem map_blockSwap_joinSet (α β : Finset (Fin l)) :
    (joinSet l α β).map (blockSwapPerm l).toEmbedding = joinSet l (revSet l β) (revSet l α) := by
  apply joinSet_ext <;> intro i <;> rw [Finset.mem_map_equiv, blockSwapPerm_symm_apply]
  · rw [blockSwapPlace_rowPlace, colPlace_mem_joinSet, rowPlace_mem_joinSet, mem_revSet]
  · rw [blockSwapPlace_colPlace, rowPlace_mem_joinSet, colPlace_mem_joinSet, mem_revSet]

/-- `A_{Θ°} = Rev A_Θᵀ Rev`. -/
theorem gammaMatrix_blockSwap (Θ : Finset (Fin (2 * l)) → ℂ) :
    gammaMatrix l (blockSwap l Θ) = revOp l * (gammaMatrix l Θ)ᵀ * revOp l := by
  ext α β
  rw [revOp_conj_apply, Matrix.transpose_apply, gammaMatrix_apply, gammaMatrix_apply, blockSwap,
    map_blockSwap_joinSet]

/-- The matrix of the cycle `Φ, Θ, Φ', Θ°` under the direct joining:
`A_Φ Rev A_Θ Rev A_{Φ'} Rev A_{Θ°} Rev = A_Φ Rev A_Θ Rev A_{Φ'} A_Θᵀ`. -/
theorem direct_blockSwap_eq (Φ Θ Φ' : Finset (Fin (2 * l)) → ℂ) :
    gammaMatrix l Φ * revOp l * gammaMatrix l Θ * revOp l * gammaMatrix l Φ' * revOp l *
        gammaMatrix l (blockSwap l Θ) * revOp l =
      gammaMatrix l Φ * revOp l * gammaMatrix l Θ * revOp l * gammaMatrix l Φ' *
        (gammaMatrix l Θ)ᵀ := by
  rw [gammaMatrix_blockSwap]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (revOp l) (revOp l), revOp_mul_revOp, Matrix.one_mul, Matrix.mul_one]

/-- Corollary 46.8 (iii): the matrices of the cycle `Φ, Θ, Φ', Θ°` are products of factors of
Lemma 46.7, for the plane joining (`A_Φ A_Θ A_{Φ'} A_{Θ°} = A_Φ A_Θ A_{Φ'} (Rev A_Θ Rev)ᵀ`) and for
the direct joining (`A_Φ Rev A_Θ Rev A_{Φ'} A_Θᵀ`). -/
theorem blockSwap_cycle_factors {Φ Θ Φ' : Finset (Fin (2 * l)) → ℂ}
    (hΦ : CaiFuMatchgateIdentities Φ) (hΘ : CaiFuMatchgateIdentities Θ)
    (hΦ' : CaiFuMatchgateIdentities Φ') :
    (gammaMatrix l Φ * gammaMatrix l Θ * gammaMatrix l Φ' * gammaMatrix l (blockSwap l Θ) =
        [gammaMatrix l Φ, gammaMatrix l Θ, gammaMatrix l Φ',
          (revOp l * gammaMatrix l Θ * revOp l)ᵀ].prod ∧
      ∀ M ∈ [gammaMatrix l Φ, gammaMatrix l Θ, gammaMatrix l Φ',
          (revOp l * gammaMatrix l Θ * revOp l)ᵀ], IsMatchgateFactor l M) ∧
    (gammaMatrix l Φ * revOp l * gammaMatrix l Θ * revOp l * gammaMatrix l Φ' *
        (gammaMatrix l Θ)ᵀ =
        [gammaMatrix l Φ, revOp l * gammaMatrix l Θ * revOp l, gammaMatrix l Φ',
          (gammaMatrix l Θ)ᵀ].prod ∧
      ∀ M ∈ [gammaMatrix l Φ, revOp l * gammaMatrix l Θ * revOp l, gammaMatrix l Φ',
          (gammaMatrix l Θ)ᵀ], IsMatchgateFactor l M) := by
  have hT : (revOp l * gammaMatrix l Θ * revOp l)ᵀ = revOp l * (gammaMatrix l Θ)ᵀ * revOp l := by
    ext x y
    rw [Matrix.transpose_apply, revOp_conj_apply, revOp_conj_apply, Matrix.transpose_apply]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [gammaMatrix_blockSwap, hT]
    simp only [List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]
  · intro M hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl
    · exact ⟨Φ, hΦ, Or.inl rfl⟩
    · exact ⟨Θ, hΘ, Or.inl rfl⟩
    · exact ⟨Φ', hΦ', Or.inl rfl⟩
    · exact ⟨Θ, hΘ, Or.inr (Or.inr (Or.inr rfl))⟩
  · simp only [List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]
  · intro M hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl
    · exact ⟨Φ, hΦ, Or.inl rfl⟩
    · exact ⟨Θ, hΘ, Or.inr (Or.inl rfl)⟩
    · exact ⟨Φ', hΦ', Or.inl rfl⟩
    · exact ⟨Θ, hΘ, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Corollary 46.8 (iii): both matrices of the cycle `Φ, Θ, Φ', Θ°` lie in `𝒢`. -/
theorem blockSwap_cycle_mem {Φ Θ Φ' : Finset (Fin (2 * l)) → ℂ}
    (hΦ : CaiFuMatchgateIdentities Φ) (hΘ : CaiFuMatchgateIdentities Θ)
    (hΦ' : CaiFuMatchgateIdentities Φ') :
    gammaMatrix l Φ * gammaMatrix l Θ * gammaMatrix l Φ' * gammaMatrix l (blockSwap l Θ) ∈
        matchgateClass l ∧
      gammaMatrix l Φ * revOp l * gammaMatrix l Θ * revOp l * gammaMatrix l Φ' *
        (gammaMatrix l Θ)ᵀ ∈ matchgateClass l := by
  obtain ⟨⟨e1, f1⟩, ⟨e2, f2⟩⟩ := blockSwap_cycle_factors (l := l) hΦ hΘ hΦ'
  exact ⟨e1 ▸ list_prod_mem_matchgateClass _ f1, e2 ▸ list_prod_mem_matchgateClass _ f2⟩

end SymPlGH.Paper.MatchgateCycles
