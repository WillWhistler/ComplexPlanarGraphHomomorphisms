module

public import SymPlGH.Paper.Section46MatchgateCyclesStep2Closure
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePivotPfaffian

/-!
# Lemma 46.7, step 2: the matchgate identities as a commutation relation

A function `Γ` of `2l` bits satisfies the matchgate identities (27.mgi) if and only if `A_Γ` has a
parity and `A_Γ ⊗ A_Γ` commutes with `Λ_l` (`matchgateIdentities_iff_mem_matchgateClass`).

At the sets `T = (α, rev β)`, `T' = (α', rev β')` the left side of (27.mgi) is
`rowExpr A_Γ α α' β β' - σ(α ∆ α') σ(β ∆ β') colExpr A_Γ α α' β β'`
(`matchgateExpr_joinSet`): the places of `α ∆ α'` give the row expression, and a place of
`β ∆ β'` is preceded by all of `α ∆ α'` and by the later elements of `β ∆ β'`. A solution of
(27.mgi) has a parity (27.recurrence), and for a matrix with a parity the sign in front of
the column expression is `1` on its support. Every matrix is `A_Γ` for exactly one `Γ`
(`gammaMatrix_matrixFunction`, `matrixFunction_gammaMatrix`), so `𝒢` is the set of the `A_Γ`
with `Γ` satisfying (27.mgi) (`exists_of_mem_matchgateClass`).
-/

@[expose] public section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset SymPlGH.Bridge
open scoped Kronecker symmDiff

variable {l : ℕ}

/-! ## Places of the bits -/

theorem rowPlace_val (j : Fin l) : (rowPlace l j : ℕ) = j := rfl

theorem colPlace_val (j : Fin l) : (colPlace l j : ℕ) = 2 * l - 1 - j := rfl

theorem rowPlace_ne_colPlace (i j : Fin l) : rowPlace l i ≠ colPlace l j := by
  intro h
  have := congrArg Fin.val h
  rw [rowPlace_val, colPlace_val] at this
  omega

theorem place_cases (p : Fin (2 * l)) : (∃ i, p = rowPlace l i) ∨ (∃ i, p = colPlace l i) := by
  by_cases h : (p : ℕ) < l
  · exact Or.inl ⟨⟨p, h⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨2 * l - 1 - p, by omega⟩, Fin.ext ?_⟩
    rw [colPlace_val]
    simp only
    omega

theorem rowPlace_mem_joinSet (α β : Finset (Fin l)) (i : Fin l) :
    rowPlace l i ∈ joinSet l α β ↔ i ∈ α := by
  simp only [joinSet, mem_union, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨k, hk, he⟩ | ⟨k, _, he⟩)
    · rwa [← rowPlace_injective l he]
    · exact absurd he.symm (rowPlace_ne_colPlace i k)
  · intro h
    exact Or.inl ⟨i, h, rfl⟩

theorem colPlace_mem_joinSet (α β : Finset (Fin l)) (i : Fin l) :
    colPlace l i ∈ joinSet l α β ↔ i ∈ β := by
  simp only [joinSet, mem_union, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨k, _, he⟩ | ⟨k, hk, he⟩)
    · exact absurd he (rowPlace_ne_colPlace k i)
    · rwa [← colPlace_injective l he]
  · intro h
    exact Or.inr ⟨i, h, rfl⟩

theorem joinSet_ext {S T : Finset (Fin (2 * l))}
    (hrow : ∀ i, rowPlace l i ∈ S ↔ rowPlace l i ∈ T)
    (hcol : ∀ i, colPlace l i ∈ S ↔ colPlace l i ∈ T) : S = T := by
  ext p
  rcases place_cases p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hrow i
  · exact hcol i

theorem joinSet_symmDiff (α β α' β' : Finset (Fin l)) :
    joinSet l α β ∆ joinSet l α' β' = joinSet l (α ∆ α') (β ∆ β') := by
  apply joinSet_ext <;> intro i <;>
    simp only [mem_symmDiff, rowPlace_mem_joinSet, colPlace_mem_joinSet]

theorem joinSet_symmDiff_rowPlace (α β : Finset (Fin l)) (j : Fin l) :
    joinSet l α β ∆ {rowPlace l j} = joinSet l (α ∆ {j}) β := by
  apply joinSet_ext <;> intro i <;>
    simp only [mem_symmDiff, rowPlace_mem_joinSet, colPlace_mem_joinSet, mem_singleton,
      (rowPlace_injective l).eq_iff, (rowPlace_ne_colPlace j i).symm, false_and,
      or_false, not_false_eq_true, and_true]

theorem joinSet_symmDiff_colPlace (α β : Finset (Fin l)) (j : Fin l) :
    joinSet l α β ∆ {colPlace l j} = joinSet l α (β ∆ {j}) := by
  apply joinSet_ext <;> intro i <;>
    simp only [mem_symmDiff, rowPlace_mem_joinSet, colPlace_mem_joinSet, mem_singleton,
      (colPlace_injective l).eq_iff, rowPlace_ne_colPlace i j, false_and,
      or_false, not_false_eq_true, and_true]

theorem card_joinSet (α β : Finset (Fin l)) : (joinSet l α β).card = α.card + β.card := by
  rw [joinSet, card_union_of_disjoint, card_map, card_map]
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [mem_map, Function.Embedding.coeFn_mk] at hp hq
  obtain ⟨i, _, rfl⟩ := hp
  obtain ⟨k, _, hk⟩ := hq
  exact rowPlace_ne_colPlace i k hk.symm

theorem setSign_joinSet (α β : Finset (Fin l)) :
    setSign (joinSet l α β) = setSign α * setSign β := by
  rw [setSign, card_joinSet, pow_add]
  rfl

/-- The row bits of a set of `2l` bits. -/
def rowPart (l : ℕ) (T : Finset (Fin (2 * l))) : Finset (Fin l) :=
  univ.filter fun j => rowPlace l j ∈ T

/-- The column bits of a set of `2l` bits. -/
def colPart (l : ℕ) (T : Finset (Fin (2 * l))) : Finset (Fin l) :=
  univ.filter fun j => colPlace l j ∈ T

theorem joinSet_rowPart_colPart (T : Finset (Fin (2 * l))) :
    joinSet l (rowPart l T) (colPart l T) = T := by
  apply joinSet_ext <;> intro i <;>
    simp [rowPlace_mem_joinSet, colPlace_mem_joinSet, rowPart, colPart]

theorem rowPart_joinSet (α β : Finset (Fin l)) : rowPart l (joinSet l α β) = α := by
  ext i
  simp [rowPart, rowPlace_mem_joinSet]

theorem colPart_joinSet (α β : Finset (Fin l)) : colPart l (joinSet l α β) = β := by
  ext i
  simp [colPart, colPlace_mem_joinSet]

/-- The function of `2l` bits read off a matrix: `Γ(α, rev β) = A(α, β)`. -/
def matrixFunction (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) :
    Finset (Fin (2 * l)) → ℂ :=
  fun T => A (rowPart l T) (colPart l T)

theorem gammaMatrix_matrixFunction (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) :
    gammaMatrix l (matrixFunction A) = A := by
  ext α β
  rw [gammaMatrix_apply, matrixFunction, rowPart_joinSet, colPart_joinSet]

theorem matrixFunction_gammaMatrix (Γ : Finset (Fin (2 * l)) → ℂ) :
    matrixFunction (gammaMatrix l Γ) = Γ := by
  funext T
  rw [matrixFunction, gammaMatrix_apply, joinSet_rowPart_colPart]

theorem gammaMatrix_injective : Function.Injective (gammaMatrix l) := by
  intro Γ Γ' h
  rw [← matrixFunction_gammaMatrix Γ, h, matrixFunction_gammaMatrix]

/-! ## The signs of (27.mgi) at a joined set -/

theorem filter_joinSet_lt_rowPlace (D E : Finset (Fin l)) (j : Fin l) :
    (joinSet l D E).filter (· < rowPlace l j) = joinSet l (D.filter (· < j)) ∅ := by
  have hr : ∀ i, rowPlace l i < rowPlace l j ↔ i < j := fun i => by
    rw [Fin.lt_def, Fin.lt_def, rowPlace_val, rowPlace_val]
  have hc : ∀ i, ¬ colPlace l i < rowPlace l j := fun i => by
    rw [Fin.lt_def, rowPlace_val, colPlace_val]; omega
  apply joinSet_ext <;> intro i
  · simp only [mem_filter, rowPlace_mem_joinSet, hr]
  · simp only [mem_filter, colPlace_mem_joinSet, hc, and_false, Finset.notMem_empty]

theorem filter_joinSet_lt_colPlace (D E : Finset (Fin l)) (j : Fin l) :
    (joinSet l D E).filter (· < colPlace l j) = joinSet l D (E.filter (j < ·)) := by
  have hr : ∀ i, rowPlace l i < colPlace l j := fun i => by
    rw [Fin.lt_def, rowPlace_val, colPlace_val]; omega
  have hc : ∀ i, colPlace l i < colPlace l j ↔ j < i := fun i => by
    rw [Fin.lt_def, Fin.lt_def, colPlace_val, colPlace_val]; omega
  apply joinSet_ext <;> intro i
  · simp only [mem_filter, rowPlace_mem_joinSet, hr, and_true]
  · simp only [mem_filter, colPlace_mem_joinSet, hc]

theorem jwSign_joinSet_rowPlace (D E : Finset (Fin l)) (j : Fin l) :
    jwSign (joinSet l D E) (rowPlace l j) = jwSign D j := by
  rw [jwSign, filter_joinSet_lt_rowPlace, card_joinSet, card_empty, add_zero]
  rfl

theorem jwSign_joinSet_colPlace (D E : Finset (Fin l)) {j : Fin l} (hj : j ∈ E) :
    jwSign (joinSet l D E) (colPlace l j) = -(setSign D * setSign E * jwSign E j) := by
  rw [jwSign, filter_joinSet_lt_colPlace, card_joinSet, pow_add,
    neg_one_pow_card_filter_gt E hj]
  change setSign D * _ = _
  ring

/-- The left side of (27.mgi) at a pair of sets, with the sign of the tree's
`CaiFuMatchgateIdentities`. -/
def matchgateExpr {n : ℕ} (Γ : Finset (Fin n) → ℂ) (T T' : Finset (Fin n)) : ℂ :=
  ∑ p ∈ T ∆ T', (-1 : ℂ) ^ ((T ∆ T').filter (· < p)).card * Γ (T ∆ {p}) * Γ (T' ∆ {p})

theorem caiFuMatchgateIdentities_iff {n : ℕ} (Γ : Finset (Fin n) → ℂ) :
    CaiFuMatchgateIdentities Γ ↔ ∀ T T', matchgateExpr Γ T T' = 0 := Iff.rfl

theorem matchgateExpr_joinSet (Γ : Finset (Fin (2 * l)) → ℂ) (α α' β β' : Finset (Fin l)) :
    matchgateExpr Γ (joinSet l α β) (joinSet l α' β') =
      rowExpr (gammaMatrix l Γ) α α' β β' -
        setSign (α ∆ α') * setSign (β ∆ β') * colExpr (gammaMatrix l Γ) α α' β β' := by
  rw [matchgateExpr, joinSet_symmDiff]
  set D := α ∆ α'
  set E := β ∆ β'
  have hdisj : Disjoint (D.map ⟨rowPlace l, rowPlace_injective l⟩)
      (E.map ⟨colPlace l, colPlace_injective l⟩) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [mem_map, Function.Embedding.coeFn_mk] at hp hq
    obtain ⟨i, _, rfl⟩ := hp
    obtain ⟨k, _, hk⟩ := hq
    exact rowPlace_ne_colPlace i k hk.symm
  conv_lhs => rw [show joinSet l D E = D.map ⟨rowPlace l, rowPlace_injective l⟩ ∪
    E.map ⟨colPlace l, colPlace_injective l⟩ from rfl]
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, sub_eq_add_neg, rowExpr, colExpr,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    change jwSign (joinSet l D E) (rowPlace l j) * Γ (joinSet l α β ∆ {rowPlace l j}) *
      Γ (joinSet l α' β' ∆ {rowPlace l j}) = _
    rw [jwSign_joinSet_rowPlace, joinSet_symmDiff_rowPlace, joinSet_symmDiff_rowPlace,
      gammaMatrix_apply, gammaMatrix_apply]
  · refine Finset.sum_congr rfl fun j hj => ?_
    change jwSign (joinSet l D E) (colPlace l j) * Γ (joinSet l α β ∆ {colPlace l j}) *
      Γ (joinSet l α' β' ∆ {colPlace l j}) = _
    rw [jwSign_joinSet_colPlace D E hj, joinSet_symmDiff_colPlace, joinSet_symmDiff_colPlace,
      gammaMatrix_apply, gammaMatrix_apply]
    ring

/-- (27.mgi) for `Γ`, entrywise in `A_Γ`. -/
theorem matchgateIdentities_iff_entries (Γ : Finset (Fin (2 * l)) → ℂ) :
    CaiFuMatchgateIdentities Γ ↔ ∀ α α' β β',
      rowExpr (gammaMatrix l Γ) α α' β β' =
        setSign (α ∆ α') * setSign (β ∆ β') * colExpr (gammaMatrix l Γ) α α' β β' := by
  rw [caiFuMatchgateIdentities_iff]
  constructor
  · intro h α α' β β'
    rw [← sub_eq_zero, ← matchgateExpr_joinSet]
    exact h _ _
  · intro h T T'
    rw [← joinSet_rowPart_colPart T, ← joinSet_rowPart_colPart T', matchgateExpr_joinSet,
      h, sub_self]

/-! ## Parity -/

/-- A solution of (27.mgi) gives a matrix with a parity. -/
theorem hasParity_of_matchgateIdentities {Γ : Finset (Fin (2 * l)) → ℂ}
    (hΓ : CaiFuMatchgateIdentities Γ) : HasParity (gammaMatrix l Γ) := by
  rw [hasParity_iff]
  by_cases h0 : ∃ U, Γ U ≠ 0
  · obtain ⟨U, hU⟩ := h0
    refine ⟨setSign U, setSign_mul_self U, fun x y => ?_⟩
    rw [gammaMatrix_apply, ← setSign_joinSet]
    by_cases hx : Γ (joinSet l x y) = 0
    · rw [hx, mul_zero, mul_zero]
    · congr 1
      have heven : Even (joinSet l x y ∆ U).card := by
        by_contra hodd
        exact hx (caiFuMatchgateIdentities_zero_of_odd_from_pivot Γ hΓ U _ hU
          (Nat.not_even_iff_odd.1 hodd))
      have hs := setSign_symmDiff (joinSet l x y) U
      rw [setSign, heven.neg_one_pow] at hs
      linear_combination (-setSign U) * hs - setSign (joinSet l x y) * setSign_mul_self U
  · push Not at h0
    refine ⟨1, one_mul 1, fun x y => ?_⟩
    rw [gammaMatrix_apply, h0, mul_zero, mul_zero]

/-! ## Step 2 -/

/-- **Lemma 46.7, step 2.** A function `Γ` of `2l` bits satisfies the matchgate
identities (27.mgi) if and only if `A_Γ` has a parity and `A_Γ ⊗ A_Γ` commutes with `Λ_l`. -/
theorem matchgateIdentities_iff_mem_matchgateClass (Γ : Finset (Fin (2 * l)) → ℂ) :
    CaiFuMatchgateIdentities Γ ↔ gammaMatrix l Γ ∈ matchgateClass l := by
  constructor
  · intro hΓ
    have hp := hasParity_of_matchgateIdentities hΓ
    refine ⟨hp, (commute_iff_entries _).2 fun α α' β β' => ?_⟩
    rw [(matchgateIdentities_iff_entries Γ).1 hΓ, colExpr_sign hp]
  · rintro ⟨hp, hc⟩
    refine (matchgateIdentities_iff_entries Γ).2 fun α α' β β' => ?_
    rw [(commute_iff_entries _).1 hc, colExpr_sign hp]

/-- Every element of `𝒢` is `A_Γ` for a solution `Γ` of (27.mgi). -/
theorem exists_of_mem_matchgateClass {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hA : A ∈ matchgateClass l) :
    ∃ Γ : Finset (Fin (2 * l)) → ℂ, CaiFuMatchgateIdentities Γ ∧ gammaMatrix l Γ = A :=
  ⟨matrixFunction A, (matchgateIdentities_iff_mem_matchgateClass _).2
    ((gammaMatrix_matrixFunction A).symm ▸ hA), gammaMatrix_matrixFunction A⟩

/-- The matrices of the lemma lie in `𝒢`: `A_V A_E` and `A_V Rev A_E Rev`. -/
theorem gammaMatrix_mul_mem {E V : Finset (Fin (2 * l)) → ℂ} (hE : CaiFuMatchgateIdentities E)
    (hV : CaiFuMatchgateIdentities V) :
    gammaMatrix l V * gammaMatrix l E ∈ matchgateClass l ∧
      gammaMatrix l V * revOp l * gammaMatrix l E * revOp l ∈ matchgateClass l := by
  have hE' := (matchgateIdentities_iff_mem_matchgateClass E).1 hE
  have hV' := (matchgateIdentities_iff_mem_matchgateClass V).1 hV
  refine ⟨matchgateClass_mul_mem hV' hE', ?_⟩
  have h := matchgateClass_mul_mem hV' (matchgateClass_revOp_conj_mem hE')
  simpa only [Matrix.mul_assoc] using h

end SymPlGH.Paper.MatchgateCycles
