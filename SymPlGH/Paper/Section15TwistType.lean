module

public import SymPlGH.Paper.TypesTwistParity
public import SymPlGH.Paper.RealHadamard.Defs

@[expose] public section

attribute [local simp] Function.swap

/-!
# The twist of order sixteen: finite type, and not a character table

Theorem 15.4 of the paper: the bipartite twinned Hadamard matrix `T₁₆` (the twist of
order sixteen) has finite type, and it is not the character table of a group.

A square matrix with entries `±1` is the character table of a group `Γ` when its
columns are indexed by the elements of `Γ`, its rows by the homomorphisms
`Γ → ℂˣ`, and each entry is the value of the row's character at the column's
element. All characters of such a table have degree one, so they are exactly the
homomorphisms to `ℂˣ`; no commutativity of `Γ` is assumed. We prove the stronger
statement that the twist is not a character table even after a change of sign of
any rows and any columns: a table of this kind satisfies the group condition of
Goldberg, Grohe, Jerrum and Thurley (the entrywise product of two rows is a row or
the negative of one, up to the common factor of a third row), and the twist fails it.
-/

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ}

/-- `H` is the character table of a group `Γ` after a change of sign of some rows
and some columns: columns are the elements of `Γ` (through `σ`), rows are all the
homomorphisms `Γ → ℂˣ` (through `χ`), and `H i c = ε i · δ c · χ i (σ c)` with signs
`ε`, `δ`. -/
def IsCharacterTableUpToSigns (H : Matrix (Fin q) (Fin q) ℤ) : Prop :=
  ∃ (Γ : Type) (_ : Group Γ) (σ : Fin q ≃ Γ) (χ : Fin q ≃ (Γ →* ℂˣ)) (ε δ : Fin q → ℤˣ),
    ∀ i c, ((H i c : ℤ) : ℂ) = (((ε i * δ c : ℤˣ) : ℤ) : ℂ) * (χ i (σ c) : ℂ)

/-- `H` is the character table of a group `Γ`: columns are the elements of `Γ`
(through `σ`), rows are all the homomorphisms `Γ → ℂˣ` (through `χ`), and
`H i c = χ i (σ c)`. -/
def IsCharacterTable (H : Matrix (Fin q) (Fin q) ℤ) : Prop :=
  ∃ (Γ : Type) (_ : Group Γ) (σ : Fin q ≃ Γ) (χ : Fin q ≃ (Γ →* ℂˣ)),
    ∀ i c, ((H i c : ℤ) : ℂ) = (χ i (σ c) : ℂ)

theorem IsCharacterTable.upToSigns {H : Matrix (Fin q) (Fin q) ℤ} (h : IsCharacterTable H) :
    IsCharacterTableUpToSigns H := by
  obtain ⟨Γ, _, σ, χ, hH⟩ := h
  exact ⟨Γ, inferInstance, σ, χ, fun _ => 1, fun _ => 1, fun i c => by simp [hH i c]⟩

private theorem units_int_cast_mul_self (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- In a character table up to signs, the entrywise product of any two rows lies in
`G(H, l)` for every row `l`. -/
theorem rowProduct_mem_rowProducts_of_characterTable {H : Matrix (Fin q) (Fin q) ℤ}
    (h : IsCharacterTableUpToSigns H) (a b l : Fin q) :
    (fun c => H a c * H b c) ∈ rowProducts H l := by
  obtain ⟨Γ, _, σ, χ, ε, δ, hH⟩ := h
  let i := χ.symm (χ a * χ b * (χ l)⁻¹)
  have hχ : χ i = χ a * χ b * (χ l)⁻¹ := χ.apply_symm_apply _
  let s : ℤˣ := ε i * ε l * ε a * ε b
  have key : ∀ c, H a c * H b c = (s : ℤ) * (H i c * H l c) := by
    intro c
    apply Int.cast_injective (α := ℂ)
    simp only [s, Units.val_mul]
    push_cast
    rw [hH a c, hH b c, hH i c, hH l c, hχ]
    have hl : ((χ l)⁻¹ (σ c) : ℂ) * (χ l (σ c) : ℂ) = 1 := by
      rw [← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel, Units.val_one]
    simp only [MonoidHom.mul_apply, Units.val_mul, Units.val_mul, Int.cast_mul]
    have e1 := units_int_cast_mul_self (ε i)
    have e2 := units_int_cast_mul_self (ε l)
    linear_combination
      (-(↑↑(ε a) * ↑↑(ε b) * ↑↑(δ c) * ↑↑(δ c) * ↑(χ a (σ c)) * ↑(χ b (σ c)))) * e1
      + (-(↑↑(ε a) * ↑↑(ε b) * ↑↑(δ c) * ↑↑(δ c) * ↑(χ a (σ c)) * ↑(χ b (σ c)) *
          (↑↑(ε i) * ↑↑(ε i)))) * e2
      + (-(↑↑(ε a) * ↑↑(ε b) * ↑↑(δ c) * ↑↑(δ c) * ↑(χ a (σ c)) * ↑(χ b (σ c)) *
          (↑↑(ε i) * ↑↑(ε i) * ↑↑(ε l) * ↑↑(ε l)))) * hl
  refine ⟨i, ?_⟩
  rcases Int.units_eq_one_or s with hs | hs
  · left; funext c; rw [key c, hs]; simp
  · right; funext c; rw [key c, hs]; simp

/-- A character table up to signs satisfies the group condition. -/
theorem groupCondition_of_characterTable {H : Matrix (Fin q) (Fin q) ℤ}
    (h : IsCharacterTableUpToSigns H) (hT : IsCharacterTableUpToSigns H.transpose) :
    GroupCondition H := by
  have sub : ∀ (M : Matrix (Fin q) (Fin q) ℤ), IsCharacterTableUpToSigns M →
      ∀ l l', rowProducts M l ⊆ rowProducts M l' := by
    rintro M hM l l' v ⟨i, hv | hv⟩
    · rw [hv]; exact rowProduct_mem_rowProducts_of_characterTable hM i l l'
    · obtain ⟨j, hj | hj⟩ := rowProduct_mem_rowProducts_of_characterTable hM i l l'
      · exact ⟨j, Or.inr (by rw [hv]; funext c; simp only [congrFun hj c])⟩
      · exact ⟨j, Or.inl (by rw [hv]; funext c; simp only [congrFun hj c, neg_neg])⟩
  exact ⟨fun l l' => (sub H h l l').antisymm (sub H h l' l),
    fun l l' => (sub _ hT l l').antisymm (sub _ hT l' l)⟩

/-- **The twist is not a character table**, even after a change of sign of any rows
and any columns. -/
theorem not_isCharacterTableUpToSigns_twist16 : ¬ IsCharacterTableUpToSigns twist16 := by
  intro h
  exact twist16_rowProduct_not_mem.2
    (rowProduct_mem_rowProducts_of_characterTable h _ _ _)

/-- **The twist is not the character table of a group.** -/
theorem not_isCharacterTable_twist16 : ¬ IsCharacterTable twist16 :=
  fun h => not_isCharacterTableUpToSigns_twist16 h.upToSigns

end SymPlGH.Paper.RealHadamard

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Paper.RealHadamard SymPlGH.Paper.Example

/-- **Theorem 15.4.** The bipartite twinned Hadamard matrix `T₁₆` has finite type
(over every field of characteristic zero), and it is not the character table of a
group, even after a change of sign of any rows and any columns. -/
theorem twist16_finiteType_and_not_characterTable {K : Type} [Field K] [CharZero K] :
    FiniteTypeBlock (twist16.map (Int.cast : ℤ → K)) ∧ ¬ IsCharacterTableUpToSigns twist16 :=
  ⟨finiteTypeBlock_twist16, not_isCharacterTableUpToSigns_twist16⟩

end SymPlGH.Paper
