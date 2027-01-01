module

public import SymPlGH.Evaluation.Odd.Record.ReaderCarried

/-!
# Diagonal readers carried through a matched passage

See Section 14.

A diagonal reader `ρ_J = E_(e J)` (the balanced action `E_J` on `W`, Lemma 13.23; the right action
`X ↦ X P_g` on a current in the basis `W P_g`, Lemma 13.23) on a letter whose passage `c_D` by the
reading code permutes the matched diagonal, `c_D(e_x ⊗ e_(e x)) = e_(e x) ⊗ e_(π x)`, has:

* fibres that are idempotents of rank one (`diagonal_rank_le_one`);
* carried fibres `∑_x B_(x'x) ρ_x = ρ_(π⁻¹ x')` (`carriedFibre_diagonal_perm`), again of rank one: the
  carried reader is the reader itself (`π = 1`, Section 15) or the left action of the atoms
  (Section 14).

So such a letter satisfies the three letter hypotheses of the two-sided count (`diagonal_lineFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix


variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The diagonal matrix unit `E_J` is an idempotent of rank one. -/
theorem diagonal_rank_le_one (E : Matrix Y Y ℂ) (J : Y) (h : ∀ x y, E x y = if x = J ∧ y = J then 1 else 0) :
    E * E = E ∧ E.rank ≤ 1 := by
  have idem : E * E = E := by
    ext x y
    simp only [Matrix.mul_apply, h]
    rw [Finset.sum_eq_single J]
    · by_cases hx : x = J <;> by_cases hy : y = J <;> simp [hx, hy]
    · intro z _ hz; simp [hz]
    · simp
  refine ⟨idem, ?_⟩
  have tr := SymPlGH.Core.matrixIdempotent_trace_eq_rank E idem
  have one : E.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, h, and_self]
    simp
  rw [one] at tr
  have : E.rank = 1 := by exact_mod_cast tr.symm
  omega

/-- **The carried reader of a diagonal reader through a passage permuting the matched diagonal**
(Section 15): `∑_x B_(x'x) ρ_x = ρ_(π⁻¹ x')`. -/
theorem carriedFibre_diagonal_perm (e : X ≃ Y) (π : X ≃ X) (cD : Matrix (Y × X) (X × Y) ℂ)
    (matched : ∀ x, cD *ᵥ (Pi.single (x, e x) 1 : X × Y → ℂ) = Pi.single (e x, π x) 1)
    (ρ : X → Matrix Y Y ℂ) (hρ : ∀ J x y, ρ J x y = if x = e J ∧ y = e J then 1 else 0) (J : X) :
    carriedFibre cD ρ J = ρ (π.symm J) := by
  have col : ∀ y' x' x, cD (y', x') (x, e x) = if y' = e x ∧ x' = π x then 1 else 0 := by
    intro y' x' x
    have := congrFun (matched x) (y', x')
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq] at this
    exact this
  ext y' y
  simp only [carriedFibre, codeBlock, Matrix.sum_apply, Matrix.mul_apply, of_apply, hρ]
  have inner : ∀ x, ∑ z, cD (y', J) (x, z) * (if z = e x ∧ y = e x then 1 else 0) =
      if y = e x then cD (y', J) (x, e x) else 0 := by
    intro x
    rw [Finset.sum_eq_single (e x)]
    · by_cases hy : y = e x <;> simp [hy]
    · intro z _ hz; simp [hz]
    · simp
  simp only [inner]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp only [Equiv.apply_symm_apply, ite_true]
    have c := col y' J (e.symm y)
    rw [Equiv.apply_symm_apply] at c
    rw [c]
    have key : (y' = y ∧ J = π (e.symm y)) ↔ (y' = e (π.symm J) ∧ y = e (π.symm J)) := by
      constructor
      · rintro ⟨rfl, rfl⟩
        simp
      · rintro ⟨h1, h2⟩
        refine ⟨h1.trans h2.symm, ?_⟩
        rw [h2]
        simp
    exact if_congr key rfl rfl
  · intro x _ hx
    have : ¬ y = e x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · simp

/-- **The three letter facts of a diagonal reader through a passage permuting the matched
diagonal**: idempotent fibres of rank one, carried fibres idempotent of rank one. -/
theorem diagonal_lineFacts (e : X ≃ Y) (π : X ≃ X) (cD : Matrix (Y × X) (X × Y) ℂ)
    (matched : ∀ x, cD *ᵥ (Pi.single (x, e x) 1 : X × Y → ℂ) = Pi.single (e x, π x) 1)
    (ρ : X → Matrix Y Y ℂ) (hρ : ∀ J x y, ρ J x y = if x = e J ∧ y = e J then 1 else 0) :
    (∀ x, (ρ x).rank ≤ 1) ∧ (∀ x, carriedFibre cD ρ x * carriedFibre cD ρ x = carriedFibre cD ρ x) ∧
      ∀ x, (carriedFibre cD ρ x).rank ≤ 1 := by
  refine ⟨fun x => (diagonal_rank_le_one (ρ x) (e x) (hρ x)).2, fun x => ?_, fun x => ?_⟩
  · rw [carriedFibre_diagonal_perm e π cD matched ρ hρ]
    exact (diagonal_rank_le_one _ (e (π.symm x)) (hρ _)).1
  · rw [carriedFibre_diagonal_perm e π cD matched ρ hρ]
    exact (diagonal_rank_le_one _ (e (π.symm x)) (hρ _)).2

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
