module

public import SymPlGH.Algebra.SuperStar.StarMatrixUnitsPattern

/-!
# The classes of the parity patterns of blocks

See Lemma 17.19. The class of a parity pattern of the indices of a block is
the smaller of its numbers of odd and even indices (`patternCls`). Two patterns of one class differ by a permutation
of the indices up to a global sign (`exists_perm_of_patternCls`), and a pattern carried to another by an invertible
matrix homogeneous up to a global sign has the same class (`patternCls_eq_of_homog`): an invertible matrix has a
permutation in its support (`exists_perm_of_mul_eq_one`). Two families of a finite type with the same number of
members in every class are in bijection by a class-preserving equivalence (`exists_clsEquiv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Algebra.Super
open SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra (exists_perm_pattern card_pattern_zero)
open scoped BigOperators

variable {B : ℕ}

/-- The number of odd indices of a parity pattern. -/
def oddCount (u : Fin B → ZMod 2) : ℕ := (Finset.univ.filter fun p => u p = 1).card

/-- **The class of a parity pattern**: the smaller of its numbers of odd and of even indices. -/
def patternCls (u : Fin B → ZMod 2) : ℕ := min (oddCount u) (B - oddCount u)

/-- The number of odd entries is at most `B`. -/
theorem oddCount_le (u : Fin B → ZMod 2) : oddCount u ≤ B := by
  unfold oddCount
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- Flipping all parities replaces the odd count by its complement. -/
theorem oddCount_add_one (u : Fin B → ZMod 2) : oddCount (fun p => u p + 1) = B - oddCount u := by
  have e : (Finset.univ.filter fun p => u p + 1 = 1) = Finset.univ.filter fun p => u p = 0 :=
    Finset.filter_congr fun p _ => by
      constructor
      · intro h
        simpa using h
      · intro h
        rw [h, zero_add]
  unfold oddCount
  rw [e, card_pattern_zero]

/-- **Two patterns of one class differ by a permutation up to a global sign.** -/
theorem exists_perm_of_patternCls (u v : Fin B → ZMod 2) (h : patternCls u = patternCls v) :
    ∃ (π : Equiv.Perm (Fin B)) (δ : ZMod 2), ∀ r, u (π r) = v r + δ := by
  have hu := oddCount_le u
  have hv := oddCount_le v
  unfold patternCls at h
  rcases (by omega : oddCount u = oddCount v ∨ oddCount u = B - oddCount v) with e | e
  · obtain ⟨π, hπ⟩ := exists_perm_pattern u v e
    exact ⟨π, 0, fun r => by rw [hπ, add_zero]⟩
  · obtain ⟨π, hπ⟩ := exists_perm_pattern u (fun p => v p + 1) (e.trans (oddCount_add_one v).symm)
    exact ⟨π, 1, hπ⟩

/-- **A pattern carried to another by a permutation up to a global sign has its class.** -/
theorem patternCls_eq_of_perm (u v : Fin B → ZMod 2) (π : Equiv.Perm (Fin B)) (δ : ZMod 2)
    (h : ∀ r, u (π r) = v r + δ) : patternCls u = patternCls v := by
  have hc : oddCount u = oddCount (fun r => v r + δ) := by
    unfold oddCount
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact (Fintype.card_congr (π.subtypeEquiv fun r => by rw [h r])).symm
  have hv := oddCount_le v
  unfold patternCls
  rcases zmod2_cases δ with rfl | rfl
  · simp only [add_zero] at hc
    rw [hc]
  · rw [hc, oddCount_add_one]
    omega

/-- **An invertible matrix has a permutation in its support.** -/
theorem exists_perm_of_mul_eq_one (W Wi : Matrix (Fin B) (Fin B) ℂ) (h : W * Wi = 1) :
    ∃ π : Equiv.Perm (Fin B), ∀ p, W (π p) p ≠ 0 := by
  have hdet : W.det ≠ 0 := by
    intro h0
    have e := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at e
    exact zero_ne_one e
  by_contra hc
  push Not at hc
  apply hdet
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun τ _ => ?_
  obtain ⟨p, hp⟩ := hc τ
  have h0 : ∏ i, W (τ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ p) hp
  rw [h0, smul_zero]

/-- **A pattern carried to another by an invertible matrix homogeneous up to a global sign has its class.** -/
theorem patternCls_eq_of_homog (W Wi : Matrix (Fin B) (Fin B) ℂ) (h1 : W * Wi = 1) (u v : Fin B → ZMod 2)
    (δ : ZMod 2) (hW : ∀ r p, W r p ≠ 0 → u r = v p + δ) : patternCls u = patternCls v := by
  obtain ⟨π, hπ⟩ := exists_perm_of_mul_eq_one W Wi h1
  exact patternCls_eq_of_perm u v π δ fun p => hW _ _ (hπ p)

/-- **Families with the same number of members in every class are in bijection preserving the class.** -/
theorem exists_clsEquiv {α : Type} [Fintype α] [DecidableEq α] (cls : α → ℕ) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q]
    (h : ∀ c, (Finset.univ.filter fun a => P a ∧ cls a = c).card = (Finset.univ.filter fun a => Q a ∧ cls a = c).card) :
    ∃ e : {a // P a} ≃ {a // Q a}, ∀ a, cls (e a).1 = cls a.1 := by
  have hc : ∀ c, Fintype.card {a : {a // P a} // cls a.1 = c} = Fintype.card {a : {a // Q a} // cls a.1 = c} :=
    fun c => by
      rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun a => cls a = c)),
        Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter Q (fun a => cls a = c)),
        Fintype.card_subtype, Fintype.card_subtype]
      exact h c
  exact ⟨Equiv.ofFiberEquiv (f := fun a : {a // P a} => cls a.1) (g := fun a : {a // Q a} => cls a.1)
      fun c => Fintype.equivOfCardEq (hc c),
    fun a => Equiv.ofFiberEquiv_map (f := fun a : {a // P a} => cls a.1) (g := fun a : {a // Q a} => cls a.1)
      (fun c => Fintype.equivOfCardEq (hc c)) a⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord
