module

public import SymPlGH.Problem.TwoSorted.TwoSortedStripTerminalMarks
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductTables

/-!
# Boundary mark products from a common root order

At a fixed boundary there are finitely many terminal multipliers.
Their values lie among zero and the roots of the common order.
The multiplier acts linearly on the unmarked boundary tensor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

private theorem terminalMarkProduct_rootOrZero
    (period : ℕ)
    (left : ∀ m x, P.leftFields.get m x = 0 ∨ P.leftFields.get m x ^ period = 1)
    (right : ∀ m y, P.rightFields.get m y = 0 ∨ P.rightFields.get m y ^ period = 1)
    (G : ResidueBoundaryGadget R word) (colour : Fin n → Fin l ⊕ Fin r) :
    G.terminalMarkProduct colour = 0 ∨ (G.terminalMarkProduct colour)^period = 1 := by
  let mark (i : Fin n) : P.field.K := match G.ports i,colour i with
    | .inl v,.inl x => gradedProductTable P.leftFields (G.input.leftMarks v) x
    | .inr v,.inr y => gradedProductTable P.rightFields (G.input.rightMarks v) y
    | _,_ => 1
  have roots (i : Fin n) : mark i = 0 ∨ (mark i)^period = 1 := by
    cases atPort : G.ports i with
    | inl v =>
      cases atColour : colour i with
      | inl x =>
        simpa only [mark,atPort,atColour] using
          gradedProductTable_rootOrZero P.leftFields period left (G.input.leftMarks v) x
      | inr _ => simp [mark,atPort,atColour]
    | inr v =>
      cases atColour : colour i with
      | inl _ => simp [mark,atPort,atColour]
      | inr y =>
        simpa only [mark,atPort,atColour] using
          gradedProductTable_rootOrZero P.rightFields period right (G.input.rightMarks v) y
  change (∏ i, mark i) = 0 ∨ (∏ i, mark i)^period = 1
  by_cases zero : ∃ i, mark i = 0
  · obtain ⟨i,vanished⟩ := zero
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) vanished)
  · right
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => (roots i).resolve_left (fun h => zero ⟨i,h⟩)

/-- Unmarked finite raw type supplies finiteness of the
marked rays at a fixed boundary. The root-or-zero terminal
products are used only as arithmetic multipliers. -/
theorem finite_rays_of_unmarked_of_rootOrder (period : ℕ) (positive : 0 < period)
    (left : ∀ m x, P.leftFields.get m x = 0 ∨ P.leftFields.get m x ^ period = 1)
    (right : ∀ m y, P.rightFields.get m y = 0 ∨ P.rightFields.get m y ^ period = 1)
    (finite : (unmarkedRays R word).Finite) : (rays R word).Finite := by
  let Word := Fin n → Fin l ⊕ Fin r
  let multipliers : Set (Word → P.field.K) := {m | ∀ x, m x = 0 ∨ m x ^ period = 1}
  let _ : Finite multipliers := (rootOrZeroTables_finite period positive : multipliers.Finite).to_subtype
  let maps (m : multipliers) : (Word → P.field.K) →ₗ[P.field.K] (Word → P.field.K) := {
    toFun := fun f x => m.val x * f x
    map_add' := fun f g => by funext x; simp [mul_add]
    map_smul' := fun a f => by funext x; simp [smul_eq_mul,mul_left_comm] }
  let marked : Set (Word → P.field.K) := {f | ∃ G : ResidueBoundaryGadget R word, G.tensor ≠ 0 ∧ G.tensor = f}
  have readRays : rays R word = projectiveRay P.field.K '' marked := by
    ext ray
    exact ⟨fun ⟨G,live,reads⟩ => ⟨G.tensor,⟨G,live,rfl⟩,reads⟩,
      fun ⟨_,⟨G,live,rfl⟩,reads⟩ => ⟨G,live,reads⟩⟩
  rw [readRays]
  apply finite_projectiveRay_of_linear_cover (unmarkedNonzeroTensors R word) marked maps finite
  rintro _ ⟨G,live,rfl⟩
  let weight : multipliers := ⟨G.terminalMarkProduct,terminalMarkProduct_rootOrZero period left right G⟩
  have read : G.tensor = maps weight G.stripTerminalMarks.tensor :=
    funext G.tensor_eq_terminalMarkProduct_mul
  have nonzero : G.stripTerminalMarks.tensor ≠ 0 := by
    intro zero
    apply live
    rw [read,zero,map_zero]
  exact ⟨weight,G.stripTerminalMarks.tensor,
    ⟨G.stripTerminalMarks,G.stripTerminalMarks_unmarked,nonzero,rfl⟩,
    congrArg (projectiveRay P.field.K) read⟩

end SymPlGH.TwoSorted.ResidueBoundaryGadget
