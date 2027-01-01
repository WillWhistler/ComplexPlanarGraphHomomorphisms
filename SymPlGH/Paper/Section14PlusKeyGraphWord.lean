module

public import SymPlGH.Paper.Section14PlusKeyGraphMul

/-! # Free words on four simultaneous slot actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

private theorem closed_under_inverse {G : Type} [Group G] [Finite G] (p : G → Prop)
    (ho : p 1) (hm : ∀ x y, p x → p y → p (x * y)) (x : G) (hx : p x) : p x⁻¹ := by
  have hp : ∀ n : ℕ, p (x ^ n) := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using ho
    | succ n ih => rw [pow_succ]; exact hm _ _ ih hx
  have h : x ^ (orderOf x - 1) = x⁻¹ := by
    apply mul_right_cancel (b := x)
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one, inv_mul_cancel]
  exact h ▸ hp _

variable {L : ExactFieldPresentation} {RT : RecordDatum L}
  {op : Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth}

local notation "Ρ" => Equiv.Perm (Σ s, Fin (RT.slots s))

/- Four permutations with a common action on sorts and preserving the graph in each sort.
The common action condition lets a product use the graph law at the intermediate sort. -/
variable (RT op) in
private def alignedGraph
    (p : Ρ × Ρ × Ρ × Ρ) : Prop :=
  SlotWord4 RT op p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ ∃ π : Equiv.Perm RT.sorts,
    (∀ x, (p.1 x).1 = π x.1) ∧ (∀ x, (p.2.1 x).1 = π x.1) ∧
    (∀ x, (p.2.2.1 x).1 = π x.1) ∧ (∀ x, (p.2.2.2 x).1 = π x.1)

private theorem aligned_one : alignedGraph RT op 1 :=
  ⟨SlotWord4.one RT op, 1, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem aligned_mul (x y : Ρ × Ρ × Ρ × Ρ) (hx : alignedGraph RT op x)
    (hy : alignedGraph RT op y) : alignedGraph RT op (x * y) := by
  rcases hx with ⟨hg, σ, hg₁, hg₂, hg₃, hg'⟩
  rcases hy with ⟨hf, π, hf₁, hf₂, hf₃, hf'⟩
  refine ⟨hg.mul hf π hf₁ hf₂ hf₃ hf', σ * π, ?_, ?_, ?_, ?_⟩
  · exact fun i => (hg₁ (y.1 i)).trans (congrArg σ (hf₁ i))
  · exact fun i => (hg₂ (y.2.1 i)).trans (congrArg σ (hf₂ i))
  · exact fun i => (hg₃ (y.2.2.1 i)).trans (congrArg σ (hf₃ i))
  · exact fun i => (hg' (y.2.2.2 i)).trans (congrArg σ (hf' i))

/-- The same free word in all four assignments preserves the graph, including inverse letters. -/
theorem SlotWord4.word {g₁ g₂ g₃ g : ℕ → Ρ}
    (h : ∀ j, SlotWord4 RT op (g₁ j) (g₂ j) (g₃ j) (g j))
    (hs : ∀ j, ∃ π : Equiv.Perm RT.sorts,
      (∀ x, (g₁ j x).1 = π x.1) ∧ (∀ x, (g₂ j x).1 = π x.1) ∧
      (∀ x, (g₃ j x).1 = π x.1) ∧ (∀ x, (g j x).1 = π x.1))
    (W : FreeGroup ℕ) :
    SlotWord4 RT op (FreeGroup.lift g₁ W) (FreeGroup.lift g₂ W) (FreeGroup.lift g₃ W) (FreeGroup.lift g W) := by
  classical
  suffices hh : alignedGraph RT op
      (FreeGroup.lift g₁ W, FreeGroup.lift g₂ W, FreeGroup.lift g₃ W, FreeGroup.lift g W) from hh.1
  induction W using FreeGroup.induction_on with
  | one =>
    simp only [map_one]
    exact aligned_one
  | of j =>
    simp only [FreeGroup.lift_apply_of]
    exact ⟨h j, hs j⟩
  | inv_of j ih =>
    simp only [map_inv]
    exact closed_under_inverse (alignedGraph RT op) aligned_one aligned_mul _ ih
  | mul u v hu hv =>
    simp only [map_mul]
    exact aligned_mul _ _ hu hv

end SymPlGH.Paper.Section14Record
