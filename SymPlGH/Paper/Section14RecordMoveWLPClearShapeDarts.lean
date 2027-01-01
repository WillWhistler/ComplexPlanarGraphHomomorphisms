module

public import SymPlGH.Paper.Section14RecordMoveWLPClearShape

/-!
# The darts at an unshaded doubled leaf (proof of Lemma 14.11)

On a dart code read from a map (`DartCode.FromMap`) the rotation is a permutation of the darts, so every dart is the
rotation of exactly one dart and `Linv` inverts it (`FromMap.L_Linv`, `FromMap.Linv_L`). The darts of a vertex are an
orbit of the rotation (`DartCode.sameVertex`); a vertex of degree two at `d` holds only `d` and `L d`
(`FromMap.sameVertex_leaf`). At a doubled leaf at `d` with a hub of degree at least four, the corner `P_x` at
`x = R (L d)`, the corner `P_z` at `Linv (R d)` and the darts `R d`, `L⁻³ x` are the first darts before `x` round the
hub (`FromMap.leaf_Linv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

namespace DartCode.FromMap

variable {c : DartCode} (hc : c.FromMap)
include hc

/-- **Every dart is the rotation of a dart.** -/
theorem L_surj {y : ℕ} (hy : y < c.count) : ∃ j < c.count, c.L j = y := by
  have hinj : Set.InjOn c.L (Finset.range c.count : Set ℕ) := fun a ha b hb e =>
    hc.L_inj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) e
  have himg : (Finset.range c.count).image c.L = Finset.range c.count := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_range.mpr (hc.L_lt a (Finset.mem_range.mp ha))
    · rw [Finset.card_image_of_injOn hinj]
  have : y ∈ (Finset.range c.count).image c.L := by rw [himg]; exact Finset.mem_range.mpr hy
  obtain ⟨j, hj, e⟩ := Finset.mem_image.mp this
  exact ⟨j, Finset.mem_range.mp hj, e⟩

theorem Linv_lt {y : ℕ} (hy : y < c.count) : c.Linv y < c.count := by
  obtain ⟨j, hj, e⟩ := hc.L_surj hy
  rw [DartCode.Linv_eq c hj e fun j' hj' e' => hc.L_inj j' hj' j hj (e'.trans e.symm)]
  exact hj

theorem L_Linv {y : ℕ} (hy : y < c.count) : c.L (c.Linv y) = y := by
  obtain ⟨j, hj, e⟩ := hc.L_surj hy
  rw [DartCode.Linv_eq c hj e fun j' hj' e' => hc.L_inj j' hj' j hj (e'.trans e.symm)]
  exact e

theorem Linv_L {j : ℕ} (hj : j < c.count) : c.Linv (c.L j) = j :=
  DartCode.Linv_eq c hj rfl fun j' hj' e' => hc.L_inj j' hj' j hj e'

theorem Linv_iterate_lt (k : ℕ) {y : ℕ} (hy : y < c.count) : c.Linv^[k] y < c.count := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact hc.Linv_lt ih

theorem L_iterate_lt (k : ℕ) {y : ℕ} (hy : y < c.count) : c.L^[k] y < c.count := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact hc.L_lt _ ih

theorem L_iterate_inj (k : ℕ) {a b : ℕ} (ha : a < c.count) (hb : b < c.count) (e : c.L^[k] a = c.L^[k] b) :
    a = b := by
  induction k generalizing a b with
  | zero => exact e
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at e
    exact hc.L_inj a ha b hb (ih (hc.L_lt a ha) (hc.L_lt b hb) e)

set_option linter.unusedSectionVars false in
/-- A dart on the orbit of a dart `d` with `L (L d) = d` is `d` or `L d`. -/
theorem iterate_leaf {d : ℕ} (hd : d < c.count) (hLL : c.L (c.L d) = d) :
    ∀ k : ℕ, c.L^[k] d = d ∨ c.L^[k] d = c.L d
  | 0 => Or.inl rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    rcases iterate_leaf hd hLL k with h | h
    · rw [h]; exact Or.inr rfl
    · rw [h, hLL]; exact Or.inl rfl

/-- **A dart at the vertex of a dart `d` with `L (L d) = d`** is `d` or `L d`. -/
theorem sameVertex_leaf {d y : ℕ} (hd : d < c.count) (hy : y < c.count) (hLL : c.L (c.L d) = d)
    (h : c.sameVertex y d = true) : y = d ∨ y = c.L d := by
  unfold DartCode.sameVertex at h
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  rw [beq_iff_eq] at hk
  have hLd := hc.L_lt d hd
  rcases iterate_leaf hc hd hLL k with h₁ | h₁
  · exact Or.inl (hc.L_iterate_inj k hy hd (hk.trans h₁.symm))
  · have h₂ : c.L^[k] (c.L d) = d := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', h₁, hLL]
    exact Or.inr (hc.L_iterate_inj k hy hLd (hk.trans h₂.symm))

set_option linter.unusedSectionVars false in
theorem sameVertex_self (y : ℕ) : c.sameVertex y y = true := by
  unfold DartCode.sameVertex
  exact List.any_eq_true.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩

end DartCode.FromMap

end SymPlGH.Paper.Section14Record
