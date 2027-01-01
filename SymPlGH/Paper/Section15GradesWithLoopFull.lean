module

public import SymPlGH.Paper.Section15GradesWithLoop

/-!
# The grades with a loop at a summand, with the grade-zero loops a module over the reference

In `Section15GradesWithLoop` the grade-zero part of the loop algebra lies in the span of the block
units, so the loops at a summand are lines. At a component of the fine opening the grade-zero loops at
a summand `a` are the reference times the block unit, `L_{a0} = l(K) p_a`, and need not be scalars. The
group property needs only that a nonzero loop space of grade `g` multiplies back onto the block unit:

* `FullLoops`: for every summand `a` and every grade `g` with `L_{ag} ≠ 0` there are loops `x_j ∈ L_{ag}`
  with `∑_j x_jᴴ x_j = p_a` (the paper's `L_{a,-g} L_{ag} = L_{a0}`);
* `fullLoops_of_zero`: with the grade-zero loops in the span of the block units this holds, with one
  unitary loop;
* `loopSpace_add_ne_bot_of_full`: the live grades of a summand are closed under sums;
* `gradesWithLoopFull`: **the grades with a nonzero loop at a summand form a subgroup of the grades**;
  `gradesWithLoopFull_le_stabilizer`: it lies in the stabiliser of the summand;
  `gradesWithLoopFull_eq_gradesWithLoop`: it is the group of `Section15GradesWithLoop` when the grade-zero
  loops lie in the span of the block units;
* `pairCount_eq_card_inf_full`, `gradesWithLoopFull_eq_of_pairCount`: the count of the pairs of loops of
  opposite grades over two summands is the order of the intersection of their groups, and the group is
  the same for every summand when these counts are one number times positive weights of the summands.

Paper: Lemma 15.17(b), Section 15.12, Step 4 (loops; the grades with a loop form a subgroup of the
stabiliser) and (5a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.Evaluation.Odd.Selection

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A) (L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ))

/-- **The loops of every live grade multiply back onto the block unit**: for `L_{ag} ≠ 0` there are
loops `x_j ∈ L_{ag}` with `∑_j x_jᴴ x_j = p_a`. -/
def FullLoops : Prop :=
  ∀ a g, LoopSystem.loopSpace Z L a g ≠ ⊥ → ∃ (n : ℕ) (x : Fin n → Matrix A.ι A.ι ℂ),
    (∀ j, x j ∈ LoopSystem.loopSpace Z L a g) ∧ ∑ j, (x j)ᴴ * x j = Z.p a

variable {Z L}

/-- **With the grade-zero loops in the span of the block units the loops are full**: one unitary loop. -/
theorem fullLoops_of_zero (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S) : FullLoops Z L := fun a g h =>
  ⟨1, fun _ => LoopSystem.loopUnit Z L hzero a g, fun _ => LoopSystem.loopUnit_mem hzero a g, by
    rw [Fin.sum_univ_one]; exact (LoopSystem.loopUnit_spec hzero h).1⟩

/-- **The live grades of a summand are closed under sums** when the loops are full. -/
theorem loopSpace_add_ne_bot_of_full (hfull : FullLoops Z L) {a : Fin Z.r} {g h : A.G}
    (hg : LoopSystem.loopSpace Z L a g ≠ ⊥) (hh : LoopSystem.loopSpace Z L a h ≠ ⊥) :
    LoopSystem.loopSpace Z L a (g + h) ≠ ⊥ := by
  obtain ⟨n, x, hx, hs⟩ := hfull a g hg
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hh
  intro hb
  have hz : ∀ j, x j * y = 0 := fun j =>
    (Submodule.eq_bot_iff _).mp hb _ (LoopSystem.loopSpace_mul_mem (hx j) hy)
  apply hy0
  calc y = Z.p a * y := hy.2.2.1.symm
    _ = ∑ j, (x j)ᴴ * (x j * y) := by
        rw [← hs, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => Matrix.mul_assoc _ _ _
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hz j, Matrix.mul_zero]

variable (hblock : ∀ a, Z.p a ∈ L) (hfull : FullLoops Z L)

/-- **The grades with a loop at a summand** `Γ_a = {g : L_{ag} ≠ 0}`, a subgroup of the grades, when the
loops are full. -/
def gradesWithLoopFull (a : Fin Z.r) : AddSubgroup A.G where
  carrier := {g | LoopSystem.loopSpace Z L a g ≠ ⊥}
  zero_mem' := (Submodule.ne_bot_iff _).mpr
    ⟨Z.p a, LoopSystem.block_mem_loopSpace hblock a, Z.ne_zero a⟩
  add_mem' hg hh := loopSpace_add_ne_bot_of_full hfull hg hh
  neg_mem' hg := LoopSystem.loopSpace_neg_ne_bot.mpr hg

theorem mem_gradesWithLoopFull {a : Fin Z.r} {g : A.G} :
    g ∈ gradesWithLoopFull hblock hfull a ↔ LoopSystem.loopSpace Z L a g ≠ ⊥ := Iff.rfl

/-- **The grades with a loop at a summand fix it.** -/
theorem gradesWithLoopFull_le_stabilizer (a : Fin Z.r) :
    gradesWithLoopFull hblock hfull a ≤ summandStabilizer Z a := by
  intro g hg
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hg
  by_contra hne
  have e1 : x * Z.p a = Z.p (Z.move g a) * x := by
    rw [(A.split g).mul_eq_theta_mul (Z.central a) hx.1, Z.theta_eq]
  apply hx0
  rw [← hx.2.2.2, e1, ← hx.2.2.1, ← Matrix.mul_assoc, Z.orth hne, Matrix.zero_mul]

/-- With the grade-zero loops in the span of the block units the group is that of
`Section15GradesWithLoop`. -/
theorem gradesWithLoopFull_eq_gradesWithLoop (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S) (a : Fin Z.r) :
    gradesWithLoopFull hblock hfull a = gradesWithLoop hzero hblock a := rfl

open Classical in
/-- **The pairs of loops over two summands are counted by the intersection of their groups.** -/
theorem pairCount_eq_card_inf_full (a b : Fin Z.r) :
    LoopSystem.pairCount Z L a b =
      (Finset.univ.filter fun g =>
        g ∈ gradesWithLoopFull hblock hfull a ⊓ gradesWithLoopFull hblock hfull b).card := by
  unfold LoopSystem.pairCount
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddSubgroup.mem_inf, mem_gradesWithLoopFull]
  rw [LoopSystem.loopSpace_neg_ne_bot]

/-- **The group of the grades with a loop is the same for every summand** when the counts of the pairs
of loops are one number times positive weights of the two summands. -/
theorem gradesWithLoopFull_eq_of_pairCount {w : Fin Z.r → ℝ} (hw : ∀ a, 0 < w a) {ρ : ℝ}
    (hρ : ∀ a b, (LoopSystem.pairCount Z L a b : ℝ) = ρ * w a * w b) (a b : Fin Z.r) :
    gradesWithLoopFull hblock hfull a = gradesWithLoopFull hblock hfull b := by
  have h := LoopSystem.hlive_of_pairCount (Z := Z) (L := L)
    (fun a b => LoopSystem.pairCount_eq_of_weighted hw hρ a b)
  ext g
  exact ⟨h a b g, h b a g⟩

end SymPlGH.Paper.Section15
