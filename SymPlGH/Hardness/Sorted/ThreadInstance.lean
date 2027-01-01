module

public import SymPlGH.Hardness.Sorted.ThreadCompress

/-!
# Thread: the outer sums of the actual gadget

Theorem 29.2 and Section 28. The compressed tensors
`compT`, `compG` of `ThreadCompress` sum over a finite family `Ω` with
weights `W`. For the threaded gadget of an actual gadget `G` at the block
`l`, this family is the family of the internal sums of one drawing:

* `OuterLab`: the labels of the old rows other than the two terminals, the
  classes of the columns, and the coordinates `u` of the two terminals;
* `outerLo`: the row labels, the terminals `r₁, r₂` labelled
  `(l, x, u₁)`, `(l, y, u₂)`;
* `outerCl`: the column classes;
* `outerW`: the product of the row weights (the vertex unaries of the old
  rows other than the terminals; the terminals are bare).

The column fields and the colours of the columns inside their classes are
inside the vertex functions `partK`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel
open scoped BigOperators

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K)

/-- The old rows of a gadget: rows `0, …, base - 1`, with the two terminals
`r₁ ≠ r₂` and the row weights. -/
structure OldRows (ι : Type) where
  base : ℕ
  r₁ : ℕ
  r₂ : ℕ
  r₁_lt : r₁ < base
  r₂_lt : r₂ < base
  r₁_ne : r₁ ≠ r₂
  weight : ℕ → ι → ℂ

variable (O : OldRows ι)

/-- The old rows other than the terminals. -/
abbrev OldRows.Inner : Type := {r : Fin O.base // r.val ≠ O.r₁ ∧ r.val ≠ O.r₂}

/-- **The outer labels**: labels of the inner old rows, column classes,
coordinates `u` of the two terminals. -/
abbrev OuterLab (κ : Type) : Type := (O.Inner → ι) × (κ → R.J) × (Fin a × Fin a)

/-- **The row labels** at an outer label, the terminals in the block `l`. -/
def outerLo (l : Fin k) (x y : Fin e → Bool) (ω : OuterLab R O κ) (r : ℕ) : ι :=
  if r = O.r₁ then lab.symm ((l, x), ω.2.2.1)
  else if r = O.r₂ then lab.symm ((l, y), ω.2.2.2)
  else if h : r < O.base ∧ (r ≠ O.r₁ ∧ r ≠ O.r₂) then ω.1 ⟨⟨r, h.1⟩, h.2⟩
  else lab.symm ((l, x), ω.2.2.1)

/-- **The column classes** at an outer label. -/
def outerCl (_x _y : Fin e → Bool) (ω : OuterLab R O κ) : κ → R.J := ω.2.1

/-- **The weight** of an outer label: the product of the row weights of the
inner old rows. -/
def outerW (_x _y : Fin e → Bool) (ω : OuterLab R O κ) : ℂ :=
  ∏ r : O.Inner, O.weight r.1.val (ω.1 r)

/-- The outer row colouring at the first old row is the given label. -/
theorem outerLo_r₁ (l : Fin k) (x y : Fin e → Bool) (ω : OuterLab R O κ) :
    outerLo R O l x y ω O.r₁ = lab.symm ((l, x), ω.2.2.1) := by
  simp [outerLo]

/-- The outer row colouring at the second old row is the given label. -/
theorem outerLo_r₂ (l : Fin k) (x y : Fin e → Bool) (ω : OuterLab R O κ) :
    outerLo R O l x y ω O.r₂ = lab.symm ((l, y), ω.2.2.2) := by
  simp [outerLo, O.r₁_ne.symm]

/-- The label of the outer row colouring at the first old row is the given label. -/
theorem lbl_outerLo_r₁ (l : Fin k) (x y : Fin e → Bool) (ω : OuterLab R O κ) :
    lbl (lab := lab) (outerLo R O l x y ω) O.r₁ = (l, x) := by
  simp [lbl, outerLo_r₁]

/-- The label of the outer row colouring at the second old row is the given label. -/
theorem lbl_outerLo_r₂ (l : Fin k) (x y : Fin e → Bool) (ω : OuterLab R O κ) :
    lbl (lab := lab) (outerLo R O l x y ω) O.r₂ = (l, y) := by
  simp [lbl, outerLo_r₂]

end SymPlGH.Hardness.Sorted.Thread
