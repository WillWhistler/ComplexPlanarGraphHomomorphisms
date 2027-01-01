module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RolesUnit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TwoLetter

/-!
# The kernels of role programs with matrix-unit letters

See Lemma 17.27: with one coordinate on every selected corner (`D = 1`) the letters of a role are scalars times matrix
units on the strand indices. A graded letter of
a matrix unit joins two real strand coordinates exactly at its transitions and indices (`gradedL_single_crd`), and the
copy with matrix-unit letters has the kernel of one entry: the row index of its input on the first output, the column
index on the second, and the cup index on the inner strands (`kern_copyMoves_single`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {G : Type} [_root_.Group G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K]

variable (par : Fin sd → ZMod 2)

omit [_root_.Group G] [DecidableEq G] in
/-- **The kernel of a field insertion**: the cap of the line strands by its endpoint letter, then the two letters on
the strands of `A`. -/
theorem kern_evenField_apply (L R C : Matrix (Fin sd) (Fin sd) K) (y₀ y₁ x₀ x₁ x₂ x₃ : Fin sd) :
    kern par [.cap 0 L, .mat 0 R, .mat 1 C] [y₀, y₁] [x₀, x₁, x₂, x₃] = L x₁ x₀ * R y₀ x₂ * C y₁ x₃ := by
  simp only [kern, run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [at', insertTwo, ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  ring

omit [_root_.Group G] [DecidableEq G] in
/-- **The kernel of an odd field**: the field insertion, then the cup of the two inner strands. -/
theorem kern_oddField_apply (L R C E : Matrix (Fin sd) (Fin sd) K) (y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃ : Fin sd) :
    kern par [.cap 0 L, .mat 0 R, .mat 1 C, .cup 1 E] [y₀, y₁, y₂, y₃] [x₀, x₁, x₂, x₃] =
      L x₁ x₀ * R y₀ x₂ * C y₃ x₃ * E y₂ y₁ := by
  simp only [kern, run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [at', insertTwo, eraseTwo, ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  ring

omit [_root_.Group G] [DecidableEq G] in
/-- **The kernel of an odd leaf**: the cap of the line strands, of the two inner strands of `X`, and of its row and
column. -/
theorem kern_oddLeaf_apply (L Em Erc : Matrix (Fin sd) (Fin sd) K) (x₀ x₁ x₂ x₃ x₄ x₅ : Fin sd) :
    kern par [.cap 0 L, .cap 1 Em, .cap 0 Erc] [] [x₀, x₁, x₂, x₃, x₄, x₅] = L x₁ x₀ * Em x₄ x₃ * Erc x₅ x₂ := by
  simp only [kern, run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [insertTwo, ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  ring

omit [_root_.Group G] [DecidableEq G] in
/-- **The kernel of a split**: the letters on the four strands of `X`, then the cup joining the column of the first
output with the row of the second. -/
theorem kern_split_apply (Mr Mm Mu Mc E : Matrix (Fin sd) (Fin sd) K) (y₀ y₁ y₂ y₃ y₄ y₅ x₀ x₁ x₂ x₃ : Fin sd) :
    kern par [.mat 0 Mr, .mat 1 Mm, .mat 2 Mu, .mat 3 Mc, .cup 3 E] [y₀, y₁, y₂, y₃, y₄, y₅] [x₀, x₁, x₂, x₃] =
      Mr y₀ x₀ * Mm y₁ x₁ * Mu y₂ x₂ * Mc y₅ x₃ * E y₄ y₃ := by
  simp only [kern, run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [at', eraseTwo, ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  ring

omit [_root_.Group G] [DecidableEq G] in
/-- **The kernel of a cup of two odd letters**: the letters on the two strands of `A`, then three nested cups. -/
theorem kern_cupX_apply (Mr Mc Em Eu Ec : Matrix (Fin sd) (Fin sd) K) (y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ x₀ x₁ : Fin sd) :
    kern par [.mat 0 Mr, .mat 1 Mc, .cup 1 Em, .cup 2 Eu, .cup 3 Ec] [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇] [x₀, x₁] =
      Mr y₀ x₀ * Mc y₇ x₁ * Em y₆ y₁ * Eu y₅ y₂ * Ec y₄ y₃ := by
  simp only [kern, run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [at', eraseTwo, ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  ring

omit [_root_.Group G] [DecidableEq G] in
/-- **The kernel of a cap of two odd letters**: four nested caps. -/
theorem kern_capX_apply (Ec Eu Em Er : Matrix (Fin sd) (Fin sd) K) (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : Fin sd) :
    kern par [.cap 3 Ec, .cap 2 Eu, .cap 1 Em, .cap 0 Er] [] [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] =
      Er x₇ x₀ * Em x₆ x₁ * Eu x₅ x₂ * Ec x₄ x₃ := by
  simp only [kern, run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [insertTwo, ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  ring

omit [_root_.Group G] [DecidableEq G] in
/-- **The kernel of a cup on two strands** is the entry of its letter at the two strands. -/
theorem kern_cup0_apply (C : Matrix (Fin sd) (Fin sd) K) (y₀ y₁ : Fin sd) :
    kern par [.cup 0 C] [y₀, y₁] [] = C y₁ y₀ := by
  simp [kern, run, step, delta, at', eraseTwo]

omit [_root_.Group G] [DecidableEq G] in
/-- **The kernel of a cap on two strands** is the entry of its letter at the two strands. -/
theorem kern_cap0_apply (C : Matrix (Fin sd) (Fin sd) K) (x₀ x₁ : Fin sd) :
    kern par [.cap 0 C] [] [x₀, x₁] = C x₁ x₀ := by
  simp only [kern, run, List.foldl_cons, List.foldl_nil, step, delta]
  simp only [List.length_nil, Nat.le_refl, ↓reduceIte, insertTwo]
  rw [Finset.sum_eq_single x₀, Finset.sum_eq_single x₁]
  · simp
  · intro y _ hy
    simp [hy]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hx]
  · simp

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
