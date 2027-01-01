module

public import SymPlGH.Evaluation.Odd.Fine.FineVacuumSlot
public import SymPlGH.Evaluation.Odd.Fine.CodeLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum point of one slot of each fine code passes every carrier literally (Lemmas 15.16 and 15.17)

See Lemmas 15.16 and 15.17.

The vacuum atoms of the two fine codes are passed literally: through a fine strand (`strand_pass_root`, from the
naturality of the passage for the vacuum point, `pass_natural`) and through a fine code (`FineCodeData.cross_vacuum`).
So for a carrier of the fine codes whose passages fix the vacuum points, the cable of the two code passages has the
identity as its block at the vacuum point pair `α₀ = (root_false, root_true)` and no block out of it to another pair
(`pairCable_vacuum`): the fibre of the bundle over one slot of each sort at `α₀` is the whole carrier, closed under the
passages (`strand_pairCable_vacuum`, `code_pairCable_vacuum`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The vacuum atom of a fine code passes a fine strand literally.** -/
theorem strand_pass_root (c p : Bool) (a : Fin (d.s c)) :
    passageBlock (d.pass c p) a (d.root c) = if a = d.root c then 1 else 0 :=
  passageBlock_point_of_natural _ _ (d.pass_natural c p).2.2 a

/-- **The cable of the passages of the two fine codes at the vacuum point pair**: the identity at `α₀` and no block
out of `α₀`, for a carrier whose passages fix the vacuum points. -/
theorem pairCable_vacuum {Y : Type} [Fintype Y] [DecidableEq Y] (P : ∀ s : Bool, Matrix (Y × Fin (d.s s))
    (Fin (d.s s) × Y) ℂ) (hP : ∀ s (a : Fin (d.s s)), passageBlock (P s) a (d.root s) = if a = d.root s then 1 else 0)
    (a : Fin (d.s false)) (b : Fin (d.s true)) :
    passageBlock (successiveCablePassage (P false) (P true)) (a, b) (d.root false, d.root true) =
      if (a, b) = (d.root false, d.root true) then 1 else 0 := by
  rw [passageBlock_successiveCablePassage, hP false a, hP true b]
  by_cases ha : a = d.root false <;> by_cases hb : b = d.root true <;> simp [ha, hb]

/-- At a fine strand. -/
theorem strand_pairCable_vacuum (p : Bool) (a : Fin (d.s false)) (b : Fin (d.s true)) :
    passageBlock (successiveCablePassage (d.pass false p) (d.pass true p)) (a, b) (d.root false, d.root true) =
      if (a, b) = (d.root false, d.root true) then 1 else 0 :=
  d.pairCable_vacuum (fun s => d.pass s p) (fun s a => d.strand_pass_root s p a) a b

/-- At the line of a fine code. -/
theorem code_pairCable_vacuum (t : Bool) (a : Fin (d.s false)) (b : Fin (d.s true)) :
    passageBlock (successiveCablePassage (d.cross false t) (d.cross true t)) (a, b) (d.root false, d.root true) =
      if (a, b) = (d.root false, d.root true) then 1 else 0 :=
  d.pairCable_vacuum (fun s => d.cross s t) (fun s a => d.cross_vacuum s t a) a b

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
