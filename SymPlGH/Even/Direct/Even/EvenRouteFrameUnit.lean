module

public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable
public import SymPlGH.Evaluation.Frames.Frame

/-!
# The unit of the frame as a bank member

See Section 15.

The unit of the frame on the slots `0, …, N` is the tensor product of the units of the codes at the
slots. Placed on the concatenated code words at the ordered product of the code charts
(`frameCableWord`, `frameCableChart`), it is a bank member when the unit of every code is one at the
chart of the code (`currentCodeMapBank_frameUnit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The constant vector on a finite set, as a column. -/
abbrev unitColumn (X : Type) : Matrix X Unit ℂ := Matrix.of fun _ _ => 1

/-- The empty chart. -/
abbrev emptyChart (q : ℕ) : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ := fun _ _ => 1

/-- **The unit of the frame is a bank member** Theorem 13.16: the frame on the slots `0, …, N` placed at
the ordered product of the code charts, when the unit of every slot code is a member at its chart. -/
theorem currentCodeMapBank_frameUnit : ∀ {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (W : Fin (N + 1) → Word (Letter R))
    (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ),
    (∀ i, unitColumn (C i) ∈ R.currentCodeMapBank (shores (.empty : Word (Letter R))) (shores (W i))
      (currents (.empty : Word (Letter R))) (currents (W i)) (emptyChart q) (χ i)) →
    unitColumn (∀ i, C i) ∈ R.currentCodeMapBank (shores (.empty : Word (Letter R)))
      (shores (frameCableWord W)) (currents (.empty : Word (Letter R))) (currents (frameCableWord W))
      (emptyChart q) (frameCableChart W χ)
  | 0, C, _, _, W, χ, unit => by
    have h := R.currentCodeMapBank_recastCuts (unit 0) rfl rfl rfl rfl rfl rfl (Equiv.refl Unit)
      (oneSlotEquiv C) rfl rfl
    exact Set.mem_of_eq_of_mem (by ext; rfl) h
  | _ + 1, C, _, _, W, χ, unit => by
    have tail := currentCodeMapBank_frameUnit (fun i => W i.succ) (fun i => χ i.succ) (fun i => unit i.succ)
    have pair := R.currentCodeMapBank_parallel (unit 0) tail
    have h := R.currentCodeMapBank_recastCuts (u' := shores (.empty : Word (Letter R)))
      (v' := shores (frameCableWord W)) (p' := currents (.empty : Word (Letter R)))
      (q' := currents (frameCableWord W)) (A' := emptyChart q) (B' := frameCableChart W χ) pair rfl rfl
      (funext fun j => j.elim0) (by rw [shores_frameCableWord_succ]; rfl) (funext fun j => j.elim0)
      (by rw [currents_frameCableWord_succ]; rfl) (Equiv.prodUnique Unit Unit).symm (Fin.consEquiv C).symm
      (by ext z u; exact mul_one (1 : ℂ)) rfl
    exact Set.mem_of_eq_of_mem (by ext; simp) h

end SymPlGH.Record.Direct
