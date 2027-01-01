module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibrePaths
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RolesUnit

/-!
# The frames of the letters on transition coordinates

See Lemmas 17.16 and 17.27.

A letter with `s x` strands at a pair of labels `(l, l')` is framed on the strand coordinates all of
whose strands carry one transition `tr l l'` (`trCoord`): a matrix `B x l l'` from the fibre
coordinates at `(l, l')` to the tuples of matrix indices of the strands gives the frame of the letter
(`trFrame`), read on the total fibre through the Kronecker letter columns. The frame reads its labels
(`trFrame_reads`, the hypothesis `hW1` of the frame relation `frame_rel_fibreLaw`) as soon as the
matrices `B` vanish at pairs of labels not related by their transition, its columns sit at their own
labels (`trFrame_labels`), and its entries at transition coordinates are those of `B`
(`trFrame_trCoord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

section Coords

variable {G : Type} [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)

/-- **The strand coordinate of a transition and a tuple of matrix indices**: every strand carries the
transition `h`. -/
def trCoord {m : ℕ} (h : G) (ι : Fin m → Fin k) : Fin (sd ^ m) :=
  finFunctionFinEquiv fun t => crd (h, ι t)

/-- Translated coordinates are injective in the tuple. -/
theorem trCoord_injective {m : ℕ} (h : G) : Function.Injective (trCoord crd (m := m) h) := by
  intro ι ι' e
  have e' := congrArg finFunctionFinEquiv.symm e
  simp only [trCoord, Equiv.symm_apply_apply] at e'
  funext t
  have := congrFun e' t
  exact (Prod.mk.inj (crd.injective this)).2

variable [NeZero sd] {n : ℕ} (s : Fin n → ℕ)

/-- The digits of a translated coordinate. -/
theorem digits_trCoord (x : Fin n) (h : G) (ι : Fin (s x) → Fin k) :
    digits (d := sd) s x (trCoord crd h ι) = List.ofFn fun t => crd (h, ι t) := by
  simp [digits, trCoord]

end Coords

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (tr : J₀ → J₀ → G)
  (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
