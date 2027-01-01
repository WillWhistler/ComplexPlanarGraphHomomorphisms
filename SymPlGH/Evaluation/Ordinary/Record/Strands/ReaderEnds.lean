module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRange
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderAtoms

/-!
# The input range of a reader in the graded frames

See Theorem 17.23. A nonzero entry of the kernel of a reader at the transition `g`
joins two coordinates all of whose strands carry `g` (`readerKernel_ne`). So the adjoint of a reader sends the frame
of a label path into the span of the frame of the same path (`readerHin_one`): the input range of a reader atom, the
condition `hin` of `AtomFrames.ofReading` and `hrange` of `AtomFrames.ofAdjointEnds`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

variable {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)

/-- **A nonzero entry of a reader kernel joins coordinates at its transition.** -/
theorem readerKernel_ne {m : ℕ} (g : G) (M : Fin m → Matrix (Fin k) (Fin k) ℂ) {c' c : Fin (sd ^ m)}
    (h : readerKernel crd g M c' c ≠ 0) : (∃ ι', trCoord crd g ι' = c') ∧ ∃ ι, trCoord crd g ι = c := by
  classical
  unfold readerKernel at h
  have ht : ∀ t, gradedL crd (moveL g g (M t)) (finFunctionFinEquiv.symm c' t) (finFunctionFinEquiv.symm c t) ≠ 0 :=
    fun t => (Finset.prod_ne_zero_iff.mp h) t (Finset.mem_univ t)
  have hs : ∀ t, (∃ j, crd (g, j) = finFunctionFinEquiv.symm c' t) ∧ ∃ j, crd (g, j) = finFunctionFinEquiv.symm c t := by
    intro t
    obtain ⟨a', ia', a, ia, hy, hx, hm⟩ := gradedL_ne_zero crd (ht t)
    obtain ⟨rfl, rfl⟩ := moveL_ne_zero hm
    exact ⟨⟨ia', hy.symm⟩, ⟨ia, hx.symm⟩⟩
  exact ⟨exists_trCoord_of_forall crd g c' fun t => (hs t).1, exists_trCoord_of_forall crd g c fun t => (hs t).2⟩

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
