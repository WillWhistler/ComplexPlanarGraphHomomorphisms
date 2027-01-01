module

public import SymPlGH.Evaluation.Frames.Resolution
public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Data.Fintype.Card

/-!
# The slot permutations of a frame as permutations of its slots (Lemma 13.27)

See Lemma 13.27. For slots of
sorts `sort : Fin N → σ` the group is `SlotPerm (slotCount sort)`, the product over the sorts of
the permutations of the `slotCount sort s` slots of sort `s` (`Frames.SlotPerm`). Numbering the
slots of each sort in increasing order (`slotEquiv`) identifies `Fin N` with
`Σ s, Fin (slotCount sort s)` (`slotSigma`); the slot permutation group acts on `Fin N` by the
group homomorphism `slotPerm`. Its image is exactly the group of the permutations of `Fin N` that
preserve the sorts (`slotPerm_surjective`), and it is injective (`slotPerm_injective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Equiv

variable {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} (sort : Fin N → σ)

/-- The number of slots of each sort. -/
def slotCount (s : σ) : ℕ := (Finset.univ.filter fun i : Fin N => sort i = s).card

/-- The numbering of the slots of sort `s`. -/
def slotEquiv (s : σ) : Fin (slotCount sort s) ≃ {i : Fin N // sort i = s} :=
  (Fintype.equivFinOfCardEq (Fintype.card_subtype _)).symm

/-- The slots as pairs of a sort and a slot number in that sort. -/
def slotSigma : Fin N ≃ Σ s, Fin (slotCount sort s) :=
  (Equiv.sigmaFiberEquiv sort).symm.trans (Equiv.sigmaCongrRight fun s => (slotEquiv sort s).symm)

/-- The sort component of `slotSigma sort i` is `sort i`. -/
theorem slotSigma_fst (i : Fin N) : (slotSigma sort i).1 = sort i := rfl

/-- The slot corresponding to `⟨s, k⟩` has sort `s`. -/
theorem slotSigma_symm_sort (p : Σ s, Fin (slotCount sort s)) :
    sort ((slotSigma sort).symm p) = p.1 := by
  obtain ⟨s, k⟩ := p
  exact ((slotEquiv sort s) k).2

/-- **The slot permutations act on the slots** (Lemma 13.27). -/
def slotPerm : SlotPerm (slotCount sort) →* Perm (Fin N) where
  toFun g := (slotSigma sort).trans ((Equiv.sigmaCongrRight g).trans (slotSigma sort).symm)
  map_one' := by ext i; simp
  map_mul' g h := by ext i; simp [Perm.mul_apply]

/-- The slot permutation of `g` sends slot `i` to the slot with the same sort and index permuted by
    `g`. -/
theorem slotPerm_apply (g : SlotPerm (slotCount sort)) (i : Fin N) :
    slotPerm sort g i =
      (slotSigma sort).symm ⟨(slotSigma sort i).1, g _ (slotSigma sort i).2⟩ := rfl

/-- The slot permutations preserve the sorts. -/
theorem sort_slotPerm (g : SlotPerm (slotCount sort)) (i : Fin N) :
    sort (slotPerm sort g i) = sort i := by
  rw [slotPerm_apply]
  exact slotSigma_symm_sort sort _

/-- The slot permutation of `g` sends the slot `⟨s, k⟩` to the slot `⟨s, g s k⟩`. -/
theorem slotPerm_symm_mk (g : SlotPerm (slotCount sort)) (s : σ) (k : Fin (slotCount sort s)) :
    slotPerm sort g ((slotSigma sort).symm ⟨s, k⟩) = (slotSigma sort).symm ⟨s, g s k⟩ := by
  simp [slotPerm]

/-- The map from sortwise slot permutations to permutations of slots is injective. -/
theorem slotPerm_injective : Function.Injective (slotPerm sort) := by
  intro g h e
  funext s
  ext k
  have hi := congrArg (fun π : Perm (Fin N) => π ((slotSigma sort).symm ⟨s, k⟩)) e
  simp only [slotPerm_symm_mk] at hi
  have := (slotSigma sort).symm.injective hi
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
  rw [this]

/-- **Every sort-preserving permutation of the slots is a slot permutation.** -/
theorem slotPerm_surjective (π : Perm (Fin N)) (h : ∀ i, sort (π i) = sort i) :
    ∃ g, slotPerm sort g = π := by
  let move : ∀ s, Fin (slotCount sort s) → Fin (slotCount sort s) := fun s k =>
    (slotEquiv sort s).symm ⟨π (slotEquiv sort s k), (h _).trans (slotEquiv sort s k).2⟩
  let back : ∀ s, Fin (slotCount sort s) → Fin (slotCount sort s) := fun s k =>
    (slotEquiv sort s).symm ⟨π.symm (slotEquiv sort s k), by
      have := h (π.symm (slotEquiv sort s k))
      rw [Equiv.apply_symm_apply] at this
      exact this.symm.trans (slotEquiv sort s k).2⟩
  let g : SlotPerm (slotCount sort) := fun s =>
    { toFun := move s
      invFun := back s
      left_inv := fun k => by simp [move, back]
      right_inv := fun k => by simp [move, back] }
  refine ⟨g, ?_⟩
  apply Equiv.ext
  intro i
  change ((slotEquiv sort (sort i)) (move (sort i) ((slotEquiv sort (sort i)).symm ⟨i, rfl⟩))).val =
    π i
  simp [move]

end SymPlGH.Evaluation.Frames
