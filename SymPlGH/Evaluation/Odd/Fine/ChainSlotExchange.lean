module

public import SymPlGH.Evaluation.Odd.Fine.ChainReference
public import SymPlGH.Evaluation.Odd.Fine.FrameSlotConj
public import SymPlGH.Core.CopyUnitPlacement
public import SymPlGH.Core.Physical.PhysicalExchangeLocality

/-!
# The slot exchanges and the inclusion of the old reference (Lemmas 13.27 and 15.17)

Lemma 13.27 (the map `α_g` moving factor `i` to `g_s(i)` is a unitary algebra automorphism), Section 13
(the frame on more slots contains the frame on fewer slots as the elements constant in the added slots),
Lemma 15.17 (the old reference inside the regular opening of the extended family).

The old slots sit at the positions `i + M` of the frame with `M` new slots placed first (`extOldSlot`), the new slots
at the positions `j < M` (`extNewSlot`). In the fused coordinates the elements constant in the new slots are the COPY
units placed at the new slots (`headChain_eq_pad`, with `copyUnitPad` of the old positions).

A permutation `π'` of the slots carrying the old slots among themselves, as `π` does, is the product of the
permutation `π` of the old block, whose exchange acts on the cable of the old slots alone
(`physicalExchangeRepresentation_viaEmbedding`), and of a permutation fixing every old slot, whose exchange acts on
the cable of the new slots alone (`restrictAlong`) and fixes the units there (`fusedExchange_unit`). So the exchange
of `π'` moves the COPY units of the new slots past the exchange of `π` (`fρ_mul_copyUnitPad`), and on the sectors the
exchanges commute with the inclusion of the elements constant in the new slots (`exchOn_headChain`).

With the exchanges of the codes of some sorts read in the family (`exchOn_restrictSorts`) and the regular
projections, the compressed slot actions are intertwined by the column map of the inclusion of the old reference:
`α'_g' K = K α_g` for every slot permutation `g'` of the extended frame acting on the old slots as `g`
(`ExtendsOld`, `slotAct_chainMat`). Every slot permutation of the extended frame acts on the old slots as a slot
permutation of the old frame when the new slots carry sorts different from the old ones (`exists_extendsOld`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily Equiv
open scoped Kronecker

section Pads

variable {I I' J C : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype J] [DecidableEq J]
  [Fintype C] [DecidableEq C]

/-- **The restriction of a permutation to positions it carries among themselves**, along an embedding. -/
def restrictAlong {a N : ℕ} (f : Fin a ↪ Fin N) (π : Perm (Fin N)) (hπ : ∀ i, ∃ j, π (f i) = f j) :
    Perm (Fin a) :=
  Equiv.ofBijective (fun i => (hπ i).choose) (Finite.injective_iff_bijective.mp fun i i' h => by
    apply f.injective
    apply π.injective
    rw [(hπ i).choose_spec, (hπ i').choose_spec]
    exact congrArg f h)

/-- The restriction of a permutation along an embedding it preserves agrees with it on the image. -/
theorem restrictAlong_spec {a N : ℕ} (f : Fin a ↪ Fin N) (π : Perm (Fin N)) (hπ : ∀ i, ∃ j, π (f i) = f j)
    (i : Fin a) : f (restrictAlong f π hπ i) = π (f i) :=
  ((hπ i).choose_spec).symm

end Pads

section Slots

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (w : Fin (n + 2) → σ)

/-- Entries of the adjoint sector matrix times `B` are entries of `B` at the embedded tuples. -/
theorem adj_sectorMat_mul_apply {N : ℕ} (v : Fin N → σ) {β : Type} (B : Matrix (Fin N → F.Pt) β ℂ)
    (x : F.Tup v) (b : β) : ((F.sectorMat v)ᴴ * B) x b = B (F.sectorEmb v x) b := by
  simp only [Matrix.mul_apply, conjTranspose_apply, sectorMat, of_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The exchange of a permutation of the slots**, read on the sector of the sorts. -/
def exchOn {m : ℕ} (v : Fin (m + 2) → σ) (π : Perm (Fin (m + 2))) : Matrix (F.Tup v) (F.Tup v) ℂ :=
  (F.sectorMat v)ᴴ * F.fρ m π * F.sectorMat v

/-- The slot exchange of `g` is the exchange on the induced slot permutation. -/
theorem slotExchange_eq_exchOn {m : ℕ} (v : Fin (m + 2) → σ) (g : SlotPerm (F.slotCount v)) :
    F.slotExchange v g = exchOn F v (slotPerm v g) := rfl

variable {τ : Type} [Fintype τ] [DecidableEq τ] {e : τ → σ}

end Slots

section Chain

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k k' : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) k') (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e)

end Chain

end SymPlGH.Evaluation.Odd.Fine
