module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindKeysLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LiveSlots
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTuplesLive

/-!
# The conditions of the matrix-unit calculation for descended slots

See Lemma 17.27.

A slot of the live coordinates that descends to the matrix parts (`IdxShift.descend`) moves a matrix part as it moves
any of its live coordinates. So when the index tuples of the live coordinates are those of their matrix parts, the
conditions of the matrix-unit calculation on the matrix parts follow from those on the live coordinates: the slot keeps
the strands off its own (`descend_slotKeeps₀`), it fixes its strand on a set (`descend_idxStrand₀`), and a strand
constant on the live coordinates is constant on the matrix parts (`descend_unitConst₀`). For the grades and index tuples
of type Q the index tuples of the live coordinates are those of their matrix parts (`QTuplesF.tupF_fst_live`), and the
tuples fix the matrix parts on a set with fixed labels and grades (`QTuplesF.tupInj₀_of_fixed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Descend

variable {O M Blk : Type} {B μ k s : ℕ} {S : IdxShift O Blk B} {L : O → Prop} {e : {o // L o} ≃ M × Fin μ}
  {hL : ∀ o, L o ↔ S.live o = true} (hD : IdxShift.Descends S L e hL) (β₀ : Fin μ)
  (tupF : O → Fin s → Fin k) (tup₀ : M → Fin s → Fin k) (hcd : ∀ t : {o // L o}, tupF t.1 = tup₀ (e t).1)

include hcd in
/-- The tuple of a descended slot is the tuple of its representative. -/
theorem tup₀_eq_rep (m : M) : tup₀ m = tupF (e.symm (m, β₀)).1 := by
  rw [hcd, Equiv.apply_symm_apply]

include hcd in
/-- **A descended slot keeps the strands off its own** when the slot keeps them on the live coordinates. -/
theorem descend_slotKeeps₀ (j : Fin s)
    (h : ∀ (t : {o // L o}) r (j' : Fin s), j' ≠ j → tupF (S.set t.1 r) j' = tupF t.1 j') :
    ∀ m r (j' : Fin s), j' ≠ j → tup₀ ((IdxShift.descend hD β₀).set m r) j' = tup₀ m j' := by
  intro m r j' hj
  show tup₀ (e (IdxShift.setL S L hL (e.symm (m, β₀)) r)).1 j' = tup₀ m j'
  rw [← hcd, tup₀_eq_rep β₀ tupF tup₀ hcd m]
  exact h _ r j' hj

include hcd in
/-- **A descended slot fixes its strand on a set of matrix parts** when the slot fixes it on their live coordinates. -/
theorem descend_idxStrand₀ (j : Fin s) (Q₀ : M → Prop)
    (h : ∀ t t' : {o // L o}, Q₀ (e t).1 → Q₀ (e t').1 → S.idx t.1 = S.idx t'.1 → tupF t.1 j = tupF t'.1 j) :
    (∀ m, Q₀ m → (IdxShift.descend hD β₀).live m = true) ∧
      ∀ m m', Q₀ m → Q₀ m' → (IdxShift.descend hD β₀).idx m = (IdxShift.descend hD β₀).idx m' →
        tup₀ m j = tup₀ m' j := by
  refine ⟨fun _ _ => rfl, fun m m' hm hm' hi => ?_⟩
  rw [tup₀_eq_rep β₀ tupF tup₀ hcd m, tup₀_eq_rep β₀ tupF tup₀ hcd m']
  exact h _ _ (by rw [Equiv.apply_symm_apply]; exact hm) (by rw [Equiv.apply_symm_apply]; exact hm') hi

include hcd β₀ in
/-- **A strand constant on the live coordinates is constant on the matrix parts.** -/
theorem descend_unitConst₀ (j : Fin s) (h : ∀ t t' : {o // L o}, tupF t.1 j = tupF t'.1 j) :
    ∀ m m', tup₀ m j = tup₀ m' j := by
  intro m m'
  rw [tup₀_eq_rep β₀ tupF tup₀ hcd m, tup₀_eq_rep β₀ tupF tup₀ hcd m']
  exact h _ _

end Descend

section Tuples

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ' : Fin n → ι}
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]
  {C : QCoordsK (liveCoords (fullCoords Φ (someL σ')) live)} {G : Type} [_root_.Group G] {k : ℕ} {s : Fin n → ℕ}
  (Q : QTuplesF C G k s)

/-- **The index tuple of a live coordinate is that of its matrix part**, the bit removed from every strand. -/
theorem QTuplesF.tupF_fst_live (x : Fin n) (t : {o // live x o}) :
    (fun j => (finProdFinEquiv.symm (Q.tupF x t.1 j)).1) =
      Q.tup₀ x (liveSplit (fullCoords Φ (someL σ')) live C x t).1 := by
  funext j
  have h := congrFun (Q.htup x ((liveEnum (fullCoords Φ (someL σ')) live x).symm t)) j
  have ht : liveEmb (fullCoords Φ (someL σ')) live x ((liveEnum (fullCoords Φ (someL σ')) live x).symm t) = t.1 := by
    simp [liveEmb]
  rw [ht] at h
  rw [h, Equiv.symm_apply_apply]
  rfl

/-- **The tuples fix the matrix parts on a set with fixed labels and grades.** -/
theorem QTuplesF.tupInj₀_of_fixed (x : Fin n) (Q₀ : Fin (C.dim₀ x) → Prop)
    (hl : ∀ m m', Q₀ m → Q₀ m' → C.lab₀ x m = C.lab₀ x m')
    (hg : ∀ m m', Q₀ m → Q₀ m' → Q.gr₀ x m = Q.gr₀ x m') : TupInj₀ Q.tup₀ x Q₀ :=
  fun m m' hm hm' ht => Q.inj₀ x m m' (hl m m' hm hm') (hg m m' hm hm') ht

end Tuples

end SymPlGH.Evaluation.Ordinary.TypedRecord
