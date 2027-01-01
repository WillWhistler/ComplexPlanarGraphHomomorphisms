module

public import SymPlGH.Problem.Ordered.OrderedCutDartRows
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Number the actual ordered pieces by the issued contact roster

The original flags keep their numbers. The two outward arms at
a contact get consecutive numbers after all earlier contacts.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Kasteleyn
open scoped BigOperators

variable {E : Type} [Fintype E] (C : OrderedEdgeCuts E)
  (edges : Fin (Fintype.card E) ≃ E)

/-- The index of the contact in the measured edge rows in order. -/
def contactOrdinal : C.Cut ≃ Fin (Nat.card C.Cut) :=
  (edges.sigmaCongrLeft (β := fun e => Fin (C.count e))).symm.trans
    (finSigmaFinEquiv.trans (finCongr (by
      rw [Nat.card_sigma]
      simp only [Nat.card_fin]
      exact Fintype.sum_equiv edges _ _ (fun _ => rfl))))

private theorem prefix_sum {n : ℕ} (width : Fin n → ℕ) (i : Fin n) :
    ((List.ofFn width).take i.val).sum = ∑ j : Fin i.val, width (Fin.castLE i.isLt.le j) := by
  rw [List.sum_take_ofFn]
  let prefixIndex : Fin i.val ↪ Fin n := ⟨Fin.castLE i.isLt.le,Fin.castLE_injective i.isLt.le⟩
  have same : Finset.univ.map prefixIndex = Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
    ext j
    simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter]
    constructor
    · rintro ⟨k,rfl⟩
      exact k.isLt
    · intro early
      exact ⟨⟨j.val,early⟩,Fin.ext rfl⟩
  rw [← same,Finset.sum_map]
  rfl

variable {n : ℕ} (oldNumber : Dart E ≃ Fin n)

/-- The issued finite numbering of every directed piece of the
actual cut graph. The backward arm at a contact comes first. -/
def numberedDart : Dart C.Piece ≃ Fin (n+2*Nat.card C.Cut) :=
  C.armEquiv.symm.trans
    ((Equiv.sumCongr oldNumber
      (((C.contactOrdinal edges).prodCongr finTwoEquiv.symm).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))))).trans finSumFinEquiv)

/-- The original arm of a dart has the old number of that dart. -/
@[simp] theorem numberedDart_original (a : Dart E) :
    (C.numberedDart edges oldNumber (C.originalArm a)).val = (oldNumber a).val := by
  rw [← C.armEquiv_original a]
  simp only [numberedDart,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,
    Sum.map_inl,finSumFinEquiv_apply_left,Fin.val_castAdd]

end PlanarHom.MultiGraph.OrderedEdgeCuts
