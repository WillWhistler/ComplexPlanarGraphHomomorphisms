module

public import SymPlGH.Problem.Entrance.EntranceFoldedVacuumDirectory

/-!
# Original square bank sites in the retained entrance prefix

The original vertices retain their numbers. The square's two
separate source sites follow that prefix, before the existing
three-site groups of signed comparisons.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.Record

variable {V S E : Type} {nv ns ne : ℕ}
  (vertex : Fin nv ≃ V) (square : Fin ns ≃ S) (edge : Fin ne ≃ E)

/-- First the original vertices, then the two actual source
sites of each original signed square in the same shore order. -/
def entranceWithSquareBankVertex : Fin (nv+ns*2) ≃ V ⊕ (S × Bool) :=
  finSumFinEquiv.symm.trans (vertex.sumCongr
    (finProdFinEquiv.symm.trans (square.prodCongr finTwoEquiv)))

/-- The larger retained prefix keeps the existing comparison
groups at the same positions relative to its end. -/
def entranceWithSquareBankSiteNumber : Fin (nv+ns*2+ne*3) ≃ EntrancePaidSite (V ⊕ (S × Bool)) E :=
  entrancePaidSiteNumber (entranceWithSquareBankVertex vertex square) edge

/-- The two sources of a square are distinct literal retained
sites, with the left source first and the right source next. -/
theorem entranceWithSquareBankSiteNumber_bank (i : Fin ns) (side : Bool) :
    ((entranceWithSquareBankSiteNumber vertex square edge).symm (.inl (.inr (square i,side)))).val =
      nv + i.val*2 + if side then 1 else 0 := by
  let n := entranceWithSquareBankSiteNumber vertex square edge
  let j := Fin.castAdd (ne*3) (Fin.natAdd nv (finProdFinEquiv (i,finTwoEquiv.symm side)))
  have read : n j = .inl (.inr (square i,side)) := by
    simp only [n,j,entranceWithSquareBankSiteNumber,entrancePaidSiteNumber,entranceWithSquareBankVertex,
      Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr,Equiv.coe_fn_mk,Sum.map_inl,Sum.map_inr,Equiv.symm_apply_apply,
      Equiv.prodCongr_apply]
    change Sum.inl (Sum.inr (square i,finTwoEquiv (finTwoEquiv.symm side))) = _
    rw [Equiv.apply_symm_apply]
  rw [← read,n.symm_apply_apply]
  change nv + (finProdFinEquiv (i,finTwoEquiv.symm side)).val = _
  rw [finProdFinEquiv_apply_val]
  cases side
  · change nv + (0+2*i.val) = nv+i.val*2+0
    omega
  · change nv + (1+2*i.val) = nv+i.val*2+1
    omega

/-- The owner keeps distinct addresses of its actual original
right and left bank sources with their selected labels. -/
def entranceSquareOccupiedVacua {Right Left : Type} (i : S) (right : Right) (left : Left) :
    OccupiedOwnerVacua Right Left :=
  let n := entranceWithSquareBankSiteNumber vertex square edge
  (some ((n.symm (.inl (.inr (i,true)))).val,right),
    some ((n.symm (.inl (.inr (i,false)))).val,left))

/-- The occupied vacua of square `i` give the row with vacua `nv + 2i + 1` at the right name and
    `nv + 2i` at the left name. -/
theorem entranceSquareOccupiedVacua_row {Right Left : Type} {nr nl : ℕ}
    (rightName : Right ≃ Fin nr) (leftName : Left ≃ Fin nl)
    (i : Fin ns) (right : Right) (left : Left) :
    (entranceSquareOccupiedVacua vertex square edge (square i) right left).row rightName leftName =
      (some (nv+2*i.val+1,(rightName right).val),some (nv+2*i.val,(leftName left).val)) := by
  unfold entranceSquareOccupiedVacua OccupiedOwnerVacua.row
  simp only [Option.map_some,entranceWithSquareBankSiteNumber_bank]
  change (some (nv+i.val*2+1,(rightName right).val),some (nv+i.val*2,(leftName left).val)) = _
  rw [Nat.mul_comm i.val 2]

end SymPlGH.TwoSorted.NativeSourceOneRoster
