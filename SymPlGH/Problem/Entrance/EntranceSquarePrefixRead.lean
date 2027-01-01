module

public import SymPlGH.Problem.Entrance.EntranceSquareOrdinaryRows

/-!
# Read every occurrence of the expanded paid prefix

The original owner address is used once. The appended addresses use
the same square ranks and shore order as the numerical source writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece

variable {l r nv ns : ℕ} {P : Presentation l r}

private theorem squarePrefix_bankNumber (i : Fin ns) (b : Bool) :
    ((finProdFinEquiv ((i,finTwoEquiv.symm b) : Fin ns × Fin 2)) : Fin (ns*2)).val =
      2*i.val+(if b then 1 else 0) := by
  rw [finProdFinEquiv_apply_val]
  cases b
  · change 0+2*i.val = 2*i.val+0
    omega
  · change 1+2*i.val = 2*i.val+1
    omega

/-- The costed retained prefix has the exact typed owner and source
rows, including the numbered bindings of both occupied bank slots. -/
theorem entrancePaidSquarePrefixProgram_numbered
    (fallback : PaidEntranceTemplate P)
    (old : Fin nv → EntrancePaidOwnerRow P) (squares : Fin ns → EntrancePaidSquareRow P)
    (owner : Fin ns ↪ Fin nv) (numbered : ∀ i, (squares i).1 = (owner i).val)
    (expected : Fin nv ⊕ (Fin ns × Bool) → EntrancePaidOwnerRow P)
    (unchanged : ∀ j, j ∉ Set.range owner → expected (.inl j) = old j)
    (updated : ∀ i, expected (.inl (owner i)) = paidSquareOwnerRow P nv i.val (squares i))
    (new : ∀ i b, expected (.inr (i,b)) =
      ((if b then (squares i).2.2.1.2 else (squares i).2.2.1.1),none,none)) :
    (entrancePaidSquarePrefixProgram P fallback).run (List.ofFn old,List.ofFn squares) =
      List.ofFn (expected ∘ entranceWithSquareBankVertex (Equiv.refl _) (Equiv.refl _)) := by
  let output := (entrancePaidSquarePrefixProgram P fallback).run (List.ofFn old,List.ofFn squares)
  let order := entranceWithSquareBankVertex (Equiv.refl (Fin nv)) (Equiv.refl (Fin ns))
  let index (i : Fin ns) : Fin (List.ofFn squares).length :=
    i.cast List.length_ofFn.symm
  have atSquare (i : Fin ns) : (List.ofFn squares).get (index i) = squares i := by
    simp only [List.get_eq_getElem,List.getElem_ofFn,index,Fin.val_cast,Fin.eta]
  have length : output.length = nv+ns*2 := by
    rw [entrancePaidSquarePrefixProgram_length,List.length_ofFn,List.length_ofFn]
  have unique : ((List.ofFn squares).map Prod.fst).Nodup := by
    rw [List.map_ofFn]
    apply List.nodup_ofFn_ofInjective
    intro i j same
    exact owner.injective (Fin.ext ((numbered i).symm.trans (same.trans (numbered j))))
  have atIndex (j : Fin (nv+ns*2)) : output[j.val]? = some (expected (order j)) := by
    refine Fin.addCases ?_ ?_ j
    · intro k
      have atOld : order (Fin.castAdd (ns*2) k) = .inl k := by
        simp only [order,entranceWithSquareBankVertex,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
          Equiv.sumCongr,Equiv.coe_fn_mk,Sum.map_inl,Equiv.refl_apply]
      rw [atOld]
      change output[k.val]? = _
      by_cases present : k ∈ Set.range owner
      · obtain ⟨i,rfl⟩ := present
        have within : ((List.ofFn squares).get (index i)).1 < (List.ofFn old).length := by
          rw [atSquare,numbered,List.length_ofFn]
          exact (owner i).isLt
        have read := entrancePaidSquarePrefixProgram_atSquare P fallback (List.ofFn old) (List.ofFn squares)
          (index i) within unique
        rw [atSquare,numbered,List.length_ofFn] at read
        exact read.trans (congrArg some (updated i).symm)
      · have untouched : k.val ∉ (List.ofFn squares).map Prod.fst := by
          rw [List.map_ofFn]
          rintro mem
          obtain ⟨i,read⟩ := List.mem_ofFn.mp mem
          exact present ⟨i,Fin.ext ((numbered i).symm.trans read)⟩
        rw [entrancePaidSquarePrefixProgram_atOrdinary fallback (List.ofFn old) (List.ofFn squares)
          k.val (by rw [List.length_ofFn]; exact k.isLt) untouched]
        simp only [List.getElem?_ofFn,dite_eq_left k.isLt,Fin.eta,unchanged k present]
    · intro k
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
      let b := finTwoEquiv j
      have atNew : order (Fin.natAdd nv (finProdFinEquiv (i,j))) = .inr (i,b) := by
        simp only [order,entranceWithSquareBankVertex,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr,Equiv.coe_fn_mk,Sum.map_inr,Equiv.symm_apply_apply,Equiv.prodCongr_apply,
          b]
        rfl
      have addr : (Fin.natAdd nv (finProdFinEquiv (i,j))).val = nv+2*i.val+(if b then 1 else 0) := by
        change nv+(finProdFinEquiv (i,j)).val = _
        rw [show j = finTwoEquiv.symm b from (finTwoEquiv.symm_apply_apply j).symm,squarePrefix_bankNumber]
        omega
      rw [atNew,addr,new]
      have read := entrancePaidSquarePrefixProgram_atSource P fallback (List.ofFn old) (List.ofFn squares) (index i) b
      rw [List.length_ofFn,atSquare] at read
      exact read
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_ofFn]
  by_cases inside : j < nv+ns*2
  · rw [dite_eq_left inside]
    exact atIndex ⟨j,inside⟩
  · rw [dite_eq_right inside,List.getElem?_eq_none (by rw [length]; omega)]

end SymPlGH.TwoSorted.NativeSourceOneRoster
