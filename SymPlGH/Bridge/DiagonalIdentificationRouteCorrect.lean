module

public import SymPlGH.Bridge.DiagonalIdentificationRouteProgram

/-!
# Typed meaning of the numeric identification route

The two printed rows are compared with the finite coordinate maps
used by the semantic identification schedule. This is solely a
numeric/finite-index assertion; no physical crossing or inverse curl
is inferred from the writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

private theorem range_eq_ofFn_val (n : ℕ) :
    List.range n = List.ofFn (fun index : Fin n => index.val) := by
  simp [List.ofFn_eq_map, List.map_coe_finRange_eq_range]

private theorem erase_final_ofFn {α : Type} (left : ℕ)
    (values : Fin (left + 2) → α) :
    (List.ofFn values).eraseIdx (left + 1) =
      List.ofFn (fun earlier : Fin (left + 1) =>
        values earlier.castSucc) := by
  rw [← List.dropLast_eq_eraseIdx (by simp), List.ofFn_succ']
  rw [List.concat_eq_append, List.dropLast_concat]

/-- The route packet's first row is the actual inverse-route table,
and its second row is the reduced label map after identifying the
equal final pair. -/
theorem numericIdentificationRouteStep_ofFn
    (left : ℕ)
    (values : Fin (left + 2) → ℕ)
    (first second : Fin (left + 2)) :
    numericIdentificationRouteStep (List.ofFn values)
        first.val second.val =
      (List.ofFn (fun index : Fin (left + 2) =>
        (deterministicReductionRoute left first second index).val),
       List.ofFn (fun earlier : Fin (left + 1) =>
        values (explicitPermutationLastPair left first second
          earlier.castSucc))) := by
  let p := penultimateIndex left
  let q := finalIndex left
  let firstSwap : Equiv.Perm (Fin (left + 2)) :=
    Equiv.swap p first
  let secondPreimage : Fin (left + 2) := firstSwap.symm second
  have hp : p.val = left := by
    simp [p, penultimateIndex]
  have hq : q.val = left + 1 := by
    simp [q, finalIndex]
  have hfirstTable :
      SymPlGH.Problem.numericSwapList 0
          (List.range (left + 2)) left first.val =
        List.ofFn (fun index : Fin (left + 2) =>
          (firstSwap index).val) := by
    rw [range_eq_ofFn_val]
    simpa [firstSwap, hp] using
      (SymPlGH.Problem.numericSwapList_ofFn 0
        (fun index : Fin (left + 2) => index.val) p first)
  have hsecondPre :
      (SymPlGH.Problem.numericSwapList 0
        (List.range (left + 2)) left first.val)[second.val]?.getD 0 =
          secondPreimage.val := by
    rw [hfirstTable]
    have hs : second.val <
        (List.ofFn (fun index : Fin (left + 2) =>
          (firstSwap index).val)).length := by
      simpa only [List.length_ofFn] using second.isLt
    rw [List.getElem?_eq_getElem hs]
    simp only [List.getElem_ofFn, Option.getD_some]
    simp [secondPreimage, firstSwap, Equiv.symm_swap]
  have hroute' :
      SymPlGH.Problem.numericSwapList 0
        (SymPlGH.Problem.numericSwapList 0
          (List.range (left + 2)) q.val
            secondPreimage.val) p.val first.val =
        List.ofFn (fun index : Fin (left + 2) =>
          (deterministicReductionRoute left first second index).val) := by
    rw [range_eq_ofFn_val]
    rw [SymPlGH.Problem.numericSwapList_ofFn]
    rw [SymPlGH.Problem.numericSwapList_ofFn]
    apply List.ofFn_inj.mpr
    funext index
    simp [deterministicReductionRoute,
      explicitPermutationLastPair, firstSwap,
      secondPreimage, p, q, Equiv.symm_trans,
      Equiv.symm_swap]
  have hroute :
      SymPlGH.Problem.numericSwapList 0
        (SymPlGH.Problem.numericSwapList 0
          (List.range (left + 2)) (left + 1)
            secondPreimage.val) left first.val =
        List.ofFn (fun index : Fin (left + 2) =>
          (deterministicReductionRoute left first second index).val) := by
    simpa only [hp, hq] using hroute'
  have hmoved' :
      SymPlGH.Problem.numericSwapList 0
        (SymPlGH.Problem.numericSwapList 0
          (List.ofFn values) p.val first.val)
        q.val secondPreimage.val =
        List.ofFn (fun index : Fin (left + 2) =>
          values (explicitPermutationLastPair left first second index)) := by
    rw [SymPlGH.Problem.numericSwapList_ofFn]
    rw [SymPlGH.Problem.numericSwapList_ofFn]
    rfl
  have hmoved :
      SymPlGH.Problem.numericSwapList 0
        (SymPlGH.Problem.numericSwapList 0
          (List.ofFn values) left first.val)
        (left + 1) secondPreimage.val =
        List.ofFn (fun index : Fin (left + 2) =>
          values (explicitPermutationLastPair left first second index)) := by
    simpa only [hp, hq] using hmoved'
  have hlen1 : left + 2 - 1 = left + 1 := by omega
  have hlen2 : left + 2 - 2 = left := by omega
  simp only [numericIdentificationRouteStep, List.length_ofFn,
    hlen1, hlen2]
  rw [hsecondPre, hroute, hmoved]
  exact Prod.ext rfl (erase_final_ofFn left _)

end SymPlGH.Bridge
