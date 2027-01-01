module

public import SymPlGH.Bridge.CanonicalFeatureOrderNodup
public import SymPlGH.Bridge.PhysicalPositiveWordActionStepProgram

/-!
# Ordered finite sums for physical action rows

The canonical bounded-feature order is complete and duplicate-free.
Consequently a physical field dot product over that row is the
ordinary matrix-vector sum over the bounded feature type. This is
the semantic bridge from the printed action step to the supplied
generator action; no runtime assertion about a word fold is used.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

private theorem sum_over_complete_order
    {I F : Type} [Fintype I] [DecidableEq I]
    [AddCommMonoid F]
    (order : List I) (hnodup : order.Nodup)
    (hcover : ∀ i : I, i ∈ order)
    (f : I → F) :
    (order.map f).sum = ∑ i : I, f i := by
  have hfin : order.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr
      (fun i => List.mem_toFinset.mpr (hcover i))
  rw [← List.sum_toFinset f hnodup, hfin]

/-- A literal dot product in any complete distinct coordinate order
equals the corresponding finite matrix-vector sum. -/
theorem fieldListDotProductProgram_run_complete_order
    {d : ℕ} (P : Presentation d)
    {I : Type} [Fintype I] [DecidableEq I]
    (order : List I) (hnodup : order.Nodup)
    (hcover : ∀ i : I, i ∈ order)
    (row vector : I → P.K) :
    P.fieldListDotProductProgram.run
        (order.map row, order.map vector) =
      ∑ i : I, row i * vector i := by
  rw [P.fieldListDotProductProgram_run_zip _ _ (by simp)]
  have hzip (xs : List I) :
      (((xs.map row).zip (xs.map vector)).map
        fun pair => pair.1 * pair.2) =
      xs.map (fun i => row i * vector i) := by
    induction xs with
    | nil => rfl
    | cons i rest ih => simp [ih]
  rw [hzip order]
  exact sum_over_complete_order order hnodup hcover _

/-- The complete restricted physical table is the supplied action
matrix serialized in the canonical typed feature order. -/
theorem canonicalRestrictedActionTableProgram_eq_ordered
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (generators : A → Matrix X X P.K)
    (a : A) (n : ℕ) :
    let order := boundedFeatureCoordinateOrder (C := X × X) n
    (canonicalRestrictedActionTableProgram P
      (generators a)).run n =
        order.map (fun source =>
          order.map (fun target =>
            (canonicalPrintedActionTable P generators n).entries a
              source target)) := by
  intro order
  let table := (canonicalRestrictedActionTableProgram P
    (generators a)).run n
  apply List.ext_getElem
  · simpa only [List.length_map] using
      canonicalRestrictedActionTableProgram_height
        P (generators a) n
  · intro i hi hi'
    let fi : Fin order.length := ⟨i, by simpa [order] using hi'⟩
    have hrowmem : table[i] ∈ table := List.getElem_mem hi
    have hwidth := canonicalRestrictedActionTableProgram_width
      P (generators a) n table[i] hrowmem
    apply List.ext_getElem
    · change table[i].length =
        (order.map (fun source =>
          order.map (fun target =>
            (canonicalPrintedActionTable P generators n).entries a
              source target)))[i].length
      rw [List.getElem_map, List.length_map]
      exact hwidth
    · intro j hj hj'
      let fj : Fin order.length := ⟨j, by simpa [order] using hj'⟩
      have hcell := canonicalRestrictedActionTableProgram_supplied_cell
        P generators a n fi fj
      change i < ((canonicalRestrictedActionTableProgram P
        (generators a)).run n).length at hi
      change j < (((canonicalRestrictedActionTableProgram P
        (generators a)).run n)[i]).length at hj
      dsimp only [fi, fj] at hcell
      rw [List.getElem?_eq_getElem hi] at hcell
      simp only [Option.getD_some] at hcell
      rw [List.getElem?_eq_getElem hj] at hcell
      simp only [Option.getD_some] at hcell
      simpa only [List.getElem_map, List.get_eq_getElem,
        fi, fj, table, order] using hcell

/-- One physical generator step computes precisely the supplied
bounded-feature linear action on a row serialized in canonical
coordinate order. -/
theorem physicalPositiveWordActionStepProgram_run_semantic
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (a : A) (n : ℕ)
    (vector : BoundedMonomialExponent (X × X) n → P.K) :
    let order := boundedFeatureCoordinateOrder (C := X × X) n
    (physicalPositiveWordActionStepProgram P aEncoding
      generators).run ((n, order.map vector), a) =
        (n, order.map
          ((canonicalPrintedActionTable P generators n).action a
            vector)) := by
  classical
  intro order
  rw [physicalPositiveWordActionStepProgram_run,
    canonicalRestrictedActionTableProgram_eq_ordered,
    physicalActionMatrixVectorProgram_run]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro source _
  change P.fieldListDotProductProgram.run
      (order.map (fun target =>
        (canonicalPrintedActionTable P generators n).entries a
          source target), order.map vector) =
    ((canonicalPrintedActionTable P generators n).action a
      vector) source
  rw [fieldListDotProductProgram_run_complete_order P
    order (boundedFeatureCoordinateOrder_nodup n)
    (boundedFeatureCoordinateOrder_cover n)
    (fun target =>
      (canonicalPrintedActionTable P generators n).entries a
        source target) vector]
  simp [SuppliedBoundedMatrixActionTable.action,
    Matrix.mulVec, dotProduct]

end SymPlGH.Bridge
