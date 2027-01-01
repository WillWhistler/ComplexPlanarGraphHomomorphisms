module

public import SymPlGH.Problem.Binary.BinaryMixedTraceSelectedLoopSum

/-!
# Selected trace sites among unchanged mixed sites

This finite product identity is the local value step for a mixed roster
containing an original signature and its two-port loop trace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH.Statement
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

private theorem selectedMixedProduct_split
    {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    (selected : Finset V) (f : selected → K) (outside : V → K) :
    (∏ v : V, if h : v ∈ selected then f ⟨v, h⟩ else outside v) =
      (∏ v : selected, f v) *
        (∏ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ selected),
          outside v) := by
  rw [← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ : Finset V) (fun v => v ∈ selected)
    (fun v => if h : v ∈ selected then f ⟨v, h⟩ else outside v)]
  congr 1
  · simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.prod_subtype (p := fun v : V => v ∈ selected)
      selected (by simp) (fun v =>
        if h : v ∈ selected then f ⟨v, h⟩ else outside v)]
    apply Finset.prod_congr rfl
    intro v _
    simp [v.property]
  · apply Finset.prod_congr rfl
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp [hv]

/-- The loop-bit sum changes exactly the selected local factors and
leaves every other site intact, even at an isolated vertex. -/
theorem binarySelectedLoop_mixedFactorProduct
    {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    (selected : Finset V) (f : Statement.Signature K 2)
    (count : V → ℕ) :
    (∑ loop : selected → Fin 2,
      ∏ v : V,
        if h : v ∈ selected then
          binarySignatureCoordinate f
            (count v + if loop ⟨v, h⟩ = 1 then 2 else 0)
        else binarySignatureCoordinate f (count v)) =
      ∏ v : V,
        if v ∈ selected then
          binarySignatureCoordinate f (count v) +
            binarySignatureCoordinate f (count v + 2)
        else binarySignatureCoordinate f (count v) := by
  let outside : V → K := fun v => binarySignatureCoordinate f (count v)
  let term (loop : selected → Fin 2) (v : selected) : K :=
    binarySignatureCoordinate f
      (count v.1 + if loop v = 1 then 2 else 0)
  have split (loop : selected → Fin 2) :
      (∏ v : V, if h : v ∈ selected then term loop ⟨v, h⟩ else outside v) =
        (∏ v : selected, term loop v) *
          (∏ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ selected),
            outside v) := selectedMixedProduct_split selected (term loop) outside
  simp_rw [show ∀ loop : selected → Fin 2,
    (∏ v : V,
      if h : v ∈ selected then
        binarySignatureCoordinate f
          (count v + if loop ⟨v, h⟩ = 1 then 2 else 0)
      else binarySignatureCoordinate f (count v)) =
      (∏ v : selected, term loop v) *
        (∏ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ selected),
          outside v) from split]
  rw [← Finset.sum_mul]
  have sum :
      (∑ loop : selected → Fin 2, ∏ v : selected, term loop v) =
        ∏ v : selected,
          (binarySignatureCoordinate f (count v.1) +
            binarySignatureCoordinate f (count v.1 + 2)) := by
    simpa only [term] using binarySelectedLoop_factorProduct selected f count
  rw [sum]
  rw [← selectedMixedProduct_split selected
    (fun v => binarySignatureCoordinate f (count v.1) +
      binarySignatureCoordinate f (count v.1 + 2)) outside]
  simp [outside]

end SymPlGH.GHStatement
