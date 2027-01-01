module

public import SymPlGH.Statement.CoordinateHeight
public import Mathlib.Tactic

/-!
# Exact Holant values on empty and singleton domains

On a singleton domain there is one edge assignment, so evaluation is a
product of row weights. On an empty domain with a positive edge count there
is no assignment and the value is zero. These formulas cover disconnected
codes, isolated vertices and nullary signatures without a planarity premise.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical

/-- With a singleton domain, every edge assignment is the constant zero
assignment, so the Holant sum has exactly one term. -/
theorem Presentation.holant_oneDomain_eq_rowWeights_prod
    (P : Presentation 1) (code : RawCode) :
    holant P.palette code =
      (P.rowWeights code (fun _ => (0 : Fin 1))).prod := by
  rw [P.holant_eq_sum_rowWeights]
  classical
  rw [Finset.univ_unique, Finset.sum_singleton]
  congr 1

/-- The only table entry relevant to a signature on the singleton domain. -/
def oneDomainSignatureWeight {K : Type}
    (signature : Signature K 1) : K :=
  signature.table (fun _ => 0)

/-- A total side-label lookup. Well-formed rows always take the present
branch; the zero fallback makes malformed labels harmless to the evaluator. -/
def oneDomainLabelWeight {K : Type} [Zero K]
    (side : List (Signature K 1)) (label : ℕ) : K :=
  if hlabel : label < side.length then
    oneDomainSignatureWeight (side.get ⟨label, hlabel⟩)
  else 0

/-- The weight of a label over a one-element domain is a side value. -/
theorem oneDomainLabelWeight_mem_fieldSideValues
    {K : Type} [Zero K]
    (side : List (Signature K 1)) (label : ℕ) :
    oneDomainLabelWeight side label ∈
      insert (0 : K) (fieldSideValues side) := by
  classical
  unfold oneDomainLabelWeight
  split_ifs with hlabel
  · apply Finset.mem_insert_of_mem
    unfold fieldSideValues
    apply Finset.mem_image.mpr
    exact ⟨⟨⟨label, hlabel⟩, fun _ => 0⟩,
      Finset.mem_univ _, rfl⟩
  · exact Finset.mem_insert_self _ _

/-- Over a one-element domain a row has the weight of its label. -/
theorem rowValue_oneDomain_eq_labelWeight_of_valid
    {K : Type} [Zero K] {e : ℕ}
    (side : List (Signature K 1)) (row : Row e)
    (hvalid : row.Valid side) :
    rowValue side (fun _ => (0 : Fin 1)) row =
      oneDomainLabelWeight side row.label := by
  obtain ⟨hlabel, harity⟩ := hvalid
  simp [rowValue, oneDomainLabelWeight,
    oneDomainSignatureWeight, hlabel, harity]

/-- The complete singleton-domain value is a product of fixed palette
entries selected by side and label. Port locations do not affect it. -/
theorem Presentation.holant_oneDomain_eq_label_product
    (P : Presentation 1) (code : RawCode)
    (hwell : code.WellFormed P.palette) :
    holant P.palette code =
      ((code.left.map
        (fun row => oneDomainLabelWeight P.palette.left row.label)) ++
       (code.right.map
        (fun row => oneDomainLabelWeight P.palette.right row.label))).prod := by
  rw [P.holant_oneDomain_eq_rowWeights_prod]
  congr 1
  unfold Presentation.rowWeights
  congr 1
  · apply List.map_congr_left
    intro row hrow
    exact rowValue_oneDomain_eq_labelWeight_of_valid
      P.palette.left row (hwell.1 row hrow)
  · apply List.map_congr_left
    intro row hrow
    exact rowValue_oneDomain_eq_labelWeight_of_valid
      P.palette.right row (hwell.2.1 row hrow)

/-- The only possible nonzero table entry of an empty-domain signature
comes from arity zero. -/
def zeroDomainSignatureWeight {K : Type} [Zero K]
    (signature : Signature K 0) : K :=
  if harity : signature.arity = 0 then
    signature.table (fun port => (Fin.cast harity port).elim0)
  else 0

/-- A total empty-domain side-label lookup, with zero for absent labels. -/
def zeroDomainLabelWeight {K : Type} [Zero K]
    (side : List (Signature K 0)) (label : ℕ) : K :=
  if hlabel : label < side.length then
    zeroDomainSignatureWeight (side.get ⟨label, hlabel⟩)
  else 0

/-- The weight of a label over the empty domain is a side value. -/
theorem zeroDomainLabelWeight_mem_fieldSideValues
    {K : Type} [Zero K]
    (side : List (Signature K 0)) (label : ℕ) :
    zeroDomainLabelWeight side label ∈
      insert (0 : K) (fieldSideValues side) := by
  classical
  unfold zeroDomainLabelWeight
  split_ifs with hlabel
  · unfold zeroDomainSignatureWeight
    split_ifs with harity
    · apply Finset.mem_insert_of_mem
      unfold fieldSideValues
      apply Finset.mem_image.mpr
      exact ⟨⟨⟨label, hlabel⟩,
        fun port => (Fin.cast harity port).elim0⟩,
        Finset.mem_univ _, rfl⟩
    · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_self _ _

end SymPlGH.Statement
