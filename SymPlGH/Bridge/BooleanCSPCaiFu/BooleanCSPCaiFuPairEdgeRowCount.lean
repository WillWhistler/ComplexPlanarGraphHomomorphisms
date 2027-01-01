module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairEdgeAssignmentReindex

/-!
# Counting selected physical edges in one parity row

Unit incidence identifies exactly one left row and one ordered port
for each physical edge. These counting lemmas turn the computable
selected-edge mask into the two row indicators in the paid pair-chord
value formula.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped BigOperators

/-- In one left row the occurrence count of a named edge is one at
its unique row-port location, and zero on every other row. -/
theorem caiFuSingleEdge_rowPortCount
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (edge : Fin base.edgeCount)
    (row : Fin base.left.length) :
    (∑ port : Fin (base.left.get row).ports.length,
      if (base.left.get row).ports.get port = edge then 1 else 0) =
      if row = ((sidePortEquiv base.left hleft).symm edge).1
      then 1 else 0 := by
  let site := (sidePortEquiv base.left hleft).symm edge
  have hsite : edgeAt base.left site = edge :=
    (sidePortEquiv base.left hleft).apply_symm_apply edge
  have hinj := (edgeAt_bijective base.left hleft).1
  change (∑ port : Fin (base.left.get row).ports.length,
      if (base.left.get row).ports.get port = edge then 1 else 0) =
      if row = site.1 then 1 else 0
  by_cases hrow : row = site.1
  · subst row
    have hpoint (port : Fin (base.left.get site.1).ports.length) :
        ((base.left.get site.1).ports.get port = edge) ↔
          port = site.2 := by
      constructor
      · intro h
        have heq : (⟨site.1, port⟩ : RowPort base.left) =
            site :=
          hinj (by simpa [edgeAt] using h.trans hsite.symm)
        exact eq_of_heq ((Sigma.mk.inj_iff.mp heq).2)
      · intro h
        subst port
        exact hsite
    simp only [hpoint]
    simp
  · have hnone (port : Fin (base.left.get row).ports.length) :
        (base.left.get row).ports.get port ≠ edge := by
      intro h
      have heq : (⟨row, port⟩ : RowPort base.left) = site :=
        hinj (by simpa [edgeAt] using h.trans hsite.symm)
      exact hrow (congrArg Sigma.fst heq)
    simp only [ite_eq_right hrow]
    apply Finset.sum_eq_zero
    intro port _
    have hne : base.left[row.val].ports[port.val] ≠ edge :=
      hnone port
    simp [hne]

/-- Two distinct selected edge names contribute one mask bit at
each of their unique left rows. If those rows coincide, the row
receives two bits and hence no net parity change. -/
theorem caiFuPairEdges_rowMaskWeight
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (first second : Fin base.edgeCount)
    (hneq : first ≠ second)
    (row : Fin base.left.length) :
    caiFuMaskWeight
      (fun port : Fin (base.left.get row).ports.length =>
        decide ((base.left.get row).ports.get port = first ∨
          (base.left.get row).ports.get port = second)) =
      (if row = ((sidePortEquiv base.left hleft).symm first).1
       then 1 else 0) +
      (if row = ((sidePortEquiv base.left hleft).symm second).1
       then 1 else 0) := by
  have hpoint (port : Fin (base.left.get row).ports.length) :
      (if decide ((base.left.get row).ports.get port = first ∨
          (base.left.get row).ports.get port = second)
       then 1 else 0) =
      (if (base.left.get row).ports.get port = first then 1 else 0) +
        (if (base.left.get row).ports.get port = second then 1 else 0) := by
    let value := base.left[row.val].ports[port.val]
    change (if decide (value = first ∨ value = second)
      then 1 else 0) =
      (if value = first then 1 else 0) +
        (if value = second then 1 else 0)
    by_cases hfirst : value = first
    · have hsecond : value ≠ second := by
        intro heq
        exact hneq (hfirst.symm.trans heq)
      simp [hfirst, hneq]
    · by_cases hsecond : value = second <;>
        simp [hfirst, hsecond, hneq.symm]
  unfold caiFuMaskWeight
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib,
    caiFuSingleEdge_rowPortCount base hleft first row,
    caiFuSingleEdge_rowPortCount base hleft second row]

/-- Exact parity change on one left row after the two-edge assignment
reindexing. The selected left rows may coincide; their two indicator
terms then cancel modulo two. -/
theorem caiFuPairEdges_leftRowWeight_mod_two
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (first second : Fin base.edgeCount)
    (hneq : first ≠ second)
    (row : Fin base.left.length)
    (bits : Fin base.edgeCount → Fin 2) :
    booleanHammingWeight
      (fun port : Fin (base.left.get row).ports.length =>
        caiFuPairFlipEdgeAssignment first second bits
          ((base.left.get row).ports.get port)) % 2 =
      (booleanHammingWeight
          (fun port : Fin (base.left.get row).ports.length =>
            bits ((base.left.get row).ports.get port)) +
        (if row = ((sidePortEquiv base.left hleft).symm first).1
         then 1 else 0) +
        (if row = ((sidePortEquiv base.left hleft).symm second).1
         then 1 else 0)) % 2 := by
  rw [caiFuPairFlipEdgeAssignment_rowWeight_mod_two,
    caiFuPairEdges_rowMaskWeight base hleft first second hneq row]
  simp only [Nat.add_assoc]

/-- Field-valued row acceptance after the two selected physical
edge variables are changed. -/
theorem caiFuPairEdges_leftRowValue
    {F : Type} [Field F]
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (first second : Fin base.edgeCount)
    (hneq : first ≠ second)
    (row : Fin base.left.length)
    (bits : Fin base.edgeCount → Fin 2) :
    caiFuEvenParityRowValue (F := F)
      (caiFuPairFlipEdgeAssignment first second bits)
      (base.left.get row) =
      if (booleanHammingWeight
          (fun port : Fin (base.left.get row).ports.length =>
            bits ((base.left.get row).ports.get port)) +
        (if row = ((sidePortEquiv base.left hleft).symm first).1
         then 1 else 0) +
        (if row = ((sidePortEquiv base.left hleft).symm second).1
         then 1 else 0)) % 2 = 0
      then 1 else 0 := by
  unfold caiFuEvenParityRowValue
  rw [caiFuPairEdges_leftRowWeight_mod_two base hleft
    first second hneq row bits]

end SymPlGH.Bridge
