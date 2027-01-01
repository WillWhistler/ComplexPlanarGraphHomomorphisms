module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformRightDoubleSplitQuery
public import SymPlGH.Bridge.Challenge.ChallengeContourRightSplitConcrete

/-!
# Planarity of the physical doubled-right-row splitter

The two halves of each appended right signature are consecutive in
the physical cyclic order. Splitting one row preserves the planar
rotation system, including arity zero. A list induction applies
this step to every appended-label occurrence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

private theorem doubleMarkedRow_length {edgeCount : ℕ}
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length)
    (row : Row edgeCount)
    (hvalid : row.Valid (right ++
      [caiFuRightDoubleSignature (right.get label)]))
    (hmarked : row.label = right.length) :
    row.ports.length = (right.get label).arity +
      (right.get label).arity := by
  obtain ⟨hbound, harity⟩ := hvalid
  have hlookup : (right ++ [caiFuRightDoubleSignature
      (right.get label)]).get ⟨row.label, hbound⟩ =
      caiFuRightDoubleSignature (right.get label) := by
    rw [List.get_eq_getElem, List.getElem_append_right hmarked.ge]
    simp [hmarked]
  rw [hlookup] at harity
  exact harity

private theorem doubleSplitOneRow_isPlane
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length)
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hplane : code.IsPlane)
    (pre post : List (Row code.edgeCount))
    (row : Row code.edgeCount)
    (hrows : code.right = pre ++ row :: post)
    (hvalid : row.Valid (right ++
      [caiFuRightDoubleSignature (right.get label)])) :
    ({code with right :=
      pre ++ caiFuRightDoubleSplitRow right label row ++ post} : RawCode).IsPlane := by
  by_cases hmarked : row.label = right.length
  · let m := (right.get label).arity
    have hlen : row.ports.length = m + m :=
      doubleMarkedRow_length right label row hvalid hmarked
    by_cases hm : m = 0
    · have hzero : row.ports = [] := by
        have hz : row.ports.length = 0 := by omega
        exact List.length_eq_zero_iff.mp hz
      have hrow : row = ⟨right.length, []⟩ := by
        cases row
        simp_all
      subst row
      simpa [caiFuRightDoubleSplitRow, hm, m] using
        rawRightEmptySplit_isPlane code hplane pre post
          right.length label.val (by simpa using hrows)
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have htake : (row.ports.take m).length = m := by
        simp [List.length_take, hlen]
      have hdrop : (row.ports.drop m).length = m := by
        simp [List.length_drop, hlen]
      obtain ⟨a, first, hu⟩ : ∃ a first,
          row.ports.take m = a :: first := by
        cases h : row.ports.take m with
        | nil => rw [h] at htake; simp at htake; omega
        | cons a first => exact ⟨a, first, rfl⟩
      obtain ⟨b, second, hv⟩ : ∃ b second,
          row.ports.drop m = b :: second := by
        cases h : row.ports.drop m with
        | nil => rw [h] at hdrop; simp at hdrop; omega
        | cons b second => exact ⟨b, second, rfl⟩
      have hports : row.ports = (a :: first) ++ (b :: second) := by
        calc
          row.ports = row.ports.take m ++ row.ports.drop m :=
            (List.take_append_drop m row.ports).symm
          _ = _ := by rw [hu, hv]
      have hrow : row = ⟨right.length,
          (a :: first) ++ (b :: second)⟩ := by
        cases row
        simp_all
      have hstep := rawRightConsecutiveSplit_isPlane
        code hleft hright hplane pre post
        right.length label.val a b first second
        (by simpa [hrow] using hrows)
      simp only [caiFuRightDoubleSplitRow, hmarked, ite_true]
      change ({code with right :=
        pre ++ [(⟨label.val, row.ports.take m⟩ : Row code.edgeCount),
          (⟨label.val, row.ports.drop m⟩ : Row code.edgeCount)] ++ post} : RawCode).IsPlane
      rw [hu, hv]
      simpa only [List.append_assoc, List.cons_append,
        List.nil_append] using hstep
  · simp only [caiFuRightDoubleSplitRow, hmarked, ite_false]
    rw [List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [← hrows]
    exact hplane

private theorem doubleSplitPending_isPlane
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length)
    (code : RawCode)
    (pre pending : List (Row code.edgeCount))
    (hvalid : ∀ row ∈ pending,
      row.Valid (right ++
        [caiFuRightDoubleSignature (right.get label)]))
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts (pre ++ pending)).count edge = 1)
    (hplane : ({code with right := pre ++ pending} : RawCode).IsPlane) :
    ({code with right :=
      pre ++ pending.flatMap (caiFuRightDoubleSplitRow right label)} : RawCode).IsPlane := by
  induction pending generalizing pre with
  | nil =>
      simpa using hplane
  | cons row tail ih =>
      have hrow : row.Valid (right ++
          [caiFuRightDoubleSignature (right.get label)]) :=
        hvalid row (by simp)
      have htail : ∀ item ∈ tail,
          item.Valid (right ++
            [caiFuRightDoubleSignature (right.get label)]) := by
        intro item hitem
        exact hvalid item (by simp [hitem])
      let next : RawCode := {code with right :=
        pre ++ caiFuRightDoubleSplitRow right label row ++ tail}
      have hstep : next.IsPlane :=
        doubleSplitOneRow_isPlane right label
          ({code with right := pre ++ row :: tail} : RawCode)
          hleft hright hplane pre tail row rfl hrow
      have hnextPorts : sidePorts next.right =
          sidePorts (pre ++ row :: tail) := by
        simp only [next, sidePorts, List.flatMap_append,
          List.flatMap_cons]
        have hrowPorts :
            List.flatMap Row.ports
              (caiFuRightDoubleSplitRow right label row) = row.ports :=
          caiFuRightDoubleSplitRow_ports right label row
        rw [hrowPorts]
        simp only [List.append_assoc]
      have hnextRight : ∀ edge : Fin next.edgeCount,
          (sidePorts next.right).count edge = 1 := by
        intro edge
        rw [hnextPorts]
        exact hright edge
      have hIH := ih (pre ++ caiFuRightDoubleSplitRow right label row)
        htail (by
          intro edge
          have h := hnextRight edge
          change (sidePorts
            (pre ++ caiFuRightDoubleSplitRow right label row ++ tail)).count edge = 1 at h
          simpa only [List.append_assoc] using h)
        (by simpa [next, List.append_assoc] using hstep)
      simpa only [next, List.flatMap_cons, List.append_assoc] using hIH

/-- Splitting every doubled right row into its two consecutive old
signature rows preserves planar incidence. The proof includes the
empty-arity case, repeated occurrences, loops and parallel edges. -/
theorem caiFuRightDoubleSplitCode_isPlane
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length)
    (code : RawCode)
    (hvalid : ∀ row ∈ code.right,
      row.Valid (right ++
        [caiFuRightDoubleSignature (right.get label)]))
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hplane : code.IsPlane) :
    (caiFuRightDoubleSplitCode right label code).IsPlane := by
  exact doubleSplitPending_isPlane right label code [] code.right
    hvalid hleft (by simpa using hright) (by simpa using hplane)

/-- The literal double of one original right signature is removable
by a single standard-TM2 query over the unrestricted planar EQᶜ
source. The query is exact with correction scalar one. -/
noncomputable def caiFuRightDoubleUnconditionalStructuredFiniteQuery
    (P : Presentation 2)
    (label : Fin P.palette.right.length) :
    StructuredFiniteQuery
      (caiFuEQcRawSourceBitEncoding
        (P.palette.right ++ [caiFuRightDoubleSignature
          (P.palette.right.get label)]))
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      P.bitEncoding P.bitEncoding
      (caiFuEQcRawValue
        (P.palette.right ++ [caiFuRightDoubleSignature
          (P.palette.right.get label)]))
      (caiFuEQcRawValue P.palette.right) :=
  caiFuRightDoubleStructuredFiniteQuery P label (fun input =>
    caiFuRightDoubleSplitCode_isPlane P.palette.right label input.val
      input.property.rightValid input.property.leftOnce
      input.property.rightOnce input.property.plane)

end SymPlGH.Bridge
