module

public import SymPlGH.Source.Numeric.NumericOrbitTourProgram
public import Mathlib.Data.List.Nodup

/-!
# First occurrences of a covered suffix

If a duplicate-free initial already contains every value of a later
suffix, the framed deduplicator retains exactly that initial. This
is the order-sensitive fact needed to identify the table-length
numeric visit row with one genuine permutation cycle.
-/

@[expose] public section

namespace SymPlGH.Source

/-- A complete nodup initial is unchanged when later visits repeat
only values from that initial. -/
theorem numericFirstOccurrences_append_eq_prefix
    (initial suffix : List ℕ)
    (hnodup : initial.Nodup)
    (hcovered : ∀ value ∈ suffix, value ∈ initial) :
    numericFirstOccurrences (initial ++ suffix) = initial := by
  have hfirst :
      initial.mapIdx
        (fun index value =>
          if index = (initial ++ suffix).idxOf value then
            [value] else []) =
        initial.map (fun value => [value]) := by
    calc
      _ = List.ofFn (fun index : Fin initial.length =>
          [initial[index]]) := by
        rw [List.mapIdx_eq_ofFn]
        apply List.ofFn_inj.mpr
        funext index
        have hmem : initial[index] ∈ initial :=
          List.getElem_mem index.isLt
        have hindex : (initial ++ suffix).idxOf initial[index] =
            index.val := by
          rw [List.idxOf_append_of_mem hmem]
          exact hnodup.idxOf_getElem index.val index.isLt
        have hidx : index.val =
            (initial ++ suffix).idxOf (initial.get index) :=
          hindex.symm
        change (if index.val =
            (initial ++ suffix).idxOf (initial.get index) then
          [initial.get index] else []) = [initial.get index]
        rw [ite_eq_left hidx]
      _ = initial.map (fun value => [value]) := by
        conv_rhs => rw [← List.ofFn_getElem (xs := initial)]
        rw [List.map_ofFn]
        rfl
  have hsecond :
      suffix.mapIdx
        (fun index value =>
          if index + initial.length =
              (initial ++ suffix).idxOf value then
            [value] else []) =
        suffix.map (fun _ => ([] : List ℕ)) := by
    calc
      _ = List.ofFn (fun _ : Fin suffix.length =>
          ([] : List ℕ)) := by
        rw [List.mapIdx_eq_ofFn]
        apply List.ofFn_inj.mpr
        funext index
        have hmem : suffix[index] ∈ suffix :=
          List.getElem_mem index.isLt
        have hprefix : suffix[index] ∈ initial :=
          hcovered _ hmem
        have hindex : (initial ++ suffix).idxOf suffix[index] =
            initial.idxOf suffix[index] :=
          List.idxOf_append_of_mem hprefix
        have hlt : initial.idxOf suffix[index] < initial.length :=
          List.idxOf_lt_length_iff.mpr hprefix
        have hne : index.val + initial.length ≠
            (initial ++ suffix).idxOf suffix[index] := by
          rw [hindex]
          omega
        have hne' : index.val + initial.length ≠
            (initial ++ suffix).idxOf (suffix.get index) := hne
        change (if index.val + initial.length =
            (initial ++ suffix).idxOf (suffix.get index) then
          [suffix.get index] else []) = []
        rw [ite_eq_right hne']
      _ = suffix.map (fun _ => ([] : List ℕ)) := by
        conv_rhs => rw [← List.ofFn_getElem (xs := suffix)]
        rw [List.map_ofFn]
        rfl
  unfold numericFirstOccurrences
  rw [List.mapIdx_append, List.flatten_append,
    hfirst, hsecond]
  have hflatten (items : List ℕ) :
      (items.map fun value => [value]).flatten = items := by
    induction items with
    | nil => rfl
    | cons value rest ih => simp [ih]
  simp [hflatten]

end SymPlGH.Source
