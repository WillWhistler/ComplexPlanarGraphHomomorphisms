module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfLoopContour
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelectedContourDecomposition

/-!
# The two selected cyclic rows of a self equality

For a right equality occurrence `[v,v]`, both selected left darts belong
to the same original variable row.  The source rotation can be presented
with that row cut at its first selected dart and the binary equality row
next to it; the second selected left dart remains in the cut variable tail.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source.Permutation

variable {A : Type} [DecidableEq A]

/-- A duplicate-free row partition may expose two distinct rows in any
order and cyclically cut the first at a chosen member. -/
theorem rightEquality_contourRotation_two_headCuts
    (rows : List (List A)) (first middle : List A)
    (a b c d : A)
    (hfirst : first ∈ rows)
    (hmiddle : middle ∈ rows)
    (hfm : first ≠ middle)
    (ha : a ∈ first)
    (hmiddleWord : middle = [b, c])
    (hd : d ∈ first) (hda : d ≠ a)
    (hnodup : rows.flatten.Nodup) :
    ∃ (left : List A) (other : List (List A)),
      d ∈ left ∧
      first ~r a :: left ∧
      contourRowsRotation rows =
        contourRowsRotation ((a :: left) :: (b :: [c]) :: other) ∧
      (((a :: left) :: (b :: [c]) :: other).flatten).Nodup := by
  have hpFirst := List.perm_cons_erase hfirst
  have hmTail : middle ∈ rows.erase first := by
    rcases List.mem_cons.mp (hpFirst.mem_iff.mp hmiddle) with heq | h
    · exact False.elim (hfm heq.symm)
    · exact h
  have hpMiddle := List.perm_cons_erase hmTail
  let other := (rows.erase first).erase middle
  have hperm : rows.Perm (first :: middle :: other) :=
    hpFirst.trans (List.Perm.cons _ hpMiddle)
  obtain ⟨left, hcut⟩ := rightEquality_row_exists_headCut first a ha
  have hdTail : d ∈ left := by
    have hmem : d ∈ a :: left := hcut.mem_iff.mp hd
    simpa [hda] using hmem
  refine ⟨left, other, hdTail, hcut, ?_, ?_⟩
  · calc
      contourRowsRotation rows =
          contourRowsRotation (first :: middle :: other) :=
        contourRowsRotation_eq_of_perm hperm hnodup
      _ = contourRowsRotation ((a :: left) :: (b :: [c]) :: other) := by
        rw [contourRowsRotation_cons, contourRowsRotation_cons,
          List.formPerm_eq_of_isRotated
            ((List.nodup_flatten.mp
              (hperm.flatten.nodup_iff.mp hnodup)).1 _
                List.mem_cons_self) hcut,
          hmiddleWord]
        rfl
  · have hn := hperm.flatten.nodup_iff.mp hnodup
    have hpFirstCut := hcut.perm
    have hpMiddle : middle.Perm (b :: [c]) := by rw [hmiddleWord]
    have hp : (first ++ middle ++ other.flatten).Perm
        ((a :: left) ++ (b :: [c]) ++ other.flatten) := by
      simpa only [List.append_assoc] using
        ((hpFirstCut.append hpMiddle).append
          (List.Perm.refl other.flatten))
    simpa only [List.flatten_cons, List.append_assoc] using
      (hp.nodup_iff.mp (by
        simpa only [List.flatten_cons, List.append_assoc] using hn))

/-- The repeated-variable source has one selected variable contour,
not two: both selected left darts lie in the same literal row. -/
theorem rightEquality_rawSelfContour_headCut
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (vertex : Fin base.left.length)
    (hleftCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hrightCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hselected : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1])
    (hfirst : rightEqualityFirstEdge base.edgeCount blockStart hbinary ∈
      (base.left.get vertex).ports)
    (hsecond : rightEqualitySecondEdge base.edgeCount blockStart hbinary ∈
      (base.left.get vertex).ports) :
    let e₀ := rightEqualityFirstEdge base.edgeCount blockStart hbinary
    let e₁ := rightEqualitySecondEdge base.edgeCount blockStart hbinary
    ∃ (left : List (Dart base)) (other : List (List (Dart base))),
      (base.left.get vertex).ports.map (fun edge => (edge, false)) ~r
        (e₀, false) :: left ∧
      (e₁, false) ∈ left ∧
      contourRowsRotation (rightEqualityRawDartRows base) =
        contourRowsRotation
          (((e₀, false) :: left) ::
            ((e₀, true) :: [(e₁, true)]) :: other) ∧
      ((((e₀, false) :: left) ::
        ((e₀, true) :: [(e₁, true)]) :: other).flatten).Nodup := by
  dsimp only
  let e₀ := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let e₁ := rightEqualitySecondEdge base.edgeCount blockStart hbinary
  let firstWord : List (Dart base) :=
    (base.left.get vertex).ports.map (fun edge => (edge, false))
  let middleWord : List (Dart base) :=
    (base.right.get selected).ports.map (fun edge => (edge, true))
  have hfirstWord : firstWord ∈ rightEqualityRawDartRows base :=
    List.mem_append_left _ (List.mem_map_of_mem (List.get_mem _ vertex))
  have hmiddleWord : middleWord ∈ rightEqualityRawDartRows base :=
    List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ selected))
  have ha : (e₀, false) ∈ firstWord := List.mem_map_of_mem hfirst
  have hd : (e₁, false) ∈ firstWord := List.mem_map_of_mem hsecond
  have hrightPorts : (base.right.get selected).ports = [e₀, e₁] := by
    apply (List.map_injective_iff.mpr Fin.val_injective)
    simpa [e₀, e₁, rightEqualityFirstEdge, rightEqualitySecondEdge]
      using hselected
  have hmiddle : middleWord = [(e₀, true), (e₁, true)] := by
    change (base.right.get selected).ports.map (fun edge => (edge, true)) = _
    rw [hrightPorts]
    rfl
  have hfm : firstWord ≠ middleWord := by
    intro heq
    have hm : (e₀, false) ∈ middleWord := heq ▸ ha
    obtain ⟨edge, _, h⟩ := List.mem_map.mp hm
    have hv := congrArg Prod.snd h
    cases hv
  have hda : (e₁, false) ≠ (e₀, false) := by
    intro h
    exact (rightEqualityFirstSecondEdge_ne
      base.edgeCount blockStart hbinary) (congrArg Prod.fst h).symm
  have hn := rightEqualityRawDartRows_nodup base hleftCount hrightCount
  obtain ⟨left, other, hmem, hcut, hrot, hnodup⟩ :=
    rightEquality_contourRotation_two_headCuts
      (rightEqualityRawDartRows base) firstWord middleWord
      (e₀, false) (e₀, true) (e₁, true) (e₁, false)
      hfirstWord hmiddleWord hfm ha hmiddle hd hda hn
  exact ⟨left, other, hcut, hmem, hrot, hnodup⟩

end SymPlGH.Bridge
