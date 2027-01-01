module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityContourTwoStep

/-!
# Selected row decomposition for EQ₂ contraction

A physical raw code stores rows in shore-major order. The two-edge
contour theorem expects the first variable row, selected equality row,
and second variable row at the front, each cyclically cut at its
selected dart. This file supplies that row reordering without changing
the rotation, including equal labels and empty unrelated rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source.Permutation
open SymPlGH.Statement

variable {A : Type} [DecidableEq A]

/-- Extract any three pairwise distinct row values, preserving all
other rows and their multiplicities. -/
theorem rightEquality_rows_perm_three_front
    (rows : List (List A)) (first middle last : List A)
    (hfirst : first ∈ rows)
    (hmiddle : middle ∈ rows)
    (hlast : last ∈ rows)
    (hfm : first ≠ middle)
    (hfl : first ≠ last)
    (hml : middle ≠ last) :
    ∃ other, rows.Perm (first :: middle :: last :: other) := by
  have hpFirst := List.perm_cons_erase hfirst
  have hmTail : middle ∈ rows.erase first := by
    rcases List.mem_cons.mp (hpFirst.mem_iff.mp hmiddle) with heq | h
    · exact False.elim (hfm heq.symm)
    · exact h
  have hpMiddle := List.perm_cons_erase hmTail
  have hlTail : last ∈ rows.erase first := by
    rcases List.mem_cons.mp (hpFirst.mem_iff.mp hlast) with heq | h
    · exact False.elim (hfl heq.symm)
    · exact h
  have hlRest : last ∈ (rows.erase first).erase middle := by
    rcases List.mem_cons.mp (hpMiddle.mem_iff.mp hlTail) with heq | h
    · exact False.elim (hml heq.symm)
    · exact h
  have hpLast := List.perm_cons_erase hlRest
  refine ⟨((rows.erase first).erase middle).erase last, ?_⟩
  exact hpFirst.trans ((List.Perm.cons _ hpMiddle).trans
    (List.Perm.cons _ (List.Perm.cons _ hpLast)))

omit [DecidableEq A] in
/-- Cut a nonempty cyclic word so a chosen member becomes its head.
The tail is the suffix after that member followed by the old prefix. -/
theorem rightEquality_row_exists_headCut
    (row : List A) (head : A) (hhead : head ∈ row) :
    ∃ tail : List A, row ~r head :: tail := by
  obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hhead
  refine ⟨post ++ pre, ?_⟩
  simpa only [List.cons_append, List.append_assoc] using
    (List.isRotated_append : (pre ++ (head :: post)) ~r
      ((head :: post) ++ pre))

/-- Three physical rows may be moved to the front and cyclically
cut at their chosen darts without changing the full row rotation. -/
theorem rightEquality_contourRotation_three_headCuts
    (rows : List (List A))
    (first middle last : List A)
    (a b c d : A)
    (hfirst : first ∈ rows)
    (hmiddle : middle ∈ rows)
    (hlast : last ∈ rows)
    (hfm : first ≠ middle)
    (hfl : first ≠ last)
    (hml : middle ≠ last)
    (ha : a ∈ first)
    (hmiddleWord : middle = [b, c])
    (hd : d ∈ last)
    (hnodup : rows.flatten.Nodup) :
    ∃ (left right : List A) (other : List (List A)),
      first ~r a :: left ∧
      last ~r d :: right ∧
      contourRowsRotation rows =
        contourRowsRotation
          ((a :: left) :: (b :: [c]) :: (d :: right) :: other) ∧
      ((a :: left) :: (b :: [c]) :: (d :: right) :: other).flatten.Nodup := by
  obtain ⟨other, hperm⟩ :=
    rightEquality_rows_perm_three_front rows first middle last
      hfirst hmiddle hlast hfm hfl hml
  obtain ⟨left, hcutFirst⟩ :=
    rightEquality_row_exists_headCut first a ha
  obtain ⟨right, hcutLast⟩ :=
    rightEquality_row_exists_headCut last d hd
  refine ⟨left, right, other, hcutFirst, hcutLast, ?_, ?_⟩
  · calc
      contourRowsRotation rows =
          contourRowsRotation (first :: middle :: last :: other) :=
        contourRowsRotation_eq_of_perm hperm hnodup
      _ = contourRowsRotation
          ((a :: left) :: (b :: [c]) :: (d :: right) :: other) := by
        rw [contourRowsRotation_cons, contourRowsRotation_cons,
          contourRowsRotation_cons,
          List.formPerm_eq_of_isRotated
            ((List.nodup_flatten.mp
              (hperm.flatten.nodup_iff.mp hnodup)).1 _
                List.mem_cons_self) hcutFirst,
          hmiddleWord,
          List.formPerm_eq_of_isRotated
            ((List.nodup_flatten.mp
              (hperm.flatten.nodup_iff.mp hnodup)).1 _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  List.mem_cons_self))) hcutLast]
        rfl
  · have hn := hperm.flatten.nodup_iff.mp hnodup
    have hpFirst := hcutFirst.perm
    have hpLast := hcutLast.perm
    have hpMiddle : middle.Perm (b :: [c]) := by rw [hmiddleWord]
    have hp : (first ++ middle ++ last ++ other.flatten).Perm
        ((a :: left) ++ (b :: [c]) ++ (d :: right) ++ other.flatten) := by
      simpa only [List.append_assoc] using
        (((hpFirst.append hpMiddle).append hpLast).append
          (List.Perm.refl other.flatten))
    simpa only [List.flatten_cons, List.append_assoc] using
      (hp.nodup_iff.mp (by
        simpa only [List.flatten_cons, List.append_assoc] using hn))

/-- The selected binary equality occurrence gives three literal,
distinct physical contour rows. Unit incidence distinguishes the two
left rows even when their labels and nonselected ports agree. -/
theorem rightEquality_rawSelectedContour_headCuts
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hne : first ≠ second)
    (hleftCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hrightCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hselected : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1])
    (hfirst : rightEqualityFirstEdge base.edgeCount blockStart hbinary ∈
      (base.left.get first).ports)
    (hsecond : rightEqualitySecondEdge base.edgeCount blockStart hbinary ∈
      (base.left.get second).ports) :
    let e₀ := rightEqualityFirstEdge base.edgeCount blockStart hbinary
    let e₁ := rightEqualitySecondEdge base.edgeCount blockStart hbinary
    ∃ (left right : List (Dart base)) (other : List (List (Dart base))),
      (base.left.get first).ports.map (fun edge => (edge, false)) ~r
        (e₀, false) :: left ∧
      (base.left.get second).ports.map (fun edge => (edge, false)) ~r
        (e₁, false) :: right ∧
      contourRowsRotation (rightEqualityRawDartRows base) =
        contourRowsRotation
          (((e₀, false) :: left) ::
            ((e₀, true) :: [(e₁, true)]) ::
            ((e₁, false) :: right) :: other) ∧
      ((((e₀, false) :: left) ::
        ((e₀, true) :: [(e₁, true)]) ::
        ((e₁, false) :: right) :: other).flatten).Nodup := by
  dsimp only
  let e₀ := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let e₁ := rightEqualitySecondEdge base.edgeCount blockStart hbinary
  let firstWord : List (Dart base) :=
    (base.left.get first).ports.map (fun edge => (edge, false))
  let middleWord : List (Dart base) :=
    (base.right.get selected).ports.map (fun edge => (edge, true))
  let lastWord : List (Dart base) :=
    (base.left.get second).ports.map (fun edge => (edge, false))
  have hfirstWord : firstWord ∈ rightEqualityRawDartRows base :=
    List.mem_append_left _ (List.mem_map_of_mem (List.get_mem _ first))
  have hmiddleWord : middleWord ∈ rightEqualityRawDartRows base :=
    List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ selected))
  have hlastWord : lastWord ∈ rightEqualityRawDartRows base :=
    List.mem_append_left _ (List.mem_map_of_mem (List.get_mem _ second))
  have ha : (e₀, false) ∈ firstWord := List.mem_map_of_mem hfirst
  have hd : (e₁, false) ∈ lastWord := List.mem_map_of_mem hsecond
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
  have hml : middleWord ≠ lastWord := by
    intro heq
    have hm : (e₁, false) ∈ middleWord := heq.symm ▸ hd
    obtain ⟨edge, _, h⟩ := List.mem_map.mp hm
    have hv := congrArg Prod.snd h
    cases hv
  have hfl : firstWord ≠ lastWord := by
    intro heq
    have hm : (e₀, false) ∈ lastWord := heq ▸ ha
    obtain ⟨edge, hedge, h⟩ := List.mem_map.mp hm
    have hval : edge = e₀ := congrArg Prod.fst h
    have hdis := rawRows_disjoint_of_unitIncidence
      base.left hleftCount first second hne
    exact (List.disjoint_left.mp hdis) hfirst (by simpa only [hval] using hedge)
  have hn := rightEqualityRawDartRows_nodup base hleftCount hrightCount
  exact rightEquality_contourRotation_three_headCuts
    (rightEqualityRawDartRows base) firstWord middleWord lastWord
    (e₀, false) (e₀, true) (e₁, true) (e₁, false)
    hfirstWord hmiddleWord hlastWord hfm hfl hml ha hmiddle hd hn


end SymPlGH.Bridge
