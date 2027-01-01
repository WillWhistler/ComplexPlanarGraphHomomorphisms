module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityNestedSurvivorRenaming

/-!
# Transporting a joined contour to a printed row

The terminal rotation acts on nested physical survivor darts. Once the
joined contour word is identified with a printed word through the exact
survivor equivalence, its cyclic successor is the printed successor.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source.Permutation

/-- A row in a complete disjoint contour partition retains its exact
cyclic successor when its carrier is renamed by an equivalence. -/
theorem rightEquality_joinedContour_transport_step
    {A B : Type} [DecidableEq A] [DecidableEq B]
    (rows : List (List A)) (joined : List A)
    (hnodup : rows.flatten.Nodup) (hjoined : joined ∈ rows)
    (E : B ≃ A) (printed : List B)
    (hword : joined = printed.map E)
    (x : B) (hx : x ∈ printed) :
    transportPerm E.symm (contourRowsRotation rows) x =
      printed.formPerm x := by
  have hpoint : E x ∈ joined := by
    rw [hword]
    exact List.mem_map_of_mem hx
  apply E.injective
  rw [rightEqualityTransportPerm_apply]
  rw [contourRowsRotation_apply_of_mem_row hnodup hjoined hpoint]
  rw [hword]
  exact PlanarHom.ListRotationErasure.formPerm_map_apply
    E E.injective printed x

/-- Two successive physical head deletions on the joined tails are
the direct printed deletion of their concatenation, in the same order. -/
theorem rightEquality_nestedJoinedWord_eq_printed
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (left right : List (Fin edgeCount × Bool)) :
    let first := rightEqualityFirstEdge edgeCount blockStart hbinary
    let middle := rightEqualitySecondTrueSurvivor
      edgeCount blockStart hbinary
    let far := rightEqualitySecondFalseSurvivor
      edgeCount blockStart hbinary
    let eraseFirst := rightEqualityContourSurvivorOption
      (first, false) (first, true)
    let eraseSecond := rightEqualityContourSurvivorOption middle far
    let rename := fun old : Fin edgeCount × Bool =>
      (rightEqualitySurvivingPort edgeCount blockStart
        hbinary old.1).map (fun edge => (edge, old.2))
    let E := rightEqualityTerminalDartEquivTrueFirst
      edgeCount blockStart hbinary
    ((left.filterMap eraseFirst) ++
      (right.filterMap eraseFirst)).filterMap eraseSecond =
      ((left.filterMap rename) ++ (right.filterMap rename)).map E := by
  dsimp only
  rw [List.filterMap_append, List.map_append]
  exact congrArg₂ List.append
    (rightEquality_nestedSurvivorWord_eq_printed
      edgeCount blockStart hbinary left)
    (rightEquality_nestedSurvivorWord_eq_printed
      edgeCount blockStart hbinary right)

/-- The joined row of the two physical nonloop contractions is
literally the printed fused variable row under the exact terminal
dart equivalence. The source contour rotation and duplicate-free
partition are retained for the subsequent planarity comparison. -/
theorem rightEquality_rawSelectedContour_joinedPrintedWord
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
    let eraseFirst := rightEqualityContourSurvivorOption
      (e₀, false) (e₀, true)
    let eraseSecond := rightEqualityContourSurvivorOption
      (rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary)
      (rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary)
    let E := rightEqualityTerminalDartEquivTrueFirst
      base.edgeCount blockStart hbinary
    ∃ (left right : List (Dart base))
        (other : List (List (Dart base))),
      contourRowsRotation (rightEqualityRawDartRows base) =
        contourRowsRotation
          (((e₀, false) :: left) ::
            ((e₀, true) :: [(e₁, true)]) ::
            ((e₁, false) :: right) :: other) ∧
      ((((e₀, false) :: left) ::
        ((e₀, true) :: [(e₁, true)]) ::
        ((e₁, false) :: right) :: other).flatten).Nodup ∧
      ((left.filterMap eraseFirst) ++
        (right.filterMap eraseFirst)).filterMap eraseSecond =
        ((rightEqualityCutAfterPort base.edgeCount blockStart hbinary
            (base.left.get first).ports e₀ ++
          rightEqualityCutAfterPort base.edgeCount blockStart hbinary
            (base.left.get second).ports e₁).map
              (fun edge => (edge, false))).map E := by
  dsimp only
  obtain ⟨left, right, other, hleftRot, hrightRot,
    hrot, hn, hcutFirst, hcutSecond⟩ :=
    rightEquality_rawSelectedContour_exactCuts
      base blockStart hbinary selected first second hne
      hleftCount hrightCount hselected hfirst hsecond
  refine ⟨left, right, other, hrot, hn, ?_⟩
  rw [rightEquality_nestedJoinedWord_eq_printed]
  simp only [List.map_append]
  have hleftSide : ∀ old ∈ left, old.2 = false := by
    intro old hold
    have hmem := hleftRot.perm.mem_iff.mpr
      (List.mem_cons_of_mem _ hold)
    obtain ⟨edge, _, heq⟩ := List.mem_map.mp hmem
    exact (congrArg Prod.snd heq).symm
  have hrightSide : ∀ old ∈ right, old.2 = false := by
    intro old hold
    have hmem := hrightRot.perm.mem_iff.mpr
      (List.mem_cons_of_mem _ hold)
    obtain ⟨edge, _, heq⟩ := List.mem_map.mp hmem
    exact (congrArg Prod.snd heq).symm
  have hleftRename :
      left.filterMap (fun old =>
        (rightEqualitySurvivingPort base.edgeCount blockStart
          hbinary old.1).map (fun edge => (edge, old.2))) =
      left.filterMap (fun old =>
        (rightEqualitySurvivingPort base.edgeCount blockStart
          hbinary old.1).map (fun edge => (edge, false))) := by
    apply List.filterMap_congr rfl
    intro old hold
    rw [hleftSide old hold]
  have hrightRename :
      right.filterMap (fun old =>
        (rightEqualitySurvivingPort base.edgeCount blockStart
          hbinary old.1).map (fun edge => (edge, old.2))) =
      right.filterMap (fun old =>
        (rightEqualitySurvivingPort base.edgeCount blockStart
          hbinary old.1).map (fun edge => (edge, false))) := by
    apply List.filterMap_congr rfl
    intro old hold
    rw [hrightSide old hold]
  rw [hleftRename, hrightRename]
  rw [hcutFirst, hcutSecond]

end SymPlGH.Bridge
