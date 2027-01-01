module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityExactCyclicHeadCut

/-!
# Tagged selected EQ₂ port cut

The contour contraction works with shore-tagged darts; the raw CSP
printer works with numbered edge rows. This file proves that the
selected tagged contour tail, after deleting and renumbering the two
EQ₂ edges, is exactly the printer's post-port cut word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source.Permutation

private theorem rightEquality_idxOf_taggedFalse
    {n : ℕ} (ports : List (Fin n)) (selected : Fin n) :
    (ports.map (fun edge => (edge, false))).idxOf (selected, false) =
      ports.idxOf selected := by
  induction ports with
  | nil => rfl
  | cons edge rest ih =>
      simp only [List.map_cons, List.idxOf_cons]
      by_cases h : edge = selected
      · subst edge
        simp
      · have ht : (edge, false) ≠ (selected, false) := by
          intro heq
          exact h (congrArg Prod.fst heq)
        simp [beq_iff_eq, h, ht, ih]

private theorem rightEquality_rotateLeft_taggedFalse
    {n : ℕ} (ports : List (Fin n)) (cut : ℕ)
    (hcut : cut ≤ ports.length) :
    (ports.map (fun edge => (edge, false))).rotateLeft cut =
      (ports.rotateLeft cut).map (fun edge => (edge, false)) := by
  rw [rightEquality_rotateLeft_eq_drop_append_take
    (ports.map (fun edge => (edge, false))) cut (by simpa using hcut),
    rightEquality_rotateLeft_eq_drop_append_take ports cut hcut]
  simp

private theorem rightEquality_filterMap_taggedFalse
    {n m : ℕ} (ports : List (Fin n))
    (rename : Fin n → Option (Fin m)) :
    (ports.map (fun edge => (edge, false))).filterMap
        (fun dart => (rename dart.1).map (fun edge => (edge, false))) =
      (ports.filterMap rename).map (fun edge => (edge, false)) := by
  induction ports with
  | nil => rfl
  | cons edge rest ih =>
      simp only [List.map_cons, List.filterMap_cons]
      cases h : rename edge with
      | none => simpa [h] using ih
      | some name => simp [ih]

/-- The physical printer's exact cut word is the tagged contour tail
after the selected head is removed. The same statement applies to
either of the two selected EQ₂ edges. -/
theorem rightEquality_taggedHeadCut_eq_physicalCut
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount))
    (selected : Fin edgeCount)
    (hnodup : ports.Nodup)
    (hselected : selected ∈ ports)
    (hremoved : rightEqualitySurvivingPort
      edgeCount blockStart hbinary selected = none)
    (tail : List (Fin edgeCount × Bool))
    (hcut : ports.map (fun edge => (edge, false)) ~r
      (selected, false) :: tail) :
    tail.filterMap
        (fun dart =>
          (rightEqualitySurvivingPort edgeCount blockStart
            hbinary dart.1).map (fun edge => (edge, false))) =
      (rightEqualityCutAfterPort edgeCount blockStart hbinary
        ports selected).map (fun edge => (edge, false)) := by
  let tagged := ports.map (fun edge => (edge, false))
  let rename : Fin edgeCount × Bool →
      Option (Fin (edgeCount - 2) × Bool) :=
    fun dart =>
      (rightEqualitySurvivingPort edgeCount blockStart
        hbinary dart.1).map (fun edge => (edge, false))
  have htagN : tagged.Nodup :=
    hnodup.map (by intro a b h; exact congrArg Prod.fst h)
  have htagMem : (selected, false) ∈ tagged :=
    List.mem_map_of_mem hselected
  have hremove : rename (selected, false) = none := by
    simp [rename, hremoved]
  have htail := rightEquality_nodupHeadCut_filterMap
    tagged htagN (selected, false) htagMem tail hcut rename hremove
  have hidx : tagged.idxOf (selected, false) = ports.idxOf selected :=
    rightEquality_idxOf_taggedFalse ports selected
  have hcutBound : ports.idxOf selected + 1 ≤ ports.length := by
    have hlt := List.idxOf_lt_length_iff.mpr hselected
    omega
  have hrotate :
      tagged.rotateLeft (tagged.idxOf (selected, false) + 1) =
        (ports.rotateLeft (ports.idxOf selected + 1)).map
          (fun edge => (edge, false)) := by
    rw [hidx]
    exact rightEquality_rotateLeft_taggedFalse
      ports _ hcutBound
  change tail.filterMap rename =
    (rightEqualityCutAfterPort edgeCount blockStart hbinary
      ports selected).map (fun edge => (edge, false))
  rw [htail, hrotate]
  simpa only [rightEqualityCutAfterPort,
    rightEqualitySurvivingPorts] using
    rightEquality_filterMap_taggedFalse
      (ports.rotateLeft (ports.idxOf selected + 1))
      (rightEqualitySurvivingPort edgeCount blockStart hbinary)

/-- For a selected distinct-variable EQ₂ occurrence, the two
existential contour tails are exactly the two concrete printed cut
words after survivor renumbering. This is the row equation needed to
identify the terminal physical rotation with the splice RawCode. -/
theorem rightEquality_rawSelectedContour_exactCuts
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
    let rename : Dart base →
        Option (Fin (base.edgeCount - 2) × Bool) :=
      fun dart =>
        (rightEqualitySurvivingPort base.edgeCount blockStart
          hbinary dart.1).map (fun edge => (edge, false))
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
        ((e₁, false) :: right) :: other).flatten).Nodup ∧
      left.filterMap rename =
        (rightEqualityCutAfterPort base.edgeCount blockStart hbinary
          (base.left.get first).ports e₀).map
            (fun edge => (edge, false)) ∧
      right.filterMap rename =
        (rightEqualityCutAfterPort base.edgeCount blockStart hbinary
          (base.left.get second).ports e₁).map
            (fun edge => (edge, false)) := by
  dsimp only
  let e₀ := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let e₁ := rightEqualitySecondEdge base.edgeCount blockStart hbinary
  let rename : Dart base →
      Option (Fin (base.edgeCount - 2) × Bool) :=
    fun dart =>
      (rightEqualitySurvivingPort base.edgeCount blockStart
        hbinary dart.1).map (fun edge => (edge, false))
  obtain ⟨left, right, other, hcutFirst, hcutSecond, hrot, hn⟩ :=
    rightEquality_rawSelectedContour_headCuts base blockStart hbinary
      selected first second hne hleftCount hrightCount
      hselected hfirst hsecond
  refine ⟨left, right, other, hcutFirst, hcutSecond, hrot, hn, ?_, ?_⟩
  · have htagN :
        ((base.left.get first).ports.map
          (fun edge => (edge, false))).Nodup :=
      (List.nodup_flatten.mp
        (rightEqualityRawDartRows_nodup base
          hleftCount hrightCount)).1 _
        (List.mem_append_left _
          (List.mem_map_of_mem (List.get_mem _ first)))
    have hportN : (base.left.get first).ports.Nodup :=
      List.Nodup.of_map _ htagN
    have hremoved : rightEqualitySurvivingPort
        base.edgeCount blockStart hbinary e₀ = none := by
      simp [rightEqualitySurvivingPort, e₀,
        rightEqualityFirstEdge]
    exact rightEquality_taggedHeadCut_eq_physicalCut
      base.edgeCount blockStart hbinary
      (base.left.get first).ports e₀ hportN hfirst hremoved
      left hcutFirst
  · have htagN :
        ((base.left.get second).ports.map
          (fun edge => (edge, false))).Nodup :=
      (List.nodup_flatten.mp
        (rightEqualityRawDartRows_nodup base
          hleftCount hrightCount)).1 _
        (List.mem_append_left _
          (List.mem_map_of_mem (List.get_mem _ second)))
    have hportN : (base.left.get second).ports.Nodup :=
      List.Nodup.of_map _ htagN
    have hremoved : rightEqualitySurvivingPort
        base.edgeCount blockStart hbinary e₁ = none := by
      simp [rightEqualitySurvivingPort, e₁,
        rightEqualitySecondEdge]
    exact rightEquality_taggedHeadCut_eq_physicalCut
      base.edgeCount blockStart hbinary
      (base.left.get second).ports e₁ hportN hsecond hremoved
      right hcutSecond


end SymPlGH.Bridge
