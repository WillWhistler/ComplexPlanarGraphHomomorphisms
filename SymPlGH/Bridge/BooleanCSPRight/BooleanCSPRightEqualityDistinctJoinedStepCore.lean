module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDistinctJoinedStepGeneric

/-!
# Selected distinct-variable joined-row successor

The source's selected right EQ₂ row gives the exact three-contour
input to the two physical nonloop contractions. The resulting joined
left row is the literal printed splice row, including empty tails.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation

/-- The two darts of the first erased edge are distinct. -/
theorem rightEqualityFirstPair_ne
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount) :
    (rightEqualityFirstEdge edgeCount blockStart hbinary, false) ≠
      (rightEqualityFirstEdge edgeCount blockStart hbinary, true) := by
  simp

/-- The two surviving darts at the second erased edge are distinct. -/
theorem rightEqualitySecondTrueFalse_ne
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount) :
    rightEqualitySecondTrueSurvivor edgeCount blockStart hbinary ≠
      rightEqualitySecondFalseSurvivor edgeCount blockStart hbinary := by
  intro h
  have hv := congrArg (fun point : PairSurvivor
    (rightEqualityFirstEdge edgeCount blockStart hbinary, false)
    (rightEqualityFirstEdge edgeCount blockStart hbinary, true) =>
      point.val.2) h
  cases hv

/-- Contracting the two non-loop edges of the erased block in the contour rotation and transporting
    to the surviving darts acts on the joined left darts as the cyclic permutation of the joined
    word. -/
theorem rightEqualityTwoNonloopPrintedRotation_joinedStep_core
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
    let printed :=
      (rightEqualityCutAfterPort base.edgeCount blockStart hbinary
        (base.left.get first).ports
        (rightEqualityFirstEdge base.edgeCount blockStart hbinary) ++
       rightEqualityCutAfterPort base.edgeCount blockStart hbinary
        (base.left.get second).ports
        (rightEqualitySecondEdge base.edgeCount blockStart hbinary)).map
          (fun edge => (edge, false))
    ∀ x ∈ printed,
      transportPerm
        (rightEqualityTerminalDartEquivTrueFirst base.edgeCount
          blockStart hbinary).symm
        (contractNonloopRotation
          (contractNonloopRotation
            (contourRowsRotation (rightEqualityRawDartRows base))
            (rightEqualityFirstEdge base.edgeCount blockStart hbinary, false)
            (rightEqualityFirstEdge base.edgeCount blockStart hbinary, true)
            (rightEqualityFirstPair_ne base.edgeCount blockStart hbinary))
          (rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary)
          (rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary)
          (rightEqualitySecondTrueFalse_ne base.edgeCount blockStart hbinary)) x =
        printed.formPerm x := by
  dsimp only
  let e₀ := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let e₁ := rightEqualitySecondEdge base.edgeCount blockStart hbinary
  let a : Dart base := (e₀, false)
  let b : Dart base := (e₀, true)
  let c : Dart base := (e₁, true)
  let d : Dart base := (e₁, false)
  have hab : a ≠ b :=
    rightEqualityFirstPair_ne base.edgeCount blockStart hbinary
  have hdiff : e₀ ≠ e₁ :=
    rightEqualityFirstSecondEdge_ne base.edgeCount blockStart hbinary
  have hcd : c ≠ d := by simp [c, d]
  have hc : c ≠ a ∧ c ≠ b := by
    simp [a, b, c, hdiff.symm]
  have hd : d ≠ a ∧ d ≠ b := by
    simp [a, b, d, hdiff.symm]
  let c' := rightEqualitySecondTrueSurvivor
    base.edgeCount blockStart hbinary
  let d' := rightEqualitySecondFalseSurvivor
    base.edgeCount blockStart hbinary
  have hcd' : c' ≠ d' :=
    rightEqualitySecondTrueFalse_ne base.edgeCount blockStart hbinary
  let E := rightEqualityTerminalDartEquivTrueFirst
    base.edgeCount blockStart hbinary
  let printed :=
    (rightEqualityCutAfterPort base.edgeCount blockStart hbinary
      (base.left.get first).ports e₀ ++
     rightEqualityCutAfterPort base.edgeCount blockStart hbinary
      (base.left.get second).ports e₁).map
        (fun edge => (edge, false))
  obtain ⟨left, right, other, hrot, hn, hword⟩ :=
    rightEquality_rawSelectedContour_joinedPrintedWord
      base blockStart hbinary selected first second hne
      hleftCount hrightCount hselected hfirst hsecond
  have hresult := rightEquality_twoContourContractions_joinedStep_named
    (contourRowsRotation (rightEqualityRawDartRows base))
    a b c d left right other hrot hab hcd hc hd hn
    c' d' rfl rfl hcd' E printed hword
  dsimp only [a, b, c', d', E, printed, e₀, e₁,
    hab, hcd'] at hresult
  convert hresult using 1

/-- The named physical two-nonloop terminal rotation follows the
printed joined variable row at every surviving port. -/
theorem rightEqualityTwoNonloopPrintedRotation_joinedStep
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
    let printed :=
      (rightEqualityCutAfterPort base.edgeCount blockStart hbinary
        (base.left.get first).ports
        (rightEqualityFirstEdge base.edgeCount blockStart hbinary) ++
       rightEqualityCutAfterPort base.edgeCount blockStart hbinary
        (base.left.get second).ports
        (rightEqualitySecondEdge base.edgeCount blockStart hbinary)).map
          (fun edge => (edge, false))
    ∀ x ∈ printed,
      rightEqualityTwoNonloopPrintedRotation base blockStart hbinary
        (rawPermutationSystem base
          (contourRowsRotation (rightEqualityRawDartRows base))) x =
        printed.formPerm x := by
  convert rightEqualityTwoNonloopPrintedRotation_joinedStep_core
    base blockStart hbinary selected first second hne
    hleftCount hrightCount hselected hfirst hsecond using 1
  simp only [rightEqualityTwoNonloopPrintedRotation,
    rawPermutationSystem, PermutationSystem.contractNonloopEdge,
    PermutationSystem.swapLeft, PermutationSystem.erasePairedEdge,
    contractNonloopRotation]

end SymPlGH.Bridge
