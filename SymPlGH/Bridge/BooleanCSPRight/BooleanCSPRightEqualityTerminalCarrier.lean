module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfLoopTrace
public import SymPlGH.Source.Permutation.PermutationPairDeletionOrder

/-!
# Terminal dart carrier after both EQ₂ incidence edges

The physical target numbers every surviving edge by deleting the
selected consecutive pair.  The contraction/loop-erasure kernels use
two nested `PairSurvivor` subtypes instead.  This file identifies the
two carriers without choosing any rotation or assuming planarity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Statement

/-- Avoiding both flags of one numbered edge is equivalent to avoiding
that edge ID. -/
theorem rightEquality_dart_ne_pair_iff
    {edgeCount : ℕ} (dart : Fin edgeCount × Bool)
    (edge : Fin edgeCount) :
    (dart ≠ (edge, false) ∧ dart ≠ (edge, true)) ↔ dart.1 ≠ edge := by
  rcases dart with ⟨index, bit⟩
  cases bit <;> simp [Prod.mk.injEq]

/-- The source edge names for the consecutive selected pair. -/
def rightEqualityFirstEdge
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :
    Fin edgeCount := ⟨blockStart, by omega⟩

/-- The second edge `blockStart + 1` of the `EQ₂` block. -/
def rightEqualitySecondEdge
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :
    Fin edgeCount := ⟨blockStart + 1, hbinary⟩

/-- The two incidence edges of a binary right equality block are distinct. -/
theorem rightEqualityFirstSecondEdge_ne
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :
    rightEqualityFirstEdge edgeCount blockStart hbinary ≠
      rightEqualitySecondEdge edgeCount blockStart hbinary := by
  intro h
  have hv := congrArg Fin.val h
  simp [rightEqualityFirstEdge, rightEqualitySecondEdge] at hv

/-- The second selected false dart after removing the first edge. -/
def rightEqualitySecondFalseSurvivor
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :
    PairSurvivor
      (rightEqualityFirstEdge edgeCount blockStart hbinary, false)
      (rightEqualityFirstEdge edgeCount blockStart hbinary, true) :=
  ⟨(rightEqualitySecondEdge edgeCount blockStart hbinary, false),
    by
      intro h
      exact (rightEqualityFirstSecondEdge_ne edgeCount blockStart hbinary)
        (congrArg Prod.fst h).symm,
    by simp⟩

/-- The second selected true dart after removing the first edge. -/
def rightEqualitySecondTrueSurvivor
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :
    PairSurvivor
      (rightEqualityFirstEdge edgeCount blockStart hbinary, false)
      (rightEqualityFirstEdge edgeCount blockStart hbinary, true) :=
  ⟨(rightEqualitySecondEdge edgeCount blockStart hbinary, true),
    by simp,
    by
      intro h
      exact (rightEqualityFirstSecondEdge_ne edgeCount blockStart hbinary)
        (congrArg Prod.fst h).symm⟩

/-- The exact nested carrier used by contraction followed by loop
erasure, with the second false/true pair in physical port order. -/
abbrev RightEqualityTerminalDart
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :=
  PairSurvivor
    (rightEqualitySecondFalseSurvivor edgeCount blockStart hbinary)
    (rightEqualitySecondTrueSurvivor edgeCount blockStart hbinary)

/-- Flatten the two nested complete-edge deletions to the old dart
subtype that simply excludes both selected edge IDs. -/
def rightEqualityTerminalOldDartEquiv
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :
    RightEqualityTerminalDart edgeCount blockStart hbinary ≃
      {old : Fin edgeCount × Bool //
        old.1.val ≠ blockStart ∧ old.1.val ≠ blockStart + 1} where
  toFun point := by
    let dart := point.val.val
    have hfirstPair : dart ≠
        (rightEqualityFirstEdge edgeCount blockStart hbinary, false) ∧
        dart ≠ (rightEqualityFirstEdge edgeCount blockStart hbinary, true) :=
      point.val.property
    have hfirst : dart.1.val ≠ blockStart := by
      intro heq
      apply (rightEquality_dart_ne_pair_iff dart
        (rightEqualityFirstEdge edgeCount blockStart hbinary)).1
        hfirstPair
      exact Fin.ext heq
    have hsecondPair : dart ≠
        (rightEqualitySecondEdge edgeCount blockStart hbinary, false) ∧
        dart ≠ (rightEqualitySecondEdge edgeCount blockStart hbinary, true) := by
      constructor
      · intro heq
        exact point.property.1 (Subtype.ext heq)
      · intro heq
        exact point.property.2 (Subtype.ext heq)
    have hsecond : dart.1.val ≠ blockStart + 1 := by
      intro heq
      apply (rightEquality_dart_ne_pair_iff dart
        (rightEqualitySecondEdge edgeCount blockStart hbinary)).1
        hsecondPair
      exact Fin.ext heq
    exact ⟨dart, hfirst, hsecond⟩
  invFun point := by
    let dart := point.val
    have hfirst : dart.1 ≠
        rightEqualityFirstEdge edgeCount blockStart hbinary := by
      intro heq
      exact point.property.1 (congrArg Fin.val heq)
    have hsecond : dart.1 ≠
        rightEqualitySecondEdge edgeCount blockStart hbinary := by
      intro heq
      exact point.property.2 (congrArg Fin.val heq)
    let firstSurvivor : PairSurvivor
        (rightEqualityFirstEdge edgeCount blockStart hbinary, false)
        (rightEqualityFirstEdge edgeCount blockStart hbinary, true) :=
      ⟨dart, (rightEquality_dart_ne_pair_iff dart _).2 hfirst⟩
    exact ⟨firstSurvivor,
      fun heq => hsecond (congrArg (fun d => d.val.1) heq),
      fun heq => hsecond (congrArg (fun d => d.val.1) heq)⟩
  left_inv point := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv point := by
    apply Subtype.ext
    rfl

/-- The canonical target numbering is the precise nested survivor
carrier for the physical two-edge deletion. -/
def rightEqualityTerminalDartEquiv
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :
    (Fin (edgeCount - 2) × Bool) ≃
      RightEqualityTerminalDart edgeCount blockStart hbinary :=
  (rightEqualitySurvivorDartEquiv edgeCount blockStart hbinary).trans
    (rightEqualityTerminalOldDartEquiv edgeCount blockStart hbinary).symm

/-- The terminal dart equivalence sends `(e, b)` to the dart `(old e, b)`, where `old e` is the old
    edge of `e`. -/
@[simp] theorem rightEqualityTerminalDartEquiv_oldVal
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (dart : Fin (edgeCount - 2) × Bool) :
    ((rightEqualityTerminalDartEquiv edgeCount blockStart hbinary dart).val).val =
      (rightEqualityOldEdge edgeCount blockStart hbinary dart.1, dart.2) := rfl

/-- The exact terminal survivor equivalence carries the printed
edge flip to the two successive old paired-dart deletions.  This is
the pairing half of the required rotation-system isomorphism. -/
theorem rightEqualityTerminalDartEquiv_flip
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (dart : Fin (base.edgeCount - 2) × Bool) :
    let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
    let secondFalse :=
      rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
    let secondTrue :=
      rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
    let firstDeleted := erasePair (flipPerm base)
      (first, false) (first, true) (by simp)
    rightEqualityTerminalDartEquiv base.edgeCount blockStart hbinary
        (dart.1, !dart.2) =
      erasePair firstDeleted secondFalse secondTrue
        (by
          intro h
          have hv := congrArg (fun point : PairSurvivor
            (first, false) (first, true) => point.val.2) h
          cases hv)
        (rightEqualityTerminalDartEquiv base.edgeCount blockStart hbinary
          dart) := by
  dsimp
  let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let secondFalse :=
    rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
  let secondTrue :=
    rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
  have hd₀ : (first, false) ≠ (first, true) := by simp
  have hd₁ : secondFalse ≠ secondTrue := by
    intro h
    have hv := congrArg (fun point : PairSurvivor
      (first, false) (first, true) => point.val.2) h
    cases hv
  let firstDeleted := erasePair (flipPerm base)
    (first, false) (first, true) hd₀
  have hpair₀ : flipPerm base (first, false) = (first, true) := rfl
  have hinvol₀ : Function.Involutive (flipPerm base) := by
    intro ⟨edge, bit⟩
    cases bit <;> rfl
  have hpair₁ : firstDeleted secondFalse = secondTrue := by
    apply Subtype.ext
    change (erasePair (flipPerm base) (first, false) (first, true)
      hd₀ secondFalse).val = secondTrue.val
    rw [erasePair_paired_apply_val (flipPerm base)
      (first, false) (first, true) hd₀ hpair₀ hinvol₀ secondFalse]
    rfl
  have hinvol₁ : Function.Involutive firstDeleted :=
    erasePair_paired_involutive (flipPerm base)
      (first, false) (first, true) hd₀ hpair₀ hinvol₀
  apply Subtype.ext
  apply Subtype.ext
  have hval₁ := erasePair_paired_apply_val firstDeleted
    secondFalse secondTrue hd₁ hpair₁ hinvol₁
      (rightEqualityTerminalDartEquiv base.edgeCount blockStart hbinary dart)
  have hval₀ := erasePair_paired_apply_val (flipPerm base)
    (first, false) (first, true) hd₀ hpair₀ hinvol₀
      (rightEqualityTerminalDartEquiv base.edgeCount blockStart hbinary dart).val
  have hplain := congrArg Subtype.val hval₁
  change (rightEqualityOldEdge base.edgeCount blockStart hbinary dart.1,
      !dart.2) =
    ((erasePair firstDeleted secondFalse secondTrue hd₁)
      (rightEqualityTerminalDartEquiv base.edgeCount blockStart hbinary
        dart)).val.val
  calc
    _ = (flipPerm base)
        (rightEqualityTerminalDartEquiv base.edgeCount blockStart
          hbinary dart).val.val := by
            rw [rightEqualityTerminalDartEquiv_oldVal]
            rfl
    _ = _ := (hplain.trans hval₀).symm

/-- The distinct-variable contraction trace deletes the second true
dart before the second false dart.  This is its exact terminal carrier. -/
def rightEqualityTerminalDartEquivTrueFirst
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :
    (Fin (edgeCount - 2) × Bool) ≃
      PairSurvivor
        (rightEqualitySecondTrueSurvivor edgeCount blockStart hbinary)
        (rightEqualitySecondFalseSurvivor edgeCount blockStart hbinary) :=
  (rightEqualityTerminalDartEquiv edgeCount blockStart hbinary).trans
    (pairSurvivorFlip
      (rightEqualitySecondFalseSurvivor edgeCount blockStart hbinary)
      (rightEqualitySecondTrueSurvivor edgeCount blockStart hbinary))

/-- The same printed edge flip intertwines the true-first second
contraction used for distinct equality endpoints. -/
theorem rightEqualityTerminalDartEquiv_trueFirst_flip
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (dart : Fin (base.edgeCount - 2) × Bool) :
    let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
    let secondFalse :=
      rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
    let secondTrue :=
      rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
    let firstDeleted := erasePair (flipPerm base)
      (first, false) (first, true) (by simp)
    rightEqualityTerminalDartEquivTrueFirst base.edgeCount blockStart
        hbinary (dart.1, !dart.2) =
      erasePair firstDeleted secondTrue secondFalse
        (by
          intro h
          have hv := congrArg (fun point : PairSurvivor
            (first, false) (first, true) => point.val.2) h
          cases hv)
        (rightEqualityTerminalDartEquivTrueFirst base.edgeCount blockStart
          hbinary dart) := by
  dsimp [rightEqualityTerminalDartEquivTrueFirst]
  let secondFalse :=
    rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
  let secondTrue :=
    rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
  have hd₁ : secondFalse ≠ secondTrue := by
    intro h
    have hv := congrArg (fun point : PairSurvivor
      (rightEqualityFirstEdge base.edgeCount blockStart hbinary, false)
      (rightEqualityFirstEdge base.edgeCount blockStart hbinary, true) =>
        point.val.2) h
    cases hv
  rw [rightEqualityTerminalDartEquiv_flip]
  exact pairSurvivorFlip_intertwines_erasePair
    (erasePair (flipPerm base)
      (rightEqualityFirstEdge base.edgeCount blockStart hbinary, false)
      (rightEqualityFirstEdge base.edgeCount blockStart hbinary, true)
      (by simp)) secondFalse secondTrue hd₁
    (rightEqualityTerminalDartEquiv base.edgeCount blockStart hbinary dart)

end SymPlGH.Bridge
