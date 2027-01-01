module

public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves
public import SymPlGH.Source.Permutation.PermutationNonloopEdgeSurvivorSuccessor
public import SymPlGH.Source.Permutation.PermutationNonloopTraceCarrierCard

/-!
# The degree-two checkerboard move as two nonloop contractions

The centre's two darts belong to different edges, whose other ends
lie in distinct vertex cycles. Contracting both edges retains exactly
the darts outside these edges. It keeps the component count and the
plane Euler measure.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Permutation Equiv Equiv.Perm

variable {D : Type*}

/-- The actual displayed degree-two corner and its protected root. -/
structure DegreeTwoCut (S : PermutationSystem D) where
  root : D
  dart : D
  colouring : S.CheckerboardColouring
  eligible : S.DegreeTwoMove root dart

namespace DegreeTwoCut

variable {S : PermutationSystem D} (M : S.DegreeTwoCut)

/-- The rotation successor of the selected dart. -/
abbrev nextDart : D := S.left M.dart
/-- The edge mate of the selected dart. -/
abbrev firstMate : D := S.right M.dart
/-- The edge mate of the rotation successor of the selected dart. -/
abbrev secondMate : D := S.right M.nextDart

/-- The contracted dart differs from the next dart. -/
theorem dart_ne_next : M.dart ≠ M.nextDart := M.eligible.1.distinct

/-- The two mates are distinct. -/
theorem firstMate_ne_secondMate : M.firstMate ≠ M.secondMate :=
  fun equal => M.dart_ne_next (S.right.injective equal)

/-- The first mate differs from the dart. -/
theorem firstMate_ne_dart : M.firstMate ≠ M.dart := M.colouring.pair_fixed_point_free M.dart

/-- The second mate differs from the next dart. -/
theorem secondMate_ne_next : M.secondMate ≠ M.nextDart := M.colouring.pair_fixed_point_free M.nextDart

include M in
/-- The left permutation has no fixed points. -/
theorem left_moved (d : D) : S.left d ≠ d :=
  not_fixed_of_colour_flip M.colouring.faceColour M.colouring.colour_at_next_vertex d

variable [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- The second mate differs from the dart. -/
theorem secondMate_ne_dart : M.secondMate ≠ M.dart := by
  intro equal
  apply M.colouring.mate_at_differentVertex M.nextDart
  change S.left.SameCycle M.nextDart M.secondMate
  rw [equal]
  exact (TwoDartCycle.sameCycle_next (p := S.left) (d := M.dart)).symm

omit [DecidableEq D] in
/-- The first mate differs from the next dart. -/
theorem firstMate_ne_next : M.firstMate ≠ M.nextDart := by
  intro equal
  apply M.colouring.mate_at_differentVertex M.dart
  change S.left.SameCycle M.dart M.firstMate
  rw [equal]
  exact TwoDartCycle.sameCycle_next

/-- The darts surviving the first nonloop contraction. -/
abbrev Intermediate := PairSurvivor M.firstMate M.dart

/-- Contract the edge from the first opposite star to the centre. -/
def afterOne : PermutationSystem M.Intermediate :=
  S.contractNonloopEdge M.firstMate M.dart M.firstMate_ne_dart

/-- The rotation successor of the selected dart, as a dart after the first contraction. -/
def remainingCentre : M.Intermediate := ⟨M.nextDart,M.firstMate_ne_next.symm,M.dart_ne_next.symm⟩

/-- The second mate, as a dart after the first contraction. -/
def remainingMate : M.Intermediate :=
  ⟨M.secondMate,M.firstMate_ne_secondMate.symm,M.secondMate_ne_dart⟩

omit [DecidableEq D] in
/-- The remaining mate differs from the remaining centre. -/
theorem remainingMate_ne_centre : M.remainingMate ≠ M.remainingCentre := by
  intro equal
  exact M.secondMate_ne_next (congrArg Subtype.val equal)

/-- The darts surviving both nonloop contractions. -/
abbrev Survivor := PairSurvivor M.remainingMate M.remainingCentre

/-- Contract the remaining edge to the second opposite star. -/
def after : PermutationSystem M.Survivor :=
  M.afterOne.contractNonloopEdge M.remainingMate M.remainingCentre M.remainingMate_ne_centre

/-- The old dart at the same retained corner. -/
def origin : M.Survivor ↪ D where
  toFun dart := dart.val.val
  inj' _ _ equal := Subtype.ext (Subtype.ext equal)

omit [DecidableEq D] in
/-- The origin of a dart is its original value. -/
@[simp] theorem origin_val (dart : M.Survivor) : M.origin dart = dart.val.val := rfl

/-- The original addresses of the two edges removed by the move. -/
def erased : List D := [M.dart,M.nextDart,M.firstMate,M.secondMate]

omit [DecidableEq D] in
/-- The origin of a surviving dart is not erased. -/
theorem origin_not_erased (dart : M.Survivor) : M.origin dart ∉ M.erased := by
  have left : dart.val.val ≠ M.secondMate := fun eq => dart.prop.1 (Subtype.ext eq)
  have right : dart.val.val ≠ M.nextDart := fun eq => dart.prop.2 (Subtype.ext eq)
  simp [erased,dart.val.prop.1,dart.val.prop.2,left,right]

/-- Flatten the two contraction carriers without changing any
original flag number. -/
def survivorEquiv : M.Survivor ≃ {dart // dart ∉ M.erased} where
  toFun dart := ⟨M.origin dart,M.origin_not_erased dart⟩
  invFun dart := by
    have keep : (dart.val ≠ M.dart ∧ dart.val ≠ M.nextDart) ∧
        dart.val ≠ M.firstMate ∧ dart.val ≠ M.secondMate := by
      simpa [erased,not_or, and_assoc] using dart.prop
    exact ⟨⟨dart.val,keep.2.1,keep.1.1⟩,
      fun equal => keep.2.2 (congrArg Subtype.val equal),
      fun equal => keep.1.2 (congrArg Subtype.val equal)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

omit [DecidableEq D] in
/-- The survivor equivalence reads the origin. -/
@[simp] theorem survivorEquiv_val (dart : M.Survivor) :
    (M.survivorEquiv dart).val = M.origin dart := rfl

omit [DecidableEq D] in
/-- The origin of the survivor of a non-erased dart is that dart. -/
@[simp] theorem origin_survivorEquiv_symm (dart : {dart // dart ∉ M.erased}) :
    M.origin (M.survivorEquiv.symm dart) = dart.val := rfl

omit [Fintype D] [DecidableEq D] in
/-- The first mate is paired with the dart. -/
theorem first_paired : S.right M.firstMate = M.dart := M.colouring.pairInvolutive M.dart

omit [DecidableEq D] in
/-- The first mate and the cut dart lie at different vertices. -/
theorem first_separate : ¬S.left.SameCycle M.firstMate M.dart :=
  fun same => M.colouring.mate_at_differentVertex M.dart same.symm

omit [Fintype D] in
/-- The pairing after the first contraction is an involution. -/
theorem first_involutive : Function.Involutive M.afterOne.right :=
  erasePair_involutive_of_pair S.right M.firstMate M.dart M.firstMate_ne_dart
    M.first_paired M.colouring.pairInvolutive

/-- After the first contraction, the remaining mate is paired with the remaining centre. -/
theorem second_paired : M.afterOne.right M.remainingMate = M.remainingCentre :=
  erasePair_preserves_surviving_pair S.right M.firstMate M.dart M.firstMate_ne_dart
    M.remainingMate M.remainingCentre (M.colouring.pairInvolutive M.nextDart)

/-- After the first step, the remaining mate and centre lie on different vertex cycles. -/
theorem second_separate : ¬M.afterOne.left.SameCycle M.remainingMate M.remainingCentre := by
  intro same
  apply S.contractNonloopEdge_not_sameCycle_of_selectedThirdCycle M.firstMate M.dart
    M.firstMate_ne_dart M.first_separate M.remainingCentre M.remainingMate
    (Or.inr (TwoDartCycle.sameCycle_next (p := S.left) (d := M.dart)).symm) _ _ same.symm
  · exact fun sharing => M.eligible.2.2 sharing.symm
  · intro sharing
    apply M.colouring.mate_at_differentVertex M.nextDart
    exact (TwoDartCycle.sameCycle_next (p := S.left) (d := M.dart)).symm.trans sharing.symm

/-- After the first contraction, the vertex successor of the remaining centre is the old successor
    of the first mate. -/
theorem first_remainingCentre_step : (M.afterOne.left M.remainingCentre).val = S.left M.firstMate :=
  S.contractNonloopEdge_left_apply_val_of_successor_second M.firstMate M.dart M.firstMate_ne_dart
    M.remainingCentre M.eligible.1.second_to_first (M.left_moved M.firstMate)

/-- After the first contraction, the vertex successor of the remaining mate is the old successor of
    the second mate. -/
theorem first_remainingMate_step : (M.afterOne.left M.remainingMate).val = S.left M.secondMate := by
  apply S.contractNonloopEdge_left_apply_val_of_successor_survives M.firstMate M.dart
    M.firstMate_ne_dart M.remainingMate
  · intro equal
    apply M.eligible.2.2
    change S.left M.secondMate = M.firstMate at equal
    have same := TwoDartCycle.sameCycle_next (p := S.left) (d := M.secondMate)
    rw [equal] at same
    exact same.symm
  · intro equal
    change S.left M.secondMate = M.dart at equal
    have same := TwoDartCycle.sameCycle_next (p := S.left) (d := M.secondMate)
    rw [equal] at same
    exact M.colouring.mate_at_differentVertex M.nextDart
      ((TwoDartCycle.sameCycle_next (p := S.left) (d := M.dart)).symm.trans same.symm)

/-- After the first contraction the remaining mate is not fixed by the vertex permutation. -/
theorem second_moved : M.afterOne.left M.remainingMate ≠ M.remainingMate := by
  intro fixed
  have eq := congrArg Subtype.val fixed
  rw [M.first_remainingMate_step] at eq
  exact M.left_moved M.secondMate eq

/-- The four removed darts are exactly the loss of cardinality. -/
theorem card_survivor_add_four : Fintype.card M.Survivor + 4 = Fintype.card D := by
  have first := card_pairSurvivor_add_two M.firstMate M.dart M.firstMate_ne_dart
  have second := card_pairSurvivor_add_two M.remainingMate M.remainingCentre M.remainingMate_ne_centre
  change Fintype.card M.Intermediate + 2 = Fintype.card D at first
  change Fintype.card M.Survivor + 2 = Fintype.card M.Intermediate at second
  omega

/-- Degree two contraction keeps the number of components. -/
theorem componentCount_after : M.after.componentCount = S.componentCount :=
  (M.afterOne.componentCount_contractNonloopEdge_of_firstMoved M.remainingMate M.remainingCentre
      M.remainingMate_ne_centre M.second_paired M.first_involutive M.second_separate M.second_moved).trans
    (S.componentCount_contractNonloopEdge_of_firstMoved M.firstMate M.dart M.firstMate_ne_dart
      M.first_paired M.colouring.pairInvolutive M.first_separate (M.left_moved M.firstMate))

/-- The degree-two contraction preserves the planar Euler measure. -/
theorem planarEulerMeasure_after : M.after.planarEulerMeasure = S.planarEulerMeasure := by
  have first := S.contractNonloopEdge_eulerPotential_of_firstMoved M.firstMate M.dart
    M.firstMate_ne_dart M.first_paired M.colouring.pairInvolutive M.first_separate (M.left_moved M.firstMate)
  have second := M.afterOne.contractNonloopEdge_eulerPotential_of_firstMoved M.remainingMate M.remainingCentre
    M.remainingMate_ne_centre M.second_paired M.first_involutive M.second_separate M.second_moved
  change M.afterOne.eulerPotential = S.eulerPotential + 1 at first
  change M.after.eulerPotential = M.afterOne.eulerPotential + 1 at second
  have card := M.card_survivor_add_four
  unfold planarEulerMeasure
  omega

/-- The face permutation after the contraction is the old face permutation with two pairs erased. -/
theorem face_after_eq_erasePairs : M.after.left * M.after.right =
    erasePair (erasePair (S.left * S.right) M.firstMate M.dart M.firstMate_ne_dart)
      M.remainingMate M.remainingCentre M.remainingMate_ne_centre := by
  change (M.afterOne.contractNonloopEdge M.remainingMate M.remainingCentre M.remainingMate_ne_centre).left *
    (M.afterOne.contractNonloopEdge M.remainingMate M.remainingCentre M.remainingMate_ne_centre).right = _
  rw [M.afterOne.contractNonloopEdge_face_eq_erasePair_of_firstMoved M.remainingMate M.remainingCentre
      M.remainingMate_ne_centre M.second_paired M.first_involutive M.second_moved]
  congr 1
  exact S.contractNonloopEdge_face_eq_erasePair_of_firstMoved M.firstMate M.dart M.firstMate_ne_dart
    M.first_paired M.colouring.pairInvolutive (M.left_moved M.firstMate)

/-- Each surviving face cycle is the restriction of exactly its old
face cycle. This also identifies the outside face after moving the root. -/
theorem faceSameCycle_after (left right : M.Survivor) :
    (M.after.left * M.after.right).SameCycle left right ↔
      (S.left * S.right).SameCycle (M.origin left) (M.origin right) := by
  rw [M.face_after_eq_erasePairs,sameCycle_erasePair_iff,sameCycle_erasePair_iff]
  rfl

end DegreeTwoCut
end SymPlGH.Source.PermutationSystem
