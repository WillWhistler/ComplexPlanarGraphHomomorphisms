module

public import SymPlGH.Source.Permutation.PermutationParallelPetalOrbits
public import SymPlGH.Source.Permutation.PermutationUnaryEdgePruning

/-!
# Delete an empty two-edge leaf disk

The local split separates the bounded two-dart face as an
isolated pair. After removing that pair, the other leaf edge has a
unary end. Removing it retains all four original dart addresses
in the cut description.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation

variable {D : Type*}

/-- A displayed leaf disk with the exterior face and root vertex protected. -/
structure LeafCut (S : PermutationSystem D) where
  colouring : S.CheckerboardColouring
  root : D
  dart : D
  eligible : S.LeafMove root dart

namespace LeafCut

variable {S : PermutationSystem D} (M : S.LeafCut)

/-- The rotation successor of the selected dart. -/
abbrev nextDart : D := S.left M.dart
/-- The edge mate of the selected dart. -/
abbrev firstMate : D := S.right M.dart
/-- The edge mate of the rotation successor of the selected dart. -/
abbrev secondMate : D := S.right M.nextDart

/-- The leaf dart differs from the next dart. -/
theorem dart_ne_next : M.dart ≠ M.nextDart := M.eligible.1.distinct

/-- The two mates are distinct. -/
theorem firstMate_ne_secondMate : M.firstMate ≠ M.secondMate :=
  fun eq => M.dart_ne_next (S.right.injective eq)

/-- The first mate differs from the dart. -/
theorem firstMate_ne_dart : M.firstMate ≠ M.dart := M.colouring.pair_fixed_point_free M.dart

/-- The second mate differs from the next dart. -/
theorem secondMate_ne_next : M.secondMate ≠ M.nextDart :=
  M.colouring.pair_fixed_point_free M.nextDart

variable [Fintype D]

/-- The first mate differs from the next dart. -/
theorem firstMate_ne_next : M.firstMate ≠ M.nextDart := by
  intro eq
  apply M.colouring.mate_at_differentVertex M.dart
  change S.left.SameCycle M.dart M.firstMate
  rw [eq]
  exact TwoDartCycle.sameCycle_next

/-- The second mate differs from the dart. -/
theorem secondMate_ne_dart : M.secondMate ≠ M.dart := by
  intro eq
  apply M.colouring.mate_at_differentVertex M.nextDart
  change S.left.SameCycle M.nextDart M.secondMate
  rw [eq]
  exact (TwoDartCycle.sameCycle_next (d := M.dart)).symm

variable [DecidableEq D]

/-- The system with the parallel petal at the selected dart split off. -/
abbrev split : PermutationSystem D := S.splitParallelPetal M.dart

omit [Fintype D] in
/-- The split fixes the next dart. -/
theorem split_next_fixed : M.split.left M.nextDart = M.nextDart :=
  (splitParallelPetal_end M.colouring M.dart M.eligible.1).2

omit [Fintype D] in
/-- The split fixes the second mate. -/
theorem split_secondMate_fixed : M.split.left M.secondMate = M.secondMate :=
  (splitParallelPetal_mate M.colouring M.dart).2.trans M.eligible.2.2.1

/-- The darts surviving the contraction of the leaf disk. -/
abbrev Intermediate := PairSurvivor M.nextDart M.secondMate

/-- The split system with the edge from the successor to the second mate contracted. -/
def afterDisk : PermutationSystem M.Intermediate :=
  M.split.contractNonloopEdge M.nextDart M.secondMate M.secondMate_ne_next.symm

/-- The first mate, as a dart after the disk contraction. -/
def attachment : M.Intermediate :=
  ⟨M.firstMate, M.firstMate_ne_next, M.firstMate_ne_secondMate⟩

/-- The selected dart, as a dart after the disk contraction. -/
def tip : M.Intermediate :=
  ⟨M.dart, M.dart_ne_next, M.secondMate_ne_dart.symm⟩

omit [DecidableEq D] in
/-- The attachment differs from the tip. -/
theorem attachment_ne_tip : M.attachment ≠ M.tip :=
  fun eq => M.firstMate_ne_dart (congrArg Subtype.val eq)

/-- The darts surviving the leaf cut. -/
abbrev Survivor := PairSurvivor M.attachment M.tip

/-- The new map keeps both survivors of the bounded-face cut and
the unary attachment contraction on their original dart addresses. -/
def after : PermutationSystem M.Survivor :=
  M.afterDisk.erasePairedEdge M.attachment M.tip M.attachment_ne_tip

/-- The embedding of surviving darts into the original darts. -/
def origin : M.Survivor ↪ D :=
  ⟨fun z => z.val.val, Subtype.val_injective.comp Subtype.val_injective⟩

omit [Fintype D] in
/-- After the split, the next dart and the second mate are paired. -/
theorem disk_pair : M.split.right M.nextDart = M.secondMate := rfl

omit [Fintype D] in
/-- After the disk cut, the vertex permutation agrees with the split on intermediate darts. -/
theorem afterDisk_left (z : M.Intermediate) :
    (M.afterDisk.left z).val = M.split.left z.val :=
  M.split.contractNonloopEdge_left_apply_val_of_isolated M.nextDart M.secondMate _
    M.split_next_fixed M.split_secondMate_fixed z

omit [Fintype D] in
/-- After the disk cut, the pairing is an involution. -/
theorem afterDisk_involutive : Function.Involutive M.afterDisk.right :=
  erasePair_paired_involutive M.split.right M.nextDart M.secondMate _
    M.disk_pair M.colouring.pairInvolutive

/-- After the disk cut, the attachment is paired with the tip. -/
theorem attachment_paired : M.afterDisk.right M.attachment = M.tip := by
  apply Subtype.ext
  exact (M.split.contractNonloopEdge_right_apply_val M.nextDart M.secondMate _ M.disk_pair
    M.colouring.pairInvolutive M.attachment).trans (M.colouring.pairInvolutive M.dart)

/-- After cutting the disk, the tip is a fixed point of the left permutation. -/
theorem tip_fixed : M.afterDisk.left M.tip = M.tip := by
  apply Subtype.ext
  exact (M.afterDisk_left M.tip).trans (splitParallelPetal_end M.colouring M.dart M.eligible.1).1

/-- After cutting the disk, the attachment's left successor is the second mate's old left
    successor. -/
theorem attachment_next : (M.afterDisk.left M.attachment).val = S.left M.secondMate :=
  (M.afterDisk_left M.attachment).trans (splitParallelPetal_mate M.colouring M.dart).1

/-- A leaf cut removes four darts. -/
theorem card_survivor_add_four : Fintype.card M.Survivor + 4 = Fintype.card D := by
  have disk : Fintype.card M.Intermediate + 2 = Fintype.card D :=
    card_pairSurvivor_add_two M.nextDart M.secondMate M.secondMate_ne_next.symm
  have leaf : Fintype.card M.Survivor + 2 = Fintype.card M.Intermediate :=
    card_pairSurvivor_add_two M.attachment M.tip M.attachment_ne_tip
  omega

/-- Cutting off the leaf disk of a planar system keeps it planar with the same number of
    components. -/
theorem afterDisk_plane_count (plane : S.planarEulerMeasure = 0) :
    M.afterDisk.planarEulerMeasure = 0 ∧ M.afterDisk.componentCount = S.componentCount := by
  have parallel : S.left.SameCycle M.firstMate M.secondMate :=
    Eq.mp (congrArg (S.left.SameCycle M.firstMate) M.eligible.2.2.1) TwoDartCycle.sameCycle_next
  have splitData := S.splitParallelPetal_plane_components M.colouring plane M.dart M.eligible.1 parallel
  have size : Fintype.card M.Intermediate + 2 = Fintype.card D :=
    card_pairSurvivor_add_two M.nextDart M.secondMate M.secondMate_ne_next.symm
  have edges : Fintype.card M.Intermediate / 2 + 1 = Fintype.card D / 2 := by omega
  have newMeasure := M.split.contractNonloopEdge_eulerMeasure_of_isolated M.nextDart M.secondMate
    M.secondMate_ne_next.symm
    M.disk_pair M.colouring.pairInvolutive M.split_next_fixed M.split_secondMate_fixed
    (Fintype.card D / 2) (Fintype.card M.Intermediate / 2) edges
  have newCount := M.split.componentCount_contractNonloopEdge_of_isolated M.nextDart M.secondMate
    M.secondMate_ne_next.symm
    M.disk_pair M.colouring.pairInvolutive M.split_next_fixed M.split_secondMate_fixed
  have newPlane : M.afterDisk.planarEulerMeasure = M.split.planarEulerMeasure := newMeasure
  have componentStep : M.afterDisk.componentCount + 1 = M.split.componentCount := newCount
  exact ⟨newPlane.trans splitData.1, Nat.add_right_cancel (componentStep.trans splitData.2.1)⟩

/-- When the base vertex has another edge, the next plane system has
the same number of components. -/
theorem after_plane_count_of_moved (plane : S.planarEulerMeasure = 0)
    (moved : M.afterDisk.left M.attachment ≠ M.attachment) :
    M.after.planarEulerMeasure = 0 ∧ M.after.componentCount = S.componentCount := by
  have start := M.afterDisk_plane_count plane
  have finish := M.afterDisk.erasePairedLeaf_plane_count M.attachment M.tip M.attachment_ne_tip
    M.attachment_paired M.afterDisk_involutive M.tip_fixed moved
  exact ⟨finish.1.trans start.1, finish.2.trans start.2⟩

/-- If the base has no other dart and the input is connected,
the entire remaining graph is represented by a single isolated vertex. -/
theorem after_terminal_of_fixed (plane : S.planarEulerMeasure = 0)
    (connected : S.componentCount = 1) (fixed : M.afterDisk.left M.attachment = M.attachment) :
    M.after.planarEulerMeasure = 0 ∧ IsEmpty M.Survivor := by
  have start := M.afterDisk_plane_count plane
  have same := M.afterDisk.contractNonloopEdge_eq_erasePairedEdge_of_second_fixed
    M.attachment M.tip M.attachment_ne_tip M.tip_fixed
  have size : Fintype.card M.Survivor + 2 = Fintype.card M.Intermediate :=
    card_pairSurvivor_add_two M.attachment M.tip M.attachment_ne_tip
  have edges : Fintype.card M.Survivor / 2 + 1 = Fintype.card M.Intermediate / 2 := by omega
  have count := M.afterDisk.componentCount_contractNonloopEdge_of_isolated M.attachment M.tip
    M.attachment_ne_tip
    M.attachment_paired M.afterDisk_involutive fixed M.tip_fixed
  have measure := M.afterDisk.contractNonloopEdge_eulerMeasure_of_isolated M.attachment M.tip
    M.attachment_ne_tip M.attachment_paired M.afterDisk_involutive fixed M.tip_fixed
    (Fintype.card M.Intermediate / 2) (Fintype.card M.Survivor / 2) edges
  rw [same] at count measure
  change M.after.componentCount + 1 = M.afterDisk.componentCount at count
  change M.after.planarEulerMeasure = M.afterDisk.planarEulerMeasure at measure
  have zero : M.after.componentCount = 0 := by
    have old := start.2
    omega
  refine ⟨measure.trans start.1, ⟨fun z => ?_⟩⟩
  let _ : Nonempty M.after.ComponentQuotient := ⟨Quotient.mk _ z⟩
  have positive : 0 < M.after.componentCount := Nat.card_pos
  omega

end LeafCut

end SymPlGH.Source.PermutationSystem
