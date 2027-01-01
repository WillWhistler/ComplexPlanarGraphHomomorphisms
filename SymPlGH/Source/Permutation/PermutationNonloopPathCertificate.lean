module

public import SymPlGH.Source.Permutation.PermutationNonloopEdgeContractionCycle

/-!
# A static certificate for a simple path of paired edges

Each edge has two distinct displayed darts, consecutive edges meet
in one rotation cycle, and all displayed path vertices have distinct
rotation cycles. The representative of vertex `i` is the start dart
of edge `i`, except for the last vertex, represented by the final
edge's end dart. This choice makes every later representative survive
deletion of the first edge.
-/

@[expose] public section

namespace SymPlGH.Source

open Permutation

variable {α : Type*}

/-- Canonical representative dart of vertex `i` in a path of
`count+1` edges. -/
def pathVertexRep {count : ℕ}
    (start finish : Fin (count + 1) → α)
    (i : Fin (count + 2)) : α :=
  if h : i.val < count + 1 then
    start ⟨i.val, h⟩
  else finish (Fin.last count)

/-- The first path vertex is the first start dart. -/
@[simp] theorem pathVertexRep_zero {count : ℕ}
    (start finish : Fin (count + 1) → α) :
    pathVertexRep start finish (0 : Fin (count + 2)) =
      start 0 := by
  simp [pathVertexRep]

/-- A physical edge path expressed entirely in the source rotation
system, before any deletion or renumbering. -/
structure NonloopPathCertificate
    (system : PermutationSystem α) (count : ℕ) where
  start : Fin (count + 1) → α
  finish : Fin (count + 1) → α
  paired : ∀ i, system.right (start i) = finish i
  rightInvolutive : Function.Involutive system.right
  dartInjective : Function.Injective
    (fun pair : Fin (count + 1) × Bool =>
      if pair.2 then finish pair.1 else start pair.1)
  endCycle : ∀ i,
    system.left.SameCycle (finish i)
      (pathVertexRep start finish i.succ)
  vertexSeparate : ∀ i j : Fin (count + 2), i ≠ j →
    ¬ system.left.SameCycle
      (pathVertexRep start finish i)
      (pathVertexRep start finish j)

namespace NonloopPathCertificate

variable {system : PermutationSystem α} {count : ℕ}

/-- The displayed signed dart of one path edge. -/
def dart (path : NonloopPathCertificate system count)
    (pair : Fin (count + 1) × Bool) : α :=
  if pair.2 then path.finish pair.1 else path.start pair.1

/-- The first start and finish darts of a nonloop path certificate differ. -/
theorem firstDarts_distinct
    (path : NonloopPathCertificate system count) :
    path.start 0 ≠ path.finish 0 := by
  intro heq
  have h : ((0 : Fin (count + 1)), false) =
      ((0 : Fin (count + 1)), true) :=
    path.dartInjective (by simpa using heq)
  exact Bool.false_ne_true (congrArg Prod.snd h)

/-- The first path edge is not a loop. -/
theorem first_nonloop
    (path : NonloopPathCertificate system count) :
    ¬ system.left.SameCycle (path.start 0) (path.finish 0) := by
  have hvertex : ¬ system.left.SameCycle
      (pathVertexRep path.start path.finish (0 : Fin (count + 2)))
      (pathVertexRep path.start path.finish (1 : Fin (count + 2))) :=
    path.vertexSeparate 0 1 (by
      intro h
      have hval := congrArg Fin.val h
      simp at hval)
  have hend := path.endCycle (0 : Fin (count + 1))
  have hstart : pathVertexRep path.start path.finish
      (0 : Fin (count + 2)) = path.start 0 :=
    pathVertexRep_zero path.start path.finish
  have hnext : (Fin.succ (0 : Fin (count + 1))) =
      (1 : Fin (count + 2)) := rfl
  rw [hstart] at hvertex
  rw [hnext] at hend
  exact fun h => hvertex (h.trans hend)

/-- Every later path dart survives removal of the first paired edge. -/
theorem laterDart_ne_first
    (path : NonloopPathCertificate system (count + 1))
    (i : Fin (count + 1)) (laterSide firstSide : Bool) :
    path.dart (i.succ, laterSide) ≠
      path.dart (0, firstSide) := by
  intro h
  have hpair : (i.succ, laterSide) =
      ((0 : Fin (count + 2)), firstSide) :=
    path.dartInjective h
  have hindex := congrArg (fun pair : Fin (count + 2) × Bool =>
    pair.1.val) hpair
  simp at hindex

/-- The start dart of each remaining edge in the canonical
two-dart-survivor carrier. -/
def tailStart
    (path : NonloopPathCertificate system (count + 1))
    (i : Fin (count + 1)) :
    PairSurvivor (path.finish 0) (path.start 0) :=
  ⟨path.start i.succ,
    path.laterDart_ne_first i false true,
    path.laterDart_ne_first i false false⟩

/-- The paired end dart of each remaining edge. -/
def tailFinish
    (path : NonloopPathCertificate system (count + 1))
    (i : Fin (count + 1)) :
    PairSurvivor (path.finish 0) (path.start 0) :=
  ⟨path.finish i.succ,
    path.laterDart_ne_first i true true,
    path.laterDart_ne_first i true false⟩

variable [Fintype α] [DecidableEq α]

/-- The exact first-contraction survivor system, oriented toward the
later path vertex. -/
def tailSystem
    (path : NonloopPathCertificate system (count + 1)) :
    PermutationSystem
      (PairSurvivor (path.finish 0) (path.start 0)) :=
  system.contractNonloopEdge
    (path.finish 0) (path.start 0) path.firstDarts_distinct.symm

/-- The tail edges are paired. -/
theorem tail_paired
    (path : NonloopPathCertificate system (count + 1))
    (i : Fin (count + 1)) :
    path.tailSystem.right (path.tailStart i) = path.tailFinish i := by
  change erasePair system.right
    (path.finish 0) (path.start 0) path.firstDarts_distinct.symm
      (path.tailStart i) = path.tailFinish i
  exact PermutationSystem.erasePair_preserves_surviving_pair
    system.right (path.finish 0) (path.start 0)
    path.firstDarts_distinct.symm (path.tailStart i)
    (path.tailFinish i) (path.paired i.succ)

/-- The tail pairing is an involution. -/
theorem tail_rightInvolutive
    (path : NonloopPathCertificate system (count + 1)) :
    Function.Involutive path.tailSystem.right := by
  change Function.Involutive
    (erasePair system.right (path.finish 0) (path.start 0)
      path.firstDarts_distinct.symm)
  have hback : system.right (path.finish 0) = path.start 0 := by
    rw [← path.paired 0]
    exact path.rightInvolutive (path.start 0)
  exact PermutationSystem.erasePair_involutive_of_pair
    system.right (path.finish 0) (path.start 0)
    path.firstDarts_distinct.symm hback path.rightInvolutive

/-- The tail darts are injective. -/
theorem tail_dartInjective
    (path : NonloopPathCertificate system (count + 1)) :
    Function.Injective
      (fun pair : Fin (count + 1) × Bool =>
        if pair.2 then path.tailFinish pair.1
        else path.tailStart pair.1) := by
  intro first second heq
  have hval := congrArg Subtype.val heq
  have horiginal :
      path.dart (first.1.succ, first.2) =
        path.dart (second.1.succ, second.2) := by
    simpa only [dart, tailStart, tailFinish, apply_ite,
      Subtype.coe_mk] using hval
  have hpair := path.dartInjective horiginal
  exact Prod.ext
    (Fin.succ_injective _ (congrArg Prod.fst hpair))
    (congrArg (fun pair : Fin (count + 2) × Bool => pair.2) hpair)

/-- Tail vertex `i` is the original vertex `i+1`, with only its
dart carrier changed to the two-point survivor subtype. -/
theorem tailVertexRep_val
    (path : NonloopPathCertificate system (count + 1))
    (i : Fin (count + 2)) :
    (pathVertexRep path.tailStart path.tailFinish i).val =
      pathVertexRep path.start path.finish i.succ := by
  by_cases hi : i.val < count + 1
  · have horiginal : i.succ.val < count + 2 := by
      simp only [Fin.val_succ]
      omega
    unfold pathVertexRep
    rw [dite_eq_left hi, dite_eq_left horiginal]
    change path.start (⟨i.val, hi⟩ : Fin (count + 1)).succ =
      path.start ⟨i.succ.val, horiginal⟩
    congr 1
  · have hlast : i.val = count + 1 := by
      have := i.isLt
      omega
    have horiginal : ¬ i.succ.val < count + 2 := by
      simp only [Fin.val_succ]
      omega
    unfold pathVertexRep
    rw [dite_eq_right hi, dite_eq_right horiginal]
    change path.finish (Fin.last count).succ =
      path.finish (Fin.last (count + 1))
    congr 1

/-- Later path vertices are not at the first vertex. -/
theorem laterVertex_not_firstCycle
    (path : NonloopPathCertificate system (count + 1))
    (i : Fin (count + 2)) :
    ¬ system.left.SameCycle
      (pathVertexRep path.start path.finish i.succ)
      (path.start 0) := by
  have hne : i.succ ≠ (0 : Fin (count + 3)) := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  have h := path.vertexSeparate i.succ 0 hne
  simpa only [pathVertexRep_zero] using h

/-- Each tail edge ends at the next path vertex. -/
theorem tail_endCycle
    (path : NonloopPathCertificate system (count + 1))
    (i : Fin (count + 1)) :
    path.tailSystem.left.SameCycle (path.tailFinish i)
      (pathVertexRep path.tailStart path.tailFinish i.succ) := by
  have hold := path.endCycle i.succ
  have hfinishOutside : ¬ system.left.SameCycle
      (path.finish i.succ) (path.start 0) := by
    intro h
    exact path.laterVertex_not_firstCycle i.succ
      (hold.symm.trans h)
  have hrepresentativeOutside : ¬ system.left.SameCycle
      (pathVertexRep path.tailStart path.tailFinish i.succ).val
      (path.start 0) := by
    rw [path.tailVertexRep_val]
    exact path.laterVertex_not_firstCycle i.succ
  have hold' : system.left.SameCycle
      (path.tailFinish i).val
      (pathVertexRep path.tailStart path.tailFinish i.succ).val := by
    change system.left.SameCycle (path.finish i.succ) _
    rw [path.tailVertexRep_val]
    exact hold
  have hcycle :=
    (system.contractNonloopEdge_sameCycle_iff_of_not_secondCycle
      (path.finish 0) (path.start 0)
      path.firstDarts_distinct.symm
      (fun h => path.first_nonloop h.symm)
      (path.tailFinish i)
      (pathVertexRep path.tailStart path.tailFinish i.succ)
      hfinishOutside hrepresentativeOutside).mpr hold'
  exact hcycle

/-- Distinct tail path vertices are separate. -/
theorem tail_vertexSeparate
    (path : NonloopPathCertificate system (count + 1))
    (i j : Fin (count + 2)) (hij : i ≠ j) :
    ¬ path.tailSystem.left.SameCycle
      (pathVertexRep path.tailStart path.tailFinish i)
      (pathVertexRep path.tailStart path.tailFinish j) := by
  have hsuccessor : i.succ ≠ j.succ :=
    fun h => hij (Fin.succ_injective _ h)
  have hold := path.vertexSeparate i.succ j.succ hsuccessor
  have hiOutside : ¬ system.left.SameCycle
      (pathVertexRep path.tailStart path.tailFinish i).val
      (path.start 0) := by
    rw [path.tailVertexRep_val]
    exact path.laterVertex_not_firstCycle i
  have hjOutside : ¬ system.left.SameCycle
      (pathVertexRep path.tailStart path.tailFinish j).val
      (path.start 0) := by
    rw [path.tailVertexRep_val]
    exact path.laterVertex_not_firstCycle j
  intro hsame
  have hbefore :=
    (system.contractNonloopEdge_sameCycle_iff_of_not_secondCycle
      (path.finish 0) (path.start 0)
      path.firstDarts_distinct.symm
      (fun h => path.first_nonloop h.symm)
      (pathVertexRep path.tailStart path.tailFinish i)
      (pathVertexRep path.tailStart path.tailFinish j)
      hiOutside hjOutside).mp hsame
  rw [path.tailVertexRep_val, path.tailVertexRep_val] at hbefore
  exact hold hbefore

/-- Deleting the first paired edge leaves a shorter path with all
the same certificate fields. This is the induction step for a finite
non-loop contraction trace. -/
def tail
    (path : NonloopPathCertificate system (count + 1)) :
    NonloopPathCertificate path.tailSystem count where
  start := path.tailStart
  finish := path.tailFinish
  paired := path.tail_paired
  rightInvolutive := path.tail_rightInvolutive
  dartInjective := path.tail_dartInjective
  endCycle := path.tail_endCycle
  vertexSeparate := path.tail_vertexSeparate

end NonloopPathCertificate

end SymPlGH.Source
