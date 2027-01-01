module

public import PlanarHom.FiniteCirclePointGap
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Tactic

/-!
# Height order of finitely many circle points

An omitted pole gives injective real Cayley heights on any finite family
of distinct unit-circle directions. Sorting those heights produces an
equivalence from a finite interval to the original labels and a strictly
increasing height sequence.
-/

@[expose] public section

noncomputable section
open PlanarHom PlanarHom.MultiGraph
open PlanarHom.RadialPottsAssemblyGeometry

namespace PlanarHom.CirclePoleChart
variable {ι : Type*} [Fintype ι]
variable (directions : ι → Plane) (pole : Plane)

def finitePointHeight (i : ι) : ℝ := height pole (directions i)

def sortedCirclePorts : List ι := by
  classical
  exact (Finset.univ.toList).mergeSort
    (fun a b => decide (finitePointHeight directions pole a ≤
      finitePointHeight directions pole b))

theorem sortedCirclePorts_perm :
    (sortedCirclePorts directions pole).Perm (Finset.univ.toList : List ι) := by
  classical
  exact List.mergeSort_perm _ _

theorem sortedCirclePorts_nodup : (sortedCirclePorts directions pole).Nodup := by
  classical
  exact (sortedCirclePorts_perm directions pole).symm.nodup (Finset.nodup_toList _)

theorem sortedCirclePorts_mem (i : ι) : i ∈ sortedCirclePorts directions pole := by
  classical
  rw [(sortedCirclePorts_perm directions pole).mem_iff]
  simp

theorem sortedCirclePorts_pairwise_le :
    (sortedCirclePorts directions pole).Pairwise
      (fun a b => finitePointHeight directions pole a ≤
        finitePointHeight directions pole b) := by
  classical
  have htrans (a b c : ι)
      (hab : decide (finitePointHeight directions pole a ≤
        finitePointHeight directions pole b) = true)
      (hbc : decide (finitePointHeight directions pole b ≤
        finitePointHeight directions pole c) = true) :
      decide (finitePointHeight directions pole a ≤
        finitePointHeight directions pole c) = true := by
    exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
  have htotal (a b : ι) :
      (decide (finitePointHeight directions pole a ≤
          finitePointHeight directions pole b) ||
        decide (finitePointHeight directions pole b ≤
          finitePointHeight directions pole a)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hh := List.pairwise_mergeSort htrans htotal (Finset.univ.toList : List ι)
  apply hh.imp
  intro a b h
  exact of_decide_eq_true h

omit [Fintype ι] in theorem finitePointHeight_injective
    (hpole : rayLength pole = 1)
    (hdirections : ∀ i, rayLength (directions i) = 1)
    (hne : ∀ i, directions i ≠ pole)
    (hinj : Function.Injective directions) :
    Function.Injective (finitePointHeight directions pole) := by
  intro i j h
  apply hinj
  exact height_injective hpole (hdirections i) (hdirections j)
    (hne i) (hne j) h

theorem sortedCirclePorts_pairwise_lt
    (hpole : rayLength pole = 1)
    (hdirections : ∀ i, rayLength (directions i) = 1)
    (hne : ∀ i, directions i ≠ pole)
    (hinj : Function.Injective directions) :
    (sortedCirclePorts directions pole).Pairwise
      (fun a b => finitePointHeight directions pole a <
        finitePointHeight directions pole b) := by
  have hle := sortedCirclePorts_pairwise_le directions pole
  have hne' : (sortedCirclePorts directions pole).Pairwise (· ≠ ·) :=
    (sortedCirclePorts_nodup directions pole)
  apply (hle.and hne').imp
  intro a b hab
  exact lt_of_le_of_ne hab.1
    ((finitePointHeight_injective directions pole hpole hdirections hne hinj).ne hab.2)

def sortedCirclePortEquiv :
    Fin (sortedCirclePorts directions pole).length ≃ ι := by
  classical
  exact List.Nodup.getEquivOfForallMemList
    (sortedCirclePorts directions pole)
    (sortedCirclePorts_nodup directions pole)
    (sortedCirclePorts_mem directions pole)

theorem sortedCirclePortEquiv_strictMono
    (hpole : rayLength pole = 1)
    (hdirections : ∀ i, rayLength (directions i) = 1)
    (hne : ∀ i, directions i ≠ pole)
    (hinj : Function.Injective directions) :
    StrictMono (fun i : Fin (sortedCirclePorts directions pole).length =>
      finitePointHeight directions pole (sortedCirclePortEquiv directions pole i)) := by
  intro i j hij
  have h := (List.pairwise_iff_getElem.mp
    (sortedCirclePorts_pairwise_lt directions pole hpole hdirections hne hinj))
    i.val j.val i.isLt j.isLt hij
  simpa [sortedCirclePortEquiv, List.Nodup.getEquivOfForallMemList] using h

end PlanarHom.CirclePoleChart
