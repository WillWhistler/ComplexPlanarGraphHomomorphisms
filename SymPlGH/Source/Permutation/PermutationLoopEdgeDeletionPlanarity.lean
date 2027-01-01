module

public import SymPlGH.Source.Permutation.PermutationNonloopEdgeContractionSymmetry
public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity
public import SymPlGH.Source.Permutation.PermutationEdgePairContraction
public import SymPlGH.Source.Permutation.PermutationNonloopTraceCarrierCard

/-!
# Deleting a planar loop edge

An edge whose darts lie in one rotation cycle can be deleted by first
splitting that vertex at the two dart successors and then contracting
the resulting non-loop edge. This identity also covers an isolated
one-loop component: the temporary split has two unary vertices.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Permutation
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Splitting the vertex at the two loop ends, then contracting the
resulting non-loop edge, is literally paired-edge deletion. -/
theorem erasePairedEdge_eq_split_contract
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second) :
    system.erasePairedEdge first second hdistinct =
      (system.swapLeft (system.left first) (system.left second)).contractNonloopEdge
        first second hdistinct := by
  let split := system.swapLeft (system.left first) (system.left second)
  have hfirst : split.left first = system.left second := by
    simp [split, swapLeft, Equiv.Perm.mul_apply]
  have hsecond : split.left second = system.left first := by
    simp [split, swapLeft, Equiv.Perm.mul_apply]
  have hrotation :
      Equiv.swap (split.left first) (split.left second) * split.left =
        system.left := by
    rw [hfirst, hsecond]
    simp [split, swapLeft, Equiv.swap_comm]
  apply PermutationSystem.ext
  · change erasePair system.left first second hdistinct =
      erasePair
        (Equiv.swap (split.left first) (split.left second) * split.left)
        first second hdistinct
    rw [hrotation]
  · change erasePair system.right first second hdistinct =
      erasePair split.right first second hdistinct
    rfl

variable [Fintype α]

/-- The selected loop becomes a genuine non-loop edge after splitting
its incident vertex at the two successor corners. -/
theorem loop_split_separates_endpoints
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hloop : system.left.SameCycle first second) :
    ¬ (system.swapLeft (system.left first) (system.left second)).left.SameCycle
        first second := by
  let split := system.swapLeft (system.left first) (system.left second)
  have hfirst : split.left first = system.left second := by
    simp [split, swapLeft, Equiv.Perm.mul_apply]
  have hsecond : split.left second = system.left first := by
    simp [split, swapLeft, Equiv.Perm.mul_apply]
  have holdFirst : system.left.SameCycle first (system.left first) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)
  have holdSecond : system.left.SameCycle second (system.left second) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left second)
  have hnext : system.left.SameCycle
      (system.left first) (system.left second) :=
    holdFirst.symm.trans (hloop.trans holdSecond)
  have hnextDistinct : system.left first ≠ system.left second :=
    fun h => hdistinct (system.left.injective h)
  have hnewNext : ¬ split.left.SameCycle
      (system.left first) (system.left second) := by
    exact not_sameCycle_swap_mul_of_sameCycle hnextDistinct hnext
  intro hnew
  have hstepFirst : split.left.SameCycle first (split.left first) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl split.left first)
  have hstepSecond : split.left.SameCycle second (split.left second) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl split.left second)
  have hnext' : split.left.SameCycle
      (split.left first) (split.left second) :=
    hstepFirst.symm.trans (hnew.trans hstepSecond)
  rw [hfirst, hsecond] at hnext'
  exact hnewNext hnext'.symm

/-- Deleting a loop edge from a planar paired permutation system
preserves the zero Euler measure. Extra edges joining vertices of the
same selected subgraph may therefore be discarded after contracting
a rooted spanning forest. -/
theorem erasePairedLoop_planarEuler
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hfixed : ∀ point, system.right point ≠ point)
    (hloop : system.left.SameCycle first second)
    (hplane : system.planarEulerMeasure = 0) :
    (system.erasePairedEdge first second hdistinct).planarEulerMeasure = 0 := by
  letI : LinearOrder α :=
    LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  let split := system.swapLeft (system.left first) (system.left second)
  have holdFirst : system.left.SameCycle first (system.left first) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)
  have holdSecond : system.left.SameCycle second (system.left second) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left second)
  have hnext : system.left.SameCycle
      (system.left first) (system.left second) :=
    holdFirst.symm.trans (hloop.trans holdSecond)
  have hle : split.planarEulerMeasure ≤ system.planarEulerMeasure := by
    unfold planarEulerMeasure
    simpa only [split, add_comm] using
      (add_le_add_right
        (system.eulerPotential_swapLeft_le_of_left_sameCycle hnext)
        ((Fintype.card α / 2 : ℕ) : ℤ))
  have hsplitInvol : Function.Involutive split.right := hinvolutive
  have hsplitFixed : ∀ point, split.right point ≠ point := hfixed
  have hnonnegative : 0 ≤ split.planarEulerMeasure :=
    split.planarEulerMeasure_nonnegative hsplitInvol hsplitFixed
  have hsplitPlane : split.planarEulerMeasure = 0 := by omega
  have hseparate : ¬ split.left.SameCycle first second :=
    system.loop_split_separates_endpoints first second hdistinct hloop
  have hcard := card_pairSurvivor_add_two first second hdistinct
  obtain ⟨half, heven⟩ :=
    FinitePairing.even_card_of_involutive_fixedPointFree
      system.right hinvolutive hfixed
  have hedge : Fintype.card (PairSurvivor first second) / 2 + 1 =
      Fintype.card α / 2 := by omega
  have hcontract :
      (split.contractNonloopEdge first second hdistinct).planarEulerMeasure = 0 := by
    exact (split.contractNonloopEdge_planarEuler_iff
      first second hdistinct hpair hinvolutive hseparate
      (Fintype.card α / 2)
      (Fintype.card (PairSurvivor first second) / 2)
      hedge).mpr hsplitPlane
  rw [system.erasePairedEdge_eq_split_contract first second hdistinct]
  exact hcontract

end SymPlGH.Source.PermutationSystem
