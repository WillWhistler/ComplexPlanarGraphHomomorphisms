module

public import PlanarHom.RadialPottsAssemblyCircleArches
public import PlanarHom.PlaneDiskSquareMap
public import PlanarHom.PlaneDrawingPolePlacement
public import PlanarHom.PlanarTrimmedSquarePort
public import Mathlib.Tactic

/-!
# Adjacent polygon arcs at prescribed circle ports

The noninterleaving-arch theorem separates complete arc
ranges. Polygon sides share their endpoints, so their open arcs need
a weak version that allows equality at an interval endpoint.
-/

@[expose] public section

noncomputable section

open Set unitInterval
open PlanarHom.MultiGraph
open PlanarHom.PlanarityLRRealization
open PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.DiskSquareMap
open PlanarHom.CirclePoleChart

namespace SymPlGH.Bridge.XZZCyclePatch

/-- Closed intervals may be disjoint, or one may be properly nested
in the other. Shared endpoints are allowed. -/
def WeakNoninterleaving (a b c d : ℝ) : Prop :=
  b ≤ c ∨ d ≤ a ∨
    (a ≤ c ∧ d ≤ b ∧ (a < c ∨ d < b)) ∨
    (c ≤ a ∧ b ≤ d ∧ (c < a ∨ b < d))

private theorem arch_height_strict (a b : ℝ) (hab : a ≠ b)
    (t : I) (ht : Inside t) :
    min a b < (arch 0 a b t).2 ∧
      (arch 0 a b t).2 < max a b := by
  change min a b < a + (b-a)*(t:ℝ) ∧
    a + (b-a)*(t:ℝ) < max a b
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr h) ht.1]
    · nlinarith [mul_pos (sub_pos.mpr h)
        (sub_pos.mpr ht.2)]
  · rw [min_eq_right h.le, max_eq_left h.le]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr h)
        (sub_pos.mpr ht.2)]
    · nlinarith [mul_pos (sub_pos.mpr h) ht.1]

/-- Open arch points cannot coincide when their endpoint intervals
are weakly noninterleaving. They may share boundary endpoints. -/
theorem arch_open_disjoint_of_weak
    (a b c d : ℝ) (hab : a ≠ b) (hcd : c ≠ d)
    (horder : WeakNoninterleaving (min a b) (max a b)
      (min c d) (max c d))
    (s t : I) (hs : Inside s) (ht : Inside t) :
    arch 0 a b s ≠ arch 0 c d t := by
  intro heq
  have hys := arch_height_strict a b hab s hs
  have hyt := arch_height_strict c d hcd t ht
  have hy := congrArg Prod.snd heq
  have hx := congrArg Prod.fst heq
  rw [arch_first_eq 0 a b s, arch_first_eq 0 c d t] at hx
  rcases horder with h | h | ⟨hac, hdb, hc | hd⟩ |
      ⟨hca, hbd, hc | hd⟩
  · linarith
  · linarith
  · have hp := mul_pos (sub_pos.mpr hc)
        (sub_pos.mpr hyt.2)
    have hq := mul_nonneg (sub_nonneg.mpr hdb)
        (sub_nonneg.mpr (le_of_lt hys.1))
    nlinarith
  · have hp := mul_pos (sub_pos.mpr hd)
        (sub_pos.mpr hys.1)
    have hq := mul_nonneg (sub_nonneg.mpr hac)
        (sub_nonneg.mpr (le_of_lt hyt.2))
    nlinarith
  · have hp := mul_pos (sub_pos.mpr hc)
        (sub_pos.mpr hys.2)
    have hq := mul_nonneg (sub_nonneg.mpr hbd)
        (sub_nonneg.mpr (le_of_lt hyt.1))
    nlinarith
  · have hp := mul_pos (sub_pos.mpr hd)
        (sub_pos.mpr hyt.1)
    have hq := mul_nonneg (sub_nonneg.mpr hca)
        (sub_nonneg.mpr (le_of_lt hys.2))
    nlinarith

end SymPlGH.Bridge.XZZCyclePatch
