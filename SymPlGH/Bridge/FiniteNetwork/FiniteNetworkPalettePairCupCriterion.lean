module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTemplate
public import SymPlGH.Core.Finite.FiniteOrderedCupSelective

/-!
# Cup criterion on a fixed palette pair template

A triangle is selective when its coupon is designated non-affine and
its two supported local tuples differ. The criterion says that every
orientation-corrected nonnegative, cup-null two-cycle vanishes on all
such triangles. The non-affine designation and exact finite support
table are explicit inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open scoped Classical

namespace FiniteNetworkPalettePairTemplate

variable {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)

/-- Selective triangles of the pair template. -/
def Selective (nonAffine : Coupon P → Prop)
    (triangle : Triangle P tables) : Prop :=
  nonAffine triangle.1.1 ∧ triangle.1.2.1 ≠ triangle.1.2.2

/-- The finite pair-template cup criterion,
with the exact support table and non-affine coupon predicate supplied. -/
def CupCriterion
    (H : FiniteNetworkPaletteDomainsExact P (fun _ _ => True) tables)
    (nonAffine : Coupon P → Prop) : Prop :=
  (complex P tables H).edges.SelectiveCupCriterion
    sign (Selective P tables nonAffine)

/-- A nonnegative cup-null pair cycle has zero coefficient at any
selective triangle. -/
theorem CupCriterion.vanishes
    (H : FiniteNetworkPaletteDomainsExact P (fun _ _ => True) tables)
    (nonAffine : Coupon P → Prop)
    (hcriterion : CupCriterion P tables H nonAffine)
    (n : (complex P tables H).edges.twoCycleSpace)
    (hnonneg : ∀ triangle,
      0 ≤ sign triangle * n.1 triangle)
    (hcup : ∀ c d : (complex P tables H).edges.oneCocycles,
      (complex P tables H).edges.cupPairing n.1 c.1 d.1 = 0)
    (triangle : Triangle P tables)
    (hselective : Selective P tables nonAffine triangle) :
    n.1 triangle = 0 :=
  hcriterion n hnonneg hcup triangle hselective

end FiniteNetworkPalettePairTemplate

end SymPlGH.Bridge
