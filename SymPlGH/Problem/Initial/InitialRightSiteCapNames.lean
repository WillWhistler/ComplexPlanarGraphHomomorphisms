module

public import SymPlGH.Problem.Initial.InitialRightInterleavedSite
public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedSiteAddresses
public import SymPlGH.Problem.SubdividedCouponRows

/-!
# Use the numbered clock-zero arms on the original old cap

The original reversed arm roster names the signed ribbon and
its two host wires. The incidence equivalence selects the
actual retained half of each wire at the original right site.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source PlanarHom MultiGraph Kasteleyn
open SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Bridge.RotationContour (finRotate_value)
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (v : Fin x.val.val.val.val.graph.val.rightVertices)

local notation "input" => x.val.val.val.val.graph
local notation "site" => (Sum.inl (Sum.inr v))
local notation "m" => initialRightSiteArmCount D x v
local notation "k" => (initialRightSiteArmCount D x v - 1)
local notation "well" => x.val.property.1.1
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "success" => (run).success
local notation "seed" => (run).seed
local notation "G" => checkerboardNativeRailSkeleton (input) (success) (seed)

theorem InitialRightSiteCapNames.count : m = k+1 := by
  have positive := initialRightSiteArmCount_pos D x v
  omega
open InitialRightSiteCapNames

def armTriple : Fin m × Fin 3 ≃ Fin (checkerboardSiteArity k) :=
  (Equiv.prodCongr (finCongr (count D x v)) (Equiv.refl _)).trans (checkerboardSiteTripleIndex k)

def InitialRightSiteCapNames.word : Fin (checkerboardSiteArity k) ≃ CheckerboardSiteRailSlot (input) (.inr v) :=
  checkerboardNativeExchangedSiteWord (input) (well) (success) (seed) (.inr v) k (count D x v)
    (checkerboardReversedSiteArmOrder (input) (well) (success) (.inr v) k (count D x v))

/-- Name each original right triple on the actual subdivided
clock-zero rail graph, including both original host incidences. -/
def initialRightSiteCoarseCaps :
    Fin m × Fin 3 ≃ {a : Dart (CheckerboardNativeWire (input) (success) × Bool) //
      ((G).subdivide.dartPair a).1 = Sum.inl site} :=
  (armTriple D x v).trans ((word D x v).trans
    ((checkerboardNativeHostSocket (input) (success) (seed) site).trans
      ((G).subdivideOriginalDartEquiv site).symm))

/-- The first incidence of a right triple is the original
numbered signed arm at that exact reversed clock position. -/
theorem initialRightSiteCoarseCaps_arm (i : Fin m) :
    (initialRightSiteCoarseCaps D x v (i,0)).val =
      subdivideOriginalArm (checkerboardNativeSocketDart (input) (success) (seed) site
        (.inl (checkerboardReversedSiteArmOrder (input) (well) (success) (.inr v) k (count D x v)
          (finCongr (count D x v) i)))) := by
  change subdivideOriginalArm (checkerboardNativeSocketDart (input) (success) (seed) site
    (word D x v (checkerboardSiteTripleIndex k (finCongr (count D x v) i,0)))) = _
  rw [word,checkerboardNativeExchangedSiteWord_arm]

/-- The two single-lane host incidences belong to the original
leaf paired with the same signed arm by the positive rotation. -/
theorem initialRightSiteCoarseCaps_host (i : Fin m) (j : Fin 2) :
    (initialRightSiteCoarseCaps D x v (i,j.succ)).val =
      subdivideOriginalArm (checkerboardNativeSocketDart (input) (success) (seed) site
        (.inr (checkerboardExchangedSiteLeafPair (input) (success) (seed) (.inr v) (well)
          (checkerboardReversedSiteArmOrder (input) (well) (success) (.inr v) k (count D x v)
            (finCongr (count D x v) i)),j))) := by
  change subdivideOriginalArm (checkerboardNativeSocketDart (input) (success) (seed) site
    (word D x v (checkerboardSiteTripleIndex k (finCongr (count D x v) i,j.succ)))) = _
  rw [word,checkerboardNativeExchangedSiteWord_leaf]

private theorem capCount : m*3 = checkerboardSiteArity k := by
  rw [checkerboardSiteArity_eq,← count D x v]
  exact Nat.mul_comm _ _

/-- All original right-site ribbons leave their site at the
physical source end of the retained half-strip. -/
theorem initialRightSiteCoarseCaps_direction (p : Fin m × Fin 3) :
    (initialRightSiteCoarseCaps D x v p).val.2 = true := by
  change (checkerboardNativeSocketDart (input) (success) (seed) site (word D x v (armTriple D x v p))).2 = true
  rw [checkerboardNativeSocketDart]
  dsimp only
  rw [checkerboardNativeSocketEnds_site]
  rfl

end SymPlGH.Record
