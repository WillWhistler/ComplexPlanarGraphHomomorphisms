module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftFibre
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJBridge
public import SymPlGH.Evaluation.Odd.Fine.TwistUnits
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockFacts
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairLetters
public import SymPlGH.Evaluation.Odd.Structure.CentralRangeCompress
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The comparison code on the two total-zero lifts as an algebra of the detector ranges at the cell (Lemma 15.17)

Lemma 15.17 (`J′` on two host letters, a range in `X_t ⊗ X_f` with the unit `ι ⊗ ι`),
Lemma 15.17 (the passages of the comparison code through `W` and `Wᵛ` keep its range, pass its
product and flip its unit), Section 44.

At the cell of a support pair:

* `jLiftAlg`: the comparison code pulled back to the word `X_t ⊗ X_f` of the two total-zero lifts of the probes along
  the inclusion `j` into the two host letters;
* `jLiftAlg_wire_e`, `jLiftAlg_wire_mul`, `jLiftAlg_wire_unit`: **its structure maps intertwine the passages of the
  pair of lifts through `W` and `Wᵛ`** (from the passages of the comparison code and the naturality of `j`);
* `jLiftLaws`: its unscaled product and unit, the unit being the tensor of the lift states (`jUnit₀_incl`);
* `jBtc`, `jBtc_central`: **the comparison code as an algebra of the self-adjoint ranges of `Tc` with central
  structure maps**; `jCornerAlg`: its compression to a simple-unit corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

/-- A unit of a product on its range, on two copies. -/
theorem unit_tensor_mul_of {K : Type*} [Category K] [MonoidalCategory K] {W : K} {u : 𝟙_ K ⟶ W}
    {m : W ⊗ W ⟶ W} {e : W ⟶ W} (hm : (λ_ W).inv ≫ (u ▷ W) ≫ m = e) (he : u ≫ e = u) :
    (λ_ (𝟙_ K)).inv ≫ (u ⊗ₘ u) ≫ m = u := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, ← Category.assoc (λ_ _).inv, ← leftUnitor_inv_naturality,
    Category.assoc, hm, he]

section PullUnits

variable {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]
  [MonoidalLinear ℂ K] {Dg : MonoidalDagger K} {H Hk : K} (B : RangeFrobenius Dg H) (V : Hk ⟶ H)
  (h1 : B.e ≫ Dg.adjoint V ≫ V = B.e) (h2 : Dg.adjoint V ≫ V ≫ B.e = B.e) {u : 𝟙_ K ⟶ H}

include h1 in
/-- A unit absorbed by the projection is absorbed by the range of the pull-back inclusion. -/
theorem pull_unit_absorb (hue : u ≫ B.e = u) : u ≫ Dg.adjoint V ≫ V = u := by
  rw [← hue, Category.assoc, h1]

include h1 in
/-- A point of the range of a range Frobenius algebra, pulled back, lies in the range of the pull. -/
theorem pull_point_e (hue : u ≫ B.e = u) : (u ≫ Dg.adjoint V) ≫ (B.pull V h1 h2).e = u ≫ Dg.adjoint V := by
  rw [RangeFrobenius.pull_e, Category.assoc, ← Category.assoc (Dg.adjoint V), ← Category.assoc u,
    pull_unit_absorb B V h1 hue, ← Category.assoc, hue]

include h1 in
/-- A unit of a product, pulled back, is a unit of the pulled product. -/
theorem pull_point_mul (hue : u ≫ B.e = u) {m : H ⊗ H ⟶ H} (hm : (λ_ (𝟙_ K)).inv ≫ (u ⊗ₘ u) ≫ m = u) :
    (λ_ (𝟙_ K)).inv ≫ ((u ≫ Dg.adjoint V) ⊗ₘ (u ≫ Dg.adjoint V)) ≫ (V ⊗ₘ V) ≫ m ≫ Dg.adjoint V =
      u ≫ Dg.adjoint V := by
  rw [← Category.assoc ((u ≫ Dg.adjoint V) ⊗ₘ (u ≫ Dg.adjoint V)), tensorHom_comp_tensorHom, Category.assoc u,
    pull_unit_absorb B V h1 hue, ← Category.assoc, ← Category.assoc, Category.assoc _ _ m, hm]

/-- If the multiplication of `B` is `a • m`, the multiplication of its pullback along `V` is `a •
    ((V ⊗ V) ≫ m ≫ Vᴴ)`. -/
theorem pull_mul_smul {a : ℂ} {m : H ⊗ H ⟶ H} (hB : B.mul = a • m) :
    (B.pull V h1 h2).mul = a • ((V ⊗ₘ V) ≫ m ≫ Dg.adjoint V) := by
  rw [RangeFrobenius.pull_mul, hB, Linear.smul_comp, Linear.comp_smul]

/-- If the unit of `B` is `b • u`, the unit of its pullback along `V` is `b • (u ≫ Vᴴ)`. -/
theorem pull_unit_smul {b : ℂ} (hB : B.unit = b • u) : (B.pull V h1 h2).unit = b • (u ≫ Dg.adjoint V) := by
  rw [RangeFrobenius.pull_unit, hB, Linear.smul_comp]

end PullUnits

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.RawY Notation.InclY Notation.PLiftY Notation.UReal Notation.HutY_2 Notation.PFixY
  Notation.PLawY Notation.PSymmY Notation.PairW Notation.PLL

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

/-- The comparison inclusion is natural for the wire passages. -/
theorem jIncl_wire (b : Bool) : ObjNatural (PLL b) (Y.jLetterPass b) (InclY) :=
  cellJIncl_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos b

/-- The host inclusion is actual. -/
theorem jHostIncl_actual : (InclY) ∈ (EActY).actual :=
  cellJIncl_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end RNatCell

end SymPlGH.Evaluation.Odd.Record
