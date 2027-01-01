module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPassNat
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The vacuum passing the host from the left through a range of the vacuum (Section 15)

Lemma 15.17 (the passage of the vacuum through the host, in `Λ`), Lemma 15.17 (the
separability tensor), Lemma 15.17 (the separability element passed through its two legs), Section 15
(the passage through a supported range).

For a unitary passage `V` of an object `R` through `X`, an isometry `ι : R → X`, the passage written on `X`,
`Vp = (ι^* ⊗ 1) V (1 ⊗ ι)`, and an isometry `w : L → R` whose range projection commutes with `V^*`, the reverse
`r_L^*` of the compression `r_L` of `V^*` to `L` is a passage of `L` through `X` along which `Vp` is natural
(`vacCompress_natural_left`); a separability element passed through its two legs by `r_L` is passed by `r_L^*` the
other way (`transparent_reverse`). At the cell (`RNatCell`):

* `cellVacRDL`: **the passage of `D` through the host**, the reverse of `r_D` (`cellVacRD`);
* `cellVacRDL_vacPass`: **`Vp` is natural along `g = w ι`**: `(g ▷ C) Vp = r_D^* (C ◁ g)` (the premise `hg` of the
  host crossed identity from the left);
* `cellVacRDL_transparent_of`: **the separability element cut to `J′` passes `D` through its two legs by `r_D^*` from
  the left** (the premise `ht` of the host crossed identity from the left).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The passage written on `X` is natural along a range inside the vacuum, from the left**
(Section 15): for `Vp = (ι^* ⊗ 1) V (1 ⊗ ι)` and an isometry `w : L → R` whose range projection commutes with `V^*`,
`(wι ⊗ 1) Vp = r_L^* (1 ⊗ wι)`, `r_L` the compression of `V^*` to `L`. -/
theorem vacCompress_natural_left {X R L : C} (V : Passage d R X) (ι : R ⟶ X) (hι : ι ≫ d.adjoint ι = 𝟙 R)
    (w : L ⟶ R) (iso : w ≫ d.adjoint w = 𝟙 L)
    (rule : (X ◁ (d.adjoint w ≫ w)) ≫ (Passage.reverse V).map = (Passage.reverse V).map ≫ ((d.adjoint w ≫ w) ▷ X)) :
    ((w ≫ ι) ▷ X) ≫ ((d.adjoint ι ▷ X) ≫ V.map ≫ (X ◁ ι)) =
      (Passage.reverse ((Passage.reverse V).restrictCarrier w iso rule)).map ≫ (X ◁ (w ≫ ι)) := by
  have r' : V.map ≫ (X ◁ (d.adjoint w ≫ w)) = ((d.adjoint w ≫ w) ▷ X) ≫ V.map := by
    have e := congrArg d.adjoint rule
    change d.adjoint ((X ◁ (d.adjoint w ≫ w)) ≫ d.adjoint V.map) =
      d.adjoint (d.adjoint V.map ≫ ((d.adjoint w ≫ w) ▷ X)) at e
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint'] at e
    simpa only [Category.assoc] using e
  have uu : w ≫ d.adjoint w ≫ w = w := by rw [← Category.assoc, iso, Category.id_comp]
  change _ = d.adjoint ((X ◁ w) ≫ d.adjoint V.map ≫ (d.adjoint w ▷ X)) ≫ (X ◁ (w ≫ ι))
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint', Category.assoc]
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc ι, hι,
    MonoidalCategory.id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_comp X w ι,
    ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% r', ← MonoidalCategory.comp_whiskerRight_assoc, uu]

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.QPY_2 Notation.CrossEY Notation.EDagCY Notation.JRgY Notation.etaY Notation.dltY
  Notation.muCY Notation.ShcY_ActcY Notation.RlY Notation.RCoY_2 Notation.dBY Notation.LiftsY_2 Notation.RvY
  Notation.VIY Notation.VpY Notation.VY Notation.IncY Notation.EDagRY

/-- **The passage of a range `D` of the vacuum letters through the host** (Section 15): the reverse of
`r_D`. -/
def cellVacRDL {Dc : BimCat (cornerRefFrobenius (corner_one Y.O.res))} (w : Dc ⟶ RvY)
    (iso : w ≫ (dBY).adjoint w = 𝟙 Dc)
    (rule : ((RCoY) ◁ ((dBY).adjoint w ≫ w)) ≫ (Structure.Passage.reverse (VY)).map =
      (Structure.Passage.reverse (VY)).map ≫ (((dBY).adjoint w ≫ w) ▷ (RCoY))) :
    Structure.Passage (dBY) Dc (RCoY) :=
  Structure.Passage.reverse (Y.cellVacRD w iso rule)

/-- **`Vp` is natural along `g = w ι`, from the left** (Lemma 15.17): `(g ▷ C) Vp = r_D^* (C ◁ g)`. -/
theorem cellVacRDL_vacPass {Dc : BimCat (cornerRefFrobenius (corner_one Y.O.res))} (w : Dc ⟶ RvY)
    (iso : w ≫ (dBY).adjoint w = 𝟙 Dc)
    (rule : ((RCoY) ◁ ((dBY).adjoint w ≫ w)) ≫ (Structure.Passage.reverse (VY)).map =
      (Structure.Passage.reverse (VY)).map ≫ (((dBY).adjoint w ≫ w) ▷ (RCoY))) :
    ((w ≫ (VIY).hom) ▷ (RCoY)) ≫ (VpY).hom = (Y.cellVacRDL w iso rule).map ≫ ((RCoY) ◁ (w ≫ (VIY).hom)) :=
  vacCompress_natural_left (VY) (VIY).hom (Y.cellJVacIncl_iso_Y) w iso rule

end RNatCell

end SymPlGH.Evaluation.Odd.Record
