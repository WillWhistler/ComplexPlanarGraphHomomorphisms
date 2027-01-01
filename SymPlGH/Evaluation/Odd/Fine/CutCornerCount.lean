module

public import SymPlGH.Evaluation.Odd.Fine.CutCornerRange
public import SymPlGH.Evaluation.Odd.Fine.CutVacuumCount

/-!
# The vacuum of a cut on a component, with the count of its blocks (Section 15)

Lemma 15.17 (at the matching cut, on one common unit component, the graded-simple blocks
`B_i`, `i ∈ I`, of the vacuum; on every simple component of the endomorphisms of
the unit, the symmetric family has a simple unit).

* `RangePassage.und_frobeniusClosure`: the closure by the cup of a range vacuum of a corner has the underlying arrow
  the closure of the underlying maps;
* `VacuumCrossingsCore.exists_cutRangeCentre_count`: the range vacuum on a component `o` of
  `exists_cutRangeCentre`, and the closure of its centre projection by its cup is `|I| o` for the number `|I|` of
  blocks of its `VacuumBlocksRead` (`VacuumCrossings.exists_vacuumRangeCentre_count` in the corner of `o`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
  SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric (sepMorW)

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangePassage

variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)] {Y : Corner d o}
  (B : RangePassage (Corner.dagger (d := d) (o := o)) Y)

/-- **The closure by the cup of a range vacuum of a corner, read on the base**, is the closure of the underlying
arrow by the cup of the underlying maps. -/
theorem und_frobeniusClosure (f : Y ⟶ Y) :
    Corner.und (frobeniusClosure (Corner.dagger (d := d) (o := o)) B.mul B.unit f) =
      frobeniusClosure d B.kMul B.kUnit (Corner.und f) := by
  change (B.kUnit ≫ d.adjoint B.kMul) ≫ (Corner.und f ⊗ₘ Y.obj.obj.p) ≫ d.adjoint (B.kUnit ≫ d.adjoint B.kMul) =
    (B.kUnit ≫ d.adjoint B.kMul) ≫ (Corner.und f ▷ Y.obj.obj.X) ≫ d.adjoint (B.kUnit ≫ d.adjoint B.kMul)
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_adjoint]
  simp only [Category.assoc]
  rw [reassoc_of% B.k_whiskerLeft_mul]

end RangePassage

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {K : CutVacua D}

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace VacuumCrossingsCore

variable (Cr : VacuumCrossingsCore K) {o : 𝟙_ C ⟶ 𝟙_ C} (hco : Cr.Component o)

include hco in
/-- **The vacuum of a cut on a component, with the count of its blocks** (Lemma 15.17): as
`exists_cutRangeCentre`, and the closure of the centre projection of the range vacuum by its cup is `|I| o` for the
number `|I|` of blocks of the `VacuumBlocksRead`. -/
theorem exists_cutRangeCentre_count (rows : ∀ X : C, D.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (hclos : Cr.CutCupClosures o) (hG : Cr.CutPowers o) :
    ∃ (V : RangeCentre D K.hostObj) (W : VacuumBlocksRead), V.e = lact o K.hostObj ≫ K.vacE ∧
      V.mul = lact o (K.hostObj ⊗ K.hostObj) ≫ K.vacMul ∧ V.unit = K.vacUnit ≫ lact o K.hostObj ∧
      V.self = lact o (K.hostObj ⊗ K.hostObj) ≫ Cr.vacSelf ∧ V.dB = (W.dB : ℝ) ∧
      frobeniusClosure D V.mul V.unit (sepMorW D V.mul V.unit V.self) = (W.r : ℂ) • o := by
  obtain ⟨V', W, he, hm, hu, hs, hd, hcl⟩ := (Cr.cutCrossings hco).exists_vacuumRangeCentre_count
    (fun X => Corner.rowState (naturalRowState Cr.Xs rows) X)
    (Corner.finiteDimensional (natural_finiteDimensional Cr.Xs fin))
    (Cr.cutCupClosures hco hclos) (Cr.cut_powers hco hG)
  have hcl' : frobeniusClosure (Corner.dagger (d := naturalDagger Cr.Xs) (o := Cr.compNat hco)) V'.mul V'.unit
      (sepMorW (Corner.dagger (d := naturalDagger Cr.Xs) (o := Cr.compNat hco)) V'.mul V'.unit V'.self) =
        (W.r : ℂ) • 𝟙 _ := by
    rw [hm, hu, hs]
    exact hcl
  have h1 := congrArg (fun f : 𝟙_ (Cr.CutCorner hco) ⟶ 𝟙_ (Cr.CutCorner hco) => (Corner.und f).hom) hcl'
  rw [V'.toRangePassage.und_frobeniusClosure, V'.toRangePassage.ofCorner_sepMorW, Corner.und_smul,
    Corner.und_id, Corner.unit_p] at h1
  refine ⟨V'.ofCorner.ofNatural, W, ?_, ?_, ?_, ?_, hd, h1⟩
  · change Cr.cund hco V'.e = _
    rw [he]
    exact Cr.cund_cutVacE hco
  · change Cr.cund hco V'.mul = _
    rw [hm]
    exact Cr.cund_cutVacMul hco
  · change Cr.cund hco V'.unit = _
    rw [hu]
    exact Cr.cund_cutVacUnit hco
  · change Cr.cund hco V'.self = _
    rw [hs]
    exact Cr.cund_cutVacSelf hco

end VacuumCrossingsCore

end SymPlGH.Evaluation.Odd.Fine
