module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastCut
public import SymPlGH.Evaluation.Odd.Fine.CutCornerCount

/-!
# The vacuum at the cell on each component, with the count of its blocks (Section 15)

Lemma 15.17 (at the matching cut, on one common unit component, the graded-simple blocks
`B_i`, `i ∈ I`), Lemma 15.16.

`lift_exists_rangeCentre_count`: the range vacuum of `lift_exists_rangeCentre` on a component `o`, and the closure of
its centre projection by its cup is `|I| o` for the number `|I|` of blocks of its `VacuumBlocksRead`
(`VacuumCrossingsCore.exists_cutRangeCentre_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section NativeCut

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The vacuum on a component, with the count of its blocks** (for Lemma 15.17): as
`lift_exists_rangeCentre`, and the closure of the centre projection of the range vacuum by its cup is `|I| o`. -/
theorem lift_exists_rangeCentre_count (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Z : C, FiniteDimensional ℂ (Y ⟶ Z)) (finite : ActualFiniteRays act)
    (hs : ∀ {Y Z : C} {g : Y ⟶ Z}, g ∈ act.actual → (((V true).s : ℂ)⁻¹ * ((V false).s : ℂ)⁻¹) • g ∈ act.actual)
    {o : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))} (hproj : UnitProj (AWords.dagger d (lobj X)) o)
    (hnat : ∀ p, (liftStrand real ru X hru fix hut law p).Natural o)
    (hmin : ∀ z, (∀ p, (liftStrand real ru X hru fix hut law p).Natural z) → ∃ c : ℂ, o ≫ z ≫ o = c • o)
    (hne : ∀ p, lact o (V p).alg.obj ≠ 0) (hclos : LiftCupClosures real ru X hru fix hut law V o) :
    ∃ (Vr : RangeCentre (AWords.dagger d (lobj X)) (liftHost real ru X hru fix hut law V symm).obj)
      (W : VacuumBlocksRead),
      Vr.e = lact o (liftHost real ru X hru fix hut law V symm).obj ∧
      Vr.mul = lact o ((liftHost real ru X hru fix hut law V symm).obj ⊗
          (liftHost real ru X hru fix hut law V symm).obj) ≫ (liftHost real ru X hru fix hut law V symm).mul ∧
      Vr.unit = (liftHost real ru X hru fix hut law V symm).unit ≫
          lact o (liftHost real ru X hru fix hut law V symm).obj ∧
      Vr.self = lact o ((liftHost real ru X hru fix hut law V symm).obj ⊗
          (liftHost real ru X hru fix hut law V symm).obj) ≫ (liftHost real ru X hru fix hut law V symm).self.map ∧
      Vr.dB = (W.dB : ℝ) ∧
      frobeniusClosure (AWords.dagger d (lobj X)) Vr.mul Vr.unit
        (sepMorW (AWords.dagger d (lobj X)) Vr.mul Vr.unit Vr.self) = (W.r : ℂ) • o := by
  have hne' : ∀ p, 𝟙 (V p).alg.obj ≠ 0 := fun p h => hne p (by rw [← Category.comp_id (lact o _), h,
    Limits.comp_zero])
  set Cr := liftCore real ru X hru fix hut law V symm hne' with hCr
  have hco : Cr.Component o :=
    Cr.component_of_native hproj hnat hmin (fun p h => hne p (by rw [← Category.comp_id (lact o _)]; exact h)) rfl
      (liftVacPassages_symm real ru X hru fix hut law V symm false true)
  have hG : Cr.CutPowers o :=
    Cr.cutPowers_of_powers hproj (liftCore_powers real ru X hru fix hut law V symm finite hs hne')
  obtain ⟨Vr, W, he, hm, hu, hsf, hd, hcl⟩ := Cr.exists_cutRangeCentre_count hco (AWords.rowState (lobj X) rows)
    (AWords.finiteDimensional (lobj X) fin)
    ((liftCore_cutCupClosures_iff real ru X hru fix hut law V symm hne' o).2 hclos) hG
  refine ⟨Vr, W, ?_, ?_, ?_, ?_, hd, hcl⟩
  · exact he.trans ((congrArg (fun g => lact o _ ≫ g) (CutVacua.ofBraided_vacE _ hne')).trans (Category.comp_id _))
  · exact hm.trans (congrArg (fun g => lact o _ ≫ g) (CutVacua.ofBraided_vacMul _ hne'))
  · exact hu.trans (congrArg (fun g => g ≫ lact o _) (CutVacua.ofBraided_vacUnit _ hne'))
  · exact hsf.trans (congrArg (fun g => lact o _ ≫ g) (VacuumCrossingsCore.ofBraided_vacSelf _ hne' _ _ _))

end NativeCut

end SymPlGH.Evaluation.Odd.Detectors.Alpha
