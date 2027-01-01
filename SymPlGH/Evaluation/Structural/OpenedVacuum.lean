module

public import SymPlGH.Evaluation.Structural.OpenedStatements

/-!
# The vacuum label of the first opening

See Theorem 17.5.
The opened point at the vacuum label is the trivial-sector representative of the old vacuum map
(`openedPoint_vac`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- **The vacuum point is old** (Theorem 13.16): `p_vac` is the trivial-sector representative of
`ε ≫ J(pointMap)`. -/
theorem openedPoint_vac :
    K.openedPoint K.vac = source (I := centralImage K.J) (F := K.fib)
      (ε (centralImage K.J) ≫ (centralImage K.J).map K.pointMap) := by
  have hp : K.point K.vac = (K.fib.map K.pointMap).hom ((ε K.fib).hom (1 : ℂ)) := by
    rw [← K.pointMap_point]; rfl
  rw [openedPoint, hp]
  change of K.code (ρ_ _).hom ((K.fib.map K.pointMap) (ε K.fib (1 : ℂ))) = _
  first | rw [← of_balance, source, sourceCoefficient] | (rw [← of_balance, source]; dsimp only; rw [sourceCoefficient])
  congr 1
  rw [rightUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc, Functor.Monoidal.η_ε_assoc]

/-- The monoidal structure on `K.Opened₁`. -/
local instance ovInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal

/-- The opened projector at the vacuum label is old: `P̂_vac = √d ρ (g ⊗ 1)` for the old vacuum
map `g = ε ≫ J(pointMap)`. -/
theorem openedProjector_vac (d : ℕ) :
    K.openedProjector d K.vac = source (I := centralImage K.J) (F := K.fib)
      (((Real.sqrt d : ℝ) : ℂ) • ((λ_ Φ.strandRange).inv ≫
        ((ε (centralImage K.J) ≫ (centralImage K.J).map K.pointMap) ▷ Φ.strandRange) ≫ K.reader)) := by
  rw [openedProjector, openedPoint_vac, source_smul]
  have hw : (inclusion (centralImage K.J) K.fib).map
        (ε (centralImage K.J) ≫ (centralImage K.J).map K.pointMap) ▷ K.openedStrand =
      (inclusion (centralImage K.J) K.fib).map
        ((ε (centralImage K.J) ≫ (centralImage K.J).map K.pointMap) ▷ Φ.strandRange) :=
    rightWhisker_source _ _
  have hl : (λ_ K.openedStrand).inv = (inclusion (centralImage K.J) K.fib).map (λ_ Φ.strandRange).inv := rfl
  erw [hw, hl, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The vacuum reads the unit vector with the factor `d^(-1/2)` (Lemma 17.6: `√d ρ(e₀ ⊗ η) = η`). -/
def VacuumReading (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈
    F₁.homSpan .empty (.letter ())) (d : ℕ) : Prop :=
  strandUnit Φ unit_mem ≫ (λ_ Φ.strandRange).inv ≫ (pointRange Φ Kin ▷ Φ.strandRange) ≫
      readerRange Φ Kin = (((Real.sqrt d : ℝ) : ℂ))⁻¹ • strandUnit Φ unit_mem

/-- The vacuum of the first opening as an old map. -/
theorem old_vacuum (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈
    F₁.homSpan .empty (.letter ())) (d : ℕ) (hd : 0 < d)
    (hv : VacuumReading (Kin := Kin) unit_mem d) :
    strandUnit Φ unit_mem ≫ (((Real.sqrt d : ℝ) : ℂ) • ((λ_ Φ.strandRange).inv ≫
        ((ε (centralImage K.J) ≫ (centralImage K.J).map K.pointMap) ▷ Φ.strandRange) ≫ K.reader)) =
      strandUnit Φ unit_mem := by
  have hs : (((Real.sqrt d : ℝ) : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    exact_mod_cast this.ne'
  rw [K.reader_real, Linear.comp_smul, ← comp_whiskerRight_assoc, K.point_real]
  erw [hv]
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- **`P̂_0 η = η`** (Theorem 13.16) on every unit component. -/
theorem openedVacuum (χ : K.ComponentDatum)
    (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F₁.homSpan .empty (.letter ()))
    (d : ℕ) (hd : 0 < d) (hv : VacuumReading (Kin := Kin) unit_mem d) :
    K.OpenedVacuum χ unit_mem d K.vac := by
  unfold OpenedVacuum projC inComponent
  have h : (inclusion (centralImage K.J) K.fib).map (strandUnit Φ unit_mem) ≫ K.openedProjector d K.vac =
      (inclusion (centralImage K.J) K.fib).map (strandUnit Φ unit_mem) := by
    rw [openedProjector_vac]
    erw [← Functor.map_comp, K.old_vacuum unit_mem d hd hv]
  exact ((toComponent χ).map_comp _ _).symm.trans (congrArg _ h)

/-- **The normal form of the opened projectors** (Theorem 13.16): `P̂_a = √d · [K, ρ, p_a]` in the
coend. -/
theorem openedProjector_of (d : ℕ) (a : K.Point) :
    K.openedProjector d a = ((Real.sqrt d : ℝ) : ℂ) • (of (I := centralImage K.J) (F := K.fib) K.code
      K.reader (K.point a) : CompactOpening.Hom (centralImage K.J) K.fib Φ.strandRange Φ.strandRange) := by
  have coh : (((centralImage K.J).obj K.code ◁ (λ_ Φ.strandRange).inv ≫
      (α_ ((centralImage K.J).obj K.code) (𝟙_ Φ.Ranges) Φ.strandRange).inv) ≫
        (ρ_ ((centralImage K.J).obj K.code)).hom ▷ Φ.strandRange) ≫ K.reader = K.reader := by
    rw [← triangle_assoc_comp_right_inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  have hw : (K.openedPoint a ▷ K.openedStrand : _ ⟶ _) =
      (of (I := centralImage K.J) (F := K.fib) K.code
        ((α_ ((centralImage K.J).obj K.code) (𝟙_ Φ.Ranges) Φ.strandRange).inv ≫
          (ρ_ ((centralImage K.J).obj K.code)).hom ▷ Φ.strandRange) (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib (𝟙_ Φ.Ranges ⊗ Φ.strandRange)
          ((centralImage K.J).obj K.code ⊗ Φ.strandRange)) :=
    rightWhisker_of _ _ _ _
  have hl : (λ_ K.openedStrand).inv =
      (inclusion (centralImage K.J) K.fib).map (λ_ Φ.strandRange).inv := rfl
  rw [openedProjector]
  erw [hw, hl]
  change _ • CompactOpening.comp (source _) (CompactOpening.comp (of _ _ _) (source _)) = _
  erw [comp_of_source, comp_source_of]
  have coh' : (centralImage K.J).obj K.code ◁ (λ_ Φ.strandRange).inv ≫
      ((α_ ((centralImage K.J).obj K.code) (𝟙_ Φ.Ranges) Φ.strandRange).inv ≫
        (ρ_ ((centralImage K.J).obj K.code)).hom ▷ Φ.strandRange) ≫ K.reader = K.reader := by
    simpa only [Category.assoc] using coh
  erw [coh']
  rfl

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
