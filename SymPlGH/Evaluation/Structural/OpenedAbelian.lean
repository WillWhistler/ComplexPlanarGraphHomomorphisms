module

public import SymPlGH.Evaluation.Structural.OpenedCupTable
public import SymPlGH.Evaluation.Structural.FusionAbelian

/-!
# The abelian law on a unit component

See Lemma 17.15 and Theorem
17.5. The sum of the opened points is the unit of the code (`sum_codePointC`, from 4.7: the unit
reads as the sum of all points), so it lies in the library. The closure of
`P̂_c Δ (P̂_a ⊗ P̂_b) Δ*` is a closed diagram with one point at each of `b`, `a`, `c`
(`closure_split_eq_read`); the centralizer counts `Σ_(b, c) t(a, b, c) t(b, a, c)` are therefore
the reads of one arrow of the library at the point `q_a` (`finitePowers_centralizer`), and their
pointwise powers have finitely many rays. With `t(a, b, c) = (d / s) [c = f(a, b)]` this makes the
law abelian (`openedAbelian_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- **The sum of the opened points is old**: it is the trivial-sector representative of the unit of
the code (Lemma 17.6). -/
theorem sum_openedPoint :
    ∑ a, K.openedPoint a = source (I := centralImage K.J) (F := K.fib)
      (ε (centralImage K.J) ≫ (centralImage K.J).map K.unit) := by
  let ofHom : K.fib.obj K.code →+
      CompactOpening.Hom (centralImage K.J) K.fib (𝟙_ Φ.Ranges) ((centralImage K.J).obj K.code) :=
    { toFun := of K.code (ρ_ _).hom
      map_zero' := of_zero_right _ _
      map_add' := of_add_right _ _ }
  have hsum : ∑ a, K.openedPoint a = of K.code (ρ_ _).hom (∑ a, K.point a) :=
    (map_sum ofHom _ _).symm
  have hp : ∑ a, K.point a = (K.fib.map K.unit).hom ((ε K.fib).hom (1 : ℂ)) := by
    rw [← K.unit_point]; rfl
  rw [hsum, hp]
  change of K.code (ρ_ _).hom ((K.fib.map K.unit) (ε K.fib (1 : ℂ))) = _
  first | rw [← of_balance, source, sourceCoefficient] | (rw [← of_balance, source]; dsimp only; rw [sourceCoefficient])
  congr 1
  rw [rightUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc, Functor.Monoidal.η_ε_assoc]

/-- The monoidal structure on `K.Opened₁`. -/
local instance abInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance abInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance abInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance abInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

attribute [local instance] strandPairingC

/-- **The opened points sum to the unit of the code** on the component. -/
theorem sum_codePointC : ∑ a, K.codePointC χ a = K.inComponent χ (unitRange Φ Kin) := by
  unfold codePointC inComponent
  have h1 : ∑ a, ((K.openedPoint a : 𝟙_ K.Opened₁ ⟶ (show K.Opened₁ from (centralImage K.J).obj K.code)) ≫
      (inclusion (centralImage K.J) K.fib).map K.codeIso.hom) =
      (inclusion (centralImage K.J) K.fib).map (unitRange Φ Kin) := by
    refine (Preadditive.sum_comp _ _ _).symm.trans ?_
    erw [sum_openedPoint]
    change CompactOpening.comp (source _) (source _) = source _
    exact (source_comp _ _).trans (congrArg _ K.unit_real)
  exact ((toComponent χ).map_sum _ _).symm.trans (congrArg (toComponent χ).map h1)

variable {copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))}
  (L : CodeLibrary Φ Kin copy_mem) (hcopy : K.PointCopy χ)

/-- The closed diagram of a split with one point at each label. -/
abbrev splitDiagram (c a b : K.Point) : 𝟙_ (K.Component χ) ⟶ 𝟙_ (K.Component χ) :=
  η_ (K.strandC χ) (K.strandC χ) ≫ ((K.readAtC χ c ≫ (K.copyC χ copy_mem ≫
    ((K.readAtC χ a ▷ K.strandC χ) ≫ ((K.strandC χ ◁ K.readAtC χ b) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem))))) ▷ K.strandC χ ≫
    (K.componentDagger χ).adjoint (η_ (K.strandC χ) (K.strandC χ)))

set_option maxHeartbeats 1600000 in
include L hcopy in
/-- **The split diagram is one arrow of the library at three points.** -/
theorem exists_splitArrow :
    letI := K.componentPointLibrary χ L hcopy
    ∃ T : (K.componentPointLibrary χ L hcopy).obj PointLibrary.triShape ⟶ 𝟙_ (K.Component χ),
      (K.componentPointLibrary χ L hcopy).mem T ∧ ∀ c a b,
        K.splitDiagram χ (copy_mem := copy_mem) c a b =
          (K.componentPointLibrary χ L hcopy).tagPoint PointLibrary.triShape ((b, a), c) ≫ T := by
  let PL := K.componentPointLibrary χ L hcopy
  have hR : PL.mem (K.inComponent χ (readerRange Φ Kin)) := K.memC_inC χ L L.reader
  have hη : PL.mem (K.inComponent χ (strandCup Φ)) := K.memC_inC χ L L.cup
  have hη' : PL.mem ((K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ))) := by
    rw [inComponent_adjoint]
    exact K.memC_inC χ L L.cup_adjoint
  have hΔ : PL.mem (K.copyC χ copy_mem) := K.memC_inC χ L L.copy
  have hΔ' : PL.mem ((K.componentDagger χ).adjoint (K.copyC χ copy_mem)) := by
    rw [inComponent_adjoint]
    exact K.memC_inC χ L L.copy_adjoint
  have gR := PL.coded_point (X := K.strandC χ) (Y := K.strandC χ) _ hR
  have g2 := PL.coded_whiskerRight .point (K.strandC χ)
    (PL.coded_point (X := K.strandC χ) (Y := K.strandC χ) _ hR)
  have g3 := PL.coded_whiskerLeft .point (K.strandC χ)
    (PL.coded_point (X := K.strandC χ) (Y := K.strandC χ) _ hR)
  have y4 := PL.coded_comp _ _ g3 (PL.coded_const _ hΔ')
  have y3 := PL.coded_comp _ _ g2 y4
  have y2 := PL.coded_comp _ _ (PL.coded_const _ hΔ) y3
  have y1 := PL.coded_comp _ _ gR y2
  have yV := PL.coded_whiskerRight _ (K.strandC χ) y1
  have z2 := PL.coded_comp _ _ yV (PL.coded_const _ hη')
  have z1 := PL.coded_comp _ _ (PL.coded_const _ hη) z2
  obtain ⟨Tz, hTz, hFz⟩ := z1
  let E : PL.obj PointLibrary.triShape ⟶ PL.obj (.node (.node .leaf (.node (.node (.node
      (.node .leaf .point) .point) .leaf) .point)) .leaf) :=
    ((λ_ PL.A).inv ▷ PL.A) ▷ PL.A ≫ (ρ_ _).inv ▷ PL.A ≫ (λ_ _).inv ≫ (ρ_ _).inv
  have hE : PL.mem E :=
    PL.comp (PL.whiskerRight (PL.whiskerRight (PL.leftUnitor_inv _) _) _)
      (PL.comp (PL.whiskerRight (PL.rightUnitor_inv _) _)
        (PL.comp (PL.leftUnitor_inv _) (PL.rightUnitor_inv _)))
  refine ⟨E ≫ (ρ_ _).inv ≫ Tz, PL.comp hE (PL.comp (PL.rightUnitor_inv _) hTz), fun c a b => ?_⟩
  have hw := hFz (((), (((((), b), a), ()), c)), ())
  have htag : PL.tagPoint PointLibrary.triShape ((b, a), c) ≫ E =
      PL.tagPoint (.node (.node .leaf (.node (.node (.node (.node .leaf .point) .point) .leaf)
        .point)) .leaf) (((), (((((), b), a), ()), c)), ()) := by
    simp only [PointLibrary.tagPoint, E]
    monoidal
  have h2 : PL.tagPoint (.node (.node .leaf (.node (.node (.node (.node .leaf .point) .point) .leaf)
        .point)) .leaf) (((), (((((), b), a), ()), c)), ()) ≫ (ρ_ _).inv ≫ Tz =
      (λ_ (𝟙_ _)).inv ≫ (PL.tagPoint (.node (.node .leaf (.node (.node (.node (.node .leaf .point)
        .point) .leaf) .point)) .leaf) (((), (((((), b), a), ()), c)), ()) ▷ 𝟙_ _) ≫ Tz := by
    rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, unitors_inv_equal]
  rw [← Category.assoc, htag, h2]
  exact hw

/-- The closure of a split on the component is its fusion reading. -/
theorem closure_split_eq_read (d : ℕ) (c a b : K.Point) :
    closureRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d c ≫ K.copyC χ copy_mem ≫
      (K.projC χ d a ⊗ₘ K.projC χ d b) ≫ (K.componentDagger χ).adjoint (K.copyC χ copy_mem)) =
    ((Real.sqrt d : ℝ) : ℂ) ^ 3 *
      (K.componentClosedRead χ).read (K.splitDiagram χ (copy_mem := copy_mem) c a b) := by
  unfold closureRead splitDiagram
  rw [projC_eq, projC_eq, projC_eq, MonoidalCategory.tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul, Category.assoc, map_smul, smul_eq_mul]
  ring_nf

include L hcopy in
/-- **The opened labels have an abelian law** (Lemma 17.15). -/
theorem openedAbelian_of (hc : CapReading (Φ := Φ) (Kin := Kin)) (d : ℕ) (hd : 0 < d)
    (hm : K.ReaderAction d) (hu : K.UnitReading d) (closure : K.OpenedClosure χ d)
    (cupVacuum : CupVacuumReading (Kin := Kin)) (hunit : L.mem (unitRange Φ Kin))
    (out : K.Point → K.Point → K.Point) (rightUnit : ∀ a, out a K.vac = a)
    (leftUnit : ∀ b, out K.vac b = b)
    (gram : ∀ c a b, gramRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) (K.copyC χ copy_mem) (c, a, b) =
      if c = out a b then (d : ℂ) * ((Fintype.card K.Point : ℂ))⁻¹ else 0) :
    K.OpenedAbelian out := by
  let PL := K.componentPointLibrary χ L hcopy
  let _ : Fintype PL.Point := K.pointFintype
  have hus : PL.mem PL.unitState := by
    have e : PL.unitState = K.inComponent χ (unitRange Φ Kin) := K.sum_codePointC χ
    rw [e]
    exact K.memC_inC χ L hunit
  obtain ⟨T, hT, hD⟩ := K.exists_splitArrow χ L hcopy
  have fin := PL.finitePowers_centralizer (K.componentClosedRead χ) hus T hT
  obtain ⟨j, -, cupId, -⟩ := exists_cupPermutation (K.componentClosedRead χ).toPositiveRead (K.projC χ d)
    (fun a => projC_adjoint χ hc d a) (projC_mul K χ d hd hm) (projC_sum K χ d hd hu) d hd K.vac
    closure (K.cupVacuum_of χ d cupVacuum) (K.cupRead_finitePowers χ L hcopy d hd)
  set t : K.Point → K.Point → K.Point → ℂ := fun c a b =>
    closureRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d c ≫ K.copyC χ copy_mem ≫
      (K.projC χ d a ⊗ₘ K.projC χ d b) ≫ (K.componentDagger χ).adjoint (K.copyC χ copy_mem))
  have ht : ∀ c a b, t c a b = if c = out a b then (d : ℂ) * ((Fintype.card K.Point : ℂ))⁻¹ else 0 :=
    fun c a b => (closureRead_proj_comp_eq_gram (K.componentClosedRead χ).toPositiveRead (K.projC χ d)
      (fun a => projC_adjoint χ hc d a) (projC_mul K χ d hd hm) j cupId _ c a b).trans (gram c a b)
  set γ : ℂ := ((Real.sqrt d : ℝ) : ℂ) ^ 3
  have hγ : γ * γ ≠ 0 := by
    have : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
      exact_mod_cast this.ne'
    exact mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ this)
  have hfin : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => (fun a => ∑ b, ∑ c, t c a b * t c b a) ^ (n + 1))).Finite := by
    have h := finitePowers_reindex _ _root_.id (γ * γ) hγ fin
    have e : (fun a => ∑ b, ∑ c, t c a b * t c b a) = (fun a => γ * γ * (fun a : PL.Point => ∑ b, ∑ c,
        (K.componentClosedRead χ).read (PL.tagPoint PointLibrary.triShape ((b, a), c) ≫ T) *
          (K.componentClosedRead χ).read (PL.tagPoint PointLibrary.triShape ((a, b), c) ≫ T)) (_root_.id a)) := by
      funext a
      simp only [_root_.id, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
      simp only [t]
      rw [closure_split_eq_read, closure_split_eq_read, hD c a b, hD c b a]
      ring
    rw [e]
    exact h
  have hκ : (d : ℂ) * ((Fintype.card K.Point : ℂ))⁻¹ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hd.ne')
      (inv_ne_zero (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨K.vac⟩).ne'))
  exact comm_of_centralizer_rays out K.vac leftUnit rightUnit _ hκ t ht hfin

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
