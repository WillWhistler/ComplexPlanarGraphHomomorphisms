module

public import SymPlGH.Paper.Section17SlotsGradePermCut

/-!
# Lemma 17.21 (i) at the fermionic cut: the bijection `ρ` of a part of a grade of the colour wire

On the fibre over the pairs at the cut, with grade factors `π_t` of the strand grading its product with a neutral
index `t₀`, the grade readers `G_t = cutStrandLR (π_t)`, and matrix-unit vectors `x_{ipq}(c)` of the algebra of grade
zero, that is, `VecUnits` whose chart is injective with image the part of grade `t₀` at every label (`unitChart`):

* `cutF_units_ne_zero`, `cutF_units_mem`: the units are nonzero and of grade `t₀`;
* `cutF_vecProd_mem_span`: the product of the parts of grades `γ` and `γ'` with `γγ' = t₀` lies in the span of the
  units;
* `cutF_gradePart_exists_perm`: **when the products of the two parts reach the units `x_{j00}` at `l` and at `r`,
  there is a bijection `ρ` of the blocks with `dim Q_{jj'} = [ρ j = j']` for the part of grade `γ` of the colour wire
  between `l` and `r`**: a colour wire has no multiplicity slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix
open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural Word
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette GradeFactorsA GradedMulR)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool))
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

set_option hygiene false in
local notation "Φ" => cutStrandLR pd R Pl Mv

set_option hygiene false in
local notation "mF" => (cutFibreF pd R Mv).mulFam (mulF pd)

variable {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} {t₀ : Fin D}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
  (hch : ∀ b, Function.Injective ((cutFibreF pd R Mv).unitChart x b) ∧
    ∀ v, Φ (gr t₀) b b *ᵥ v = v ↔ ∃ X, (cutFibreF pd R Mv).unitChart x b X = v)

include hch in
/-- **The matrix-unit vectors are of grade `t₀`.** -/
theorem cutF_units_mem (i : Blk) (p q : Fin B) (b : J₀) : Φ (gr t₀) b b *ᵥ x i p q b = x i p q b :=
  ((hch b).2 _).mpr ⟨_, RegularFibre.unitChart_single _ x b i p q⟩

include hch in
/-- **The matrix-unit vectors are nonzero.** -/
theorem cutF_units_ne_zero (i : Blk) (p q : Fin B) (b : J₀) : x i p q b ≠ 0 := by
  intro h0
  have h1 : (cutFibreF pd R Mv).unitChart x b (Pi.single i (Matrix.single p q 1)) =
      (cutFibreF pd R Mv).unitChart x b 0 := by
    rw [RegularFibre.unitChart_single, h0, map_zero]
  have h2 := congrFun (congrFun (congrFun ((hch b).1 h1) i) p) q
  simp at h2

include hch in
/-- A vector of grade `t₀` lies in the span of the units. -/
theorem cutF_mem_span_units {b : J₀} {w : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) b b → ℂ}
    (hw : Φ (gr t₀) b b *ᵥ w = w) :
    w ∈ Submodule.span ℂ (Set.range fun t : Blk × Fin B × Fin B => x t.1 t.2.1 t.2.2 b) := by
  obtain ⟨X, rfl⟩ := ((hch b).2 w).mp hw
  rw [RegularFibre.unitChart_flat]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

variable {mulIdx : Fin D → Fin D → Fin D} (HG : GradeFactorsA _ _ R gr) (hgm : GradedMulR _ _ R gr mulIdx)
  (hl : ∀ h, mulIdx t₀ h = h) (hr : ∀ h, mulIdx h t₀ = h)

include hch HG hgm in
/-- **The product of the parts of grades `γ` and `γ'` with `γγ' = t₀` lies in the span of the units.** -/
theorem cutF_vecProd_mem_span (γ γ' : Fin D) (hγ : mulIdx γ γ' = t₀) (l r : J₀)
    (ξ : gradePartF (fun t l r => Φ (gr t) l r) γ l r) (ζ : gradePartF (fun t l r => Φ (gr t) l r) γ' r l) :
    (cutFibreF pd R Mv).vecProd mF ξ.1 ζ.1 ∈
      Submodule.span ℂ (Set.range fun t : Blk × Fin B × Fin B => x t.1 t.2.1 t.2.2 l) := by
  refine cutF_mem_span_units pd R Pl Mv hch ?_
  have h := cutGr_vecProd_mem pd R Pl Mv HG hgm γ γ' ξ.1 ζ.1 ξ.2 ζ.2
  rwa [hγ] at h

variable [NeZero B]
  (hx : RegularFibre.VecUnits mF ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
    ((cutFibreF pd R Mv).unitVec (unitF pd)) x)

include hx hch HG hgm hl hr in
/-- **Lemma 17.21 (i), the bijection, at the fermionic cut**: for the part of grade `γ` of the colour wire between `l`
and `r` and the part of the inverse grade `γ'` between `r` and `l`, when the products of the two parts reach the units
`x_{j00}` at `l` and at `r`, there is a bijection `ρ` of the blocks such that the multiplicity space `Q_{jj'}` has
dimension `1` for `j' = ρ j` and is zero otherwise. -/
theorem cutF_gradePart_exists_perm (γ γ' : Fin D) (hγ : mulIdx γ γ' = t₀) (hγ' : mulIdx γ' γ = t₀) (l r : J₀)
    (hsl : ∀ j, x j 0 0 l ∈ Submodule.span ℂ {w | ∃ (ξ : gradePartF (fun t l r => Φ (gr t) l r) γ l r)
      (ζ : gradePartF (fun t l r => Φ (gr t) l r) γ' r l), w = (cutFibreF pd R Mv).vecProd mF ξ.1 ζ.1})
    (hsr : ∀ j, x j 0 0 r ∈ Submodule.span ℂ {w | ∃ (ζ : gradePartF (fun t l r => Φ (gr t) l r) γ' r l)
      (ξ : gradePartF (fun t l r => Φ (gr t) l r) γ l r), w = (cutFibreF pd R Mv).vecProd mF ζ.1 ξ.1}) :
    ∃ ρ : Blk ≃ Blk, ∀ j j', finrank ℂ (corner
      (gradeUnitsLF (cutF_matrixUnitActsA pd R Mv hx)
        (fun t i p q l r => cutGr_unitL_comm pd R Pl Mv HG hgm hl (cutF_units_mem pd R Pl Mv hch) t i p q l r) γ l r)
      (gradeUnitsRF (cutF_matrixUnitActsA pd R Mv hx)
        (fun t i p q l r => cutGr_unitR_comm pd R Pl Mv HG hgm hr (cutF_units_mem pd R Pl Mv hch) t i p q l r) γ l r)
      blkBase blkBase j j') = if ρ j = j' then 1 else 0 :=
  gradePart_exists_perm (h := cutF_matrixUnitActsA pd R Mv hx)
    (hGL := fun t i p q l r => cutGr_unitL_comm pd R Pl Mv HG hgm hl (cutF_units_mem pd R Pl Mv hch) t i p q l r)
    (hGR := fun t i p q l r => cutGr_unitR_comm pd R Pl Mv HG hgm hr (cutF_units_mem pd R Pl Mv hch) t i p q l r)
    (hx := hx) (hassoc := fun u v w => cutF_vecProd_assoc pd R Mv u v w)
    (hML := fun i p q l r v => cutF_unitL_vecProd pd R Mv x i p q l r v)
    (hMR := fun i p q l r v => cutF_unitR_vecProd pd R Mv x i p q l r v)
    γ γ' l r (fun i => cutF_units_ne_zero pd R Pl Mv hch i 0 0 l)
    (fun i => cutF_units_ne_zero pd R Pl Mv hch i 0 0 r)
    (fun ξ ζ => cutF_vecProd_mem_span pd R Pl Mv hch HG hgm γ γ' hγ l r ξ ζ)
    (fun ζ ξ => cutF_vecProd_mem_span pd R Pl Mv hch HG hgm γ' γ hγ' r l ζ ξ) hsl hsr

end SymPlGH.Paper.Section17
