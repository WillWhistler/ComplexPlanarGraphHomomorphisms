module

public import SymPlGH.Decision.Loops.Cut.LiftOddW
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireCharts

/-!
# The corner and chain embeddings in the natural category of the lift detectors (Section 44)

Theorem 44.3 (the maps along the horizontal and vertical lines, isometric up to scale, their sources
decomposing the corners `z_t N z_s` for either letter, with full support at the source position) and Section
44 (the second lifting condition: `z_c Y Yᵛ z_c` embeds into two full chains), at the detector data of the total-zero
lifts, from the chart data (`ChainData.ChartData`).

* `WNat g`: a map between products `Y Yᵛ`, `Y' Y'ᵛ` of two letters satisfying the naturality equation for every lift
  detector; `wMap`: such a map as an arrow of the natural category, with its composition, adjoints, sums and the
  actions of the positions (`wMap_comp`, `wMap_adjoint`, `wMap_sum`, `lact_liftWirePos`, `ract_liftWirePos`).
* `chartLineOf`: the maps along the lines of one algebra of the chart data (`ChartLine`): the corners of
  the realization through `W Wᵛ`, the sources of either letter included in them (by the change of realization for
  `Wᵛ`), the line maps rescaled to isometries, and the full support of the sources.
* `pair_aux`: the isometries of `z_c Y Yᵛ z_c` into the product of the full chains of the two shores (Section 44).
* `LiftChartMaps.ofChartData`, `liftOddWOfCharts`, `liftCharts_loops`: the letter data of the lift detectors of a
  family of probes from the maps `Ψ` at every position `c` into the product of the probes `pc c`, `qc c` of
  the family (the full chains of the two shores at `c`, `ChainData.SidePsi`), with the algebras from the chart data
  at one position `c₀`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Compile.Bal SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Decision.Spaces.Pair.DetectorPassage

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Ranges

variable {d : MonoidalDagger C}

/-- **A map isometric on the source range restricts to an isometry of the ranges.** -/
theorem ofUnder_iso' (A B : TargetRanges d) (f : A.obj.X ⟶ B.obj.X) (h : A.obj.p ≫ f = f ≫ B.obj.p)
    (hf : A.obj.p ≫ f ≫ d.adjoint f ≫ A.obj.p = A.obj.p) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) (ofUnder A B f h) := by
  apply und_injective
  have hp : d.adjoint A.obj.p = A.obj.p := A.property
  rw [und_comp, und_adjoint, und_ofUnder, und_id, d.adjoint_comp, hp]
  simpa only [Category.assoc] using hf

/-- The underlying map of a map of ranges, as an additive map. -/
def undAddHom (A B : TargetRanges d) : (A ⟶ B) →+ (A.obj.X ⟶ B.obj.X) where
  toFun := und
  map_zero' := und_zero
  map_add' := und_add

/-- The underlying map of a finite sum of maps of ranges is the sum of the underlying maps. -/
theorem und_finsum {ι : Type*} (s : Finset ι) {A B : TargetRanges d} (F : ι → (A ⟶ B)) :
    und (∑ i ∈ s, F i) = ∑ i ∈ s, und (F i) :=
  map_sum (undAddHom A B) F s

end Ranges

section Lift

variable {d : MonoidalDagger C} {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

local notation "E" => Mat_.embedding (AWords (lobj X))

/-! ### Maps between products of two letters -/

/-- A map between products of two letters satisfying the naturality equation for every lift detector. -/
def WNat {u u' : Bool} (g : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))) : Prop :=
  ∀ y, (wdet real ru X hru fix hut law y).Natural
    (InducedCategory.homMk g : wrW X (!u) ⊗ wrW X (!(!u)) ⟶ wrW X (!u') ⊗ wrW X (!(!u')))

/-- **A map between products of two letters satisfying the naturality equation as an arrow of the natural category.** -/
def wMap {u u' : Bool} (g : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u')))
    (hg : WNat real ru X hru fix hut law g) :
    liftWireObj real ru X hru fix hut law u ⊗ liftWireObj real ru X hru fix hut law (!u) ⟶
      liftWireObj real ru X hru fix hut law u' ⊗ liftWireObj real ru X hru fix hut law (!u') :=
  natMap2 real ru X hru fix hut law (InducedCategory.homMk g) hg

/-- The underlying map of a natural wire map is the ambient map. -/
theorem wMap_hom {u u' : Bool} (g : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u')))
    (hg : WNat real ru X hru fix hut law g) :
    (wMap real ru X hru fix hut law g hg).hom = amb2 (InducedCategory.homMk g) := rfl

/-- Natural maps of two-letter words are closed under composition. -/
theorem WNat.comp {u u' u'' : Bool} {g : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))}
    {h : D.letter (!u') ⊗ D.letter (!(!u')) ⟶ D.letter (!u'') ⊗ D.letter (!(!u''))}
    (hg : WNat real ru X hru fix hut law g) (hh : WNat real ru X hru fix hut law h) :
    WNat real ru X hru fix hut law (g ≫ h) :=
  fun y => natural_comp (hg y) (hh y)

/-- Natural maps of two-letter words are closed under adjoints. -/
theorem WNat.adjoint {u u' : Bool} {g : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))}
    (hg : WNat real ru X hru fix hut law g) : WNat real ru X hru fix hut law (d.adjoint g) :=
  fun y => natural_adjoint (hg y)

/-- Natural maps of two-letter words are closed under scalar multiplication. -/
theorem WNat.smul {u u' : Bool} (c : ℂ) {g : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))}
    (hg : WNat real ru X hru fix hut law g) : WNat real ru X hru fix hut law (c • g) :=
  fun y => natural_smul c (hg y)

/-- Wire maps compose. -/
theorem wMap_comp {u u' u'' : Bool}
    {g : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))}
    {h : D.letter (!u') ⊗ D.letter (!(!u')) ⟶ D.letter (!u'') ⊗ D.letter (!(!u''))}
    (hg : WNat real ru X hru fix hut law g) (hh : WNat real ru X hru fix hut law h) :
    wMap real ru X hru fix hut law g hg ≫ wMap real ru X hru fix hut law h hh =
      wMap real ru X hru fix hut law (g ≫ h) (hg.comp real ru X hru fix hut law hh) :=
  WideSubcategory.hom_ext _ (amb2_comp _ _)

/-- Wire maps commute with adjoints. -/
theorem wMap_adjoint {u u' : Bool}
    {g : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))}
    (hg : WNat real ru X hru fix hut law g) :
    (naturalDagger (liftXs real ru X hru fix hut law)).adjoint (wMap real ru X hru fix hut law g hg) =
      wMap real ru X hru fix hut law (d.adjoint g) (hg.adjoint real ru X hru fix hut law) :=
  WideSubcategory.hom_ext _ (amb2_adjoint _)

/-- Wire maps commute with scalars. -/
theorem wMap_smul {u u' : Bool} (c : ℂ)
    {g : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))}
    (hg : WNat real ru X hru fix hut law g) :
    wMap real ru X hru fix hut law (c • g) (hg.smul real ru X hru fix hut law c) =
      c • wMap real ru X hru fix hut law g hg :=
  WideSubcategory.hom_ext _ (amb2_smul c _)

/-- Wire maps of equal maps are equal. -/
theorem wMap_congr {u u' : Bool}
    {g g' : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))}
    (hg : WNat real ru X hru fix hut law g) (hg' : WNat real ru X hru fix hut law g') (e : g = g') :
    wMap real ru X hru fix hut law g hg = wMap real ru X hru fix hut law g' hg' := by
  subst e; rfl

/-- The wire map of zero is zero. -/
theorem wMap_zero {u u' : Bool} (hg : WNat real ru X hru fix hut law
    (0 : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u')))) :
    wMap real ru X hru fix hut law 0 hg = 0 :=
  WideSubcategory.hom_ext _ amb2_zero

/-- Wire maps are additive. -/
theorem wMap_add {u u' : Bool}
    {g g' : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))}
    (hg : WNat real ru X hru fix hut law g) (hg' : WNat real ru X hru fix hut law g') :
    wMap real ru X hru fix hut law (g + g') (fun y => natural_add (hg y) (hg' y)) =
      wMap real ru X hru fix hut law g hg + wMap real ru X hru fix hut law g' hg' :=
  WideSubcategory.hom_ext _ (amb2_add _ _)

/-- Natural maps of two-letter words are closed under finite sums. -/
theorem WNat.sum {u u' : Bool} {ι : Type} (s : Finset ι)
    (g : ι → (D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))))
    (hg : ∀ i, WNat real ru X hru fix hut law (g i)) : WNat real ru X hru fix hut law (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y
    simp only [Finset.sum_empty]
    exact DetectorPassage.natural_zero
  | insert a s ha ih =>
    intro y
    rw [Finset.sum_insert ha]
    exact DetectorPassage.natural_add (hg a y) (ih y)

/-- Wire maps commute with finite sums. -/
theorem wMap_sum {u u' : Bool} {ι : Type} (s : Finset ι)
    (g : ι → (D.letter (!u) ⊗ D.letter (!(!u)) ⟶ D.letter (!u') ⊗ D.letter (!(!u'))))
    (hg : ∀ i, WNat real ru X hru fix hut law (g i)) (hs : WNat real ru X hru fix hut law (∑ i ∈ s, g i)) :
    wMap real ru X hru fix hut law (∑ i ∈ s, g i) hs = ∑ i ∈ s, wMap real ru X hru fix hut law (g i) (hg i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact wMap_zero real ru X hru fix hut law _
  | insert a s ha ih =>
    have h' : WNat real ru X hru fix hut law (g a + ∑ i ∈ s, g i) :=
      fun y => natural_add (hg a y) (WNat.sum real ru X hru fix hut law s g hg y)
    rw [wMap_congr real ru X hru fix hut law hs h' (Finset.sum_insert ha),
      wMap_add real ru X hru fix hut law (hg a) (WNat.sum real ru X hru fix hut law s g hg),
      ih (WNat.sum real ru X hru fix hut law s g hg), Finset.sum_insert ha]

/-! ### The cuts in the natural category -/

/-- The corner projection at a position is idempotent. -/
theorem cpos_idem (c : Fin D.hL × Fin D.hR) : cpos D c ≫ cpos D c = cpos D c := by
  rw [cpos_mul]; simp

/-- The outer cut maps are natural. -/
theorem wnat_outer (u : Bool) (c c' : Fin D.hL × Fin D.hR) :
    WNat real ru X hru fix hut law (u := u) (u' := u) (D.outerCut (!u) (cpos D c) (cpos D c')) :=
  fun y => outerWW_natural real ru X hru fix hut law (!u) _ _ (cpos_commutes c) (cpos_commutes c') y

/-- The middle cut maps by commuting unit endomorphisms are natural. -/
theorem wnat_mid (u : Bool) (z : 𝟙_ C ⟶ 𝟙_ C) (hz : ∀ b, UnitCommutes z (S b).probe.obj) :
    WNat real ru X hru fix hut law (u := u) (u' := u) (D.midCut (!u) z) :=
  fun y => midWW_natural real ru X hru fix hut law (!u) z hz y

/-- The cut of the second letter by a position, whiskered, is the middle cut. -/
theorem ract_liftWirePos_whisker (u : Bool) (c : Fin D.hL × Fin D.hR) :
    ract (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law u) ▷
        liftWireObj real ru X hru fix hut law (!u) =
      wMap real ru X hru fix hut law (D.midCut (!u) (cpos D c)) (wnat_mid real ru X hru fix hut law u _
        (cpos_commutes c)) := by
  apply WideSubcategory.hom_ext
  change ract ((E).map (posWW X c)) ((E).obj (wrW X (!u))) ▷ (E).obj (wrW X (!(!u))) = _
  rw [amb_ract, whiskerRight_map]
  rfl

/-- The outer cut of a product of two letters by positions. -/
theorem cutP_liftWirePos (u : Bool) (c c' : Fin D.hL × Fin D.hR) :
    cutP (liftWirePos real ru X hru fix hut law c) (liftWirePos real ru X hru fix hut law c')
        (liftWireObj real ru X hru fix hut law u ⊗ liftWireObj real ru X hru fix hut law (!u)) =
      wMap real ru X hru fix hut law (D.outerCut (!u) (cpos D c) (cpos D c')) (wnat_outer real ru X hru fix hut law u c c') := by
  apply WideSubcategory.hom_ext
  change lact ((E).map (posWW X c)) ((E).obj (wrW X (!u)) ⊗ (E).obj (wrW X (!(!u)))) ≫
    ract ((E).map (posWW X c')) ((E).obj (wrW X (!u)) ⊗ (E).obj (wrW X (!(!u)))) = _
  rw [amb2_lact, amb2_ract, amb2_comp]
  rfl

/-- The right action of a natural scalar on a product of two letters. -/
theorem ract_liftUnit (u : Bool) (p : 𝟙_ (NaturalCat (liftXs real ru X hru fix hut law)) ⟶ 𝟙_ _) (p₀ : 𝟙_ C ⟶ 𝟙_ C)
    (hp : p.hom = (E).map (InducedCategory.homMk p₀ : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)))) :
    (ract p (liftWireObj real ru X hru fix hut law u ⊗ liftWireObj real ru X hru fix hut law (!u))).hom =
      amb2 (InducedCategory.homMk (ract p₀ (D.letter (!u) ⊗ D.letter (!(!u)))) :
        wrW X (!u) ⊗ wrW X (!(!u)) ⟶ wrW X (!u) ⊗ wrW X (!(!u))) := by
  change ract p.hom ((E).obj (wrW X (!u)) ⊗ (E).obj (wrW X (!(!u)))) = _
  rw [hp, amb2_ract]
  rfl

/-! ### The corners and the sources of the corner embeddings as ranges -/

section Line

variable (τ : d.toComplexDagger.RowState (𝟙_ C)) {ho hp : ℕ} {zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)}
  {zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)} (AC : D.AlgebraChart zo zp)
  (hzo : ∀ a, zo a ≫ zo a = zo a) (hzoa : ∀ a, d.adjoint (zo a) = zo a)
  (hzoc : ∀ a b, UnitCommutes (zo a) (S b).probe.obj)

/-- The projection `π` is natural. -/
theorem wnat_pi (u : Bool) : WNat real ru X hru fix hut law (u := u) (u' := u) (AC.π (!u)) :=
  fun y => piWW_natural real ru X hru fix hut law AC (!u) y

/-- The corner projections are natural. -/
theorem wnat_corner (c c' : Fin D.hL × Fin D.hR) :
    WNat real ru X hru fix hut law (u := true) (u' := true) (AC.cornerP false (cpos D c) (cpos D c')) :=
  (wnat_outer real ru X hru fix hut law true c c').comp real ru X hru fix hut law
    (wnat_pi real ru X hru fix hut law AC true)

include hzoc in
/-- The source projections are natural. -/
theorem wnat_source (u : Bool) (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) :
    WNat real ru X hru fix hut law (u := u) (u' := u) (AC.sourceP (!u) (cpos D c) (cpos D c') a) :=
  ((wnat_outer real ru X hru fix hut law u c c').comp real ru X hru fix hut law
    (wnat_pi real ru X hru fix hut law AC u)).comp real ru X hru fix hut law
    (wnat_mid real ru X hru fix hut law u (zo a) (hzoc a))

/-- The adjoint of `θ` is natural. -/
theorem wnat_thetaAdj : WNat real ru X hru fix hut law (u := false) (u' := true) (d.adjoint AC.θ) :=
  fun y => natural_adjoint (thetaWW_natural real ru X hru fix hut law AC y)

/-- **The corner `z_t N z_s` of the algebra** as a range of the natural category, in the realization through
`W Wᵛ`. -/
def cornerRng (c c' : Fin D.hL × Fin D.hR) : TargetRanges (naturalDagger (liftXs real ru X hru fix hut law)) :=
  rng _ (liftWireObj real ru X hru fix hut law true ⊗ liftWireObj real ru X hru fix hut law (!true))
    (wMap real ru X hru fix hut law (u := true) (u' := true) (AC.cornerP false (cpos D c) (cpos D c'))
      (wnat_corner real ru X hru fix hut law AC c c'))
    (by
      rw [wMap_comp]
      exact wMap_congr real ru X hru fix hut law _ _ (AC.cornerP_idem (cpos_idem c) (cpos_idem c') false))
    (by
      rw [wMap_adjoint]
      exact wMap_congr real ru X hru fix hut law _ _
        (AC.cornerP_adjoint (cpos_adjoint τ c) (cpos_adjoint τ c') false))

/-- **The source `z_t p_a N z_s` of the corner embedding** for the letter `U u`, as a range of the natural category. -/
def sourceRng (u : Bool) (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) :
    TargetRanges (naturalDagger (liftXs real ru X hru fix hut law)) :=
  rng _ (liftWireObj real ru X hru fix hut law u ⊗ liftWireObj real ru X hru fix hut law (!u))
    (wMap real ru X hru fix hut law (AC.sourceP (!u) (cpos D c) (cpos D c') a)
      (wnat_source real ru X hru fix hut law AC hzoc u c c' a))
    (by
      rw [wMap_comp]
      exact wMap_congr real ru X hru fix hut law _ _
        (AC.sourceP_idem (cpos_idem c) (cpos_idem c') (!u) a (hzo a)))
    (by
      rw [wMap_adjoint]
      exact wMap_congr real ru X hru fix hut law _ _
        (AC.sourceP_adjoint (cpos_adjoint τ c) (cpos_adjoint τ c') (!u) a (hzoa a)))

include hzo in
/-- The source projection is below the corner projection. -/
theorem source_le_corner (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) :
    wMap real ru X hru fix hut law (u := true) (u' := true) (AC.sourceP false (cpos D c) (cpos D c') a)
        (wnat_source real ru X hru fix hut law AC hzoc true c c' a) ≫
      wMap real ru X hru fix hut law (u := true) (u' := true) (AC.cornerP false (cpos D c) (cpos D c'))
        (wnat_corner real ru X hru fix hut law AC c c') =
    wMap real ru X hru fix hut law (u := true) (u' := true) (AC.sourceP false (cpos D c) (cpos D c') a)
      (wnat_source real ru X hru fix hut law AC hzoc true c c' a) := by
  rw [wMap_comp]
  exact wMap_congr real ru X hru fix hut law _ _ (AC.sourceP_le (cpos_idem c) (cpos_idem c') false a)

include hzoc in
/-- The source projection followed by the adjoint of `θ` is natural. -/
theorem wnat_sourceTheta (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) :
    WNat real ru X hru fix hut law (u := false) (u' := true)
      (AC.sourceP true (cpos D c) (cpos D c') a ≫ d.adjoint AC.θ) :=
  (wnat_source real ru X hru fix hut law AC hzoc false c c' a).comp real ru X hru fix hut law
    (wnat_thetaAdj real ru X hru fix hut law AC)

include hzo in
/-- The source projection followed by `θ*` intertwines the source and corner projections. -/
theorem sourceTheta_inter (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) :
    wMap real ru X hru fix hut law (u := false) (u' := false) (AC.sourceP true (cpos D c) (cpos D c') a)
        (wnat_source real ru X hru fix hut law AC hzoc false c c' a) ≫
        wMap real ru X hru fix hut law _ (wnat_sourceTheta real ru X hru fix hut law AC hzoc c c' a) =
      wMap real ru X hru fix hut law _ (wnat_sourceTheta real ru X hru fix hut law AC hzoc c c' a) ≫
        wMap real ru X hru fix hut law (u := true) (u' := true) (AC.cornerP false (cpos D c) (cpos D c'))
          (wnat_corner real ru X hru fix hut law AC c c') := by
  rw [wMap_comp, wMap_comp]
  apply wMap_congr
  rw [← Category.assoc, AC.sourceP_idem (cpos_idem c) (cpos_idem c') true a (hzo a),
    AC.theta_corner (cpos_idem c) (cpos_idem c') a]

/-- **The inclusion of the source into the corner**: the identity for `W`, the change of realization for
`Wᵛ` (Section 44). -/
def sourceIncl : (u : Bool) → (c c' : Fin D.hL × Fin D.hR) → (a : Fin ho) →
    (sourceRng real ru X hru fix hut law τ AC hzo hzoa hzoc u c c' a ⟶
      cornerRng real ru X hru fix hut law τ AC c c')
  | true, c, c', a => inclLe _ _ _ _ (source_le_corner real ru X hru fix hut law AC hzo hzoc c c' a)
  | false, c, c', a => ofUnder _ _ _ (sourceTheta_inter real ru X hru fix hut law AC hzo hzoc c c' a)

include τ hzo hzoa in
/-- The source projection followed by `θ*` is a partial isometry on the source. -/
theorem sourceTheta_iso (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) :
    wMap real ru X hru fix hut law (u := false) (u' := false) (AC.sourceP true (cpos D c) (cpos D c') a)
        (wnat_source real ru X hru fix hut law AC hzoc false c c' a) ≫
      wMap real ru X hru fix hut law _ (wnat_sourceTheta real ru X hru fix hut law AC hzoc c c' a) ≫
        (naturalDagger (liftXs real ru X hru fix hut law)).adjoint
          (wMap real ru X hru fix hut law _ (wnat_sourceTheta real ru X hru fix hut law AC hzoc c c' a)) ≫
          wMap real ru X hru fix hut law (u := false) (u' := false) (AC.sourceP true (cpos D c) (cpos D c') a)
            (wnat_source real ru X hru fix hut law AC hzoc false c c' a) =
    wMap real ru X hru fix hut law (u := false) (u' := false) (AC.sourceP true (cpos D c) (cpos D c') a)
      (wnat_source real ru X hru fix hut law AC hzoc false c c' a) := by
  rw [wMap_adjoint, wMap_comp, wMap_comp, wMap_comp]
  apply wMap_congr
  rw [← Category.assoc (AC.sourceP true (cpos D c) (cpos D c') a ≫ d.adjoint AC.θ),
    AC.theta_iso (cpos_idem c) (cpos_idem c') (cpos_adjoint τ c) (cpos_adjoint τ c') a (hzo a) (hzoa a),
    AC.sourceP_idem (cpos_idem c) (cpos_idem c') true a (hzo a),
    AC.sourceP_idem (cpos_idem c) (cpos_idem c') true a (hzo a)]

/-- The source inclusion is an isometry. -/
theorem sourceIncl_iso (u : Bool) (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) :
    IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger (liftXs real ru X hru fix hut law)))
      (sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc u c c' a) := by
  cases u
  · exact ofUnder_iso' _ _ _ _ (sourceTheta_iso real ru X hru fix hut law τ AC hzo hzoa hzoc c c' a)
  · exact inclLe_iso _ _ _ _ (source_le_corner real ru X hru fix hut law AC hzo hzoc c c' a)

include τ hzo hzoa in
/-- **The sources decompose the corner**, for either letter (Theorem 44.3: as `i` varies, the sources of
the line maps decompose the single object `z_(lr) N z_(ls)`, for either choice of `Y`). -/
theorem sourceIncl_sum (hzos : ∑ a, zo a = 𝟙 _) (u : Bool) (c c' : Fin D.hL × Fin D.hR) :
    ∑ a, (DaggerKaroubi.monoidalDagger (naturalDagger (liftXs real ru X hru fix hut law))).adjoint
        (sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc u c c' a) ≫
        sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc u c c' a =
      𝟙 (cornerRng real ru X hru fix hut law τ AC c c') := by
  apply und_injective
  rw [und_finsum, und_id]
  cases u
  · let g : Fin ho → (D.letter (!true) ⊗ D.letter (!(!true)) ⟶ D.letter (!true) ⊗ D.letter (!(!true))) :=
      fun a => d.adjoint (AC.sourceP true (cpos D c) (cpos D c') a ≫ AC.sourceP true (cpos D c) (cpos D c') a ≫
        d.adjoint AC.θ) ≫ (AC.sourceP true (cpos D c) (cpos D c') a ≫
          AC.sourceP true (cpos D c) (cpos D c') a ≫ d.adjoint AC.θ)
    have hg : ∀ a, WNat real ru X hru fix hut law (g a) := fun a =>
      ((((wnat_source real ru X hru fix hut law AC hzoc false c c' a).comp real ru X hru fix hut law
        (wnat_sourceTheta real ru X hru fix hut law AC hzoc c c' a)).adjoint real ru X hru fix hut law)).comp
        real ru X hru fix hut law ((wnat_source real ru X hru fix hut law AC hzoc false c c' a).comp
          real ru X hru fix hut law (wnat_sourceTheta real ru X hru fix hut law AC hzoc c c' a))
    have e : ∀ a, und ((DaggerKaroubi.monoidalDagger (naturalDagger (liftXs real ru X hru fix hut law))).adjoint
          (sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc false c c' a) ≫
          sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc false c c' a) =
        wMap real ru X hru fix hut law (g a) (hg a) := by
      intro a
      rw [und_comp, und_adjoint]
      change (naturalDagger (liftXs real ru X hru fix hut law)).adjoint
          (wMap real ru X hru fix hut law (u := false) (u' := false) (AC.sourceP true (cpos D c) (cpos D c') a)
              (wnat_source real ru X hru fix hut law AC hzoc false c c' a) ≫
            wMap real ru X hru fix hut law _ (wnat_sourceTheta real ru X hru fix hut law AC hzoc c c' a)) ≫
          (wMap real ru X hru fix hut law (u := false) (u' := false) (AC.sourceP true (cpos D c) (cpos D c') a)
              (wnat_source real ru X hru fix hut law AC hzoc false c c' a) ≫
            wMap real ru X hru fix hut law _ (wnat_sourceTheta real ru X hru fix hut law AC hzoc c c' a)) = _
      rw [wMap_comp, wMap_adjoint, wMap_comp]
    calc ∑ a, und ((DaggerKaroubi.monoidalDagger (naturalDagger (liftXs real ru X hru fix hut law))).adjoint
            (sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc false c c' a) ≫
            sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc false c c' a)
        = ∑ a, wMap real ru X hru fix hut law (g a) (hg a) := Finset.sum_congr rfl (fun a _ => e a)
      _ = wMap real ru X hru fix hut law (∑ a, g a) (WNat.sum real ru X hru fix hut law _ g hg) :=
          (wMap_sum real ru X hru fix hut law _ g hg _).symm
      _ = wMap real ru X hru fix hut law (u := true) (u' := true) (AC.cornerP false (cpos D c) (cpos D c'))
            (wnat_corner real ru X hru fix hut law AC c c') :=
          wMap_congr real ru X hru fix hut law _ _ (AC.theta_sum (cpos_idem c) (cpos_idem c')
            (cpos_adjoint τ c) (cpos_adjoint τ c') hzo hzoa hzos)
  · have e : ∀ a, und ((DaggerKaroubi.monoidalDagger (naturalDagger (liftXs real ru X hru fix hut law))).adjoint
          (sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc true c c' a) ≫
          sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc true c c' a) =
        wMap real ru X hru fix hut law (u := true) (u' := true) (AC.sourceP false (cpos D c) (cpos D c') a)
          (wnat_source real ru X hru fix hut law AC hzoc true c c' a) := by
      intro a
      rw [und_comp, und_adjoint]
      change (naturalDagger (liftXs real ru X hru fix hut law)).adjoint
          (wMap real ru X hru fix hut law (u := true) (u' := true) (AC.sourceP false (cpos D c) (cpos D c') a)
            (wnat_source real ru X hru fix hut law AC hzoc true c c' a)) ≫
          wMap real ru X hru fix hut law (u := true) (u' := true) (AC.sourceP false (cpos D c) (cpos D c') a)
            (wnat_source real ru X hru fix hut law AC hzoc true c c' a) = _
      rw [wMap_adjoint, wMap_comp]
      apply wMap_congr
      rw [AC.sourceP_adjoint (cpos_adjoint τ c) (cpos_adjoint τ c') false a (hzoa a),
        AC.sourceP_idem (cpos_idem c) (cpos_idem c') false a (hzo a)]
    calc ∑ a, und ((DaggerKaroubi.monoidalDagger (naturalDagger (liftXs real ru X hru fix hut law))).adjoint
            (sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc true c c' a) ≫
            sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc true c c' a)
        = ∑ a, wMap real ru X hru fix hut law (u := true) (u' := true) (AC.sourceP false (cpos D c) (cpos D c') a)
            (wnat_source real ru X hru fix hut law AC hzoc true c c' a) := Finset.sum_congr rfl (fun a _ => e a)
      _ = wMap real ru X hru fix hut law (u := true) (u' := true) (∑ a, AC.sourceP false (cpos D c) (cpos D c') a)
            (WNat.sum real ru X hru fix hut law _ _ (fun a => wnat_source real ru X hru fix hut law AC hzoc true c c' a)) :=
          (wMap_sum real ru X hru fix hut law _ _ _ _).symm
      _ = wMap real ru X hru fix hut law (u := true) (u' := true) (AC.cornerP false (cpos D c) (cpos D c'))
            (wnat_corner real ru X hru fix hut law AC c c') :=
          wMap_congr real ru X hru fix hut law _ _ (AC.sum_sourceP false hzos)

/-! ### The maps -/

variable (hzp : ∀ x, zp x ≫ zp x = zp x) (hzpa : ∀ x, d.adjoint (zp x) = zp x)
  (hzpc : ∀ x b, UnitCommutes (zp x) (S b).probe.obj)

include hzoc hzpc in
/-- The line maps are natural. -/
theorem wnat_line (u : Bool) (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) (x : Fin hp) :
    WNat real ru X hru fix hut law (u := u) (u' := u) (AC.lineMap (!u) (cpos D c) (cpos D c') a x) :=
  (wnat_source real ru X hru fix hut law AC hzoc u c c' a).comp real ru X hru fix hut law
    (wnat_mid real ru X hru fix hut law u (zp x) (hzpc x))

include τ hzo hzoa hzp hzpa in
/-- Every line map times its adjoint is a positive multiple of the source projection. -/
theorem lineMap_iso_cpos (u : Bool) (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) (x : Fin hp) :
    ∃ k : ℝ, 0 < k ∧ AC.lineMap (!u) (cpos D c) (cpos D c') a x ≫
      d.adjoint (AC.lineMap (!u) (cpos D c) (cpos D c') a x) = (k : ℂ) • AC.sourceP (!u) (cpos D c) (cpos D c') a :=
  AC.lineMap_iso (cpos_idem c) (cpos_idem c') (cpos_adjoint τ c) (cpos_adjoint τ c') (!u) a (hzo a) (hzoa a) x
    (hzp x) (hzpa x)

/-- The positive scalar of the line maps of Theorem 44.3 (Section 15). -/
def lineScale (u : Bool) (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) (x : Fin hp) : ℝ :=
  Classical.choose (lineMap_iso_cpos τ AC hzo hzoa hzp hzpa u c c' a x)

/-- The line scale is positive and is the multiple of the source projection given by the line map
    times its adjoint. -/
theorem lineScale_spec (u : Bool) (c c' : Fin D.hL × Fin D.hR) (a : Fin ho) (x : Fin hp) :
    0 < lineScale τ AC hzo hzoa hzp hzpa u c c' a x ∧ AC.lineMap (!u) (cpos D c) (cpos D c') a x ≫
      d.adjoint (AC.lineMap (!u) (cpos D c) (cpos D c') a x) =
        (lineScale τ AC hzo hzoa hzp hzpa u c c' a x : ℂ) • AC.sourceP (!u) (cpos D c) (cpos D c') a :=
  Classical.choose_spec (lineMap_iso_cpos τ AC hzo hzoa hzp hzpa u c c' a x)

/-- The projection of the product of two cut letters. -/
theorem tensor_cutRng_p (u : Bool) (ct cm cs : Fin D.hL × Fin D.hR) :
    (cutRng (liftWirePos_proj real ru X hru fix hut law τ ct) (liftWirePos_proj real ru X hru fix hut law τ cm)
        (liftWireObj real ru X hru fix hut law u) ⊗
      cutRng (liftWirePos_proj real ru X hru fix hut law τ cm) (liftWirePos_proj real ru X hru fix hut law τ cs)
        (liftWireObj real ru X hru fix hut law (!u))).obj.p =
    wMap real ru X hru fix hut law (u := u) (u' := u) (D.midCut (!u) (cpos D cm) ≫ D.outerCut (!u) (cpos D ct) (cpos D cs))
      ((wnat_mid real ru X hru fix hut law u _ (cpos_commutes cm)).comp real ru X hru fix hut law
        (wnat_outer real ru X hru fix hut law u ct cs)) := by
  change cutP _ _ _ ⊗ₘ cutP _ _ _ = _
  rw [tensor_cutP _ _ _ (liftWirePos_proj real ru X hru fix hut law τ cm).idem,
    ract_liftWirePos_whisker, cutP_liftWirePos, wMap_comp]

include hzo hzp in
/-- The line map intertwines the source projection with the middle and outer cuts. -/
theorem lineMap_inter (u : Bool) (ct cs cm : Fin D.hL × Fin D.hR) (a : Fin ho) (x : Fin hp)
    (hm : cpos D cm = zo a ≫ zp x) :
    wMap real ru X hru fix hut law (u := u) (u' := u) (AC.sourceP (!u) (cpos D ct) (cpos D cs) a)
        (wnat_source real ru X hru fix hut law AC hzoc u ct cs a) ≫
        wMap real ru X hru fix hut law _ (wnat_line real ru X hru fix hut law AC hzoc hzpc u ct cs a x) =
      wMap real ru X hru fix hut law _ (wnat_line real ru X hru fix hut law AC hzoc hzpc u ct cs a x) ≫
        wMap real ru X hru fix hut law (u := u) (u' := u)
          (D.midCut (!u) (cpos D cm) ≫ D.outerCut (!u) (cpos D ct) (cpos D cs))
          ((wnat_mid real ru X hru fix hut law u _ (cpos_commutes cm)).comp real ru X hru fix hut law
            (wnat_outer real ru X hru fix hut law u ct cs)) := by
  rw [wMap_comp, wMap_comp]
  apply wMap_congr
  rw [AC.lineMap_source (cpos_idem ct) (cpos_idem cs) (!u) a (hzo a) x, D.midCut_outerCut, hm,
    AC.lineMap_target (cpos_idem ct) (cpos_idem cs) (!u) a (hzo a) x (hzp x)]

/-- The scalar normalizing to an isometry. -/
abbrev lineNorm (u : Bool) (ct cs : Fin D.hL × Fin D.hR) (a : Fin ho) (x : Fin hp) : ℂ :=
  (((Real.sqrt (lineScale τ AC hzo hzoa hzp hzpa u ct cs a x))⁻¹ : ℝ) : ℂ)

/-- The normalized line map intertwines the source range with the cut ranges. -/
theorem lineE_inter (u : Bool) (ct cs cm : Fin D.hL × Fin D.hR) (a : Fin ho) (x : Fin hp)
    (hm : cpos D cm = zo a ≫ zp x) :
    (sourceRng real ru X hru fix hut law τ AC hzo hzoa hzoc u ct cs a).obj.p ≫
        (lineNorm τ AC hzo hzoa hzp hzpa u ct cs a x •
          wMap real ru X hru fix hut law _ (wnat_line real ru X hru fix hut law AC hzoc hzpc u ct cs a x)) =
      (lineNorm τ AC hzo hzoa hzp hzpa u ct cs a x •
          wMap real ru X hru fix hut law _ (wnat_line real ru X hru fix hut law AC hzoc hzpc u ct cs a x)) ≫
        (cutRng (liftWirePos_proj real ru X hru fix hut law τ ct) (liftWirePos_proj real ru X hru fix hut law τ cm)
            (liftWireObj real ru X hru fix hut law u) ⊗
          cutRng (liftWirePos_proj real ru X hru fix hut law τ cm) (liftWirePos_proj real ru X hru fix hut law τ cs)
            (liftWireObj real ru X hru fix hut law (!u))).obj.p := by
  rw [tensor_cutRng_p (τ := τ)]
  have hS := wnat_source real ru X hru fix hut law AC hzoc u ct cs a
  have hL := wnat_line real ru X hru fix hut law AC hzoc hzpc u ct cs a x
  have hT := (wnat_mid real ru X hru fix hut law u _ (cpos_commutes cm)).comp real ru X hru fix hut law
    (wnat_outer real ru X hru fix hut law u ct cs)
  change wMap real ru X hru fix hut law (u := u) (u' := u) (AC.sourceP (!u) (cpos D ct) (cpos D cs) a) hS ≫
      (lineNorm τ AC hzo hzoa hzp hzpa u ct cs a x • wMap real ru X hru fix hut law _ hL) =
    (lineNorm τ AC hzo hzoa hzp hzpa u ct cs a x • wMap real ru X hru fix hut law _ hL) ≫
      wMap real ru X hru fix hut law (u := u) (u' := u)
        (D.midCut (!u) (cpos D cm) ≫ D.outerCut (!u) (cpos D ct) (cpos D cs)) hT
  rw [Linear.comp_smul, Linear.smul_comp]
  congr 1
  exact lineMap_inter real ru X hru fix hut law AC hzo hzoc hzp hzpc u ct cs cm a x hm

/-- **The map** from the source to the cut `z_t Y z_m Yᵛ z_s`, rescaled to an isometry. -/
def lineE (u : Bool) (ct cs cm : Fin D.hL × Fin D.hR) (a : Fin ho) (x : Fin hp)
    (hm : cpos D cm = zo a ≫ zp x) :
    sourceRng real ru X hru fix hut law τ AC hzo hzoa hzoc u ct cs a ⟶
      cutRng (liftWirePos_proj real ru X hru fix hut law τ ct) (liftWirePos_proj real ru X hru fix hut law τ cm)
          (liftWireObj real ru X hru fix hut law u) ⊗
        cutRng (liftWirePos_proj real ru X hru fix hut law τ cm) (liftWirePos_proj real ru X hru fix hut law τ cs)
          (liftWireObj real ru X hru fix hut law (!u)) :=
  ofUnder _ _ (lineNorm τ AC hzo hzoa hzp hzpa u ct cs a x •
      wMap real ru X hru fix hut law _ (wnat_line real ru X hru fix hut law AC hzoc hzpc u ct cs a x))
    (lineE_inter real ru X hru fix hut law τ AC hzo hzoa hzoc hzp hzpa hzpc u ct cs cm a x hm)

/-- `(√κ)⁻¹ (√κ)⁻¹ κ = 1` for positive `κ`. -/
theorem inv_sqrt_sq {κ : ℝ} (hκ : 0 < κ) :
    (((Real.sqrt κ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt κ)⁻¹ : ℝ) : ℂ) * (κ : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hκ.le, inv_mul_cancel₀ hκ.ne',
    Complex.ofReal_one]

/-- The normalized line map is an isometry. -/
theorem lineE_iso (u : Bool) (ct cs cm : Fin D.hL × Fin D.hR) (a : Fin ho) (x : Fin hp)
    (hm : cpos D cm = zo a ≫ zp x) :
    IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger (liftXs real ru X hru fix hut law)))
      (lineE real ru X hru fix hut law τ AC hzo hzoa hzoc hzp hzpa hzpc u ct cs cm a x hm) := by
  obtain ⟨hk, hLL⟩ := lineScale_spec τ AC hzo hzoa hzp hzpa u ct cs a x
  apply ofUnder_iso'
  have hS := wnat_source real ru X hru fix hut law AC hzoc u ct cs a
  have hL := wnat_line real ru X hru fix hut law AC hzoc hzpc u ct cs a x
  change wMap real ru X hru fix hut law (u := u) (u' := u) (AC.sourceP (!u) (cpos D ct) (cpos D cs) a) hS ≫
      (lineNorm τ AC hzo hzoa hzp hzpa u ct cs a x • wMap real ru X hru fix hut law _ hL) ≫
      (naturalDagger (liftXs real ru X hru fix hut law)).adjoint
        (lineNorm τ AC hzo hzoa hzp hzpa u ct cs a x • wMap real ru X hru fix hut law _ hL) ≫
      wMap real ru X hru fix hut law (u := u) (u' := u) (AC.sourceP (!u) (cpos D ct) (cpos D cs) a) hS =
    wMap real ru X hru fix hut law (u := u) (u' := u) (AC.sourceP (!u) (cpos D ct) (cpos D cs) a) hS
  rw [map_smulₛₗ, Complex.conj_ofReal, wMap_adjoint]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [wMap_comp, wMap_comp, wMap_comp]
  have e : AC.sourceP (!u) (cpos D ct) (cpos D cs) a ≫ AC.lineMap (!u) (cpos D ct) (cpos D cs) a x ≫
      d.adjoint (AC.lineMap (!u) (cpos D ct) (cpos D cs) a x) ≫ AC.sourceP (!u) (cpos D ct) (cpos D cs) a =
        (lineScale τ AC hzo hzoa hzp hzpa u ct cs a x : ℂ) • AC.sourceP (!u) (cpos D ct) (cpos D cs) a := by
    rw [← Category.assoc (AC.lineMap _ _ _ _ _), hLL, Linear.smul_comp, Linear.comp_smul,
      AC.sourceP_idem (cpos_idem ct) (cpos_idem cs) (!u) a (hzo a),
      AC.sourceP_idem (cpos_idem ct) (cpos_idem cs) (!u) a (hzo a)]
  rw [wMap_congr real ru X hru fix hut law _ (hS.smul real ru X hru fix hut law _) e, wMap_smul, smul_smul,
    inv_sqrt_sq hk, one_smul]

include τ hzo in
/-- **Full support of the sources** (Theorems 44.3 and 15.11). -/
theorem source_supp (u : Bool) {o : Fin ho} {x x' : Fin hp} (ct cs : Fin D.hL × Fin D.hR)
    (hct : cpos D ct = zo o ≫ zp x) (hcs : cpos D cs = zo o ≫ zp x') (a : Fin ho)
    (p : 𝟙_ (NaturalCat (liftXs real ru X hru fix hut law)) ⟶ 𝟙_ _)
    (hp : UnitProj (naturalDagger (liftXs real ru X hru fix hut law)) p) (hp0 : p ≠ 0)
    (hpz : p ≫ liftWirePos real ru X hru fix hut law cs = p) :
    ract (unitK _ p) (sourceRng real ru X hru fix hut law τ AC hzo hzoa hzoc u ct cs a) ≠ 0 := by
  obtain ⟨p₀, hE, hi, hs, hn0⟩ := liftUnit_block real ru X hru fix hut law p hp hp0
  have hpz0 : p₀ ≫ cpos D cs = p₀ := by
    have h := congrArg (fun g => g.hom) hpz
    change p.hom ≫ (E).map (posWW X cs) = p.hom at h
    rw [hE] at h
    change ((E).map (InducedCategory.homMk p₀ : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) ≫
      (E).map (posWW X cs) : (E).obj (𝟙_ (AWords (lobj X))) ⟶ (E).obj (𝟙_ (AWords (lobj X)))) =
        (E).map (InducedCategory.homMk p₀ : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) at h
    rw [← (E).map_comp] at h
    have h' := congrArg InducedCategory.Hom.hom ((E).map_injective h)
    exact h'
  have hne : lact (cpos D ct) _ ≫ AC.π (!u) ≫ D.midCut (!u) (zo a) ≫ ract p₀ _ ≠ 0 := by
    rw [hct]
    exact AC.supp (!u) o x x' a p₀ hi hs hn0 (by rw [← hcs]; exact hpz0)
  have hC := AC.sourceP_ract_ne_zero (cpos_idem ct) (cpos_idem cs) (!u) a (hzo a) p₀ hpz0 hne
  intro h0
  apply hC
  have h1 := congrArg und h0
  rw [und_ract_unitK] at h1
  have h2 := congrArg (fun g => g.hom) h1
  have hS := wnat_source real ru X hru fix hut law AC hzoc u ct cs a
  change (wMap real ru X hru fix hut law (u := u) (u' := u) (AC.sourceP (!u) (cpos D ct) (cpos D cs) a) hS).hom ≫
      (ract p (liftWireObj real ru X hru fix hut law u ⊗ liftWireObj real ru X hru fix hut law (!u))).hom ≫
      (wMap real ru X hru fix hut law (u := u) (u' := u) (AC.sourceP (!u) (cpos D ct) (cpos D cs) a) hS).hom = 0
    at h2
  rw [wMap_hom, ract_liftUnit real ru X hru fix hut law u p p₀ hE, amb2_comp, amb2_comp] at h2
  have h3 := congrArg InducedCategory.Hom.hom (amb2_injective (h2.trans amb2_zero.symm))
  exact h3

/-- **The maps along the lines of one algebra of the chart data** (Theorem 44.3): the corners
`z_t N z_s` through `W Wᵛ`, the sources `z_t p_a N z_s` of either letter with their inclusions into the corners,
the maps rescaled to isometries into the cut `z_t Y z_(a x) Yᵛ z_s`, and the full support of the sources.
The line runs through the own index `own b`, from the opposite index `xs b` (the source position) to `xt b` (the
target position). -/
def chartLineOf (hzos : ∑ a, zo a = 𝟙 _) (pos : Fin ho → Fin hp → Fin D.hL × Fin D.hR)
    (hpos : ∀ o x, cpos D (pos o x) = zo o ≫ zp x) {Bt : Type} (own : Bt → Fin ho) (xt xs : Bt → Fin hp) :
    ChartLine (naturalDagger (liftXs real ru X hru fix hut law)) (liftWireObj real ru X hru fix hut law)
      (liftWirePos real ru X hru fix hut law) (liftWirePos_proj real ru X hru fix hut law τ)
      Bt (Fin ho) (Fin hp) (fun b => pos (own b) (xs b)) (fun b => pos (own b) (xt b)) (fun _ a f => pos a f) where
  M b := cornerRng real ru X hru fix hut law τ AC (pos (own b) (xt b)) (pos (own b) (xs b))
  S u b a := sourceRng real ru X hru fix hut law τ AC hzo hzoa hzoc u (pos (own b) (xt b)) (pos (own b) (xs b)) a
  ι u b a := sourceIncl real ru X hru fix hut law τ AC hzo hzoa hzoc u (pos (own b) (xt b))
    (pos (own b) (xs b)) a
  ι_iso u b a := sourceIncl_iso real ru X hru fix hut law τ AC hzo hzoa hzoc u (pos (own b) (xt b))
    (pos (own b) (xs b)) a
  ι_sum u b := sourceIncl_sum real ru X hru fix hut law τ AC hzo hzoa hzoc hzos u (pos (own b) (xt b))
    (pos (own b) (xs b))
  e u b a f := lineE real ru X hru fix hut law τ AC hzo hzoa hzoc hzp hzpa hzpc u (pos (own b) (xt b))
    (pos (own b) (xs b)) (pos a f) a f (hpos a f)
  e_iso u b a f := lineE_iso real ru X hru fix hut law τ AC hzo hzoa hzoc hzp hzpa hzpc u (pos (own b) (xt b))
    (pos (own b) (xs b)) (pos a f) a f (hpos a f)
  supp u b a p hp hp0 hpz := source_supp real ru X hru fix hut law τ AC hzo hzoa hzoc u (o := own b)
    (x := xt b) (x' := xs b) (pos (own b) (xt b)) (pos (own b) (xs b)) (hpos _ _) (hpos _ _) a p hp hp0 hpz

end Line

/-! ### The diagonal corners of `Y Yᵛ` in the product of the full chains -/

/-- **The isometric embedding of `z_c Y Yᵛ z_c` into the product of the full chains of the two shores**
(Sections 44 and 15): the cut followed by the map `Ψ` at `c` into the product of two probes
of the family, rescaled. -/
theorem pair_aux (τ : d.toComplexDagger.RowState (𝟙_ C)) (c : Fin D.hL × Fin D.hR) {π π' : Pk}
    (CD : D.SidePsi (S π) (S π') c) (u : Bool) (a a' : Pk) (ha : a = π) (ha' : a' = π') :
    ∃ f : rng (naturalDagger (liftXs real ru X hru fix hut law)) (liftWireObj real ru X hru fix hut law u)
          (lact (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law u))
          (lact_idem (liftWirePos_proj real ru X hru fix hut law τ c) _)
          (lact_sa (liftWirePos_proj real ru X hru fix hut law τ c) _) ⊗
        rng (naturalDagger (liftXs real ru X hru fix hut law)) (liftWireObj real ru X hru fix hut law (!u))
          (ract (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law (!u)))
          (ract_idem (liftWirePos_proj real ru X hru fix hut law τ c) _)
          (ract_sa (liftWirePos_proj real ru X hru fix hut law τ c) _) ⟶
        rng (naturalDagger (liftXs real ru X hru fix hut law))
            (⟨(E).obj (plW X a)⟩ : NaturalCat (liftXs real ru X hru fix hut law)) (𝟙 _) (Category.id_comp _)
            ((naturalDagger (liftXs real ru X hru fix hut law)).adjoint_id _) ⊗
          rng (naturalDagger (liftXs real ru X hru fix hut law))
            (⟨(E).obj (plW X a')⟩ : NaturalCat (liftXs real ru X hru fix hut law)) (𝟙 _) (Category.id_comp _)
            ((naturalDagger (liftXs real ru X hru fix hut law)).adjoint_id _),
      IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger (liftXs real ru X hru fix hut law))) f := by
  subst ha ha'
  obtain ⟨κ, hκ, hiso⟩ := CD.Ψ_iso (!u)
  have hiso' : D.outerCut (!u) (cpos D c) (cpos D c) ≫ CD.Ψ (!u) ≫ d.adjoint (CD.Ψ (!u)) ≫
      D.outerCut (!u) (cpos D c) (cpos D c) = (κ : ℂ) • D.outerCut (!u) (cpos D c) (cpos D c) := hiso
  let g : D.letter (!u) ⊗ D.letter (!(!u)) ⟶ (S a).probe.obj ⊗ (S a').probe.obj :=
    D.outerCut (!u) (cpos D c) (cpos D c) ≫ CD.Ψ (!u)
  let G : wrW X (!u) ⊗ wrW X (!(!u)) ⟶ plW X a ⊗ plW X a' := InducedCategory.homMk g
  let O : wrW X (!u) ⊗ wrW X (!(!u)) ⟶ wrW X (!u) ⊗ wrW X (!(!u)) :=
    InducedCategory.homMk (D.outerCut (!u) (cpos D c) (cpos D c))
  have hg : ∀ y, (wdet real ru X hru fix hut law y).Natural G :=
    fun y => natural_comp (outerWW_natural real ru X hru fix hut law (!u) _ _ (cpos_commutes c)
      (cpos_commutes c) y)
      (psiWW_natural real ru X hru fix hut law a a' (CD.Ψ (!u)) (CD.Ψ_actual _) c (CD.Ψ_supp _)
        (CD.Ψ_coev _) y)
  have hA : (lact (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law u) ⊗ₘ
      ract (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law (!u))).hom =
        amb2 O := by
    rw [MonoidalCategory.tensorHom_def, ← lact_tensor, ← ract_tensor]
    exact congrArg (fun F => F.hom) (cutP_liftWirePos real ru X hru fix hut law u c c)
  have hO : O ≫ G = G := by
    ext
    change D.outerCut (!u) (cpos D c) (cpos D c) ≫ (D.outerCut (!u) (cpos D c) (cpos D c) ≫ CD.Ψ (!u)) =
      D.outerCut (!u) (cpos D c) (cpos D c) ≫ CD.Ψ (!u)
    rw [← Category.assoc, D.outerCut_idem (!u) (cpos_idem c) (cpos_idem c)]
  have hI : O ≫ G ≫
        (AWords.dagger d (lobj X)).adjoint G ≫
          O =
      (κ : ℂ) • O := by
    ext
    change D.outerCut (!u) (cpos D c) (cpos D c) ≫ (D.outerCut (!u) (cpos D c) (cpos D c) ≫ CD.Ψ (!u)) ≫
        d.adjoint (D.outerCut (!u) (cpos D c) (cpos D c) ≫ CD.Ψ (!u)) ≫ D.outerCut (!u) (cpos D c) (cpos D c) =
      (κ : ℂ) • D.outerCut (!u) (cpos D c) (cpos D c)
    rw [adjoint_comp', D.outerCut_adjoint, cpos_adjoint τ c]
    simp only [Category.assoc]
    rw [← Category.assoc (D.outerCut (!u) (cpos D c) (cpos D c)) (D.outerCut (!u) (cpos D c) (cpos D c)),
      D.outerCut_idem (!u) (cpos_idem c) (cpos_idem c)]
    exact hiso'
  refine ⟨ofUnder _ _ ((((Real.sqrt κ)⁻¹ : ℝ) : ℂ) •
    natMap2 real ru X hru fix hut law G hg) ?_, ofUnder_iso' _ _ _ _ ?_⟩
  · apply WideSubcategory.hom_ext
    change (lact (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law u) ⊗ₘ
        ract (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law (!u))).hom ≫
        ((((Real.sqrt κ)⁻¹ : ℝ) : ℂ) • amb2 G) =
      ((((Real.sqrt κ)⁻¹ : ℝ) : ℂ) • amb2 G) ≫
        (𝟙 _ ⊗ₘ 𝟙 _ : (E).obj (plW X a) ⊗ (E).obj (plW X a') ⟶ _)
    rw [hA, MonoidalCategory.id_tensorHom_id, Category.comp_id, Linear.comp_smul, amb2_comp, hO]
  · apply WideSubcategory.hom_ext
    change (lact (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law u) ⊗ₘ
        ract (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law (!u))).hom ≫
        ((((Real.sqrt κ)⁻¹ : ℝ) : ℂ) • amb2 G) ≫
        (aAmbientDagger d (lobj X)).adjoint ((((Real.sqrt κ)⁻¹ : ℝ) : ℂ) • amb2 G) ≫
        (lact (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law u) ⊗ₘ
          ract (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law (!u))).hom =
      (lact (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law u) ⊗ₘ
        ract (liftWirePos real ru X hru fix hut law c) (liftWireObj real ru X hru fix hut law (!u))).hom
    rw [hA, map_smulₛₗ, Complex.conj_ofReal, amb2_adjoint]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [amb2_comp, amb2_comp, amb2_comp, hI, amb2_smul, smul_smul, inv_sqrt_sq hκ, one_smul]

end Lift

/-! ### The letter data of the lift detectors from the chart data -/

section Producer

variable {d : MonoidalDagger C} {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (B : FamBridge D S)
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (B.real b).word).Transparent
    ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X) (hn : ∀ x, (X x).n = 2)
  (gram : Gram X hn)

local notation "Od" => liftDetectorData B ru X hru fix hut law symm hn gram

/-- The left projections are idempotent. -/
theorem zL_idem' (i : Fin D.hL) : D.zL i ≫ D.zL i = D.zL i := by rw [D.zL_idem]; simp

/-- The right projections are idempotent. -/
theorem zR_idem' (j : Fin D.hR) : D.zR j ≫ D.zR j = D.zR j := by rw [D.zR_idem]; simp

/-- **The corner embeddings and the chain embeddings of the diagonal corners of the lift detectors from the
chart data** (Section 44): the horizontal lines from the algebra `N` (own positions `z^L`) and the vertical lines
from `N'` (own positions `z^R`) of the chart data at `c₀`, and the embeddings of the diagonal corners into the
product of the full chains of the two shores from their embeddings at every position `c` into the product of
the probes `pc c` and `qc c` of the family, given a lift of every probe of the family. -/
def LiftChartMaps.ofChartData (τ : d.toComplexDagger.RowState (𝟙_ C)) (c₀ : Fin D.hL × Fin D.hR)
    (CD₀ : D.ChartData c₀) (pc qc : Fin D.hL × Fin D.hR → Pk) (Ψc : ∀ c, D.SidePsi (S (pc c)) (S (qc c)) c)
    (lifts : ∀ a : Pk, ∃ x : Ξ, side x = a) :
    LiftChartMaps B ru X hru fix hut law symm hn gram τ where
  pair c u := by
    obtain ⟨p, hp⟩ := lifts (pc c)
    obtain ⟨p', hp'⟩ := lifts (qc c)
    obtain ⟨f, hf⟩ := pair_aux B.real ru X hru fix hut law τ c (Ψc c) u (side p) (side p') hp hp'
    exact ⟨p, p', f, hf⟩
  hline := chartLineOf B.real ru X hru fix hut law τ CD₀.A zL_idem' (zL_adjoint τ)
    (fun i b => zL_commutes i b)
    zR_idem' (zR_adjoint τ) (fun j b => zR_commutes j b) D.zL_sum (fun o x => (o, x)) (fun _ _ => rfl)
    (fun b : Fin D.hL × Fin D.hR × Fin D.hR => b.1) (fun b => b.2.1) (fun b => b.2.2)
  vline := chartLineOf B.real ru X hru fix hut law τ CD₀.B zR_idem' (zR_adjoint τ)
    (fun j b => zR_commutes j b)
    zL_idem' (zL_adjoint τ) (fun i b => zL_commutes i b) D.zR_sum (fun o x => (x, o))
    (fun o x => ChainData.unit_scalar_comm (D.zL x) (D.zR o)) (fun b : Fin D.hL × Fin D.hL × Fin D.hR => b.2.2)
    (fun b => b.1) (fun b => b.2.1)

/-- **The letter data of the lift detectors** (Section 44) from the chart data at `c₀`, the maps `Ψ` at every
position, the full support of the wires (Theorem 15.11) and a lift of every probe of the family. -/
def liftOddWOfCharts (τ : d.toComplexDagger.RowState (𝟙_ C)) (hfs : D.FullSupport) (c₀ : Fin D.hL × Fin D.hR)
    (CD₀ : D.ChartData c₀) (pc qc : Fin D.hL × Fin D.hR → Pk) (Ψc : ∀ c, D.SidePsi (S (pc c)) (S (qc c)) c)
    (lifts : ∀ a : Pk, ∃ x : Ξ, side x = a) : OddW (Od) D.hL D.hR :=
  liftOddW B ru X hru fix hut law symm hn gram τ hfs
    (LiftChartMaps.ofChartData B ru X hru fix hut law symm hn gram τ c₀ CD₀ pc qc Ψc lifts)

end Producer

end SymPlGH.Decision.Loops.Cut
