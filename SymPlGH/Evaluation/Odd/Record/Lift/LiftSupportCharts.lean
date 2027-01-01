module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSupportPsi
public import SymPlGH.Evaluation.Odd.Record.Support.SupportTraceChart
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftWireRange
public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCentre
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed

@[expose] public section

attribute [local simp] Function.swap

/-!
# The algebra charts of the ranges of the support projections, from chain charts

Lemma 15.17 (proof: the chart of the block in the range of the projection), Lemma 15.17 (graded-simple blocks, the
chart of Lemma 15.21 for each factor invertible before the lift),
Lemma 15.21 (the separability tensor), Lemma 15.17.

A chart of a chain lift is a block `B` with a product, a unit and an isometric map `j : B → X_a` up to the
multiplicity `m`, carrying the product of `B` to the chain product of the pair and its unit to the compressed chain
cup. Pulling back along the compression and following the wire of the lift turns it into an algebra chart of the range
of the realised projection (`RecordDatum.OpeningWireFamily.chartOfChain`): the block is the pullback of `B`, with the
product through the tensorator (`chartMul`) and the unit through the adjoint of the unit comparison (`chartUnit`), and
the chart is the pulled chart followed by the wire of the lift (`chartU`). Its loop, isometry and range are those of
the chain chart (`chart_loop`, `chart_isom`, `chart_range`); the norm of its unit is its loop times the cut by the
central support of the block, under the support of the compression (`chart_norm`); the products and units correspond through the readings of the record cups and products
(`chart_mul_hom`, `chart_unit_hom`).

The pullback carries the separability morphism (`pullHom_sepMorW`); so the pulled block with the pulled crossing
conjugated by the tensorator (`chartCross`) satisfies the separability equation of the chain block (`chart_sep`), and
the chart carries that crossing to the compressed self-crossing of the letter algebra when the crossing of the chain
chart is carried by `j ⊗ j` to the symmetry of the lift (`chart_cross_hom`). The compressed self-crossing of descended
lifts is read as the compressed chain symmetry (`hatCompress_hatSymm_realize`, `openedHom_compress_symm_of_realize`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Symmetric
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Pull

variable {K K' : Type} [Ring K] [Algebra ℂ K] [StarRing K] [Ring K'] [Algebra ℂ K'] [StarRing K']
  {F : RefFrobenius K} {F' : RefFrobenius K'} {π : K →⋆ₐ[ℂ] K'} (hπ : Function.Surjective π)
  (P : PullSupport F F' π)

include P in
/-- **The pullback carries the separability morphism**: with the product through the tensorator, the unit through the
adjoint of the unit comparison and the crossing conjugated by the tensorator. -/
theorem pullHom_sepMorW {B : BimCat F'} (mul : B ⊗ B ⟶ B) (unit : 𝟙_ (BimCat F') ⟶ B) (cross : B ⊗ B ⟶ B ⊗ B) :
    sepMorW BimCat.bimMonoidalDagger ((BimCat.pullTensor hπ B B).hom ≫ BimCat.pullHom mul)
        (BimCat.adj (BimCat.pullUnit (F := F) (F' := F') (π := π)) ≫ BimCat.pullHom unit)
        ((BimCat.pullTensor hπ B B).hom ≫ BimCat.pullHom cross ≫ (BimCat.pullTensor hπ B B).inv) =
      BimCat.pullHom (sepMorW BimCat.bimMonoidalDagger mul unit cross) := by
  have hT : BimCat.adj (BimCat.pullTensor (F := F) hπ B B).hom = (BimCat.pullTensor hπ B B).inv :=
    BimCat.pullTensor_unitary hπ B B
  have hlu : BimCat.pullHom (F := F) (π := π) (λ_ B).inv =
      (λ_ (BimCat.pullObj π B)).inv ≫ (BimCat.adj (BimCat.pullUnit (F := F) (F' := F') (π := π)) ▷
        BimCat.pullObj π B) ≫ (BimCat.pullTensor hπ (𝟙_ (BimCat F')) B).hom := by
    have h := congrArg BimCat.adj (BimCat.pull_leftUnitor hπ P B)
    have e1 : BimCat.adj (λ_ B).hom = (λ_ B).inv := rfl
    have e2 : BimCat.adj (λ_ (BimCat.pullObj (F := F) π B)).hom = (λ_ (BimCat.pullObj π B)).inv := rfl
    have e3 : BimCat.adj (BimCat.pullTensor (F := F) hπ (𝟙_ (BimCat F')) B).inv =
        (BimCat.pullTensor hπ (𝟙_ (BimCat F')) B).hom := by
      rw [← BimCat.pullTensor_unitary hπ (𝟙_ (BimCat F')) B, BimCat.adj_adj_host]
    rw [← BimCat.pullHom_adj, e1, BimCat.adj_comp_bim', BimCat.adj_comp_bim', e2, e3] at h
    rw [h, Category.assoc]
    congr 2
    exact BimCat.bimMonoidalDagger.adjoint_whiskerRight _ _
  have hR : ∀ {X Y : BimCat F'} (f : X ⟶ Y), BimCat.pullHom (F := F) (π := π) (f ▷ B) =
      (BimCat.pullTensor hπ X B).inv ≫ (BimCat.pullHom f ▷ BimCat.pullObj π B) ≫ (BimCat.pullTensor hπ Y B).hom := by
    intro X Y f
    rw [← MonoidalCategory.tensorHom_id]
    erw [BimCat.pullTensor_natural hπ f (𝟙 B)]
    rw [BimCat.pullHom_id, MonoidalCategory.tensorHom_id]
  have hL : ∀ {X Y : BimCat F'} (f : X ⟶ Y), BimCat.pullHom (F := F) (π := π) (B ◁ f) =
      (BimCat.pullTensor hπ B X).inv ≫ (BimCat.pullObj π B ◁ BimCat.pullHom f) ≫ (BimCat.pullTensor hπ B Y).hom := by
    intro X Y f
    rw [← MonoidalCategory.id_tensorHom]
    erw [BimCat.pullTensor_natural hπ (𝟙 B) f]
    rw [BimCat.pullHom_id, MonoidalCategory.id_tensorHom]
  have hadj : ∀ {X Y : BimCat F} (f : X ⟶ Y), BimCat.bimMonoidalDagger.adjoint f = BimCat.adj f := fun _ => rfl
  have hadj' : ∀ {X Y : BimCat F'} (f : X ⟶ Y), BimCat.bimMonoidalDagger.adjoint f = BimCat.adj f := fun _ => rfl
  unfold sepMorW
  simp only [BimCat.pullHom_comp, hlu, hR, hL, BimCat.pullTensor_assoc hπ, hadj, hadj', BimCat.adj_comp_bim', hT,
    ← BimCat.pullHom_adj, Category.assoc, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  erw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

end Pull

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The tensorator of the opened record words is natural for the identifications of equal words. -/
theorem eqToHom_tensorHom_openedTensorIso {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') :
    (eqToHom (congrArg (R.openedObj laws) hu) ⊗ₘ eqToHom (congrArg (R.openedObj laws) hv)) ≫
        (R.openedTensorIso laws u' v').hom =
      (R.openedTensorIso laws u v).hom ≫ eqToHom (congrArg (R.openedObj laws) (congrArg₂ (· ++ ·) hu hv)) := by
  subst hu hv
  simp

end RecordDatum

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ : Function.Surjective π) (hpp : P.p * P.p = P.p)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι) (hic : ∀ c, Wf.letter (ic c) = c)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))
  (pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage BimCat.bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]))
  {a : Fin p} {Bc : BimCat Fo} (mulc : Bc ⊗ Bc ⟶ Bc) (unitc : 𝟙_ (BimCat Fo) ⟶ Bc) (j : Bc ⟶ Xc a)

/-- The product of the pulled block, through the tensorator. -/
def chartMul : BimCat.pullObj (F := R.refFrobenius laws) π Bc ⊗ BimCat.pullObj (F := R.refFrobenius laws) π Bc ⟶ BimCat.pullObj (F := R.refFrobenius laws) π Bc :=
  (BimCat.pullTensor (F := R.refFrobenius laws) hπ Bc Bc).hom ≫ BimCat.pullHom mulc

/-- The unit of the pulled block, through the adjoint of the unit comparison. -/
def chartUnit : R.openedObj laws [] ⟶ BimCat.pullObj (F := R.refFrobenius laws) π Bc :=
  (R.openedUnitIso laws).inv ≫ BimCat.adj (BimCat.pullUnit (F := R.refFrobenius laws) (F' := Fo) (π := π)) ≫
    BimCat.pullHom (F := R.refFrobenius laws) (π := π) unitc

/-- The chart of the pulled block: the pulled chart into the lift followed by the wire of the lift. -/
def chartU : BimCat.pullObj (F := R.refFrobenius laws) π Bc ⟶ R.openedObj laws [base a, R.dual (base a)] :=
  BimCat.pullHom (F := R.refFrobenius laws) (π := π) j ≫ Wf.liftWire hπ ic hic Xc ιc a

/-- The loop of the pulled block. -/
theorem chart_loop {δ : ℂ} (hloop : BimCat.adj mulc ≫ mulc = δ • 𝟙 Bc) :
    BimCat.adj (chartMul hπ mulc) ≫ chartMul hπ mulc = δ • 𝟙 (BimCat.pullObj (F := R.refFrobenius laws) π Bc) := by
  unfold chartMul
  rw [BimCat.adj_comp_bim', BimCat.pullTensor_unitary, ← BimCat.pullHom_adj, Category.assoc, Iso.inv_hom_id_assoc,
    ← BimCat.pullHom_comp, hloop, BimCat.pullHom_smul, BimCat.pullHom_id]

include hιc in
/-- The pulled chart is `√m` times an isometry. -/
theorem chart_isom {m : ℕ} (hisom : j ≫ BimCat.adj j = (m : ℂ) • 𝟙 Bc) :
    chartU Wf hπ ic hic Xc ιc j ≫ BimCat.adj (chartU Wf hπ ic hic Xc ιc j) = (m : ℂ) • 𝟙 (BimCat.pullObj (F := R.refFrobenius laws) π Bc) := by
  unfold chartU
  rw [BimCat.adj_comp_bim', Category.assoc, ← Category.assoc (Wf.liftWire hπ ic hic Xc ιc a),
    Wf.liftWire_isometry hπ ic hic Xc ιc hιc a, Category.id_comp, ← BimCat.pullHom_adj, ← BimCat.pullHom_comp, hisom,
    BimCat.pullHom_smul, BimCat.pullHom_id]

/-- The range of the pulled chart is `m` times the realised projection. -/
theorem chart_range {m : ℕ} (hrange : BimCat.adj j ≫ j = (m : ℂ) • 𝟙 (Xc a)) :
    BimCat.adj (chartU Wf hπ ic hic Xc ιc j) ≫ chartU Wf hπ ic hic Xc ιc j =
      (m : ℂ) • Wf.realPhat hπ ic hic Xc ιc a := by
  unfold chartU
  rw [BimCat.adj_comp_bim', Category.assoc, ← Category.assoc (BimCat.adj (BimCat.pullHom j)), ← BimCat.pullHom_adj,
    ← BimCat.pullHom_comp, hrange, BimCat.pullHom_smul, BimCat.pullHom_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Wf.realPhat_range hπ ic hic Xc ιc a]

/-- **The norm of the unit of the pulled block** (Lemma 15.17; a positive scalar times `h`): when the unit of the
chain block has the norm `δ` times the image of the central support `k` lying under the support of the compression,
the unit of the pulled block has the norm `δ` times the cut by `k` of the empty word. -/
theorem chart_norm {δ : ℂ} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hnorm : unitc ≫ BimCat.adj unitc =
      δ • BimCat.centralUnit (π (R.refCentral laws k)) (map_central hπ (refCentral_comm hk)))
    (hkp : P.p * R.refCentral laws k = R.refCentral laws k) :
    chartUnit (π := π) unitc ≫ BimCat.adj (chartUnit (π := π) unitc) =
      δ • R.openedHom laws (ocut R k (oid laws [])) (obimod_ocut hk (obimod_oid laws [])) := by
  have hpu : BimCat.adj (BimCat.pullUnit (F := R.refFrobenius laws) (F' := Fo) (π := π)) ≫ BimCat.pullUnit =
      BimCat.centralUnit P.p P.central :=
    BimCat.mat_injective (by rw [BimCat.mat_pullUnit_range P, BimCat.mat_centralUnit])
  have hkk : BimCat.centralUnit (F := R.refFrobenius laws) (R.refCentral laws k) (refCentral_comm hk) ≫
      BimCat.centralUnit P.p P.central = BimCat.centralUnit (R.refCentral laws k) (refCentral_comm hk) := by
    apply BimCat.mat_injective
    rw [BimCat.mat_comp, BimCat.mat_centralUnit, BimCat.mat_centralUnit, ← map_mul, hkp]
  have hpull : BimCat.pullHom (F := R.refFrobenius laws) (π := π)
      (BimCat.centralUnit (π (R.refCentral laws k)) (map_central hπ (refCentral_comm hk))) =
      unitLeft (BimCat.centralUnit (F := R.refFrobenius laws) (R.refCentral laws k) (refCentral_comm hk))
        (BimCat.pullObj (F := R.refFrobenius laws) π (𝟙_ (BimCat Fo))) := by
    rw [unitLeft_pullObj (refCentral_comm hk) (map_central hπ (refCentral_comm hk)),
      unitLeft_unit (C := BimCat Fo)]
  have hnat := unitLeft_natural (BimCat.centralUnit (R.refCentral laws k) (refCentral_comm hk))
    (R.openedUnitIso laws).hom
  have hU : unitLeft (BimCat.centralUnit (R.refCentral laws k) (refCentral_comm hk))
      (BimCat.unitObj (R.refFrobenius laws)) = BimCat.centralUnit (R.refCentral laws k) (refCentral_comm hk) :=
    unitLeft_unit (C := BimCat (R.refFrobenius laws)) _
  rw [hU] at hnat
  have hnat' : BimCat.centralUnit (F := R.refFrobenius laws) (R.refCentral laws k) (refCentral_comm hk) ≫
      BimCat.adj (BimCat.pullUnit (F := R.refFrobenius laws) (F' := Fo) (π := π)) =
      BimCat.adj (BimCat.pullUnit (F := R.refFrobenius laws) (F' := Fo) (π := π)) ≫
        unitLeft (BimCat.centralUnit (F := R.refFrobenius laws) (R.refCentral laws k) (refCentral_comm hk))
          (BimCat.pullObj (F := R.refFrobenius laws) π (𝟙_ (BimCat Fo))) := by
    have h := unitLeft_natural (BimCat.centralUnit (F := R.refFrobenius laws) (R.refCentral laws k)
      (refCentral_comm hk)) (BimCat.adj (BimCat.pullUnit (F := R.refFrobenius laws) (F' := Fo) (π := π)))
    rw [hU] at h
    exact h
  have hinv : BimCat.adj (R.openedUnitIso laws).inv = (R.openedUnitIso laws).hom := by
    rw [← adj_openedUnitIso_hom, BimCat.adj_adj_host]
  unfold chartUnit
  rw [BimCat.adj_comp_bim', BimCat.adj_comp_bim', BimCat.adj_adj_host, hinv, ← BimCat.pullHom_adj]
  simp only [Category.assoc]
  rw [← Category.assoc (BimCat.pullHom unitc), ← BimCat.pullHom_comp, hnorm, BimCat.pullHom_smul, hpull,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, ← Category.assoc (BimCat.adj _), ← hnat', Category.assoc,
    ← Category.assoc (BimCat.adj _), hpu, reassoc_of% hkk, hnat, Iso.inv_hom_id_assoc, openedHom_ocut_oid hk []]

include hpp in
/-- The unit of the pulled block is carried by the chart to the cup compressed by the projection, from the chain form
of the unit and the reading of the cup. -/
theorem chart_unit_hom
    (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])
    (hunit : unitc ≫ j ≫ ιc a = Wf.chainCup ic κ a ≫ Wf.chainProj ic Xc ιc a)
    (hcup : unitLeft (supportUnit laws P) (R.openedObj laws []) ≫
        R.openedHom laws (ocup laws (base a)) (obimod_ocup laws _) =
      Wf.creal hπ Wf.letterWord_nil (Wf.letterWord_ic_pair ic hic _ _) (Wf.chainCup ic κ a))
    {Pr : R.LetterProjections base} (hPb : ∀ a, R.OBimod laws (Pr a))
    (hP : ∀ a, R.openedHom laws (Pr a) (hPb a) = Wf.realPhat hπ ic hic Xc ιc a) :
    chartUnit unitc ≫ chartU Wf hπ ic hic Xc ιc j =
      R.openedHom laws (ocomp laws (Pr a) (ocup laws (base a))) (obimod_ocomp (hPb a) (obimod_ocup laws _)) := by
  have hw0 : BimCat.adj (Wf.wireWord hπ []) =
      (R.openedUnitIso laws).inv ≫ BimCat.adj (BimCat.pullUnit (F := R.refFrobenius laws) (F' := Fo) (π := π) :
        BimCat.pullObj (F := R.refFrobenius laws) π (Wf.chainWord []) ⟶ BimCat.unitObj (R.refFrobenius laws)) := by
    change BimCat.adj (BimCat.pullUnit ≫ (R.openedUnitIso laws).hom) = _
    rw [BimCat.adj_comp_bim', adj_openedUnitIso_hom]
  have e1 : chartUnit unitc ≫ chartU Wf hπ ic hic Xc ιc j =
      Wf.creal hπ Wf.letterWord_nil (Wf.letterWord_ic_pair ic hic _ _) ((unitc : Wf.chainWord [] ⟶ Bc) ≫ j ≫ ιc a) := by
    have key : ∀ {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : BimCat (R.refFrobenius laws)} (a₁ : X₁ ⟶ X₂) (a₂ : X₂ ⟶ X₃)
        (c₁ : X₃ ⟶ X₄) (c₂ : X₄ ⟶ X₅) (c₃ : X₅ ⟶ X₆) (d : X₆ ⟶ X₇) (e : X₇ ⟶ X₈),
        ((a₁ ≫ a₂) ≫ (c₁ ≫ c₂ ≫ c₃) ≫ d) ≫ e = a₁ ≫ a₂ ≫ c₁ ≫ c₂ ≫ c₃ ≫ d ≫ e := by
      intros; simp only [Category.assoc]
    unfold chartUnit chartU liftWire creal ocastHom realize
    have h1 : eqToHom (congrArg (R.openedObj laws) (Wf.letterWord_nil).symm) = 𝟙 _ := eqToHom_refl _ _
    rw [h1, hw0, Category.id_comp]
    simp only [Category.assoc]
    exact (key _ _ (BimCat.pullHom unitc) (BimCat.pullHom j) (BimCat.pullHom (ιc a)) _ _).symm
  have hcutP : unitLeft (supportUnit laws P) (R.openedObj laws [base a, R.dual (base a)]) ≫
      R.openedHom laws (Pr a) (hPb a) = R.openedHom laws (Pr a) (hPb a) := by
    rw [hP a]
    exact Wf.unitLeft_creal hπ hpp _ _ _
  have e2 : Wf.creal hπ Wf.letterWord_nil (Wf.letterWord_ic_pair ic hic _ _)
        ((unitc : Wf.chainWord [] ⟶ Bc) ≫ j ≫ ιc a) =
      Wf.creal hπ Wf.letterWord_nil (Wf.letterWord_ic_pair ic hic _ _)
        (Wf.chainCup ic κ a ≫ Wf.chainProj ic Xc ιc a) :=
    congrArg (Wf.creal hπ Wf.letterWord_nil (Wf.letterWord_ic_pair ic hic _ _))
      (hunit : (unitc : Wf.chainWord [] ⟶ Bc) ≫ j ≫ ιc a = _)
  rw [e1, e2, ← Wf.creal_comp hπ _ (Wf.letterWord_ic_pair ic hic _ _) (Wf.letterWord_ic_pair ic hic _ _), ← hcup,
    openedHom_ocomp' (obimod_ocup laws _) (hPb a)]
  have hPa : Wf.creal hπ (Wf.letterWord_ic_pair ic hic _ _) (Wf.letterWord_ic_pair ic hic _ _)
      (Wf.chainProj ic Xc ιc a) = R.openedHom laws (Pr a) (hPb a) := (hP a).symm
  rw [hPa, Category.assoc, unitLeft_comp_cut _ _ _ hcutP]

include hpp in
/-- The product of the pulled block is carried by the chart to the product of the letter algebra, from the chain form
of the product and the reading of the product of the letter algebra. -/
theorem chart_mul_hom
    (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
      Wf.chainWord [ic (base a), ic (R.dual (base a))])
    (hmul : (j ⊗ₘ j) ≫ (ιc a ⊗ₘ ιc a) ≫
        (Wf.chainWordAppend [ic (base a), ic (R.dual (base a))] [ic (base a), ic (R.dual (base a))]).inv ≫ μc a =
      mulc ≫ j ≫ ιc a)
    (hmr : unitLeft (supportUnit laws P) (R.openedObj laws (R.jflat base [a, a])) ≫
        R.openedHom laws (letterMul laws a) (obimod_letterMul' laws a) =
      Wf.creal hπ (Wf.letterWord_jflat_two ic hic a a) (Wf.letterWord_jflat_one ic hic a) (μc a)) :
    (chartU Wf hπ ic hic Xc ιc j ⊗ₘ chartU Wf hπ ic hic Xc ιc j) ≫
        (R.openedTensorIso laws [base a, R.dual (base a)] [base a, R.dual (base a)]).hom ≫
        R.openedHom laws (physMul laws (base a)) (obimod_physMul laws (base a)) =
      chartMul hπ mulc ≫ chartU Wf hπ ic hic Xc ιc j := by
  have hw2 : Wf.wireWord hπ ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ≫
      unitLeft (supportUnit laws P) (R.openedObj laws
        (Wf.letterWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]))) =
      Wf.wireWord hπ ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) := by
    rw [← Wf.wireWord_range hπ hpp, ← Category.assoc, Wf.wireWord_isometry hπ, Category.id_comp]
  have h1 : BimCat.pullHom (F := R.refFrobenius laws) (π := π) (μc a) ≫
      Wf.wireWord hπ [ic (base a), ic (R.dual (base a))] =
      Wf.wireWord hπ ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ≫
        Wf.realize hπ (μc a) := by
    unfold realize
    rw [← Category.assoc, Wf.wireWord_isometry hπ, Category.id_comp]
  have hu : Wf.letterWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) =
      [base a, R.dual (base a), base a, R.dual (base a)] := Wf.letterWord_jflat_two ic hic a a
  have hv : Wf.letterWord [ic (base a), ic (R.dual (base a))] = [base a, R.dual (base a)] :=
    Wf.letterWord_ic_pair ic hic (base a) (R.dual (base a))
  have hmr' : unitLeft (supportUnit laws P) (R.openedObj laws [base a, R.dual (base a), base a, R.dual (base a)]) ≫
      R.openedHom laws (physMul laws (base a)) (obimod_physMul laws (base a)) = Wf.creal hπ hu hv (μc a) := by
    have e := openedHom_congr' (letterMul_eq_physMul (base := base) a) (obimod_letterMul' laws a)
      (obimod_physMul laws (base a))
    rw [e] at hmr
    exact hmr
  have h2 : Wf.realize hπ (μc a) ≫ eqToHom (congrArg (R.openedObj laws) hv) =
      eqToHom (congrArg (R.openedObj laws) hu) ≫ Wf.creal hπ hu hv (μc a) := by
    unfold creal ocastHom
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h4 : Wf.wireWord hπ ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ≫
      eqToHom (congrArg (R.openedObj laws) hu) ≫
      unitLeft (supportUnit laws P) (R.openedObj laws [base a, R.dual (base a), base a, R.dual (base a)]) =
      Wf.wireWord hπ ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ≫
      eqToHom (congrArg (R.openedObj laws) hu) := by
    rw [← unitLeft_natural, ← Category.assoc, hw2]
  have hread : BimCat.pullHom (F := R.refFrobenius laws) (π := π) (μc a) ≫
      Wf.wireWord hπ [ic (base a), ic (R.dual (base a))] ≫ eqToHom (congrArg (R.openedObj laws) hv) =
      Wf.wireWord hπ ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ≫
        eqToHom (congrArg (R.openedObj laws) hu) ≫
        R.openedHom laws (physMul laws (base a)) (obimod_physMul laws (base a)) := by
    calc BimCat.pullHom (F := R.refFrobenius laws) (π := π) (μc a) ≫
          Wf.wireWord hπ [ic (base a), ic (R.dual (base a))] ≫ eqToHom (congrArg (R.openedObj laws) hv)
        = (BimCat.pullHom (F := R.refFrobenius laws) (π := π) (μc a) ≫
          Wf.wireWord hπ [ic (base a), ic (R.dual (base a))]) ≫ eqToHom (congrArg (R.openedObj laws) hv) :=
          (Category.assoc _ _ _).symm
      _ = Wf.wireWord hπ ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ≫
          Wf.realize hπ (μc a) ≫ eqToHom (congrArg (R.openedObj laws) hv) := by rw [h1, Category.assoc]
      _ = Wf.wireWord hπ ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ≫
          eqToHom (congrArg (R.openedObj laws) hu) ≫ Wf.creal hπ hu hv (μc a) := by rw [h2]
      _ = _ := by rw [← hmr', reassoc_of% h4]
  have hcore : (Wf.wireWord hπ [ic (base a), ic (R.dual (base a))] ⊗ₘ
        Wf.wireWord hπ [ic (base a), ic (R.dual (base a))]) ≫
      (eqToHom (congrArg (R.openedObj laws) hv) ⊗ₘ eqToHom (congrArg (R.openedObj laws) hv)) ≫
      (R.openedTensorIso laws [base a, R.dual (base a)] [base a, R.dual (base a)]).hom ≫
      R.openedHom laws (physMul laws (base a)) (obimod_physMul laws (base a)) =
      (BimCat.pullTensor (F := R.refFrobenius laws) hπ (Wf.chainWord [ic (base a), ic (R.dual (base a))])
        (Wf.chainWord [ic (base a), ic (R.dual (base a))])).hom ≫
      BimCat.pullHom ((Wf.chainWordAppend [ic (base a), ic (R.dual (base a))]
        [ic (base a), ic (R.dual (base a))]).inv ≫ μc a) ≫
      Wf.wireWord hπ [ic (base a), ic (R.dual (base a))] ≫ eqToHom (congrArg (R.openedObj laws) hv) := by
    have hwa := Wf.wireWord_append hπ [ic (base a), ic (R.dual (base a))] [ic (base a), ic (R.dual (base a))]
    have hL := eqToHom_tensorHom_openedTensorIso laws hv hv
    rw [reassoc_of% hL, BimCat.pullHom_comp, Category.assoc, hread, reassoc_of% hwa]
    simp only [Iso.hom_inv_id_assoc, eqToHom_trans_assoc]
  have hnat : (BimCat.pullHom (F := R.refFrobenius laws) (π := π) (j ≫ ιc a) ⊗ₘ
        BimCat.pullHom (F := R.refFrobenius laws) (π := π) (j ≫ ιc a)) ≫
      (BimCat.pullTensor hπ (Wf.chainWord [ic (base a), ic (R.dual (base a))])
        (Wf.chainWord [ic (base a), ic (R.dual (base a))])).hom =
      (BimCat.pullTensor hπ Bc Bc).hom ≫ BimCat.pullHom ((j ≫ ιc a) ⊗ₘ (j ≫ ιc a)) := by
    have h := BimCat.pullTensor_natural (F := R.refFrobenius laws) (π := π) hπ (j ≫ ιc a) (j ≫ ιc a)
    rw [show BimCat.pullHom (F := R.refFrobenius laws) (π := π) ((j ≫ ιc a) ⊗ₘ (j ≫ ιc a)) =
      BimCat.pullHom (F := R.refFrobenius laws) (π := π) (BimCat.tensorHom (j ≫ ιc a) (j ≫ ιc a)) from rfl, h,
      Iso.hom_inv_id_assoc]
  have hm' : ((j ≫ ιc a) ⊗ₘ (j ≫ ιc a)) ≫
      (Wf.chainWordAppend [ic (base a), ic (R.dual (base a))] [ic (base a), ic (R.dual (base a))]).inv ≫ μc a =
      mulc ≫ j ≫ ιc a := by
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
    exact hmul
  calc (chartU Wf hπ ic hic Xc ιc j ⊗ₘ chartU Wf hπ ic hic Xc ιc j) ≫
        (R.openedTensorIso laws [base a, R.dual (base a)] [base a, R.dual (base a)]).hom ≫
        R.openedHom laws (physMul laws (base a)) (obimod_physMul laws (base a))
      = (BimCat.pullHom (F := R.refFrobenius laws) (π := π) (j ≫ ιc a) ⊗ₘ
          BimCat.pullHom (F := R.refFrobenius laws) (π := π) (j ≫ ιc a)) ≫
        ((Wf.wireWord hπ [ic (base a), ic (R.dual (base a))] ⊗ₘ
          Wf.wireWord hπ [ic (base a), ic (R.dual (base a))]) ≫
        (eqToHom (congrArg (R.openedObj laws) hv) ⊗ₘ
          eqToHom (congrArg (R.openedObj laws) hv)) ≫
        (R.openedTensorIso laws [base a, R.dual (base a)] [base a, R.dual (base a)]).hom ≫
        R.openedHom laws (physMul laws (base a)) (obimod_physMul laws (base a))) := by
        unfold chartU liftWire
        simp only [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, BimCat.pullHom_comp]
    _ = (BimCat.pullHom (F := R.refFrobenius laws) (π := π) (j ≫ ιc a) ⊗ₘ
          BimCat.pullHom (F := R.refFrobenius laws) (π := π) (j ≫ ιc a)) ≫
        (BimCat.pullTensor (F := R.refFrobenius laws) hπ (Wf.chainWord [ic (base a), ic (R.dual (base a))])
          (Wf.chainWord [ic (base a), ic (R.dual (base a))])).hom ≫
        BimCat.pullHom ((Wf.chainWordAppend [ic (base a), ic (R.dual (base a))]
          [ic (base a), ic (R.dual (base a))]).inv ≫ μc a) ≫
        Wf.wireWord hπ [ic (base a), ic (R.dual (base a))] ≫
        eqToHom (congrArg (R.openedObj laws) hv) := by
        rw [hcore]
    _ = (BimCat.pullTensor hπ Bc Bc).hom ≫
        BimCat.pullHom (((j ≫ ιc a) ⊗ₘ (j ≫ ιc a)) ≫
          (Wf.chainWordAppend [ic (base a), ic (R.dual (base a))] [ic (base a), ic (R.dual (base a))]).inv ≫
          μc a) ≫
        Wf.wireWord hπ [ic (base a), ic (R.dual (base a))] ≫
        eqToHom (congrArg (R.openedObj laws) hv) := by
        rw [reassoc_of% hnat]
        simp only [BimCat.pullHom_comp, Category.assoc]
    _ = chartMul hπ mulc ≫ chartU Wf hπ ic hic Xc ιc j := by
        rw [hm']
        unfold chartMul chartU liftWire
        simp only [BimCat.pullHom_comp, Category.assoc]

/-- The crossing of the pulled block, conjugated by the tensorator. -/
def chartCross (crossc : Bc ⊗ Bc ⟶ Bc ⊗ Bc) :
    BimCat.pullObj (F := R.refFrobenius laws) π Bc ⊗ BimCat.pullObj (F := R.refFrobenius laws) π Bc ⟶
      BimCat.pullObj (F := R.refFrobenius laws) π Bc ⊗ BimCat.pullObj (F := R.refFrobenius laws) π Bc :=
  (BimCat.pullTensor (F := R.refFrobenius laws) hπ Bc Bc).hom ≫ BimCat.pullHom crossc ≫
    (BimCat.pullTensor (F := R.refFrobenius laws) hπ Bc Bc).inv

include P in
/-- The separability equation of the pulled block, from the separability equation of the block. -/
theorem chart_sep (crossc : Bc ⊗ Bc ⟶ Bc ⊗ Bc) {c' : ℂ}
    (hsep : sepMorW BimCat.bimMonoidalDagger mulc unitc crossc = c' • (BimCat.adj unitc ≫ unitc)) :
    sepMorW BimCat.bimMonoidalDagger (chartMul hπ mulc) ((R.openedUnitIso laws).hom ≫ chartUnit (π := π) unitc)
        (chartCross hπ crossc) =
      c' • (BimCat.adj ((R.openedUnitIso laws).hom ≫ chartUnit (π := π) unitc) ≫
        (R.openedUnitIso laws).hom ≫ chartUnit (π := π) unitc) := by
  have hu : (R.openedUnitIso laws).hom ≫ chartUnit (π := π) unitc =
      BimCat.adj (BimCat.pullUnit (F := R.refFrobenius laws) (F' := Fo) (π := π)) ≫ BimCat.pullHom unitc :=
    Iso.hom_inv_id_assoc _ _
  rw [hu]
  unfold chartMul chartCross
  rw [pullHom_sepMorW hπ P mulc unitc crossc, hsep, BimCat.pullHom_smul, BimCat.pullHom_comp, BimCat.pullHom_adj,
    BimCat.adj_comp_bim', BimCat.adj_adj_host, Category.assoc, reassoc_of% (BimCat.pullUnit_isometry hπ P)]

include hpp hιc in
/-- **The algebra chart of the range of a realised projection, from a chart of the chain lift**
(Lemma 15.17): the pulled block with the pulled product and unit, charted by the pulled chart into the lift followed by
the wire of the lift; the support of the compression is the left action of `k`. -/
def chartOfChain
    (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
      Wf.chainWord [ic (base a), ic (R.dual (base a))])
    (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])
    {m : ℕ} {δ : ℝ} {δL : L.K} (hδ : L.complexEmbedding δL = (δ : ℂ))
    (hloop : BimCat.adj mulc ≫ mulc = (δ : ℂ) • 𝟙 Bc)
    {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hnorm : unitc ≫ BimCat.adj unitc =
      (δ : ℂ) • BimCat.centralUnit (π (R.refCentral laws k)) (map_central hπ (refCentral_comm hk)))
    (hisom : j ≫ BimCat.adj j = (m : ℂ) • 𝟙 Bc) (hrange : BimCat.adj j ≫ j = (m : ℂ) • 𝟙 (Xc a))
    (hmul : (j ⊗ₘ j) ≫ (ιc a ⊗ₘ ιc a) ≫
        (Wf.chainWordAppend [ic (base a), ic (R.dual (base a))] [ic (base a), ic (R.dual (base a))]).inv ≫ μc a =
      mulc ≫ j ≫ ιc a)
    (hunit : unitc ≫ j ≫ ιc a = Wf.chainCup ic κ a ≫ Wf.chainProj ic Xc ιc a)
    (hcup : unitLeft (supportUnit laws P) (R.openedObj laws []) ≫
        R.openedHom laws (ocup laws (base a)) (obimod_ocup laws _) =
      Wf.creal hπ Wf.letterWord_nil (Wf.letterWord_ic_pair ic hic _ _) (Wf.chainCup ic κ a))
    (hmr : unitLeft (supportUnit laws P) (R.openedObj laws (R.jflat base [a, a])) ≫
        R.openedHom laws (letterMul laws a) (obimod_letterMul' laws a) =
      Wf.creal hπ (Wf.letterWord_jflat_two ic hic a a) (Wf.letterWord_jflat_one ic hic a) (μc a))
    {Pr : R.LetterProjections base} (hPb : ∀ a, R.OBimod laws (Pr a))
    (hP : ∀ a, R.openedHom laws (Pr a) (hPb a) = Wf.realPhat hπ ic hic Xc ιc a)
    (hkp : P.p * R.refCentral laws k = R.refCentral laws k) :
    BlockChart laws (base a) (Pr a) (hPb a) k hk m δL where
  B := BimCat.pullObj (F := R.refFrobenius laws) π Bc
  mul := chartMul hπ mulc
  unit := chartUnit unitc
  u := chartU Wf hπ ic hic Xc ιc j
  loop := by rw [hδ]; exact chart_loop hπ mulc hloop
  norm := by rw [hδ]; exact chart_norm hπ unitc hk hnorm hkp
  isom := chart_isom Wf hπ ic hic Xc ιc hιc j hisom
  range := by rw [hP a]; exact chart_range Wf hπ ic hic Xc ιc j hrange
  mul_hom := chart_mul_hom Wf hπ hpp ic hic Xc ιc mulc j μc hmul hmr
  unit_hom := chart_unit_hom Wf hπ hpp ic hic Xc ιc unitc j κ hunit hcup hPb hP

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
