module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairFrobenius
public import SymPlGH.Evaluation.Odd.Detectors.EmbedPair
public import SymPlGH.Evaluation.Odd.Fine.FlatRangeClosures
public import SymPlGH.Decision.Spaces.Pair.CentralUnits
public import SymPlGH.Decision.Loops.Cut.Units
public import SymPlGH.Decision.Spaces.Pair.StrandDetector
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation

/-!
# Equal cut closures of the comparison code on two lift ranges (Section 14)

See Section 14.

* `RangeFrobenius.pull_closures_eq`: the closures of the cup of a pull-back along a map `V` with `V^* V = 1` are those
  of the algebra at `V^* g V`;
* `Envelope.embedRange_closures_entry`: the closures of the cup of a one-summand algebra are those of the algebra at
  the block (`Envelope.oneEntry`);
* `liftPairAmb_cutClosures`: **over words read in the bimodules, for an algebra `B` on two lift ranges with a
  standard flat unit, the two closures of a natural arrow on the cup of its ambient form have equal cuts by every
  self-adjoint idempotent natural endomorphism `o` of the unit that is minimal for the natural closed arrows and acts
  equally on both sides of the block** (the closures are natural, so their cuts are multiples of `o`, and the
  multiples agree by `Fine.wordsCutClosures_of_flatStandard` at the block, `unitEntry`);
* `liftPairAmb_closures_of_split`, `liftPairAmb_closures_of_unitSplit`: hence equal closures at every natural arrow,
  over projections summing to `1`, such as the simple units of `Tc`;
* `Fine.rangeFlatStandard_of_gram`: the standard flat unit from a scalar Gram `g` of the unit and the flat trace
  `g k` of the projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **The closures of the cup of a pull-back along a coisometry are those of the algebra at the conjugate.** -/
theorem pull_closures_eq {H K : C} (B : RangeFrobenius D H) (V : K ⟶ H)
    (h1 : B.e ≫ D.adjoint V ≫ V = B.e) (h2 : D.adjoint V ≫ V ≫ B.e = B.e) (hV : D.adjoint V ≫ V = 𝟙 H)
    (g : K ⟶ K) :
    ((B.pull V h1 h2).unit ≫ D.adjoint (B.pull V h1 h2).mul) ≫ (K ◁ g) ≫
        D.adjoint ((B.pull V h1 h2).unit ≫ D.adjoint (B.pull V h1 h2).mul) =
      (B.unit ≫ D.adjoint B.mul) ≫ (H ◁ (D.adjoint V ≫ g ≫ V)) ≫ D.adjoint (B.unit ≫ D.adjoint B.mul) ∧
    ((B.pull V h1 h2).unit ≫ D.adjoint (B.pull V h1 h2).mul) ≫ (g ▷ K) ≫
        D.adjoint ((B.pull V h1 h2).unit ≫ D.adjoint (B.pull V h1 h2).mul) =
      (B.unit ≫ D.adjoint B.mul) ≫ ((D.adjoint V ≫ g ≫ V) ▷ H) ≫ D.adjoint (B.unit ≫ D.adjoint B.mul) := by
  have hcup : (B.pull V h1 h2).unit ≫ D.adjoint (B.pull V h1 h2).mul =
      (B.unit ≫ D.adjoint B.mul) ≫ (D.adjoint V ⊗ₘ D.adjoint V) := by
    rw [pull_unit, pull_mul]
    simp only [D.adjoint_comp, DaggerKaroubi.adjoint_tensor D, D.adjoint_adjoint, Category.assoc]
    rw [reassoc_of% (B.unit_pullProj V h1)]
  have hcap : D.adjoint ((B.unit ≫ D.adjoint B.mul) ≫ (D.adjoint V ⊗ₘ D.adjoint V)) =
      (V ⊗ₘ V) ≫ D.adjoint (B.unit ≫ D.adjoint B.mul) := by
    rw [D.adjoint_comp, DaggerKaroubi.adjoint_tensor D, D.adjoint_adjoint]
  rw [hcup, hcap]
  constructor
  · rw [← id_tensorHom, ← id_tensorHom]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, hV]
  · rw [← tensorHom_id, ← tensorHom_id]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, hV]

end SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A range Frobenius algebra of bimodules whose unit has a scalar Gram `g` and whose projection has flat trace
`g` times the dimension of the reference has a standard flat unit** (Lemma 15.17: the norm and the trace of the
identity are scalar identities). -/
theorem rangeFlatStandard_of_gram {M : BimCat F} (B : RangeFrobenius (BimCat.bimMonoidalDagger (F := F)) M) {g : ℂ}
    (hg : B.unit ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint B.unit = g • 𝟙 _)
    (ht : (BimCat.mat B.e).trace = g * F.k) : RangeFlatStandard B := by
  unfold RangeFlatStandard
  rw [ht, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (BimCat.mat B.unit)ᴴ, ← BimCat.mat_adj,
    ← BimCat.mat_comp]
  change ((refOne F)ᴴ * (BimCat.mat (B.unit ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint B.unit) * refOne F)) () () = _
  rw [hg, BimCat.mat_smul, BimCat.mat_id, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply,
    refOne_normSq, tau_one_eq_card, smul_eq_mul]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Structure
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

local notation "E" => Mat_.embedding C

/-- `((E).obj X).ι` has exactly one element. -/
local instance uniqueEmbPC (X : C) : Unique ((E).obj X).ι := inferInstanceAs (Unique Unit)

/-- `(𝟙_ (Mat_ C)).ι` has exactly one element. -/
local instance uniqueUnitPC : Unique (𝟙_ (Mat_ C)).ι := inferInstanceAs (Unique Unit)

/-- `(X ⊗ Y).ι` has exactly one element. -/
local instance uniqueTensorPC (X Y : Mat_ C) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι := by
  change Unique (X.ι × Y.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

/-- The block of an endomorphism of a one-summand object. -/
def oneEntry {H : C} (h : (E).obj H ⟶ (E).obj H) : H ⟶ H := (h : Mat_.Hom ((E).obj H) ((E).obj H)) () ()

/-- **The closures of the cup of a one-summand algebra are those of the algebra at the block.** -/
theorem embedRange_closures_entry {H : C} (B : RangeFrobenius d H) (h : (E).obj H ⟶ (E).obj H)
    (i j : (𝟙_ (Mat_ C)).ι) :
    (((embedRange B).unit ≫ (monoidalDagger d).adjoint (embedRange B).mul) ≫ ((E).obj H ◁ h) ≫
        (monoidalDagger d).adjoint ((embedRange B).unit ≫ (monoidalDagger d).adjoint (embedRange B).mul) :
          Mat_.Hom _ _) i j =
      (B.unit ≫ d.adjoint B.mul) ≫ (H ◁ oneEntry h) ≫ d.adjoint (B.unit ≫ d.adjoint B.mul) ∧
    (((embedRange B).unit ≫ (monoidalDagger d).adjoint (embedRange B).mul) ≫ (h ▷ (E).obj H) ≫
        (monoidalDagger d).adjoint ((embedRange B).unit ≫ (monoidalDagger d).adjoint (embedRange B).mul) :
          Mat_.Hom _ _) i j =
      (B.unit ≫ d.adjoint B.mul) ≫ (oneEntry h ▷ H) ≫ d.adjoint (B.unit ≫ d.adjoint B.mul) := by
  simp only [(monoidalDagger d).adjoint_comp, (monoidalDagger d).adjoint_adjoint, d.adjoint_comp]
  constructor
  · simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerLeft_entry, id_entry, monoidalDagger_adjoint_apply]
    refine (?_ : _ = (B.unit ≫ d.adjoint B.mul) ≫ (𝟙 H ⊗ₘ oneEntry h) ≫ B.mul ≫ d.adjoint B.unit).trans ?_
    · simp only [Category.assoc]
      rfl
    · rw [MonoidalCategory.id_tensorHom, d.adjoint_adjoint]
  · simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerRight_entry, id_entry, monoidalDagger_adjoint_apply]
    refine (?_ : _ = (B.unit ≫ d.adjoint B.mul) ≫ (oneEntry h ⊗ₘ 𝟙 H) ≫ B.mul ≫ d.adjoint B.unit).trans ?_
    · simp only [Category.assoc]
      rfl
    · rw [MonoidalCategory.tensorHom_id, d.adjoint_adjoint]

end SymPlGH.Evaluation.Odd.Detectors.Envelope

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair
open scoped Classical

/-- `(𝟙_ (Mat_ C)).ι` has exactly one element. -/
local instance uniqueUnitCut {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] :
    Unique (𝟙_ (Mat_ C)).ι := inferInstanceAs (Unique Unit)

/-- The block of an endomorphism of the unit of the matrix envelope. -/
def unitEntry {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
    (o : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) : 𝟙_ C ⟶ 𝟙_ C :=
  (o : Mat_.Hom (𝟙_ (Mat_ C)) (𝟙_ (Mat_ C))) () ()

/-- The unit entry is multiplicative. -/
theorem unitEntry_comp {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
    (o z : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) : unitEntry (o ≫ z) = unitEntry o ≫ unitEntry z := by
  unfold unitEntry
  simp only [Mat_.comp_apply, Fintype.sum_unique]
  rfl

/-- The unit entry is homogeneous. -/
theorem unitEntry_smul {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    (c : ℂ) (o : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) : unitEntry (c • o) = c • unitEntry o := rfl

/-- A unit endomorphism of the envelope with zero unit entry is zero. -/
theorem unitEntry_eq_zero {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
    {o : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)} (h : unitEntry o = 0) : o = 0 := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  exact h

/-- `(X ⊗ Y).ι` has exactly one element. -/
local instance uniqueTensorCut {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] (X Y : Mat_ C)
    [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι := by
  change Unique (X.ι × Y.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

/-- `((Mat_.embedding C).obj X).ι` has exactly one element. -/
local instance uniqueEmbCut {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] (X : C) :
    Unique ((Mat_.embedding C).obj X).ι := inferInstanceAs (Unique Unit)

/-- The block of the left action of an endomorphism of the unit on a one-summand object. -/
theorem lact_entry {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (z : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) (A : C) :
    (lact z ((Mat_.embedding C).obj A) : Mat_.Hom ((Mat_.embedding C).obj A) ((Mat_.embedding C).obj A))
      default default = lact (unitEntry z) A := by
  unfold lact unitEntry
  simp only [Mat_.comp_apply, Fintype.sum_unique]
  rw [Envelope.leftUnitor_inv_entry, Envelope.whiskerRight_entry, Envelope.id_entry, Envelope.leftUnitor_hom_entry]
  exact congrArg (fun t => (λ_ A).inv ≫ t ≫ (λ_ A).hom) (MonoidalCategory.tensorHom_id (unitEntry z) A)

/-- The block of the right action of an endomorphism of the unit on a one-summand object. -/
theorem ract_entry {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (z : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) (A : C) :
    (ract z ((Mat_.embedding C).obj A) : Mat_.Hom ((Mat_.embedding C).obj A) ((Mat_.embedding C).obj A))
      default default = ract (unitEntry z) A := by
  unfold ract unitEntry
  simp only [Mat_.comp_apply, Fintype.sum_unique]
  rw [Envelope.rightUnitor_inv_entry, Envelope.whiskerLeft_entry, Envelope.id_entry, Envelope.rightUnitor_hom_entry]
  exact congrArg (fun t => (ρ_ A).inv ≫ t ≫ (ρ_ A).hom) (MonoidalCategory.id_tensorHom A (unitEntry z))

section CutClosures

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} {Pk : Type}
  {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ (ReadWords.Words read))
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

set_option hygiene false in
local notation "dW" => ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))

set_option hygiene false in
local notation "dA" => aAmbientDagger dW (lobj X)

open scoped Notation.XsL

variable {X} in
/-- **A natural endomorphism of the unit of the ambient acts equally on both sides of the block of two lift
ranges.** -/
theorem liftPairWord_unitCommutes {x₁ x₂ : Ξ} {z : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X))}
    (hz : ∀ y, (XsL y).Natural z) :
    lact (unitEntry z).hom (aread (lobj X) (liftPairWord X x₁ x₂)) =
      ract (unitEntry z).hom (aread (lobj X) (liftPairWord X x₁ x₂)) := by
  have hl : ∀ y : Ξ, lact (show 𝟙_ (ReadWords.Words read) ⟶ 𝟙_ (ReadWords.Words read) from (unitEntry z).hom)
      (aread (lobj X) (FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))) =
      ract (show 𝟙_ (ReadWords.Words read) ⟶ 𝟙_ (ReadWords.Words read) from (unitEntry z).hom)
        (aread (lobj X) (FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))) := by
    intro y
    have h : lact z ((Mat_.embedding (AWords (lobj X))).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))) =
        ract z ((Mat_.embedding (AWords (lobj X))).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))) :=
      lact_eq_ract z (fun T => (XsL y).pass T) (hz y) (XsL y).unit
    have h2 := congrArg (fun f : (Mat_.embedding (AWords (lobj X))).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))
        ⟶ (Mat_.embedding (AWords (lobj X))).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr y))) =>
      (f : Mat_.Hom ((Mat_.embedding (AWords (lobj X))).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr y))))
        ((Mat_.embedding (AWords (lobj X))).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr y))))) default default) h
    have h3 := (lact_entry z _).symm.trans (h2.trans (ract_entry z _))
    have h4 := congrArg InducedCategory.Hom.hom h3
    simp only [lact, ract, InducedCategory.comp_hom, AWords.leftUnitor_inv_hom, AWords.leftUnitor_hom_hom,
      AWords.rightUnitor_inv_hom, AWords.rightUnitor_hom_hom, AWords.whiskerLeft_hom, AWords.whiskerRight_hom] at h4
    exact h4
  change lact (show 𝟙_ (ReadWords.Words read) ⟶ 𝟙_ (ReadWords.Words read) from (unitEntry z).hom)
      (aread (lobj X) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
        aread (lobj X) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂)))) =
    ract (show 𝟙_ (ReadWords.Words read) ⟶ 𝟙_ (ReadWords.Words read) from (unitEntry z).hom)
      (aread (lobj X) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
        aread (lobj X) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))))
  rw [lact_tensor, hl x₁, ← whiskerLeft_lact, hl x₂, ← ract_tensor]

variable {X} in
/-- **Cut closures of the comparison code on two lift ranges agree** (Section 15): for an algebra
`B` on two lift ranges with a standard flat unit and a self-adjoint idempotent natural endomorphism `o` of the unit
of the ambient, minimal for the natural closed arrows, acting equally on both sides of the block, the two closures of
every natural `g` on the cup of the ambient algebra have equal cuts by `o`. -/
theorem liftPairAmb_cutClosures {x₁ x₂ : Ξ} {B : RangeFrobenius dW (aread (lobj X) (liftPairWord X x₁ x₂))}
    (Lw : LiftPairLaws X B) (hstd : Fine.RangeFlatStandard (Fine.wordsFlatRange B))
    {o : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X))} (hidem : o ≫ o = o) (hsa : (dA).adjoint o = o)
    (hV : lact (unitEntry o).hom (aread (lobj X) (liftPairWord X x₁ x₂)) =
      ract (unitEntry o).hom (aread (lobj X) (liftPairWord X x₁ x₂)))
    (hmin : ∀ z : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)), (∀ y, (XsL y).Natural z) →
      ∃ c : ℂ, o ≫ z ≫ o = c • o)
    (g : _ ⟶ _) (hg : ∀ y, (XsL y).Natural g) :
    o ≫ ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) ≫ (_ ◁ g) ≫
        (dA).adjoint ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) =
      o ≫ ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) ≫ (g ▷ _) ≫
        (dA).adjoint ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) := by
  have hw : ∀ y, (XsL y).Natural ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) := fun y =>
    DetectorPassage.natural_comp (liftPairAmb_unit_natural real ru hru fix hut law Lw y)
      (DetectorPassage.natural_adjoint (liftPairAmb_mul_natural real ru hru fix hut law Lw y))
  obtain ⟨c, hc⟩ := hmin _ fun y => DetectorPassage.natural_comp (hw y)
    (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerLeft _ (hg y))
      (DetectorPassage.natural_adjoint (hw y)))
  obtain ⟨c', hc'⟩ := hmin _ fun y => DetectorPassage.natural_comp (hw y)
    (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerRight (hg y) _)
      (DetectorPassage.natural_adjoint (hw y)))
  have hcut : ∀ z : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)), o ≫ z = o ≫ z ≫ o := fun z => by
    rw [unitEnd_comm z o, ← Category.assoc, hidem]
  have hc_l := (hcut _).trans hc
  have hcR := (hcut _).trans hc'
  by_cases ho : o = 0
  · subst ho
    rw [Limits.zero_comp, Limits.zero_comp]
  have hne : (unitEntry o).hom ≠ 0 := fun h0 => ho (unitEntry_eq_zero (InducedCategory.hom_ext h0))
  have p := RangeFrobenius.pull_closures_eq
    (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)) (liftPairCmp X x₁ x₂).hom
    (by rw [liftPairCmp_proj, Category.comp_id]) (by rw [reassoc_of% liftPairCmp_proj]) (liftPairCmp_proj X) g
  have q := Envelope.embedRange_closures_entry (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)
    ((Envelope.monoidalDagger (AWords.dagger dW (lobj X))).adjoint (liftPairCmp X x₁ x₂).hom ≫ g ≫
      (liftPairCmp X x₁ x₂).hom) () ()
  obtain ⟨gC, hgC⟩ : ∃ k, k = (Envelope.oneEntry ((Envelope.monoidalDagger (AWords.dagger dW (lobj X))).adjoint
    (liftPairCmp X x₁ x₂).hom ≫ g ≫ (liftPairCmp X x₁ x₂).hom)).hom := ⟨_, rfl⟩
  have a := congrArg (fun z : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)) => (unitEntry z).hom) p.1
  have b := congrArg InducedCategory.Hom.hom q.1
  have b' : (((RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B).unit ≫
      (AWords.dagger dW (lobj X)).adjoint (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B).mul) ≫
      (liftPairWord X x₁ x₂ ◁ Envelope.oneEntry ((Envelope.monoidalDagger (AWords.dagger dW (lobj X))).adjoint
        (liftPairCmp X x₁ x₂).hom ≫ g ≫ (liftPairCmp X x₁ x₂).hom)) ≫
      (AWords.dagger dW (lobj X)).adjoint ((RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B).unit ≫
        (AWords.dagger dW (lobj X)).adjoint (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B).mul)).hom =
      (B.unit ≫ (dW).adjoint B.mul) ≫ (aread (lobj X) (liftPairWord X x₁ x₂) ◁ gC) ≫
        (dW).adjoint (B.unit ≫ (dW).adjoint B.mul) := by
    subst hgC
    simp only [InducedCategory.comp_hom, AWords.whiskerLeft_hom, AWords.dagger_adjoint_hom]
    rfl
  have eL := a.trans (b.trans b')
  have eL' : (unitEntry (((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) ≫ (_ ◁ g) ≫
      (dA).adjoint ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul))).hom =
      (B.unit ≫ (dW).adjoint B.mul) ≫ (aread (lobj X) (liftPairWord X x₁ x₂) ◁ gC) ≫
        (dW).adjoint (B.unit ≫ (dW).adjoint B.mul) := eL
  have a2 := congrArg (fun z : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)) => (unitEntry z).hom) p.2
  have b2 := congrArg InducedCategory.Hom.hom q.2
  have b2' : (((RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B).unit ≫
      (AWords.dagger dW (lobj X)).adjoint (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B).mul) ≫
      (Envelope.oneEntry ((Envelope.monoidalDagger (AWords.dagger dW (lobj X))).adjoint
        (liftPairCmp X x₁ x₂).hom ≫ g ≫ (liftPairCmp X x₁ x₂).hom) ▷ liftPairWord X x₁ x₂) ≫
      (AWords.dagger dW (lobj X)).adjoint ((RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B).unit ≫
        (AWords.dagger dW (lobj X)).adjoint (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B).mul)).hom =
      (B.unit ≫ (dW).adjoint B.mul) ≫ (gC ▷ aread (lobj X) (liftPairWord X x₁ x₂)) ≫
        (dW).adjoint (B.unit ≫ (dW).adjoint B.mul) := by
    subst hgC
    simp only [InducedCategory.comp_hom, AWords.whiskerRight_hom, AWords.dagger_adjoint_hom]
    rfl
  have eR := a2.trans (b2.trans b2')
  have eR' : (unitEntry (((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) ≫ (g ▷ _) ≫
      (dA).adjoint ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul))).hom =
      (B.unit ≫ (dW).adjoint B.mul) ≫ (gC ▷ aread (lobj X) (liftPairWord X x₁ x₂)) ≫
        (dW).adjoint (B.unit ≫ (dW).adjoint B.mul) := eR
  have hL := congrArg (fun z : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)) => (unitEntry z).hom) hc_l
  have hR := congrArg (fun z : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)) => (unitEntry z).hom) hcR
  simp only [unitEntry_comp, unitEntry_smul, InducedCategory.comp_hom, AWords.smul_hom] at hL hR
  rw [eL'] at hL
  rw [eR'] at hR
  have hiC : (unitEntry o).hom ≫ (unitEntry o).hom = (unitEntry o).hom := by
    have a := congrArg (fun z : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)) => (unitEntry z).hom) hidem
    simp only [unitEntry_comp, InducedCategory.comp_hom] at a
    exact a
  have hsC : (dW).adjoint (unitEntry o).hom = (unitEntry o).hom :=
    congrArg (fun z : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)) => (unitEntry z).hom) hsa
  have key := Fine.wordsCutClosures_of_flatStandard B hstd hiC hsC hV gC hL hR
  have k2 := hL.symm.trans (key.trans hR)
  have hcc : c = c' := smul_left_injective ℂ hne k2
  rw [hc_l, hcR, hcc]

variable {X} in
/-- **Equal closures of the comparison code on two lift ranges at every natural arrow** (Lemma 15.17): from equal cut
closures on a family of projections of the unit summing to the identity. -/
theorem liftPairAmb_closures_of_split {x₁ x₂ : Ξ} {B : RangeFrobenius dW (aread (lobj X) (liftPairWord X x₁ x₂))}
    (Lw : LiftPairLaws X B) (hstd : Fine.RangeFlatStandard (Fine.wordsFlatRange B)) {m : ℕ}
    (os : Fin m → (𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)))) (hsum : ∑ i, os i = 𝟙 _)
    (hidem : ∀ i, os i ≫ os i = os i) (hsa : ∀ i, (dA).adjoint (os i) = os i)
    (hnat : ∀ i y, (XsL y).Natural (os i))
    (hmin : ∀ i, ∀ z : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)), (∀ y, (XsL y).Natural z) →
      ∃ c : ℂ, os i ≫ z ≫ os i = c • os i)
    (g : _ ⟶ _) (hg : ∀ y, (XsL y).Natural g) :
    ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) ≫ (_ ◁ g) ≫
        (dA).adjoint ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) =
      ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) ≫ (g ▷ _) ≫
        (dA).adjoint ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) := by
  rw [← Category.id_comp (((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) ≫ (_ ◁ g) ≫ _),
    ← Category.id_comp (((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) ≫ (g ▷ _) ≫ _), ← hsum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ =>
    liftPairAmb_cutClosures real ru hru fix hut law Lw hstd (hidem i) (hsa i)
      (liftPairWord_unitCommutes real ru hru fix hut law (hnat i)) (hmin i) g hg

set_option hygiene false in
local notation "GsL" => SymPlGH.Decision.Compile.Bal.chainGensOf (liftXs real ru X hru fix hut law) (liftChain X)

variable {X} in
/-- **Equal closures of the comparison code on two lift ranges at every natural arrow, from a splitting of the unit
of `Tc` into simple units** (Lemma 15.17 and Theorem 44.3). -/
theorem liftPairAmb_closures_of_unitSplit {x₁ x₂ : Ξ}
    {B : RangeFrobenius dW (aread (lobj X) (liftPairWord X x₁ x₂))} (Lw : LiftPairLaws X B)
    (hstd : Fine.RangeFlatStandard (Fine.wordsFlatRange B))
    (Us : SymPlGH.Decision.Loops.Cut.UnitSplit (tcDagger (XsL) (GsL)))
    (g : _ ⟶ _) (hg : ∀ y, (XsL y).Natural g) :
    ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) ≫ (_ ◁ g) ≫
        (dA).adjoint ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) =
      ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) ≫ (g ▷ _) ≫
        (dA).adjoint ((liftPairAmb X B).unit ≫ (dA).adjoint (liftPairAmb X B).mul) := by
  have hsum : ∑ i, (Us.o i).hom.hom = 𝟙 (𝟙_ (AAmbient (lobj X))) := by
    have e := congrArg (tcUnderlying (𝟙_ (NaturalComponent (XsL) (GsL))) (𝟙_ (NaturalComponent (XsL) (GsL))))
      Us.sum
    rw [map_sum] at e
    exact e
  exact liftPairAmb_closures_of_split real ru hru fix hut law Lw hstd (fun i => (Us.o i).hom.hom) hsum
    (fun i => congrArg (fun f : 𝟙_ (NaturalComponent (XsL) (GsL)) ⟶ 𝟙_ (NaturalComponent (XsL) (GsL)) => f.hom.hom)
      (Us.simple i).proj.idem)
    (fun i => congrArg (fun f : 𝟙_ (NaturalComponent (XsL) (GsL)) ⟶ 𝟙_ (NaturalComponent (XsL) (GsL)) => f.hom.hom)
      (Us.simple i).proj.sa)
    (fun i y => (Us.o i).hom.2 y)
    (fun i z hz => by
      obtain ⟨c, hc⟩ := (Us.simple i).minimal (ObjectProperty.homMk ⟨z, hz⟩)
      exact ⟨c, congrArg (fun f : 𝟙_ (NaturalComponent (XsL) (GsL)) ⟶ 𝟙_ (NaturalComponent (XsL) (GsL)) =>
        f.hom.hom) hc⟩)
    g hg

end CutClosures

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

section UnitGram

open SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}
variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  {X : ∀ x, TotalZeroLift (S (side x))}

/-- **The unit of an algebra on two lift ranges has a scalar Gram** when the two lift states have scalar Grams. -/
theorem LiftPairLaws.unit_gram {x₁ x₂ : Ξ} {B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂))}
    (Lw : LiftPairLaws X B) {c₁ c₂ : ℂ}
    (h₁ : lstate X (.inr (.inr x₁)) ≫ d.adjoint (lstate X (.inr (.inr x₁))) = c₁ • 𝟙 (𝟙_ C))
    (h₂ : lstate X (.inr (.inr x₂)) ≫ d.adjoint (lstate X (.inr (.inr x₂))) = c₂ • 𝟙 (𝟙_ C)) :
    B.unit ≫ d.adjoint B.unit = (Lw.b * starRingEnd ℂ Lw.b * (c₁ * c₂)) • 𝟙 (𝟙_ C) := by
  have hl : d.adjoint (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have key : ((λ_ (𝟙_ C)).inv ≫ (lstate X (.inr (.inr x₁)) ⊗ₘ lstate X (.inr (.inr x₂)))) ≫
      d.adjoint ((λ_ (𝟙_ C)).inv ≫ (lstate X (.inr (.inr x₁)) ⊗ₘ lstate X (.inr (.inr x₂)))) =
      (c₁ * c₂) • 𝟙 (𝟙_ C) := by
    rw [d.adjoint_comp, DaggerKaroubi.adjoint_tensor d, hl]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, h₁, h₂, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id]
  have key' : Lw.u₀ ≫ d.adjoint Lw.u₀ = (c₁ * c₂) • 𝟙 (𝟙_ C) := by
    rw [Lw.hstate]
    exact key
  rw [Lw.hunit, map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, key', smul_smul]

end UnitGram

end SymPlGH.Evaluation.Odd.Detectors.Alpha
