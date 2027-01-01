module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZReadA
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreResolutions
public import SymPlGH.Evaluation.Symmetric.NeutralPin

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tags of the strand: the components of its controlled projector at the refined tags

See Section 12.

Three pairwise commuting complete families of orthogonal idempotents multiply to a complete family of orthogonal
idempotents indexed by the triples (`comp_triple`, `sum_comp_triple`). For the strand, the grade factors `P_g` (a
complete family of orthogonal self-adjoint idempotents graded by the product), the left multiplications `L_i` and the
right multiplications `R_j` by the block states of the neutral part (`StateCentreResolutions`) commute: the left and the
right multiplications by neutral states preserve the grades, and the block units are central in the neutral part. So
the tags `P_g L_i R_j` of the strand (`tagA`) are a complete family of orthogonal self-adjoint idempotents
(`tagA_comp`, `tagA_sum`, `tagA_adjoint`) commuting with the left and the right multiplications by the neutral states
(`tagA_comm_lmulA`, `tagA_comm_rmulA`).

The controlled projector of the strand normalized by `c s̄² D` pins at the product point of a refined tag to that tag
moved into the range of the strand (`recordZReadA_pinned_tagA`). So its pins are a complete family of orthogonal
self-adjoint idempotents commuting with the multiplications by the neutral states (`recordZReadA_pinned_*`), and its
components at the opened points of the record code letter, the fibres of the pins, are idempotent, orthogonal,
self-adjoint and sum to one (`recordZReadA_codeComp_*`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix

universe u v

/-! ## Products of three commuting resolutions -/

section Triple

variable {C : Type*} [Category C] [Preadditive C] {X : C} {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  [DecidableEq ι₃] (e : ι₁ → (X ⟶ X)) (f : ι₂ → (X ⟶ X)) (g : ι₃ → (X ⟶ X))

/-- **Products of three pairwise commuting families of orthogonal idempotents are orthogonal idempotents.** -/
theorem comp_triple (he : ∀ a b, e a ≫ e b = if a = b then e a else 0)
    (hf : ∀ a b, f a ≫ f b = if a = b then f a else 0) (hg : ∀ a b, g a ≫ g b = if a = b then g a else 0)
    (hef : ∀ a b, e a ≫ f b = f b ≫ e a) (heg : ∀ a b, e a ≫ g b = g b ≫ e a) (hfg : ∀ a b, f a ≫ g b = g b ≫ f a)
    (a a' : ι₁) (b b' : ι₂) (c c' : ι₃) :
    (e a ≫ f b ≫ g c) ≫ (e a' ≫ f b' ≫ g c') =
      if (a, b, c) = (a', b', c') then e a ≫ f b ≫ g c else 0 := by
  simp only [Category.assoc]
  rw [← reassoc_of% (heg a' c), ← reassoc_of% (hef a' b), ← reassoc_of% (hfg b' c), reassoc_of% (he a a'),
    reassoc_of% (hf b b'), hg c c']
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [ha, hb, hc]

/-- **Products of three resolutions of the identity resolve the identity.** -/
theorem sum_comp_triple [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] (he : ∑ a, e a = 𝟙 X) (hf : ∑ b, f b = 𝟙 X)
    (hg : ∑ c, g c = 𝟙 X) : ∑ a, ∑ b, ∑ c, e a ≫ f b ≫ g c = 𝟙 X := by
  simp only [← Preadditive.comp_sum, hg, hf, he, Category.comp_id]

end Triple

/-! ## The tags of the strand -/

section Tags

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "κAA" => (Word.tensor (Word.letter (none : PLetter L.period))
  (Word.tensor (Word.letter (some CompiledLetter.even : PLetter L.period))
    (Word.letter (some CompiledLetter.even : PLetter L.period))))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  (Z : ZChart P words) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words)) {D : ℕ}
  (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D)
  {k : ℕ} (u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) (cg : ℂ)

/-- **The tag of the strand at a refined tag** `(g, (i, j))`: the grade factor of `g`, then the left multiplication by
the block state of `i` and the right multiplication by the block state of `j`. -/
def tagA (w : Fin (D * (Zb.r * Zb.r))) : R.w αA ⟶ R.w αA :=
  (cg • statePinA P words R O (finProdFinEquiv.symm w).1) ≫
    lmulA P words R (centreBlockState u laws hn Zb (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1) ≫
      rmulA P words R (centreBlockState u laws hn Zb (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2)

/-- The three coordinates of a refined tag determine it. -/
theorem triple_idx_eq {D r : ℕ} (w w' : Fin (D * (r * r))) :
    ((finProdFinEquiv.symm w).1, (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2) =
      ((finProdFinEquiv.symm w').1, (finProdFinEquiv.symm (finProdFinEquiv.symm w').2).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm w').2).2) ↔ w = w' := by
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    apply finProdFinEquiv.symm.injective
    refine Prod.ext h1 ?_
    apply finProdFinEquiv.symm.injective
    exact Prod.ext h2 h3
  · rintro rfl
    rfl

variable {R O u cg}
variable (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab}
  (HF : GradeFactorsA P words R (fun t => cg • statePinA P words R O t))
  {shift : Fin D → Lab → Lab} (HG : GradeTagsA P words R Pl (fun t => cg • statePinA P words R O t) shift)
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA P words R O t₀) (mulReadA P words R))
  (hNunit : unitReadA P words R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA P words R)

include horth hgm hl in
/-- **The neutral part is the trivial-grade pin when the projection onto the points is the scaled pin** (no fermion):
the points, the states and the product of the neutral part from `pointsProj u = c_g P_{t₀}` and the graded product. -/
theorem neutralPin_of_eq (hpin : pointsProj (DaggerKaroubi.monoidalDagger d) u = cg • statePinA P words R O t₀) :
    NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA P words R O t₀) (mulReadA P words R) := by
  refine NeutralPin.of_eq horth hpin ?_
  have h := hgm t₀ t₀
  rw [hl t₀] at h
  exact h

include hgm hl hP0 in
/-- The neutral part is closed under the read product. -/
theorem neutral_mul_closed :
    (pointsProj (DaggerKaroubi.monoidalDagger d) u ⊗ₘ pointsProj (DaggerKaroubi.monoidalDagger d) u) ≫
        mulReadA P words R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u =
      (pointsProj (DaggerKaroubi.monoidalDagger d) u ⊗ₘ pointsProj (DaggerKaroubi.monoidalDagger d) u) ≫
        mulReadA P words R := by
  exact hP0.mul

include horth HF hgm hl hr hP0 in
/-- **The multiplications by the points of the neutral part commute with the grade factors.** -/
theorem neutral_comm_grade_ofF (x : Fin k → ℂ) (t : Fin D) :
    (cg • statePinA P words R O t) ≫ lmulA P words R (coordPt u x) =
        lmulA P words R (coordPt u x) ≫ (cg • statePinA P words R O t) ∧
      (cg • statePinA P words R O t) ≫ rmulA P words R (coordPt u x) =
        rmulA P words R (coordPt u x) ≫ (cg • statePinA P words R O t) := by
  exact GradeFactorsA.comm_neutral P words R HF hgm hl hr (hP0.coordPt x) t

include horth HF hgm hl hr hP0 in
/-- The multiplications by the points of the neutral part commute with the projection onto it. -/
theorem neutral_comm_proj_ofF (x : Fin k → ℂ) :
    pointsProj (DaggerKaroubi.monoidalDagger d) u ≫ lmulA P words R (coordPt u x) =
        lmulA P words R (coordPt u x) ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u ∧
      pointsProj (DaggerKaroubi.monoidalDagger d) u ≫ rmulA P words R (coordPt u x) =
        rmulA P words R (coordPt u x) ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u := by
  have h := neutral_comm_grade_ofF horth HF hgm hl hr hP0 x t₀
  exact ⟨hP0.comm (HF.adj t₀) h.1, hP0.comm (HF.adj t₀) h.2⟩

include horth hmul hgm hl hP0 in
/-- **Multiplications by the block states commute with multiplications by the points of the neutral part** on the
same side: the block units are central. -/
theorem centreBlockState_comm (hsN : sN ≠ 0) (l : Fin Zb.r) (x : Fin k → ℂ) :
    lmulA P words R (centreBlockState u laws hn Zb l) ≫ lmulA P words R (coordPt u x) =
        lmulA P words R (coordPt u x) ≫ lmulA P words R (centreBlockState u laws hn Zb l) ∧
      rmulA P words R (centreBlockState u laws hn Zb l) ≫ rmulA P words R (coordPt u x) =
        rmulA P words R (coordPt u x) ≫ rmulA P words R (centreBlockState u laws hn Zb l) := by
  have hN := neutral_mul_closed hgm hl hP0
  have hc : prodStates P words R (coordPt u x) (centreBlockState u laws hn Zb l) =
      prodStates P words R (centreBlockState u laws hn Zb l) (coordPt u x) := by
    unfold centreBlockState
    rw [prodStates_coordPt horth hmul hN, prodStates_coordPt horth hmul hN, vecTensor_smul_left,
      vecTensor_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, centreBlockCoord_central laws hn Zb hsN l x]
  refine ⟨?_, ?_⟩
  · rw [lmulA_comp, lmulA_comp, hc]
  · rw [rmulA_comp, rmulA_comp, hc]

include horth HF hgm hl hr hP0 in
/-- The multiplications by the block states commute with the grade factors. -/
theorem centreBlockState_comm_grade_ofF (l : Fin Zb.r) (t : Fin D) :
    (cg • statePinA P words R O t) ≫ lmulA P words R (centreBlockState u laws hn Zb l) =
        lmulA P words R (centreBlockState u laws hn Zb l) ≫ (cg • statePinA P words R O t) ∧
      (cg • statePinA P words R O t) ≫ rmulA P words R (centreBlockState u laws hn Zb l) =
        rmulA P words R (centreBlockState u laws hn Zb l) ≫ (cg • statePinA P words R O t) :=
  neutral_comm_grade_ofF horth HF hgm hl hr hP0 (sN • centreBlockCoord laws hn Zb l) t

include horth hmul HF hgm hl hr hP0 in
/-- **The tags of the strand are orthogonal idempotents.** -/
theorem tagA_comp_ofF (w w' : Fin (D * (Zb.r * Zb.r))) :
    tagA R O u laws hn Zb cg w ≫ tagA R O u laws hn Zb cg w' = if w = w' then tagA R O u laws hn Zb cg w else 0 := by
  have hN := neutral_mul_closed hgm hl hP0
  have he : ∀ a b, (cg • statePinA P words R O a) ≫ (cg • statePinA P words R O b) =
      if a = b then cg • statePinA P words R O a else 0 := fun a b => by
    split_ifs with h
    · subst h; exact HF.idem a
    · exact HF.orth a b h
  have hef : ∀ a b, (cg • statePinA P words R O a) ≫ lmulA P words R (centreBlockState u laws hn Zb b) =
      lmulA P words R (centreBlockState u laws hn Zb b) ≫ (cg • statePinA P words R O a) :=
    fun a b => (centreBlockState_comm_grade_ofF laws hn Zb horth HF hgm hl hr hP0 b a).1
  have heg : ∀ a b, (cg • statePinA P words R O a) ≫ rmulA P words R (centreBlockState u laws hn Zb b) =
      rmulA P words R (centreBlockState u laws hn Zb b) ≫ (cg • statePinA P words R O a) :=
    fun a b => (centreBlockState_comm_grade_ofF laws hn Zb horth HF hgm hl hr hP0 b a).2
  have h := comp_triple (fun a => cg • statePinA P words R O a)
    (fun b => lmulA P words R (centreBlockState u laws hn Zb b))
    (fun c => rmulA P words R (centreBlockState u laws hn Zb c)) he (lmulA_blockState_comp horth hmul hN laws hn Zb)
    (rmulA_blockState_comp horth hmul hN laws hn Zb) hef heg
    (fun a b => lmulA_comm_rmulA P words R _ _)
    (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w').1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm w').2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2
    (finProdFinEquiv.symm (finProdFinEquiv.symm w').2).2
  unfold tagA
  exact h.trans (if_congr (triple_idx_eq w w') rfl rfl)

include horth hmul HG hgm hl hr hP0 in
/-- The same with grade factors carrying label supports. -/
theorem tagA_comp (w w' : Fin (D * (Zb.r * Zb.r))) :
    tagA R O u laws hn Zb cg w ≫ tagA R O u laws hn Zb cg w' = if w = w' then tagA R O u laws hn Zb cg w else 0 :=
  tagA_comp_ofF (HF := HG.factors) (w := w) (w' := w') (horth := horth) (hmul := hmul) (hgm := hgm) (hl := hl)
      (hr := hr) (hP0 := hP0) (O := O) (R := R) (Zb := Zb) (cg := cg) (hn := hn) (laws := laws) (u := u)

include horth hunit hNunit HF in
/-- **The tags of the strand resolve the identity.** -/
theorem tagA_sum_ofF (hsN : sN ≠ 0) : ∑ w, tagA R O u laws hn Zb cg w = 𝟙 _ := by
  have h := sum_comp_triple (fun a => cg • statePinA P words R O a)
    (fun b => lmulA P words R (centreBlockState u laws hn Zb b))
    (fun c => rmulA P words R (centreBlockState u laws hn Zb c)) HF.total
    (sum_lmulA_blockState horth hunit hNunit laws hn Zb hsN) (sum_rmulA_blockState horth hunit hNunit laws hn Zb hsN)
  rw [← h]
  unfold tagA
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun w : Fin (D * (Zb.r * Zb.r)) => (cg • statePinA P words R O (finProdFinEquiv.symm w).1) ≫
      lmulA P words R (centreBlockState u laws hn Zb (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1) ≫
        rmulA P words R (centreBlockState u laws hn Zb (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun j : Fin (Zb.r * Zb.r) => (cg • statePinA P words R O a) ≫
      lmulA P words R (centreBlockState u laws hn Zb (finProdFinEquiv.symm j).1) ≫
        rmulA P words R (centreBlockState u laws hn Zb (finProdFinEquiv.symm j).2))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]

include horth hunit hNunit HG in
/-- The same with grade factors carrying label supports. -/
theorem tagA_sum (hsN : sN ≠ 0) : ∑ w, tagA R O u laws hn Zb cg w = 𝟙 _ :=
  tagA_sum_ofF (HF := HG.factors) (hsN := hsN) (horth := horth) (hunit := hunit) (hNunit := hNunit) (O := O) (R := R)
      (Zb := Zb) (cg := cg) (hn := hn) (laws := laws) (u := u)

include horth hmul hunit HF hgm hl hr hP0 hNunit in
/-- **The tags of the strand are self-adjoint.** -/
theorem tagA_adjoint_ofF (hsN : sN ≠ 0) (w : Fin (D * (Zb.r * Zb.r))) :
    (DaggerKaroubi.monoidalDagger d).adjoint (tagA R O u laws hn Zb cg w) = tagA R O u laws hn Zb cg w := by
  have hN := neutral_mul_closed hgm hl hP0
  have hcomm := neutral_comm_proj_ofF horth HF hgm hl hr hP0
  have hadj : ∀ t, (DaggerKaroubi.monoidalDagger d).adjoint (cg • statePinA P words R O t) =
      cg • statePinA P words R O t := HF.adj
  unfold tagA
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp, hadj,
    lmulA_blockState_adjoint horth hmul hunit hN hNunit laws hn Zb hcomm hsN,
    rmulA_blockState_adjoint horth hmul hunit hN hNunit laws hn Zb hcomm hsN, Category.assoc,
    ← (centreBlockState_comm_grade_ofF laws hn Zb horth HF hgm hl hr hP0 _ _).1,
    ← reassoc_of% (centreBlockState_comm_grade_ofF laws hn Zb horth HF hgm hl hr hP0 _ _).2, lmulA_comm_rmulA]

include horth hmul hunit HG hgm hl hr hP0 hNunit in
/-- The same with grade factors carrying label supports. -/
theorem tagA_adjoint (hsN : sN ≠ 0) (w : Fin (D * (Zb.r * Zb.r))) :
    (DaggerKaroubi.monoidalDagger d).adjoint (tagA R O u laws hn Zb cg w) = tagA R O u laws hn Zb cg w :=
  tagA_adjoint_ofF (HF := HG.factors) (hsN := hsN) (w := w) (horth := horth) (hmul := hmul) (hunit := hunit)
      (hgm := hgm) (hl := hl) (hr := hr) (hP0 := hP0) (hNunit := hNunit) (O := O) (R := R) (Zb := Zb) (cg := cg)
      (hn := hn) (laws := laws) (u := u)

include horth hmul HF hgm hl hr hP0 in
/-- **The tags of the strand commute with the left multiplications by the points of the neutral part.** -/
theorem tagA_comm_lmulA_ofF (hsN : sN ≠ 0) (w : Fin (D * (Zb.r * Zb.r))) (x : Fin k → ℂ) :
    tagA R O u laws hn Zb cg w ≫ lmulA P words R (coordPt u x) =
      lmulA P words R (coordPt u x) ≫ tagA R O u laws hn Zb cg w := by
  unfold tagA
  simp only [Category.assoc]
  rw [← lmulA_comm_rmulA, reassoc_of% (centreBlockState_comm laws hn Zb horth hmul hgm hl hP0 hsN _ x).1,
    reassoc_of% (neutral_comm_grade_ofF horth HF hgm hl hr hP0 x _).1]

include horth hmul HF hgm hl hr hP0 in
/-- **The tags of the strand commute with the right multiplications by the points of the neutral part.** -/
theorem tagA_comm_rmulA_ofF (hsN : sN ≠ 0) (w : Fin (D * (Zb.r * Zb.r))) (x : Fin k → ℂ) :
    tagA R O u laws hn Zb cg w ≫ rmulA P words R (coordPt u x) =
      rmulA P words R (coordPt u x) ≫ tagA R O u laws hn Zb cg w := by
  unfold tagA
  simp only [Category.assoc]
  rw [(centreBlockState_comm laws hn Zb horth hmul hgm hl hP0 hsN _ x).2, reassoc_of% (lmulA_comm_rmulA P words R _ _),
    reassoc_of% (neutral_comm_grade_ofF horth HF hgm hl hr hP0 x _).2]

/-! ### The tags in the ranges of the record -/

variable (R) in
/-- The inclusion of the range of the strand into the strand. -/
def rangeInclA : (recordZReading Z R).w αA ⟶ R.w αA :=
  R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) αA

variable (R) in
/-- The projection of the strand onto its range. -/
def rangeOutA : R.w αA ⟶ (recordZReading Z R).w αA :=
  R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) αA

/-- The range inclusion of the strand followed by the range outclusion is the identity. -/
theorem rangeInclA_outA : rangeInclA Z R ≫ rangeOutA Z R = 𝟙 _ :=
  R.rangeIncl_out (stateZRealization P words Z) (stateZRealization_expands Z) αA

/-- The range of the strand is the whole strand: the projection followed by the inclusion is the identity. -/
theorem rangeOutA_inclA : rangeOutA Z R ≫ rangeInclA Z R = 𝟙 _ :=
  (R.rangeOut_incl (stateZRealization P words Z) (stateZRealization_expands Z) αA).trans
    (projL_eq Z R CompiledLetter.even)

/-- The adjoint of the range outclusion of the strand is the range inclusion. -/
theorem adjoint_rangeOutA : (DaggerKaroubi.monoidalDagger d).adjoint (rangeOutA Z R) = rangeInclA Z R :=
  R.adjoint_rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) αA

variable (R) in
/-- **An endomorphism of the strand moved into the range of the strand** in the reading of the record. -/
def rangeConjA (f : R.w αA ⟶ R.w αA) : (recordZReading Z R).w αA ⟶ (recordZReading Z R).w αA :=
  rangeInclA Z R ≫ f ≫ rangeOutA Z R

/-- Conjugation to the range of the strand preserves composition. -/
theorem rangeConjA_comp (f g : R.w αA ⟶ R.w αA) :
    rangeConjA Z R f ≫ rangeConjA Z R g = rangeConjA Z R (f ≫ g) := by
  unfold rangeConjA
  simp only [Category.assoc]
  rw [reassoc_of% (rangeOutA_inclA Z (R := R))]

/-- Conjugation to the range of the strand preserves finite sums. -/
theorem rangeConjA_sum {ι' : Type*} (s : Finset ι') (f : ι' → (R.w αA ⟶ R.w αA)) :
    ∑ i ∈ s, rangeConjA Z R (f i) = rangeConjA Z R (∑ i ∈ s, f i) := by
  unfold rangeConjA
  rw [Preadditive.sum_comp, Preadditive.comp_sum]

/-- Conjugation to the range of the strand sends the identity to the identity. -/
theorem rangeConjA_id : rangeConjA Z R (𝟙 _) = 𝟙 _ := by
  unfold rangeConjA
  rw [Category.id_comp, rangeInclA_outA]

/-- **The block states are the normalized block points scaled by `s √D`.** -/
theorem centreBlockState_eq_smul_centrePt {Dk : ℕ} (hD : Dk ≠ 0) (i : Fin Zb.r) :
    centreBlockState u laws hn Zb i = (sN * ((Real.sqrt Dk : ℝ) : ℂ)) • centrePt u (Zb.z i) Dk := by
  have hs : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  calc centreBlockState u laws hn Zb i = coordPt u (sN • centreBlockCoord laws hn Zb i) := rfl
    _ = coordPt u ((sN * ((Real.sqrt Dk : ℝ) : ℂ)) •
          ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • centreBlockCoord laws hn Zb i)) := by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hs, mul_one]
    _ = (sN * ((Real.sqrt Dk : ℝ) : ℂ)) • coordPt u ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • centreBlockCoord laws hn Zb i) :=
        map_smul _ _ _
    _ = _ := rfl

variable {Dk : ℕ}
  (zr : ∀ i, centrePt u (Zb.z i) Dk ≫ R.G Z.proj = centrePt u (Zb.z i) Dk)
  (zo : ∀ i j, centrePt u (Zb.z j) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) =
    if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) ≫ centrePt u (Zb.z i) Dk = R.G Z.proj)
  (hpassZ : ∀ j, R.PointPasses (centrePt u (Zb.z j) Dk)
    (R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even))))

/-- **The normalization of the controlled projector of the strand**: `c (s̄ √D)²`. -/
abbrev readANorm (c s : ℂ) (n : ℕ) : ℂ := c * star (s * ((Real.sqrt n : ℝ) : ℂ)) * star (s * ((Real.sqrt n : ℝ) : ℂ))

variable (O) in
/-- **The points of the record code letter at the normalized block points.** -/
abbrev recordZPointsA :
    OpenedPoints (DaggerKaroubi.monoidalDagger d) ((recordZReading Z R).w κ) (D * (Zb.r * Zb.r)) :=
  recordZPoints Z R (productPoints R O fun i => centrePt u (Zb.z i) Dk)
    (productPoints_projK Z R O _ zr) (productPoints_orth R O _ zo) (productPoints_sumK Z R O _ zs)

include horth hmul hunit HF hgm hl hr hP0 hNunit hpassZ in
/-- **The controlled projector of the strand, normalized by `c (s̄ √D)²`, pins at the point of a refined tag to the
tag.** -/
theorem recordZReadA_pinned_tagA_ofF (hsN : sN ≠ 0) (hD : Dk ≠ 0) (w : Fin (D * (Zb.r * Zb.r))) :
    (recordZReading Z R).pinned (recordZPointsA Z O laws hn Zb zr zo zs)
        (recordZReadAH P words Z (readANorm cg sN Dk)) w =
      rangeConjA Z R (tagA R O u laws hn Zb cg w) := by
  have hN := neutral_mul_closed hgm hl hP0
  have hcomm := neutral_comm_proj_ofF horth HF hgm hl hr hP0
  have hL : ∀ i, lmulA P words R (centreBlockState u laws hn Zb i) = star (sN * ((Real.sqrt Dk : ℝ) : ℂ)) •
      (DaggerKaroubi.monoidalDagger d).adjoint (lmulA P words R (centrePt u (Zb.z i) Dk)) := fun i => by
    rw [← lmulA_blockState_adjoint horth hmul hunit hN hNunit laws hn Zb hcomm hsN i,
      centreBlockState_eq_smul_centrePt laws hn Zb hD i, lmulA_smul, adjoint_smul_eq, starRingEnd_apply]
  have hR : ∀ j, rmulA P words R (centreBlockState u laws hn Zb j) = star (sN * ((Real.sqrt Dk : ℝ) : ℂ)) •
      (DaggerKaroubi.monoidalDagger d).adjoint (rmulA P words R (centrePt u (Zb.z j) Dk)) := fun j => by
    rw [← rmulA_blockState_adjoint horth hmul hunit hN hNunit laws hn Zb hcomm hsN j,
      centreBlockState_eq_smul_centrePt laws hn Zb hD j, rmulA_smul, adjoint_smul_eq, starRingEnd_apply]
  have hmid : readANorm cg sN Dk • (statePinA P words R O (finProdFinEquiv.symm w).1 ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (lmulA P words R (centrePt u (Zb.z (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1) Dk)) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (rmulA P words R (centrePt u (Zb.z (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2) Dk))) =
      tagA R O u laws hn Zb cg w := by
    unfold tagA readANorm
    rw [hL, hR]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    ring
  exact (recordZReadA_pinned Z R O _ _ zr zo zs hpassZ w).trans (congrArg (fun X => _ ≫ X ≫ _) hmid)

include horth hmul hunit HF hgm hl hr hP0 hNunit hpassZ in
/-- **The pins of the controlled projector of the strand resolve the identity.** -/
theorem recordZReadA_pinned_sum_ofF (hsN : sN ≠ 0) (hD : Dk ≠ 0) :
    ∑ w, (recordZReading Z R).pinned (recordZPointsA Z O laws hn Zb zr zo zs)
        (recordZReadAH P words Z (readANorm cg sN Dk)) w = 𝟙 _ := by
  simp only [recordZReadA_pinned_tagA_ofF Z laws hn Zb horth hmul hunit HF hgm hl hr hP0 hNunit zr zo zs hpassZ hsN hD]
  rw [rangeConjA_sum, tagA_sum_ofF laws hn Zb horth hunit HF hNunit hsN, rangeConjA_id]

/-! ### The components at the opened points -/

variable {line neutral evenSort : PLetter L.period → Prop}
  {reader : ∀ W : Word (PLetter L.period), Set (Mat (recordZPalette P words Z).dim W W)}
  (PP : PlainPalette ((recordZReading Z R).regularFibre Pl) line neutral evenSort reader)

include horth hmul hunit HF hgm hl hr hP0 hNunit hpassZ in
/-- **The components of the controlled projector of the strand at the opened points sum to one.** -/
theorem recordZReadA_codeComp_sum_ofF (hsN : sN ≠ 0) (hD : Dk ≠ 0) (a b : Lab) :
    ∑ w, codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsA Z O laws hn Zb zr zo zs) PP)
        (recordZReadAH P words Z (readANorm cg sN Dk)) a b w = 1 :=
  GeneratedReading.codeCompOf_openedCodeFibre_sum Pl (recordZReading Z R) _ PP _
    (recordZReadA_pinned_sum_ofF Z laws hn Zb horth hmul hunit HF hgm hl hr hP0 hNunit zr zo zs hpassZ hsN hD) a b

end Tags

end SymPlGH.Evaluation.Ordinary.Palette
