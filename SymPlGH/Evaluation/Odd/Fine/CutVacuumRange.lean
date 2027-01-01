module

public import SymPlGH.Evaluation.Odd.Fine.CutVacuumTwist
public import SymPlGH.Evaluation.Odd.Fine.CutBlockLoops
public import SymPlGH.Evaluation.Odd.Structure.RangeCollapse
public import SymPlGH.Evaluation.Odd.Structure.VacuumCentreFibre

/-!
# The vacuum of a cut written on the host (Lemma 15.17)

Lemma 15.17 (`C_0 = B := D_0 ⊗_τ A_0`, special with the product `μ` and the unit
`ι`; the symmetric family of the total-zero words, the symmetry; a dagger `B`-bimodule `X`, with the unitary
passage `c` of `B` through `X` natural for the actions, unit and product and braided with the self-passage),
Lemma 15.16.

The vacuum of a cut uses only the vacua of its two strands (`CutVacua`, `VacuumCrossings`). Written on the host
`H`, the first strand tensored with the second, with the vacuum projection `Π_0 = Π_vac ⊗ Π_vac` (`CutVacua.vacE`):

* the product `(s_R s_L)^(1/2) (Π_0 ⊗ Π_0) m_H Π_0` (`CutVacua.vacMul`), the unit `(s_R s_L)^(-1/2) η_H`
  (`CutVacua.vacUnit`), the restricted host cable `(Π_0 ⊗ Π_0) c_H (Π_0 ⊗ Π_0)` (`VacuumCrossings.vacSelf`), the
  centre projection `Z = sepMorW m η s`, the diagram `G = Z m^* (Z ⊗ Z) m Z` and the curl `θ` formed with them;
* `VacuumCrossings.vacuumRangePassage`: the vacuum passage of the symmetric family (`vacuumPassage`), realized among
  the ranges of `Tc`, collapsed twice and read in the ambient category, is a range passage on `(H, Π_0)` whose
  product, unit and self-passage are the maps above (`vacuumRangePassage_mul`, `_unit`, `_self`): the
  realization of the symmetry of the vacuum word is the restricted cable of the passages (`und_crossing`), and the
  realization of the twisted product is the twisted product of the host (`und_twist`, the twist `τ` being the
  passage of the second strand through the first);
* `VacuumCrossings.CupClosures` (the two positive closures of each strand cup agree on the arrows natural for both
  detectors) gives the equal closures of the cups of the two strand vacua in the ranges of the central words
  (`letter_closure`), hence the standard norm of the unit of the vacuum in a super fibre (`vacuum_unitNorm`);
* the reading of the endomorphisms of the vacuum on the host (`vacuumReading`, injective and multiplicative)
  carries the separability projection, the curl and the diagram `G` of the vacuum to `Z`, `θ` and `vacG`
  (`reading_sepMor`, `reading_frobCurl`, `reading_centreDiagram`);
* `VacuumCrossings.exists_vacuumRangeCentre`: with `CupClosures` and finite power rays of `vacG` on the host, the
  vacuum is a `RangeCentre` on `(H, Π_0)` with the product `vacMul`, the unit `vacUnit` and the
  self-passage `vacSelf`, whose dimension is that of a `VacuumBlocksRead` of the graded blocks of its reading
  (Lemma 15.17: the powers rule gives one block dimension, and the centre identities hold by faithfulness).

The crossings of a cut give all of this through their vacua (`CutCrossings.toVacuum`; `CutStrands.vacE`,
`CutCrossingsCore.vacSelf`, `CutCrossings.exists_vacuumRangeCentre`), and `CutCrossings.exists_cutVacuumCentre` is the
vacuum as a `CutVacuumCentre`, with the scales `k = (s_R s_L)^(1/2)` and `k' = (s_R s_L)^(-1/2)`; on the cut the
vacuum projection is the grade `0` of the host (`CutStrands.vacE_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-! ### The twist of ranges -/

section KaroubiTwist

variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] (D₀ : MonoidalDagger C₀)

/-- **The underlying map of the twist of ranges** is the twist of the underlying map, after the projections. -/
theorem und_twist {A X Y B Y' X' : DaggerKaroubi D₀.toComplexDagger} (φ : X ⊗ Y ⟶ Y' ⊗ X') :
    DaggerKaroubi.underlying D₀.toComplexDagger (twist A B φ) =
      ((A.obj.p ⊗ₘ X.obj.p) ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫
        twist A.obj.X B.obj.X (DaggerKaroubi.underlying D₀.toComplexDagger φ) := by
  have hφ : (X.obj.p ⊗ₘ Y.obj.p) ≫ DaggerKaroubi.underlying D₀.toComplexDagger φ ≫ (Y'.obj.p ⊗ₘ X'.obj.p) =
      DaggerKaroubi.underlying D₀.toComplexDagger φ := φ.hom.comm
  set w := DaggerKaroubi.underlying D₀.toComplexDagger φ with hw
  have hin : (X.obj.p ⊗ₘ Y.obj.p) ≫ w = w := by
    conv_lhs => rw [← hφ]
    rw [← Category.assoc, tensorHom_comp_tensorHom, X.obj.idem, Y.obj.idem, hφ]
  have hout : w ≫ (Y'.obj.p ⊗ₘ X'.obj.p) = w := by
    conv_lhs => rw [← hφ]
    rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Y'.obj.idem, X'.obj.idem]
    exact hφ
  change (((A.obj.p ⊗ₘ X.obj.p) ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ (α_ _ _ _).hom) ≫
      (A.obj.p ⊗ₘ (((X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ (α_ _ _ _).inv) ≫ (w ⊗ₘ B.obj.p) ≫
        (((Y'.obj.p ⊗ₘ X'.obj.p) ⊗ₘ B.obj.p) ≫ (α_ _ _ _).hom))) ≫
      ((A.obj.p ⊗ₘ (Y'.obj.p ⊗ₘ (X'.obj.p ⊗ₘ B.obj.p))) ≫ (α_ _ _ _).inv) = _
  have P1 : (X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ (X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) =
      X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, X.obj.idem, Y.obj.idem, B.obj.idem]
  have e1 : (w ⊗ₘ B.obj.p) ≫ ((Y'.obj.p ⊗ₘ X'.obj.p) ⊗ₘ B.obj.p) = w ⊗ₘ B.obj.p := by
    rw [tensorHom_comp_tensorHom, hout, B.obj.idem]
  have e2 : ((X.obj.p ⊗ₘ Y.obj.p) ⊗ₘ B.obj.p) ≫ (w ⊗ₘ B.obj.p) = w ⊗ₘ B.obj.p := by
    rw [tensorHom_comp_tensorHom, hin, B.obj.idem]
  have e3 : ((X.obj.p ⊗ₘ Y.obj.p) ⊗ₘ B.obj.p) ≫ (w ⊗ₘ 𝟙 B.obj.X) = w ⊗ₘ B.obj.p := by
    rw [tensorHom_comp_tensorHom, hin, Category.comp_id]
  have hinner : (X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ (((X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫
      (α_ _ _ _).inv) ≫ (w ⊗ₘ B.obj.p) ≫ (((Y'.obj.p ⊗ₘ X'.obj.p) ⊗ₘ B.obj.p) ≫ (α_ _ _ _).hom)) ≫
        (Y'.obj.p ⊗ₘ (X'.obj.p ⊗ₘ B.obj.p)) =
      (X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ ((α_ _ _ _).inv ≫ (w ⊗ₘ 𝟙 B.obj.X) ≫ (α_ _ _ _).hom) := by
    simp only [Category.assoc]
    rw [← associator_naturality, reassoc_of% P1, reassoc_of% e1, reassoc_of% e1,
      associator_inv_naturality_assoc, reassoc_of% e2, associator_inv_naturality_assoc, reassoc_of% e3]
  have hcomp : ∀ v : X.obj.X ⊗ (Y.obj.X ⊗ B.obj.X) ⟶ Y'.obj.X ⊗ (X'.obj.X ⊗ B.obj.X),
      (X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ v ≫ (Y'.obj.p ⊗ₘ (X'.obj.p ⊗ₘ B.obj.p)) =
        (X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ ((α_ _ _ _).inv ≫ (w ⊗ₘ 𝟙 B.obj.X) ≫ (α_ _ _ _).hom) →
      (((A.obj.p ⊗ₘ X.obj.p) ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ (α_ _ _ _).hom) ≫ (A.obj.p ⊗ₘ v) ≫
          ((A.obj.p ⊗ₘ (Y'.obj.p ⊗ₘ (X'.obj.p ⊗ₘ B.obj.p))) ≫ (α_ _ _ _).inv) =
        ((A.obj.p ⊗ₘ X.obj.p) ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ ((α_ _ _ _).hom ≫
          (𝟙 A.obj.X ⊗ₘ ((α_ _ _ _).inv ≫ (w ⊗ₘ 𝟙 B.obj.X) ≫ (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv) := by
    intro v hv
    calc (((A.obj.p ⊗ₘ X.obj.p) ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ (α_ _ _ _).hom) ≫ (A.obj.p ⊗ₘ v) ≫
          ((A.obj.p ⊗ₘ (Y'.obj.p ⊗ₘ (X'.obj.p ⊗ₘ B.obj.p))) ≫ (α_ _ _ _).inv)
        = (α_ _ _ _).hom ≫ ((A.obj.p ⊗ₘ (X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p))) ≫ (A.obj.p ⊗ₘ v) ≫
            (A.obj.p ⊗ₘ (Y'.obj.p ⊗ₘ (X'.obj.p ⊗ₘ B.obj.p)))) ≫ (α_ _ _ _).inv := by
          rw [associator_naturality]; simp only [Category.assoc]
      _ = (α_ _ _ _).hom ≫ (A.obj.p ⊗ₘ ((X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫ v ≫
            (Y'.obj.p ⊗ₘ (X'.obj.p ⊗ₘ B.obj.p)))) ≫ (α_ _ _ _).inv := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, A.obj.idem, A.obj.idem]
      _ = (α_ _ _ _).hom ≫ (A.obj.p ⊗ₘ ((X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ B.obj.p)) ≫
            ((α_ _ _ _).inv ≫ (w ⊗ₘ 𝟙 B.obj.X) ≫ (α_ _ _ _).hom))) ≫ (α_ _ _ _).inv := by rw [hv]
      _ = _ := by
          rw [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  unfold twist
  exact hcomp _ hinner

/-- The twist of a tensor product of two maps is the two maps on their legs. -/
theorem twist_tensorHom {A B X Y X' Y' : C₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    twist A B (f ⊗ₘ g) = (A ◁ f) ⊗ₘ (g ▷ B) := by
  have h1 : (α_ X Y B).inv ≫ ((f ⊗ₘ g) ⊗ₘ 𝟙 B) ≫ (α_ X' Y' B).hom = f ⊗ₘ (g ⊗ₘ 𝟙 B) := by
    rw [associator_naturality, Iso.inv_hom_id_assoc]
  unfold twist
  rw [h1, ← associator_naturality_assoc, Iso.hom_inv_id, Category.comp_id, id_tensorHom, tensorHom_id]

end KaroubiTwist

/-! ### The norm of the unit of a twisted product in a super fibre -/

section FibreNorm

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S} (ω : UnitarySuperFibre S e)

/-- **The unit of a twisted product has the standard norm** when the units of its two factors have: the norm
of `η_R ⊗ η_L` is the product of the two norms, and the fibre of `R ⊗ L` has the product dimension. -/
theorem fibre_unitNorm_tensor (AR AL : FrobeniusAlgebra e)
    (hR : AR.unit ≫ e.adjoint AR.unit = (ω.n AR.obj : ℂ) • 𝟙 (𝟙_ S))
    (hL : AL.unit ≫ e.adjoint AL.unit = (ω.n AL.obj : ℂ) • 𝟙 (𝟙_ S)) :
    ((λ_ (𝟙_ S)).inv ≫ (AR.unit ⊗ₘ AL.unit)) ≫ e.adjoint ((λ_ (𝟙_ S)).inv ≫ (AR.unit ⊗ₘ AL.unit)) =
      (ω.n (AR.obj ⊗ AL.obj) : ℂ) • 𝟙 (𝟙_ S) := by
  rw [twistedUnit_comp_adjoint, hR, hL, fibre_n_tensor, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
    smul_smul, Nat.cast_mul]

end FibreNorm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

attribute [local instance] IdempotentCompletion.symmetric

/-! ### The vacuum maps of the host -/

namespace CutVacua

variable (K : CutVacua D)

/-- **The vacuum projection of the host** `Π_0 = Π_vac ⊗ Π_vac`, the vacuum projections of the first and of the
second strand. -/
abbrev vacE : K.hostObj ⟶ K.hostObj := K.KR.P ⊗ₘ K.KL.P

/-- **The vacuum product** `(s_R s_L)^(1/2) (Π_0 ⊗ Π_0) m_H Π_0` (Lemma 15.16). -/
def vacMul : K.hostObj ⊗ K.hostObj ⟶ K.hostObj :=
  ((Real.sqrt ((K.KR.s : ℝ) * K.KL.s) : ℝ) : ℂ) • ((K.vacE ⊗ₘ K.vacE) ≫ K.hostMul ≫ K.vacE)

/-- **The vacuum unit** `(s_R s_L)^(-1/2) η_H` (Lemma 15.16). -/
def vacUnit : 𝟙_ C ⟶ K.hostObj :=
  (((Real.sqrt ((K.KR.s : ℝ) * K.KL.s))⁻¹ : ℝ) : ℂ) • ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit))

/-- The vacuum projections of the two strands, in the order of the passage `τ`, are idempotent. -/
theorem vacLR_idem : (K.KL.P ⊗ₘ K.KR.P) ≫ (K.KL.P ⊗ₘ K.KR.P) = K.KL.P ⊗ₘ K.KR.P := by
  rw [tensorHom_comp_tensorHom, K.KL.idem, K.KR.idem]

/-- The vacuum projection of the host on both legs is idempotent. -/
theorem vacEE_idem : (K.vacE ⊗ₘ K.vacE) ≫ (K.vacE ⊗ₘ K.vacE) = K.vacE ⊗ₘ K.vacE := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, K.KL.idem, K.KR.idem]

/-- The restricted product of a strand absorbs the vacuum projection on its second input. -/
theorem restrictedMul_whiskerLeft (S : VacuumStrand D) :
    (S.A.obj ◁ S.P) ≫ ((S.P ⊗ₘ S.P) ≫ S.A.mul ≫ S.P) = (S.P ⊗ₘ S.P) ≫ S.A.mul ≫ S.P := by
  rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, S.idem]

/-- The restricted product of a strand absorbs the vacuum projection on its first input. -/
theorem restrictedMul_whiskerRight (S : VacuumStrand D) :
    (S.P ▷ S.A.obj) ≫ ((S.P ⊗ₘ S.P) ≫ S.A.mul ≫ S.P) = (S.P ⊗ₘ S.P) ≫ S.A.mul ≫ S.P := by
  rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, S.idem]

/-- The twist through the restricted passage `τ` is the twist through `τ` followed by the vacuum projections
on the middle legs. -/
theorem twist_vacLR :
    SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj ((K.KL.P ⊗ₘ K.KR.P) ≫ (K.KL.P ⊗ₘ K.KR.P) ≫ K.τ) =
      SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ ≫ ((K.KR.A.obj ◁ K.KR.P) ⊗ₘ (K.KL.P ▷ K.KL.A.obj)) := by
  rw [reassoc_of% K.vacLR_idem, K.τ_cov, ← SymPlGH.Evaluation.Odd.Fine.twist_comp, twist_tensorHom]

end CutVacua

namespace VacuumCrossings

variable {K : CutVacua D} (Cr : VacuumCrossings K)

/-- **The host cable**: the passage of the host through the host, the cable of the two strands. -/
abbrev hostCable : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  DetectorPassage.cablePass (Cr.Xs true) (Cr.Xs false) K.hostObj

/-- **The self-passage of the vacuum**: the host cable, the passage of the host through itself, restricted to the
vacuum (Lemma 15.17: the symmetry of the vacuum word). -/
def vacSelf : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (K.vacE ⊗ₘ K.vacE) ≫ Cr.hostCable ≫ (K.vacE ⊗ₘ K.vacE)

/-- **The centre projection of the vacuum** `Z = sepMorW m η s`. -/
def vacZ : K.hostObj ⟶ K.hostObj := sepMorW D K.vacMul K.vacUnit Cr.vacSelf

/-- **The diagram `G = Z m^* (Z ⊗ Z) m Z`** of the vacuum (Lemma 15.17). -/
def vacG : K.hostObj ⟶ K.hostObj :=
  Cr.vacZ ≫ D.adjoint K.vacMul ≫ (Cr.vacZ ⊗ₘ Cr.vacZ) ≫ K.vacMul ≫ Cr.vacZ

/-- **The equal positive closures of the strand cups** (the proof of Lemma 15.17: the fine cups are native trace
cups.
The two positive closures agree by the block trace calculation in the proof of Lemma 15.17): for every arrow `f`
of a strand natural for both detectors, closing `f` on either leg of the strand cup gives one scalar. -/
def CupClosures : Prop :=
  ∀ (p : Bool) (f : (Cr.Xs p).obj ⟶ (Cr.Xs p).obj), (∀ p', (Cr.Xs p').Natural f) →
    Cr.strandCup p ≫ ((Cr.Xs p).obj ◁ f) ≫ D.adjoint (Cr.strandCup p) =
      Cr.strandCup p ≫ (f ▷ (Cr.Xs p).obj) ≫ D.adjoint (Cr.strandCup p)

/-! ### The vacuum passage written on the host -/

variable (rows : ∀ X : C, D.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

/-- The vacuum passage realized among the ranges of the ranges of `Tc`. -/
abbrev vacR1 := (Cr.vacuumPassage rows fin).realize.toRangePassage

/-- The vacuum passage on the ranges of `Tc`. -/
abbrev vacR2 := (Cr.vacR1 rows fin).collapse rfl

/-- The vacuum passage in `Tc`. -/
abbrev vacR3 := (Cr.vacR2 rows fin).collapse rfl

/-- **The vacuum passage of a cut written on the host** (Lemma 15.17): the vacuum passage of the symmetric
family, realized among the ranges of `Tc`, collapsed to `Tc` and read in the ambient category. -/
def vacuumRangePassage : RangePassage D K.hostObj := (Cr.vacR3 rows fin).toAmbient

/-- The projection of the vacuum range passage is the host vacuum projection. -/
theorem vacuumRangePassage_e : (Cr.vacuumRangePassage rows fin).e = K.vacE := rfl

/-- The reading of the symmetry of the two vacuum letters: the twist `τ` on the vacuum ranges. -/
theorem und_braiding_letters :
    rangeUnd (und (β_ ((Cr.vacuumPairSetup rows fin).letterObj false)
      ((Cr.vacuumPairSetup rows fin).letterObj true)).hom) =
      (K.KL.P ⊗ₘ K.KR.P) ≫ (K.KL.P ⊗ₘ K.KR.P) ≫ K.τ := by
  show (K.KL.P ⊗ₘ K.KR.P) ≫
    rangeUnd (Cr.detectorRanges.tcRangeCentralLetters.crossing (.letter false) (Cr.detectorRanges.letter true)) = _
  rw [Cr.detectorRanges.und_crossing_letter]
  show (K.KL.P ⊗ₘ K.KR.P) ≫ (K.KL.P ⊗ₘ K.KR.P) ≫ Cr.pass false (K.strand true).A.obj = _
  rw [Cr.twist]

/-- The scale of the product of the vacuum: `k(s_R⁻¹) k(s_L⁻¹) = (s_R s_L)^(1/2)`. -/
theorem scale_mul (a b : ℕ) :
    RangeClosure.k ((a : ℝ))⁻¹ * RangeClosure.k ((b : ℝ))⁻¹ = ((Real.sqrt ((a : ℝ) * b) : ℝ) : ℂ) := by
  rw [RangeClosure.k, RangeClosure.k, ← Complex.ofReal_mul, Real.sqrt_inv, Real.sqrt_inv, inv_inv, inv_inv,
    ← Real.sqrt_mul (Nat.cast_nonneg a)]

/-- The scale of the unit of the vacuum: `k'(s_R⁻¹) k'(s_L⁻¹) = (s_R s_L)^(-1/2)`. -/
theorem scale_unit (a b : ℕ) :
    RangeClosure.k' ((a : ℝ))⁻¹ * RangeClosure.k' ((b : ℝ))⁻¹ = (((Real.sqrt ((a : ℝ) * b))⁻¹ : ℝ) : ℂ) := by
  rw [RangeClosure.k', RangeClosure.k', ← Complex.ofReal_mul, Real.sqrt_inv, Real.sqrt_inv, ← mul_inv,
    ← Real.sqrt_mul (Nat.cast_nonneg a)]

/-- **The unit of the vacuum passage is the vacuum unit of the host.** -/
theorem vacuumRangePassage_unit : (Cr.vacuumRangePassage rows fin).unit = K.vacUnit := by
  show (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ≫
      ((RangeClosure.k' (((K.strand true).s : ℝ))⁻¹ • Cr.dunit true) ⊗ₘ
        (RangeClosure.k' (((K.strand false).s : ℝ))⁻¹ • Cr.dunit false)) = _
  rw [Category.id_comp, Category.id_comp, CutStrands.smul_tensor_smul, Linear.comp_smul, scale_unit]
  rfl

/-- The cable of the host passes the vacuum projection of the host on both legs. -/
theorem vacE_cablePass : (K.vacE ⊗ₘ K.vacE) ≫ Cr.hostCable = Cr.hostCable ≫ (K.vacE ⊗ₘ K.vacE) := by
  have h1 : (K.vacE ▷ K.hostObj) ≫ Cr.hostCable = Cr.hostCable ≫ (K.hostObj ◁ K.vacE) :=
    Cr.detectorRanges.amb_proj_comm vacWord K.hostObj
  have h2 : (K.hostObj ◁ K.vacE) ≫ Cr.hostCable = Cr.hostCable ≫ (K.vacE ▷ K.hostObj) :=
    Cr.detectorRanges.amb_natural vacWord K.vacE
      (fun x => DetectorRanges.natural_und (𝟙 (real Cr.detectorRanges.letter vacWord)) x)
  calc (K.vacE ⊗ₘ K.vacE) ≫ Cr.hostCable = (K.vacE ▷ K.hostObj) ≫ (K.hostObj ◁ K.vacE) ≫ Cr.hostCable := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc]
    _ = Cr.hostCable ≫ (K.vacE ⊗ₘ K.vacE) := by
        rw [h2, reassoc_of% h1, ← MonoidalCategory.tensorHom_def']

/-- **The self-passage of the vacuum passage is the restricted host cable.** -/
theorem vacuumRangePassage_self : (Cr.vacuumRangePassage rows fin).self = Cr.vacSelf := by
  show (K.vacE ⊗ₘ K.vacE) ≫
    rangeUnd (Cr.detectorRanges.tcRangeCentralLetters.crossing vacWord (real Cr.detectorRanges.letter vacWord)) = _
  rw [Cr.detectorRanges.und_crossing vacWord]
  change (K.vacE ⊗ₘ K.vacE) ≫ (K.vacE ⊗ₘ K.vacE) ≫ Cr.hostCable = Cr.vacSelf
  unfold vacSelf
  rw [Cr.vacE_cablePass]

/-- **The product of the vacuum passage is the vacuum product of the host**: the realization of the twisted
product of the two strand vacua through the symmetry is the product of the host, through the twist `τ`, on the
vacuum. -/
theorem vacuumRangePassage_mul : (Cr.vacuumRangePassage rows fin).mul = K.vacMul := by
  have h1 := und_twist (centralDagger Cr.detectorRanges.tcRangeCentralLetters)
    (A := (Cr.vacuumPairSetup rows fin).letterObj true) (B := (Cr.vacuumPairSetup rows fin).letterObj false)
    (β_ ((Cr.vacuumPairSetup rows fin).letterObj false) ((Cr.vacuumPairSetup rows fin).letterObj true)).hom
  have h2 := und_twist (tcDagger Cr.Xs Cr.gens) (A := Cr.detectorRanges.letter true)
    (B := Cr.detectorRanges.letter false)
    (und (β_ ((Cr.vacuumPairSetup rows fin).letterObj false) ((Cr.vacuumPairSetup rows fin).letterObj true)).hom)
  have e3 : tcUnd (DaggerKaroubi.underlying (tcDagger Cr.Xs Cr.gens).toComplexDagger
      (SymPlGH.Evaluation.Odd.Fine.twist (Cr.detectorRanges.letter true) (Cr.detectorRanges.letter false)
        (und (β_ ((Cr.vacuumPairSetup rows fin).letterObj false)
          ((Cr.vacuumPairSetup rows fin).letterObj true)).hom))) =
      (K.vacE ⊗ₘ K.vacE) ≫ SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj
        ((K.KL.P ⊗ₘ K.KR.P) ≫ (K.KL.P ⊗ₘ K.KR.P) ≫ K.τ) := by
    rw [h2]
    exact congrArg (fun ψ : K.KL.A.obj ⊗ K.KR.A.obj ⟶ K.KR.A.obj ⊗ K.KL.A.obj =>
      (K.vacE ⊗ₘ K.vacE) ≫ SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj ψ)
      (Cr.und_braiding_letters rows fin)
  have e1 := congrArg (fun g => rangeUnd g.hom ≫
    ((RangeClosure.k ((K.KR.s : ℝ))⁻¹ • ((K.KR.P ⊗ₘ K.KR.P) ≫ K.KR.A.mul ≫
      K.KR.P)) ⊗ₘ
    (RangeClosure.k ((K.KL.s : ℝ))⁻¹ • ((K.KL.P ⊗ₘ K.KL.P) ≫ K.KL.A.mul ≫
      K.KL.P)))) h1
  have key : (Cr.vacuumRangePassage rows fin).mul =
      ((K.vacE ⊗ₘ K.vacE) ≫ ((K.vacE ⊗ₘ K.vacE) ≫ SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj
        ((K.KL.P ⊗ₘ K.KR.P) ≫ (K.KL.P ⊗ₘ K.KR.P) ≫ K.τ))) ≫
        ((RangeClosure.k ((K.KR.s : ℝ))⁻¹ • ((K.KR.P ⊗ₘ K.KR.P) ≫ K.KR.A.mul ≫
          K.KR.P)) ⊗ₘ
        (RangeClosure.k ((K.KL.s : ℝ))⁻¹ • ((K.KL.P ⊗ₘ K.KL.P) ≫ K.KL.A.mul ≫
          K.KL.P))) :=
    e1.trans (congrArg (fun t : K.hostObj ⊗ K.hostObj ⟶ (K.KR.A.obj ⊗ K.KR.A.obj) ⊗ (K.KL.A.obj ⊗ K.KL.A.obj) =>
      ((K.vacE ⊗ₘ K.vacE) ≫ t) ≫
        ((RangeClosure.k ((K.KR.s : ℝ))⁻¹ • ((K.KR.P ⊗ₘ K.KR.P) ≫ K.KR.A.mul ≫
          K.KR.P)) ⊗ₘ
        (RangeClosure.k ((K.KL.s : ℝ))⁻¹ • ((K.KL.P ⊗ₘ K.KL.P) ≫ K.KL.A.mul ≫
          K.KL.P)))) e3)
  rw [key, K.twist_vacLR]
  simp only [Category.assoc]
  rw [reassoc_of% K.vacEE_idem, tensorHom_comp_tensorHom, Linear.comp_smul, Linear.comp_smul,
    CutVacua.restrictedMul_whiskerLeft, CutVacua.restrictedMul_whiskerRight, CutStrands.smul_tensor_smul,
    scale_mul, Linear.comp_smul, Linear.comp_smul]
  unfold CutVacua.vacMul CutVacua.hostMul
  congr 1
  have hnat := SymPlGH.Evaluation.Odd.Fine.twist_natural K.τ (K.KR.P) (K.KL.P)
    (K.KR.P) (K.KL.P) (K.KR.P) (K.KL.P) K.τ_cov
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
    ← Category.assoc (SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ), ← hnat]
  simp only [Category.assoc]
  rw [reassoc_of% K.vacEE_idem]

/-! ### The equal closures of the strand vacua -/

/-- The dagger of the ranges of the central words of a cut. -/
abbrev vacDagger : MonoidalDagger (CentralRanges Cr.detectorRanges.tcRangeCentralLetters) :=
  DaggerKaroubi.monoidalDagger (centralDagger Cr.detectorRanges.tcRangeCentralLetters)

/-- **The closures of the strand cup on the vacuum**: for an arrow `g` of a strand natural for both detectors
and supported on the vacuum, the two closures of `g` on the restricted strand cup agree. -/
theorem strandCup_closure_proj (hclos : Cr.CupClosures) (p : Bool) (g : (Cr.Xs p).obj ⟶ (Cr.Xs p).obj)
    (hg : ∀ p', (Cr.Xs p').Natural g) (hgl : Cr.detectorRanges.proj p ≫ g = g)
    (hgr : g ≫ Cr.detectorRanges.proj p = g) :
    (Cr.strandCup p ≫ (Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p)) ≫
        (Cr.detectorRanges.proj p ⊗ₘ g) ≫
        D.adjoint (Cr.strandCup p ≫ (Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p)) =
      (Cr.strandCup p ≫ (Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p)) ≫
        (g ⊗ₘ Cr.detectorRanges.proj p) ≫
        D.adjoint (Cr.strandCup p ≫ (Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p)) := by
  have hP := Cr.detectorRanges.idem p
  have hcp := Cr.strandCup_proj p
  have hcp' : (Cr.detectorRanges.proj p ▷ (Cr.Xs p).obj) ≫ D.adjoint (Cr.strandCup p) =
      ((Cr.Xs p).obj ◁ Cr.detectorRanges.proj p) ≫ D.adjoint (Cr.strandCup p) := by
    have h := congrArg D.adjoint hcp
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft,
      Cr.detectorRanges.sa] at h
    exact h
  have hL : Cr.strandCup p ≫ (Cr.detectorRanges.proj p ⊗ₘ g) ≫ D.adjoint (Cr.strandCup p) =
      Cr.strandCup p ≫ ((Cr.Xs p).obj ◁ g) ≫ D.adjoint (Cr.strandCup p) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, reassoc_of% hcp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hgl]
  have hR : Cr.strandCup p ≫ (g ⊗ₘ Cr.detectorRanges.proj p) ≫ D.adjoint (Cr.strandCup p) =
      Cr.strandCup p ≫ (g ▷ (Cr.Xs p).obj) ≫ D.adjoint (Cr.strandCup p) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← hcp', ← MonoidalCategory.comp_whiskerRight_assoc,
      hgr]
  rw [D.adjoint_comp, adjoint_tensorHom', Cr.detectorRanges.sa]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hP, hgl, hgr]
  rw [hL, hR]
  exact hclos p g hg

/-- **The reading of the cup of a strand vacuum** is the strand cup on the vacuum: the scales `s^(1/2)` of the
unit and `s^(-1/2)` of the product cancel. -/
theorem und_letterCup (p : Bool) :
    rangeUnd (und (frobeniusCup Cr.vacDagger (Cr.vacuumLetterAlgebra rows fin p).mul
      (Cr.vacuumLetterAlgebra rows fin p).unit)) =
      Cr.strandCup p ≫ (Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p) := by
  have hu : Cr.dunit p ≫ Cr.detectorRanges.proj p = Cr.dunit p := (K.strand p).unit_vac
  change (RangeClosure.k' ((((K.strand p).s : ℝ))⁻¹) • Cr.dunit p) ≫
      D.adjoint (RangeClosure.k ((((K.strand p).s : ℝ))⁻¹) • ((Cr.detectorRanges.proj p ⊗ₘ
        Cr.detectorRanges.proj p) ≫ Cr.dmul p ≫ Cr.detectorRanges.proj p)) = _
  rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, RangeClosure.conj_k,
    mul_comm (RangeClosure.k' _), (Cr.strandClosure p).k_mul_k', one_smul, D.adjoint_comp, D.adjoint_comp,
    adjoint_tensorHom', Cr.detectorRanges.sa]
  simp only [Category.assoc]
  rw [reassoc_of% hu, strandCup, Category.assoc]

/-- **The two closures of the cup of a strand vacuum agree** in the ranges of the central words, read from
the equal closures of the strand cup. -/
theorem letter_closure (hclos : Cr.CupClosures) (p : Bool)
    (f : (Cr.vacuumLetterAlgebra rows fin p).obj ⟶ (Cr.vacuumLetterAlgebra rows fin p).obj) :
    frobeniusCup Cr.vacDagger (Cr.vacuumLetterAlgebra rows fin p).mul (Cr.vacuumLetterAlgebra rows fin p).unit ≫
        ((Cr.vacuumLetterAlgebra rows fin p).obj ◁ f) ≫ Cr.vacDagger.adjoint (frobeniusCup Cr.vacDagger
          (Cr.vacuumLetterAlgebra rows fin p).mul (Cr.vacuumLetterAlgebra rows fin p).unit) =
      frobeniusCup Cr.vacDagger (Cr.vacuumLetterAlgebra rows fin p).mul (Cr.vacuumLetterAlgebra rows fin p).unit ≫
        (f ▷ (Cr.vacuumLetterAlgebra rows fin p).obj) ≫ Cr.vacDagger.adjoint (frobeniusCup Cr.vacDagger
          (Cr.vacuumLetterAlgebra rows fin p).mul (Cr.vacuumLetterAlgebra rows fin p).unit) := by
  have hgl : Cr.detectorRanges.proj p ≫ rangeUnd (und f) = rangeUnd (und f) :=
    (DetectorRanges.und_comp (𝟙 _) (und f)).symm.trans (congrArg rangeUnd (Category.id_comp (und f)))
  have hgr : rangeUnd (und f) ≫ Cr.detectorRanges.proj p = rangeUnd (und f) :=
    (DetectorRanges.und_comp (und f) (𝟙 _)).symm.trans (congrArg rangeUnd (Category.comp_id (und f)))
  have key := Cr.strandCup_closure_proj hclos p (rangeUnd (und f))
    (fun p' => DetectorRanges.natural_und (und f) p') hgl hgr
  have hc := Cr.und_letterCup rows fin p
  apply und_injective
  apply DetectorRanges.und_injective
  calc _ = (Cr.strandCup p ≫ (Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p)) ≫
          (Cr.detectorRanges.proj p ⊗ₘ rangeUnd (und f)) ≫
          D.adjoint (Cr.strandCup p ≫ (Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p)) :=
        congrArg (fun γ : 𝟙_ C ⟶ (Cr.Xs p).obj ⊗ (Cr.Xs p).obj =>
          γ ≫ (Cr.detectorRanges.proj p ⊗ₘ rangeUnd (und f)) ≫ D.adjoint γ) hc
    _ = _ := key
    _ = _ := (congrArg (fun γ : 𝟙_ C ⟶ (Cr.Xs p).obj ⊗ (Cr.Xs p).obj =>
          γ ≫ (rangeUnd (und f) ⊗ₘ Cr.detectorRanges.proj p) ≫ D.adjoint γ) hc).symm

/-! ### The fibre of the vacuum -/

/-- The unit of a strand vacuum is not zero (its vacuum projection is not). -/
theorem letterUnit_ne_zero (p : Bool) : (Cr.vacuumLetterAlgebra rows fin p).unit ≠ 0 := by
  intro h
  have h1 : RangeClosure.k' ((((K.strand p).s : ℝ))⁻¹) • Cr.dunit p = 0 :=
    congrArg (fun g => rangeUnd (und g)) h
  have hk : RangeClosure.k' ((((K.strand p).s : ℝ))⁻¹) ≠ 0 := by
    intro h0
    have h2 := (Cr.strandClosure p).k_mul_k'
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  exact K.strandUnit_ne_zero p ((smul_eq_zero.mp h1).resolve_left hk)

/-- **The unit of the vacuum has the standard norm** in a super fibre: the norm of each strand vacuum is the
dimension of its fibre (equal closures), and the fibre of the vacuum is their product. -/
theorem vacuum_unitNorm
    (ω : UnitarySuperFibre (CentralRanges Cr.detectorRanges.tcRangeCentralLetters) Cr.vacDagger)
    (hclos : Cr.CupClosures) :
    (Cr.vacuumPassage rows fin).unit ≫ Cr.vacDagger.adjoint (Cr.vacuumPassage rows fin).unit =
      (ω.n (Cr.vacuumPassage rows fin).obj : ℂ) • 𝟙 _ := by
  have hR := unitNorm_of_closure ω (Cr.vacuumLetterAlgebra rows fin true) (Cr.letter_closure rows fin hclos true)
  have hL := unitNorm_of_closure ω (Cr.vacuumLetterAlgebra rows fin false)
    (Cr.letter_closure rows fin hclos false)
  exact fibre_unitNorm_tensor ω (Cr.vacuumLetterAlgebra rows fin true) (Cr.vacuumLetterAlgebra rows fin false)
    hR hL

/-- The fibre of the vacuum is not zero. -/
theorem vacuum_n_ne_zero
    (ω : UnitarySuperFibre (CentralRanges Cr.detectorRanges.tcRangeCentralLetters) Cr.vacDagger) :
    ω.n (Cr.vacuumPassage rows fin).obj ≠ 0 := by
  change ω.n ((Cr.vacuumLetterAlgebra rows fin true).obj ⊗ (Cr.vacuumLetterAlgebra rows fin false).obj) ≠ 0
  rw [fibre_n_tensor]
  exact mul_ne_zero (fibre_n_ne_zero ω (Cr.letterUnit_ne_zero rows fin true))
    (fibre_n_ne_zero ω (Cr.letterUnit_ne_zero rows fin false))

/-! ### The reading of the vacuum on the host -/

/-- **The reading of the endomorphisms of the vacuum on the host**: the underlying ambient map. -/
def vacuumReading :
    ((Cr.vacuumPassage rows fin).obj ⟶ (Cr.vacuumPassage rows fin).obj) →ₗ[ℂ] (K.hostObj ⟶ K.hostObj) where
  toFun f := rangeUnd (und f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The reading of vacuum endomorphisms on the host is injective. -/
theorem vacuumReading_injective : Function.Injective (Cr.vacuumReading rows fin) :=
  fun f g h => und_injective (DetectorRanges.und_injective (f := und f) (g := und g) h)

/-- The reading of vacuum endomorphisms on the host is multiplicative. -/
theorem vacuumReading_comp (f g : (Cr.vacuumPassage rows fin).obj ⟶ (Cr.vacuumPassage rows fin).obj) :
    Cr.vacuumReading rows fin (f ≫ g) = Cr.vacuumReading rows fin f ≫ Cr.vacuumReading rows fin g := rfl

/-- **The reading of the separability projection of the vacuum is `Z = sepMorW m η s`** on the host. -/
theorem reading_sepMor :
    Cr.vacuumReading rows fin (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul
      (Cr.vacuumPassage rows fin).unit) = Cr.vacZ := by
  have h1 := congrArg (fun g => tcUnd (DaggerKaroubi.underlying (tcDagger Cr.Xs Cr.gens).toComplexDagger g))
    (Cr.vacR1 rows fin).collapse_und_sepMorW
  have h2 := congrArg tcUnd (Cr.vacR2 rows fin).collapse_und_sepMorW
  have h3 : sepMorW D (Cr.vacuumRangePassage rows fin).mul (Cr.vacuumRangePassage rows fin).unit
      (Cr.vacuumRangePassage rows fin).self = Cr.vacZ := by
    unfold vacZ
    rw [Cr.vacuumRangePassage_mul, Cr.vacuumRangePassage_unit, Cr.vacuumRangePassage_self]
  exact h1.trans (h2.trans h3)

/-- **The reading of the diagram `G` of the vacuum** is `vacG` on the host. -/
theorem reading_centreDiagram :
    Cr.vacuumReading rows fin (centreDiagram (Cr.vacuumPassage rows fin).toFrobeniusAlgebra) = Cr.vacG := by
  change Cr.vacuumReading rows fin (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul
      (Cr.vacuumPassage rows fin).unit) ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul ≫
      (Cr.vacuumReading rows fin (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul
        (Cr.vacuumPassage rows fin).unit) ⊗ₘ Cr.vacuumReading rows fin (sepMor Cr.vacDagger
          (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit)) ≫
      (Cr.vacuumRangePassage rows fin).mul ≫ Cr.vacuumReading rows fin (sepMor Cr.vacDagger
        (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit) = _
  rw [Cr.reading_sepMor, Cr.vacuumRangePassage_mul]
  rfl

/-! ### The vacuum of a cut as a range vacuum of the host -/

include rows fin in
/-- **The vacuum of a cut as a range vacuum of the host** (Lemma 15.17): with equal
closures of the strand cups and finite power rays of the diagram `G` on the host, the vacuum passage of the
symmetric family, written on the host `H` with the vacuum projection `Π_0`, is a range
vacuum `V` with the vacuum product, the vacuum unit and the restricted host cable, whose centre column is
`d_B⁻¹ Π_0` for the dimension `d_B` of a `VacuumBlocksRead` of its graded blocks in the super fibre. -/
theorem exists_vacuumRangeCentre (hclos : Cr.CupClosures)
    (hG : (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of Cr.vacG ^ (n + 1)).asHom).Finite) :
    ∃ (V : RangeCentre D K.hostObj) (W : VacuumBlocksRead), V.e = K.vacE ∧ V.mul = K.vacMul ∧
      V.unit = K.vacUnit ∧ V.self = Cr.vacSelf ∧ V.dB = (W.dB : ℝ) := by
  obtain ⟨ω⟩ := Cr.exists_vacuumFibre rows fin
  have hG' := finitePowerRays_of_reading ω (Cr.vacuumReading rows fin) (Cr.vacuumReading_injective rows fin)
    (Cr.vacuumReading_comp rows fin) (centreDiagram (Cr.vacuumPassage rows fin).toFrobeniusAlgebra)
    (by rw [Cr.reading_centreDiagram rows fin]; exact hG)
  obtain ⟨Vc, W, hV, hdB⟩ := exists_vacuumCentre_of_reading ω (Cr.vacuumPassage rows fin) rfl
    (Cr.vacuum_unitNorm rows fin ω hclos) (Cr.vacuum_n_ne_zero rows fin ω) hG'
  obtain ⟨V', dB, dB_pos, hca, hcc⟩ := Vc
  dsimp only at hV hdB
  subst hV
  exact ⟨((VacuumCentre.realize ⟨Cr.vacuumPassage rows fin, dB, dB_pos, hca, hcc⟩).toRangeCentre.collapse
    rfl).collapse rfl |>.toAmbient, W, rfl, Cr.vacuumRangePassage_mul rows fin, Cr.vacuumRangePassage_unit rows fin,
    Cr.vacuumRangePassage_self rows fin, hdB⟩

end VacuumCrossings

/-! ### The vacuum of the crossings of a cut -/

namespace CutStrands

variable {R : PositiveRead D} (K : CutStrands R)

/-- **The vacuum projection of the host** `Π_0 = Π_vac(D_R) ⊗ Π_vac(D_L)`. -/
abbrev vacE : K.hostObj ⟶ K.hostObj := K.KR.proj K.KR.vac ⊗ₘ K.KL.proj K.KL.vac

attribute [local instance] StrandComponent.positionGroup in

/-- **The vacuum product** `(s_R s_L)^(1/2) (Π_0 ⊗ Π_0) m_H Π_0` (Lemma 15.16). -/
def vacMul : K.hostObj ⊗ K.hostObj ⟶ K.hostObj :=
  ((Real.sqrt ((K.KR.s : ℝ) * K.KL.s) : ℝ) : ℂ) • ((K.vacE ⊗ₘ K.vacE) ≫ K.hostMul ≫ K.vacE)

/-- **The vacuum unit** `(s_R s_L)^(-1/2) η_H` (Lemma 15.16). -/
def vacUnit : 𝟙_ C ⟶ K.hostObj :=
  (((Real.sqrt ((K.KR.s : ℝ) * K.KL.s))⁻¹ : ℝ) : ℂ) • ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit))

end CutStrands

namespace CutCrossingsCore

variable {R : PositiveRead D} {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- **The self-passage of the vacuum**: the host cable (`CutCrossingsCore.hostCable`, the passage of the host through
itself), restricted to the vacuum (Lemma 15.17: the symmetry of the vacuum word). -/
def vacSelf : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (K.vacE ⊗ₘ K.vacE) ≫ Cr.hostCable ≫ (K.vacE ⊗ₘ K.vacE)

/-- **The centre projection of the vacuum** `Z = sepMorW m η s`. -/
def vacZ : K.hostObj ⟶ K.hostObj := sepMorW D K.vacMul K.vacUnit Cr.vacSelf

/-- **The diagram `G = Z m^* (Z ⊗ Z) m Z`** of the vacuum (Lemma 15.17). -/
def vacG : K.hostObj ⟶ K.hostObj :=
  Cr.vacZ ≫ D.adjoint K.vacMul ≫ (Cr.vacZ ⊗ₘ Cr.vacZ) ≫ K.vacMul ≫ Cr.vacZ

end CutCrossingsCore

namespace CutCrossings

variable {R : PositiveRead D} {K : CutStrands R} (Cr : CutCrossings K)

/-- **The equal positive closures of the strand cups** (Lemma 15.17): for every arrow `f` of a strand
natural for both detectors, closing `f` on either leg of the strand cup gives one scalar. -/
def CupClosures : Prop :=
  ∀ (p : Bool) (f : (Cr.Xs p).obj ⟶ (Cr.Xs p).obj), (∀ p', (Cr.Xs p').Natural f) →
    Cr.strandCup p ≫ ((Cr.Xs p).obj ◁ f) ≫ D.adjoint (Cr.strandCup p) =
      Cr.strandCup p ≫ (f ▷ (Cr.Xs p).obj) ≫ D.adjoint (Cr.strandCup p)

variable (rows : ∀ X : C, D.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

include rows fin in
/-- **The vacuum of a cut as a range vacuum of the host** (Lemma 15.17), from its vacua. -/
theorem exists_vacuumRangeCentre (hclos : Cr.CupClosures)
    (hG : (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of Cr.vacG ^ (n + 1)).asHom).Finite) :
    ∃ (V : RangeCentre D K.hostObj) (W : VacuumBlocksRead), V.e = K.vacE ∧ V.mul = K.vacMul ∧
      V.unit = K.vacUnit ∧ V.self = Cr.vacSelf ∧ V.dB = (W.dB : ℝ) :=
  Cr.toVacuum.exists_vacuumRangeCentre rows fin hclos hG

include rows fin in
/-- **The vacuum of a cut on the range of its vacuum projection** (Lemma 15.17), as a
`CutVacuumCentre`: the range vacuum of `exists_vacuumRangeCentre`, with the scale `k = (s_R s_L)^(1/2)` of the
product and `k' = (s_R s_L)^(-1/2)` of the unit, together with a `VacuumBlocksRead` of its dimension. -/
theorem exists_cutVacuumCentre (hclos : Cr.CupClosures)
    (hG : (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of Cr.vacG ^ (n + 1)).asHom).Finite) :
    ∃ (W : CutVacuumCentre Cr.toCutCrossingsCore) (B : VacuumBlocksRead), W.V.dB = (B.dB : ℝ) := by
  obtain ⟨V, B, he, hm, hu, hs, hd⟩ := Cr.exists_vacuumRangeCentre rows fin hclos hG
  have hR : 0 < ((K.strand true).s : ℝ) := Nat.cast_pos.mpr (K.strand true).s_pos
  have hL : 0 < ((K.strand false).s : ℝ) := Nat.cast_pos.mpr (K.strand false).s_pos
  have hpos : 0 < Real.sqrt ((K.KR.s : ℝ) * K.KL.s) := Real.sqrt_pos.mpr (mul_pos hR hL)
  refine ⟨{ V := V
            k := Real.sqrt ((K.KR.s : ℝ) * K.KL.s)
            k' := (((Real.sqrt ((K.KR.s : ℝ) * K.KL.s))⁻¹ : ℝ) : ℂ)
            k_mul := ?_
            e_eq := he
            mul_eq := ?_
            unit_eq := ?_
            self_eq := ?_ }, B, hd⟩
  · rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
  · rw [hm, he]
    rfl
  · rw [hu]
    rfl
  · rw [hs, he]
    rfl

end CutCrossings

end SymPlGH.Evaluation.Odd.Fine
