module

public import SymPlGH.Evaluation.Odd.Fine.PaddedReadings
public import SymPlGH.Evaluation.Odd.Detectors.ProbeFamily
public import SymPlGH.Evaluation.Odd.Detectors.ProjLetters
public import SymPlGH.Evaluation.Odd.Chains.CornerPassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projection rule of the realized probes from the paddings at the shores (Section 15)

Lemma 15.16 (the realized probes of a family, with the projection
rule for the range of each realization at the word passages of all probes), on the words of the shores with the
letters of the actual orthogonal projections (Lemma 15.16).

* `Shores.extEA`, `Shores.extPadding`: the pads of a shore and the padded presentations of its probe letter, for
  shores on one wire, in the words with the projection letters;
* `Shores.extPadding_projectionRule`: **(Lemma 15.16) at a shore** (Lemma 13.3 at the padded ordinary passage): an
  actual self-adjoint idempotent
  fixing a nonzero transparent state passes an actual passage of the probe letter flipping the unit of the probe,
  given the unit of the cut read as an opened seed and the Frobenius cup of the cut read by the two-fold right
  presentation as a matrix `W` with `W W^* = c ≠ 0`; the host flip comes from the unit of `E = M Mᵛ`, the nonzero
  padded range from the snake of `M`, and the cup of the probe from that of the cut (`cup_mateCable`);
* `Shores.isoRule_side`, `Shores.isoRule`: **(Lemma 15.16) at the range of an isometry**: the range projection of an
  actual isometry into a word, fixing the image of a state that the word passage of a probe passes literally, passes
  that word passage;
* `Shores.famBridge_rule`: **the projection rule of `FamBridge`** for chains of shores on one wire whose probe sides
  are the descended probes of shores read with the projection letters (`Shores.isoRule` at the realizations): the
  range projection `ι ι^*` of every realization is fixed by the realized unit, which the word passages pass
  (Section 15), and passes the word passage of every probe.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains ReadWords Detectors

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

variable {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))))
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))} {τ : Type} (Sh : Shores act' τ)

section ExtShore

variable {R hV} in
/-- The pads of a shore in the words with the projection letters, as an algebra `E = M Mᵛ`. -/
def _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extEA (s : τ) :
    EndAlgebra (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) where
  M := .letter (Sum.inl (.M s))
  Md := .letter (Sum.inl (.Md s))
  ev := InducedCategory.homMk (Sh.sh s).S.A.ev
  unit := InducedCategory.homMk (Sh.sh s).S.A.unit

variable {R hV} in
/-- The extended endomorphism algebra of each shore has a normalized evaluation. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extEA_evNorm (s : τ) : (Sh.extEA act₀ s).EvNorm := by
  have h := (Sh.sh s).S.he
  unfold EndAlgebra.EvNorm at *
  ext
  exact h

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P) (s : τ)
  (ι : (Sh.sh s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
  (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh s).S.G.p (FO R hV hp P pP))
  (pF : UnitCommutes (Sh.sh s).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh s).S.A.SnakeDual)

/-- **The padding at a shore in the words with the projection letters** (the padding of Lemma 15.16): the descended
probe `P` of the shore `s` of shores on one wire, with the pads `M`, `Mᵛ`, in the coordinates of the words in the
letters of the shores and of the actual orthogonal projections. -/
def _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding :
    PaddingPresentations (BimCat.wordCoordReading (extRead act₀ Sh.read)) (.letter (Sum.inl (.M s)))
      (.letter (Sum.inl (.Md s))) (.letter (Sum.inl (.P s))) :=
  wordPadding R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s)) (h := Sum.inl (.Md s))
    (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary (evMate (Sh.sh s).S.X.chiL)
    (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF (Sh.sh s).S.M_supp
    (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e)

include iso range pF hsd in
/-- **(Lemma 15.16) for the full probe at a shore** (Lemma 13.3 at the padded ordinary passage), in the words with the
projection letters: an actual
self-adjoint idempotent `J` of a word passes an actual passage `r` of the probe letter `P` flipping the unit of `P`,
when `J` fixes a nonzero transparent state; given the unit of the cut `D` read by the opened seed of a nonzero
vector `w`, the cup of `P` actual, and the cup `δ_D η_D` of the cut read by the two-fold right presentation beside
every bimodule on which the position acts trivially as the vector of a matrix `W` with `W W^* = c ≠ 0`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_projectionRule
    {act : ActualClass (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
    (hfin : ActualFiniteRays act) {A : Words (extRead act₀ Sh.read)}
    (r : Passage (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))
      (.letter (Sum.inl (.P s))) A)
    (hr : r.map ∈ act.actual) {J : A ⟶ A} (hJ : J ∈ act.actual) (idem : J ≫ J = J)
    (adj : (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint J = J)
    (y : 𝟙_ (Words (extRead act₀ Sh.read)) ⟶ A) (transparent : r.Transparent y) (fix : y ≫ J = y) (hy : y ≠ 0)
    {w : Matrix Y Unit ℂ} (hw : (carrierData R P hV hp pP).PassesLiterally w) (hw0 : w ≠ 0)
    (hD : (Sh.sh s).S.X.DF.unit ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft (Sh.sh s).S.G.p (FO R hV hp P pP))
    (unitFlip : (λ_ A).inv ≫ ((InducedCategory.homMk (Sh.sh s).S.X.unitP :
        𝟙_ (Words (extRead act₀ Sh.read)) ⟶ .letter (Sum.inl (.P s))) ▷ A) ≫ r.map =
      (ρ_ A).inv ≫ (A ◁ (InducedCategory.homMk (Sh.sh s).S.X.unitP :
        𝟙_ (Words (extRead act₀ Sh.read)) ⟶ .letter (Sum.inl (.P s)))))
    (hcoev : (InducedCategory.homMk ((Sh.sh s).S.X.unitP ≫ BimCat.adj (Sh.sh s).S.X.mulP) :
      𝟙_ (Words (extRead act₀ Sh.read)) ⟶ .letter (Sum.inl (.P s)) ⊗ .letter (Sum.inl (.P s))) ∈ act.actual)
    (W : Matrix Y Y ℂ) {c : ℂ} (hW : W * Wᴴ = c • 1) (hc : c ≠ 0)
    (hread : ∀ Z : BimCat (cornerRefFrobenius hV), unitRight (Sh.sh s).S.G.p Z = 𝟙 Z →
      presentCutRight₂ R hV hp P Z pP ι *
        matBalR ((ρ_ Z).inv ≫ (Z ◁ ((Sh.sh s).S.X.DF.unit ≫ BimCat.adj (Sh.sh s).S.X.DF.mul)) ≫
          (α_ Z (Sh.sh s).S.X.DF.obj (Sh.sh s).S.X.DF.obj).inv) =
      Matrix.of fun (q : Z.bim.ι × (Y × Y)) (z : Z.bim.ι) => if q.1 = z then W q.2.1 q.2.2 else 0) :
    (.letter (Sum.inl (.P s)) ◁ J) ≫ r.map = r.map ≫ (J ▷ .letter (Sum.inl (.P s))) := by
  have hunitL : (ρ_ (Sh.sh s).S.A.M).hom ≫ (λ_ (Sh.sh s).S.A.M).inv ≫
      ((Sh.sh s).S.X.DF.unit ▷ (Sh.sh s).S.A.M) ≫ (Sh.sh s).S.X.chiL =
      (Sh.sh s).S.A.M ◁ (Sh.sh s).S.X.unitP := by
    rw [(Sh.sh s).S.X.whiskerLeft_unitPL (Sh.sh s).S.he, EndAlgebra.FrobeniusProbe.unitPhiL]
    simp only [Category.assoc]
  have cup := wordPadding_cup R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e)
    (InducedCategory.homMk ((Sh.sh s).S.X.unitP ≫ BimCat.adj (Sh.sh s).S.X.mulP))
    ((Sh.sh s).S.X.DF.unit ≫ BimCat.adj (Sh.sh s).S.X.DF.mul) (cup_mateCable (Sh.sh s).S.X (Sh.sh s).S.he hsd) W
    hread A
  exact wordPadding_projectionRule R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e)
    hfin r hr hJ idem adj y transparent fix hy (Sh.sh s).S.A.unit
    (unit_pass_chiL (Sh.sh s).S.X hsd (Sh.sh s).S.he) (Sh.sh s).S.A.ev (Sh.sh s).S.hs (Sh.sh s).S.G.p_idem
    hw hw0 (Sh.sh s).S.X.DF.unit (InducedCategory.homMk (Sh.sh s).S.X.unitP) hD hunitL
    (evMate_unit (Sh.sh s).S.X.chiL (Sh.sh s).S.X.DF.unit (Sh.sh s).S.X.unitP hunitL hsd) unitFlip
    _ hcoev W hW hc cup

end ExtShore

section Rule

variable {R hV} in
/-- The unit of the descended probe of a shore, read with the projection letters, is the lift of its unit. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.frobeniusInl_unit (t : τ) :
    (frobeniusInl (B' := projRead (act₀ := act₀)) ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).unit =
      (InducedCategory.homMk (Sh.sh t).S.X.unitP :
        𝟙_ (Words (extRead act₀ Sh.read)) ⟶ .letter (Sum.inl (.P t))) := by
  ext
  show 𝟙 _ ≫ (Sh.sh t).S.X.unitP ≫ 𝟙 _ = (Sh.sh t).S.X.unitP
  exact (Category.id_comp _).trans (Category.comp_id _)

variable {R hV} in
/-- The product of the descended probe of a shore, read with the projection letters, is the lift of its product. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.frobeniusInl_mul (t : τ) :
    (frobeniusInl (B' := projRead (act₀ := act₀)) ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).mul =
      InducedCategory.homMk (Sh.sh t).S.X.mulP := by
  ext
  show (Iso.refl _ ⊗ᵢ Iso.refl _).hom ≫ (Sh.sh t).S.X.mulP ≫ 𝟙 _ = (Sh.sh t).S.X.mulP
  rw [tensorIso_hom, Iso.refl_hom, MonoidalCategory.id_tensorHom_id]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The range projection `ι^* ι` of an isometry is a self-adjoint idempotent fixing the image of every map. -/
private theorem rangeProj_laws {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {X Y : C} (i : X ⟶ Y)
    (hi : i ≫ d.adjoint i = 𝟙 X) :
    (d.adjoint i ≫ i) ≫ (d.adjoint i ≫ i) = d.adjoint i ≫ i ∧ d.adjoint (d.adjoint i ≫ i) = d.adjoint i ≫ i ∧
      ∀ {Z : C} (u : Z ⟶ X), (u ≫ i) ≫ (d.adjoint i ≫ i) = u ≫ i := by
  refine ⟨?_, ?_, fun u => ?_⟩
  · simp only [Category.assoc]
    rw [reassoc_of% hi]
  · rw [d.adjoint_comp, d.adjoint_adjoint]
  · simp only [Category.assoc]
    rw [reassoc_of% hi]

variable {R hV} in
/-- The range projection of a realization vanishes with the realized unit. -/
private theorem incl_eq_zero_of_unit
    {act : ActualClass (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
    {D : ChainData (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) act}
    {s : D.ProbeSide} (re : ProbeRealization D s) (h0 : s.probe.unit ≫ re.incl = 0) : re.incl = 0 := by
  have hu : s.probe.unit = 0 := by
    have e := congrArg (fun f => f ≫ (dagger (extRead act₀ Sh.read)
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint re.incl) h0
    simp only [Category.assoc, re.incl_iso, Category.comp_id, Limits.zero_comp] at e
    exact e
  have h1 : 𝟙 s.probe.obj = 0 := by
    rw [← s.probe.unit_mul, hu, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  rw [← Category.id_comp re.incl, h1, Limits.zero_comp]

set_option maxHeartbeats 500000 in
/-- **(Lemma 15.16) at the range of an isometry** (Lemma 13.3 at the padded ordinary passage): for a probe side whose
probe is the descended probe of
the shore `t` read with the projection letters, the range projection `L^* L` of an actual isometry `L` of an object
into a word passes the word passage of the probe, when the word passage passes the image `y L` of a state `y`
literally and `y L ≠ 0`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.isoRule_side
    {act : ActualClass (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
    (D : ChainData (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) act)
    (t : τ)
    (toW : Passage (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))
      (frobeniusInl (B' := projRead (act₀ := act₀)) ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).obj D.W)
    (toWd : Passage (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))
      (frobeniusInl (B' := projRead (act₀ := act₀)) ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).obj D.Wd)
    (hW' : toW.map ∈ act.actual) (hWd' : toWd.map ∈ act.actual)
    (hL : SideLaws (⟨frobeniusInl (B' := projRead (act₀ := act₀))
      ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t)), toW, toWd, hW', hWd'⟩ : D.ProbeSide))
    (hm : (frobeniusInl (B' := projRead (act₀ := act₀))
      ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).mul ∈ act.actual)
    (hu : (frobeniusInl (B' := projRead (act₀ := act₀))
      ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).unit ∈ act.actual)
    {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P)
    (ι : (Sh.sh t).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
    (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh t).S.G.p (FO R hV hp P pP))
    (pF : UnitCommutes (Sh.sh t).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh t).S.A.SnakeDual)
    {w : Matrix Y Unit ℂ} (hw : (carrierData R P hV hp pP).PassesLiterally w) (hw0 : w ≠ 0)
    (hD : (Sh.sh t).S.X.DF.unit ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft (Sh.sh t).S.G.p (FO R hV hp P pP))
    (W : Matrix Y Y ℂ) {c : ℂ} (hW : W * Wᴴ = c • 1) (hc : c ≠ 0)
    (hread : ∀ Z : BimCat (cornerRefFrobenius hV), unitRight (Sh.sh t).S.G.p Z = 𝟙 Z →
      presentCutRight₂ R hV hp P Z pP ι *
        matBalR ((ρ_ Z).inv ≫ (Z ◁ ((Sh.sh t).S.X.DF.unit ≫ BimCat.adj (Sh.sh t).S.X.DF.mul)) ≫
          (α_ Z (Sh.sh t).S.X.DF.obj (Sh.sh t).S.X.DF.obj).inv) =
      Matrix.of fun (q : Z.bim.ι × (Y × Y)) (z : Z.bim.ι) => if q.1 = z then W q.2.1 q.2.2 else 0)
    {Z : Words (extRead act₀ Sh.read)} {T : List Bool} (Li : Z ⟶ D.wordObj T) (hLa : Li ∈ act.actual)
    (hLi : Li ≫ (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint Li =
      𝟙 Z)
    (st : 𝟙_ (Words (extRead act₀ Sh.read)) ⟶ Z)
    (ht : (D.probeWordPassage ⟨frobeniusInl (B' := projRead (act₀ := act₀))
      ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t)), toW, toWd, hW', hWd'⟩ T).Transparent (st ≫ Li))
    (hy : st ≫ Li ≠ 0) :
    ((frobeniusInl (B' := projRead (act₀ := act₀)) ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).obj ◁
        ((dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint Li ≫
          Li)) ≫
        (D.probeWordPassage ⟨frobeniusInl (B' := projRead (act₀ := act₀))
          ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t)), toW, toWd, hW', hWd'⟩ T).map =
      (D.probeWordPassage ⟨frobeniusInl (B' := projRead (act₀ := act₀))
          ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t)), toW, toWd, hW', hWd'⟩ T).map ≫
        (((dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint Li ≫
          Li) ▷ (frobeniusInl (B' := projRead (act₀ := act₀))
            ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).obj) := by
  obtain ⟨idem, adj, fixAll⟩ := rangeProj_laws Li hLi
  have hJ := act.comp_mem (act.adjoint_mem hLa) hLa
  have hU : (⟨frobeniusInl (B' := projRead (act₀ := act₀)) ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t)),
      toW, toWd, hW', hWd'⟩ : D.ProbeSide).probe.unit =
      (InducedCategory.homMk (Sh.sh t).S.X.unitP : 𝟙_ (Words (extRead act₀ Sh.read)) ⟶ .letter (Sum.inl (.P t))) :=
    Sh.frobeniusInl_unit act₀ t
  have hflip := word_unit hL T
  unfold Passage.UnitFlip at hflip
  rw [hU] at hflip
  have hcupEq : (InducedCategory.homMk ((Sh.sh t).S.X.unitP ≫ BimCat.adj (Sh.sh t).S.X.mulP) :
      𝟙_ (Words (extRead act₀ Sh.read)) ⟶ .letter (Sum.inl (.P t)) ⊗ .letter (Sum.inl (.P t))) =
      (frobeniusInl (B' := projRead (act₀ := act₀)) ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).unit ≫
        (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
          (frobeniusInl (B' := projRead (act₀ := act₀))
            ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).mul := by
    rw [Sh.frobeniusInl_unit act₀ t, Sh.frobeniusInl_mul act₀ t]
    rfl
  have hcoev : (InducedCategory.homMk ((Sh.sh t).S.X.unitP ≫ BimCat.adj (Sh.sh t).S.X.mulP) :
      𝟙_ (Words (extRead act₀ Sh.read)) ⟶ .letter (Sum.inl (.P t)) ⊗ .letter (Sum.inl (.P t))) ∈ act.actual := by
    rw [hcupEq]
    exact act.comp_mem hu (act.adjoint_mem hm)
  exact Sh.extPadding_projectionRule R hV hp act₀ P pP t ι iso range pF hsd D.finite
    (D.probeWordPassage ⟨frobeniusInl (B' := projRead (act₀ := act₀))
      ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t)), toW, toWd, hW', hWd'⟩ T)
    (word_actual (D := D) (s := ⟨frobeniusInl (B' := projRead (act₀ := act₀))
      ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t)), toW, toWd, hW', hWd'⟩) T) hJ idem adj _ ht (fixAll st) hy hw hw0 hD hflip hcoev W hW hc hread

/-- **(Lemma 15.16) at the range of an isometry, for a probe side read as the descended probe of a shore**: given at the
shore the unit of the cut read as an opened seed of a nonzero vector (`K1`) and the cup of the cut read by the
two-fold right presentation as a matrix `W` with `W W^* = c ≠ 0` (`K2`). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.isoRule
    {act : ActualClass (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
    (D : ChainData (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) act)
    (t : τ) (s : D.ProbeSide)
    (hprobe : s.probe = frobeniusInl (B' := projRead (act₀ := act₀))
      ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t)))
    (hL : SideLaws s) (hm : s.probe.mul ∈ act.actual) (hu : s.probe.unit ∈ act.actual)
    {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P)
    (ι : (Sh.sh t).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
    (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh t).S.G.p (FO R hV hp P pP))
    (pF : UnitCommutes (Sh.sh t).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh t).S.A.SnakeDual)
    (K1 : ∃ (w : Matrix Y Unit ℂ) (hw : (carrierData R P hV hp pP).PassesLiterally w), w ≠ 0 ∧
      (Sh.sh t).S.X.DF.unit ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft (Sh.sh t).S.G.p (FO R hV hp P pP))
    (K2 : ∃ (W : Matrix Y Y ℂ) (c : ℂ), W * Wᴴ = c • 1 ∧ c ≠ 0 ∧
      ∀ Z : BimCat (cornerRefFrobenius hV), unitRight (Sh.sh t).S.G.p Z = 𝟙 Z →
        presentCutRight₂ R hV hp P Z pP ι *
          matBalR ((ρ_ Z).inv ≫ (Z ◁ ((Sh.sh t).S.X.DF.unit ≫ BimCat.adj (Sh.sh t).S.X.DF.mul)) ≫
            (α_ Z (Sh.sh t).S.X.DF.obj (Sh.sh t).S.X.DF.obj).inv) =
        Matrix.of fun (q : Z.bim.ι × (Y × Y)) (z : Z.bim.ι) => if q.1 = z then W q.2.1 q.2.2 else 0)
    {Z : Words (extRead act₀ Sh.read)} {T : List Bool} (Li : Z ⟶ D.wordObj T) (hLa : Li ∈ act.actual)
    (hLi : Li ≫ (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint Li =
      𝟙 Z)
    (st : 𝟙_ (Words (extRead act₀ Sh.read)) ⟶ Z) (ht : (D.probeWordPassage s T).Transparent (st ≫ Li))
    (hy : st ≫ Li ≠ 0) :
    (s.probe.obj ◁ ((dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
        Li ≫ Li)) ≫ (D.probeWordPassage s T).map =
      (D.probeWordPassage s T).map ≫
        (((dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint Li ≫
          Li) ▷ s.probe.obj) := by
  obtain ⟨w, hw, hw0, hD⟩ := K1
  obtain ⟨W, c, hW, hc, hread⟩ := K2
  obtain ⟨probe, toW, toWd, hW', hWd'⟩ := s
  dsimp only at hprobe
  subst hprobe
  exact Sh.isoRule_side R hV hp act₀ D t toW toWd hW' hWd' hL hm hu P pP ι iso range pF hsd hw hw0 hD W hW hc hread
    Li hLa hLi st ht hy

/-- **The projection rule of the realized probes** (Lemma 15.16 at the shore of each probe, Lemma 15.16): for chains of
shores on one wire in the words with the projection letters, with a family of probe sides that are the descended
probes of shores and realizations of the probes, the range projection of every realization passes the word passage
of every probe. Given at each shore: the cut of an opened carrier, with the unit of the cut an opened seed of a
nonzero vector (`K1`) and the cup of the cut read by the two-fold right presentation as a matrix `W` with
`W W^* = c ≠ 0` (`K2`); and the realized units transparent for the word passages (`hut`, from the nested cups of the
realizations: the cut of each realized unit is a position). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.famBridge_rule
    {act : ActualClass (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
    (D : ChainData (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) act)
    {Pk : Type} (S : Pk → D.ProbeSide) [D.FamilyLaws S] (real : ∀ p, ProbeRealization D (S p))
    (sh : Pk → τ) (hprobe : ∀ a, (S a).probe = frobeniusInl (B' := projRead (act₀ := act₀))
      ((Sh.liftProbe (sh a)).toFrobeniusP' (Sh.liftEA_evNorm (sh a))))
    (Ys : Pk → Type) [∀ a, Fintype (Ys a)] [∀ a, DecidableEq (Ys a)] (Ps : ∀ a, F.Carrier (Ys a))
    (pPs : ∀ a, CPass R V (Ps a)) (ι : ∀ a, (Sh.sh (sh a)).S.X.DF.obj ⟶ FO R hV hp (Ps a) (pPs a))
    (iso : ∀ a, ι a ≫ BimCat.adj (ι a) = 𝟙 _)
    (range : ∀ a, BimCat.adj (ι a) ≫ ι a = unitLeft (Sh.sh (sh a)).S.G.p (FO R hV hp (Ps a) (pPs a)))
    (pF : ∀ a, UnitCommutes (Sh.sh (sh a)).S.G.p (FO R hV hp (Ps a) (pPs a)))
    (hsd : ∀ a, (Sh.sh (sh a)).S.A.SnakeDual)
    (K1 : ∀ a, ∃ (w : Matrix (Ys a) Unit ℂ) (hw : (carrierData R (Ps a) hV hp (pPs a)).PassesLiterally w), w ≠ 0 ∧
      (Sh.sh (sh a)).S.X.DF.unit ≫ ι a =
        (carrierData R (Ps a) hV hp (pPs a)).seed hw ≫ unitLeft (Sh.sh (sh a)).S.G.p (FO R hV hp (Ps a) (pPs a)))
    (K2 : ∀ a, ∃ (W : Matrix (Ys a) (Ys a) ℂ) (c : ℂ), W * Wᴴ = c • 1 ∧ c ≠ 0 ∧
      ∀ Z : BimCat (cornerRefFrobenius hV), unitRight (Sh.sh (sh a)).S.G.p Z = 𝟙 Z →
        presentCutRight₂ R hV hp (Ps a) Z (pPs a) (ι a) *
          matBalR ((ρ_ Z).inv ≫ (Z ◁ ((Sh.sh (sh a)).S.X.DF.unit ≫ BimCat.adj (Sh.sh (sh a)).S.X.DF.mul)) ≫
            (α_ Z (Sh.sh (sh a)).S.X.DF.obj (Sh.sh (sh a)).S.X.DF.obj).inv) =
        Matrix.of fun (q : Z.bim.ι × (Ys a × Ys a)) (z : Z.bim.ι) => if q.1 = z then W q.2.1 q.2.2 else 0)
    (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
    (a b : Pk) :
    ((S a).probe.obj ◁ ((dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
        (real b).incl ≫ (real b).incl)) ≫ (D.probeWordPassage (S a) (real b).word).map =
      (D.probeWordPassage (S a) (real b).word).map ≫
        (((dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
          (real b).incl ≫ (real b).incl) ▷ (S a).probe.obj) := by
  -- a vanishing realized unit gives a vanishing projection
  by_cases hy : (S b).probe.unit ≫ (real b).incl = 0
  · rw [incl_eq_zero_of_unit act₀ Sh (real b) hy]
    simp only [map_zero, Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  exact Sh.isoRule R hV hp act₀ D (sh a) (S a) (hprobe a) (ChainData.FamilyLaws.laws (S := S) a)
    (ChainData.FamilyLaws.mul_actual (S := S) a) (ChainData.FamilyLaws.unit_actual (S := S) a) (Ps a) (pPs a) (ι a)
    (iso a) (range a) (pF a) (hsd a) (K1 a) (K2 a) (real b).incl (real b).incl_actual (real b).incl_iso _ (hut a b) hy

end Rule

end SymPlGH.Evaluation.Odd.Fine
