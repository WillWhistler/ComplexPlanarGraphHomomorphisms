module

public import SymPlGH.Evaluation.Odd.Fine.PairCut
public import SymPlGH.Evaluation.Odd.Fine.PaddedFamRule
public import SymPlGH.Evaluation.Odd.Record.PadRestrict
public import SymPlGH.Evaluation.Odd.Chains.DescendedAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The padded presentations read the product and the unit of the probe (Lemma 15.16)

Lemma 15.16 and its padding (the free presentation `pK ⊗ D_L` of the cut probe, applied to each
letter: the two consecutive contractions on two inputs are the free presentation of `pF(D_L ⊗ D_L)`), and the
proof of Lemma 15.16 (`P` carries the special dagger Frobenius structure transported from `D`: `1_M
m_P = χ (m_D ⊗ 1)(1 ⊗ χ^*)
(χ^* ⊗ 1)` and `1_M η_P = χ (η_D ⊗ 1)`).

* `presentCut_mul`: **the free presentation of the cut reads a product carried to an opened carrier product as the
  carrier product**: for `m : D ⊗ D → D` with `m ι = (ι ⊗ ι) T F(μ)`, `μ : P ⊗ P → P` a carrier map, the free
  presentation of the cut beside `W` reads `m ⊗ 1_W` as `μ ⊗ 1` against the two-fold presentation
  (`presentLeft_carrierHomTo`, `presentCut₂_eq`);
* `FrobeniusProbe.padLeftMap_mulP`: the left padding change carries `1_M (m_P ⊗ 1_W) 1_H` to the product of the cut
  after the two-letter padding change (the transported product of Lemma 15.16);
* `wordPadding_mul_readsL₂`, `wordPadding_unit_readsL₂`: **the padded presentations of a probe letter read its product
  as the carrier product `μ` and its unit as the vector `w`** of the opened seed of the unit of the cut;
* `Shores.extPadding_mul_readsL₂`, `Shores.extPadding_unit_readsL₂`: the same at the padding of a shore in the words
  with the projection letters, for the product and the unit of its descended probe.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- The transported product followed by the inverse Morita factor is the product of the cut after the two-letter
Morita factor. -/
theorem mulPhiL_adj :
    X.mulPhiL ≫ d.adjoint X.chiL = X.split₂ ≫ (α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M) := by
  unfold mulPhiL split₂
  simp only [Category.assoc, X.chiL_unitary.1, Category.comp_id]

/-- **The left padding change carries the padded product of the probe to the product of the cut** (Lemma 15.16: the
transported product `1_M m_P = χ (m_D ⊗ 1)(1 ⊗ χ^*)(χ^* ⊗ 1)`), after the two-letter padding change. -/
theorem padLeftMap_mulP (he : A.EvNorm) (W H : C) :
    ((A.M ◁ (X.mulP ▷ W)) ▷ H) ≫ padLeftMap d X.chiL W H =
      padLeftMap₂ d X.chiL W H ≫ (α_ X.DF.obj X.DF.obj ((A.M ⊗ W) ⊗ H)).inv ≫
        (X.DF.mul ▷ ((A.M ⊗ W) ⊗ H)) := by
  have e : (A.M ◁ (X.mulP ▷ W)) ≫ (α_ A.M X.P W).inv ≫ (d.adjoint X.chiL ▷ W) =
      (α_ A.M (X.P ⊗ X.P) W).inv ≫ ((X.split₂ ≫ (α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M)) ▷ W) := by
    rw [whiskerLeft_whiskerRight', X.whiskerLeft_mulPL he, ← X.mulPhiL_adj]
    simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  calc ((A.M ◁ (X.mulP ▷ W)) ▷ H) ≫ padLeftMap d X.chiL W H
      = (((A.M ◁ (X.mulP ▷ W)) ≫ (α_ A.M X.P W).inv ≫ (d.adjoint X.chiL ▷ W) ≫ (α_ X.DF.obj A.M W).hom) ▷ H) ≫
          (α_ X.DF.obj (A.M ⊗ W) H).hom := by
        simp only [padLeftMap, comp_whiskerRight, Category.assoc]
    _ = (((α_ A.M (X.P ⊗ X.P) W).inv ≫ ((X.split₂ ≫ (α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M)) ▷ W) ≫
          (α_ X.DF.obj A.M W).hom) ▷ H) ≫ (α_ X.DF.obj (A.M ⊗ W) H).hom := by
        rw [reassoc_of% e]
    _ = _ := by
        rw [padLeftMap₂_eq]
        monoidal

end EndAlgebra.FrobeniusProbe

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P) (pPP : CPass R V (P.tensor P))

section CutProduct

variable {D : BimCat (cornerRefFrobenius hV)} (ι : D ⟶ FO R hV hp P pP)

/-- **The free presentation of the cut reads a product carried to an opened carrier product as the carrier product**
(the padding of Lemma 15.16: the two consecutive contractions on two inputs are the free presentation of
`pF(D_L ⊗ D_L)`): for `m : D ⊗ D → D` with `m ι = (ι ⊗ ι) T F(μ)`, `μ : P ⊗ P → P` a carrier map, the free presentation
of the cut beside `W` reads `m ⊗ 1_W` as `μ ⊗ 1` against the two-fold presentation of the cut. -/
theorem presentCut_mul {μ : Matrix Y (Y × Y) ℂ} (hμ : CodeFamily.Carrier.Hom (P.tensor P) P μ) {mD : D ⊗ D ⟶ D}
    (hm : mD ≫ ι = (ι ⊗ₘ ι) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP)
    (W : BimCat (cornerRefFrobenius hV)) :
    presentCut R hV hp P W pP ι * matBalL ((α_ D D W).inv ≫ (mD ▷ W)) =
      (μ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) * presentCut₂ R hV hp P W pP ι := by
  have coh : (ι ▷ (D ⊗ W)) ≫ (FO R hV hp P pP ◁ (ι ▷ W)) ≫ (α_ (FO R hV hp P pP) (FO R hV hp P pP) W).inv =
      (α_ D D W).inv ≫ ((ι ⊗ₘ ι) ▷ W) := by
    rw [MonoidalCategory.tensorHom_def]; monoidal
  have key : ((α_ D D W).inv ≫ (mD ▷ W)) ≫ (ι ▷ W) =
      psiMap R hV hp P pP pPP ι W ≫ (carrierHom R hV hp hμ pPP pP ▷ W) := by
    rw [Category.assoc, ← comp_whiskerRight, hm]
    simp only [psiMap, comp_whiskerRight, Category.assoc, reassoc_of% coh]
  have hmat : BimCat.mat (ι ▷ W) * BimCat.mat ((α_ D D W).inv ≫ (mD ▷ W)) =
      BimCat.tmat (M := FO R hV hp (P.tensor P) pPP) (M' := FO R hV hp P pP)
        (BimCat.mat (carrierHom R hV hp hμ pPP pP)) (1 : Matrix W.bim.ι W.bim.ι ℂ) * matPsi R hV hp P pP pPP ι W :=
    (BimCat.mat_comp _ _).symm.trans ((congrArg BimCat.mat key).trans (BimCat.mat_comp _ _))
  rw [presentCut₂_eq R hV hp P pP pPP ι W, ← Matrix.mul_assoc,
    ← presentLeft_carrierHomTo R hV hp (P.tensor P) W pPP P pP hμ, Matrix.mul_assoc, ← hmat, presentCut,
    Matrix.mul_assoc]
  rfl

end CutProduct

section WordProduct

open ReadWords Detectors

variable {D : BimCat (cornerRefFrobenius hV)} (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h x : L}
  (χ : D ⊗ read m ⟶ read m ⊗ read x) (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _)
  (χ' : read h ⊗ D ⟶ read x ⊗ read h) (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _)
  (iso : ι ≫ BimCat.adj ι = 𝟙 D) (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
  (pF : UnitCommutes z (FO R hV hp P pP)) (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
  (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
  (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g)

/-- **The padded presentations of a probe letter read its product as the carrier product** (left form; the padding of
Lemma 15.16): when the left padding change carries `1_M (m_X ⊗ 1_W) 1_H` to the product `m_D` of the cut
after the two-letter change, and the free presentation of the cut reads `m_D` as `μ`. -/
theorem wordPadding_mul_readsL₂ {μ : Matrix Y (Y × Y) ℂ} {mD : D ⊗ D ⟶ D} {mX : read x ⊗ read x ⟶ read x}
    (hcut : ∀ W : BimCat (cornerRefFrobenius hV),
      presentCut R hV hp P W pP ι * matBalL ((α_ D D W).inv ≫ (mD ▷ W)) =
        (μ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) * presentCut₂ R hV hp P W pP ι)
    (hφ : ∀ W, ((read m ◁ (mX ▷ W)) ▷ read h) ≫ padLeftMap BimCat.bimMonoidalDagger χ W (read h) =
      padLeftMap₂ BimCat.bimMonoidalDagger χ W (read h) ≫ (α_ D D ((read m ⊗ W) ⊗ read h)).inv ≫
        (mD ▷ ((read m ⊗ W) ⊗ read h))) :
    PaddingPresentations.ReadsL₂
      (PaddingPresentations.tensor (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
        (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc))
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (InducedCategory.homMk mX) (Coord.ofMat (X := ⟨Y⟩ ⊗ ⟨Y⟩) (Y := ⟨Y⟩) μ) := by
  refine PaddingPresentations.readsL₂_of_hom (fun A => ?_)
  have hT := wordPadding_tensor_presL R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc A
  have m1 : padMatL (padLeftMap BimCat.bimMonoidalDagger χ (SymPlGH.Decision.Spaces.Words.real read A) (read h)) *
      BimCat.mat ((read m ◁ (mX ▷ SymPlGH.Decision.Spaces.Words.real read A)) ▷ read h) =
      matBalL ((α_ D D ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h)).inv ≫
          (mD ▷ ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h))) *
        BimCat.mat (padLeftMap₂ BimCat.bimMonoidalDagger χ (SymPlGH.Decision.Spaces.Words.real read A) (read h)) :=
    (BimCat.mat_comp _ _).symm.trans ((congrArg BimCat.mat (hφ _)).trans (BimCat.mat_comp _ _))
  ext1
  rw [Coord.mat_comp, Coord.mat_comp, hT]
  change padPresentL R hV hp P pP ι χ (SymPlGH.Decision.Spaces.Words.real read A) (read h) *
      BimCat.mat ((read m ◁ (mX ▷ SymPlGH.Decision.Spaces.Words.real read A)) ▷ read h) =
    (μ ⊗ₖ (1 : Matrix ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h).bim.ι
        ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h).bim.ι ℂ)) *
      (presentCut₂ R hV hp P ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h) pP ι *
        matBalL (padLeftMap₂ BimCat.bimMonoidalDagger χ (SymPlGH.Decision.Spaces.Words.real read A) (read h)))
  rw [padPresentL, Matrix.mul_assoc, m1, ← Matrix.mul_assoc, hcut]
  exact Matrix.mul_assoc _ _ _

/-- **The padded presentations of a probe letter read its unit as the vector of the opened seed** (left form; the
padding of Lemma 15.16): when the Morita factor carries the unit of the cut, whose image is the seed of `w` cut by
the
position, to the unit of the probe. -/
theorem wordPadding_unit_readsL₂ {w : Matrix Y Unit ℂ} (hw : (carrierData R P hV hp pP).PassesLiterally w)
    (ηD : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D) (ηX : 𝟙_ (Words read) ⟶ .letter x)
    (hD : ηD ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft z (FO R hV hp P pP))
    (hunit : (ρ_ (read m)).hom ≫ (λ_ (read m)).inv ≫ (ηD ▷ read m) ≫ χ = read m ◁ ηX.hom) :
    PaddingPresentations.ReadsL₂ (PaddingPresentations.unit lc rc)
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc) ηX
      (Coord.ofMat (X := 𝟙_ Coord) (Y := ⟨Y⟩) w) := by
  refine PaddingPresentations.readsL₂_of_hom (fun A => ?_)
  have hu := wordPadding_unitL R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc hw ηD ηX hD hunit A
  have e2 : (BimCat.wordCoordReading read).map ((.letter m ◁ (λ_ A).hom) ▷ .letter h) ≫
      (BimCat.wordCoordReading read).map ((.letter m ◁ ((λ_ A).inv ≫ (ηX ▷ A))) ▷ .letter h) =
      (BimCat.wordCoordReading read).map ((.letter m ◁ (ηX ▷ A)) ▷ .letter h) := by
    rw [PadCoordReading.map_pad_comp, Iso.hom_inv_id_assoc]
  rw [← e2, Category.assoc]
  simp only [PaddingPresentations.unit, padIso, Iso.trans_hom, Iso.symm_hom, PadCoordReading.mapIso_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  congr 1
  ext1
  refine hu.trans ?_
  ext p a
  simp only [PaddingData.leftCol, Coord.mat_comp, Coord.mat_leftUnitor_inv, Coord.mul_permMatrix]
  rfl

end WordProduct

section ExtShore

open ReadWords Detectors

variable {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))))
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))} {τ : Type} (Sh : Shores act' τ)
  (s : τ) (ι : (Sh.sh s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
  (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh s).S.G.p (FO R hV hp P pP))
  (pF : UnitCommutes (Sh.sh s).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh s).S.A.SnakeDual)

/-- **The padding at a shore with the projection letters reads the product of its probe as the carrier product**
(the padding of Lemma 15.16): when the product of the cut is carried by `ι` to the opened product of a carrier
map `μ : P ⊗ P → P`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_mul_readsL₂ {μ : Matrix Y (Y × Y) ℂ}
    (hμ : CodeFamily.Carrier.Hom (P.tensor P) P μ)
    (hm : (Sh.sh s).S.X.DF.mul ≫ ι =
      (ι ⊗ₘ ι) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP) :
    PaddingPresentations.ReadsL₂
      (PaddingPresentations.tensor (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd)
        (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd))
      (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd)
      (InducedCategory.homMk (Sh.sh s).S.X.mulP) (Coord.ofMat (X := ⟨Y⟩ ⊗ ⟨Y⟩) (Y := ⟨Y⟩) μ) :=
  wordPadding_mul_readsL₂ R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e)
    (presentCut_mul R hV hp P pP pPP ι hμ hm)
    (fun W => (Sh.sh s).S.X.padLeftMap_mulP (Sh.sh s).S.he W (Sh.sh s).S.A.Md)

/-- **The padding at a shore with the projection letters reads the unit of its probe as the vector of the opened
seed** (the padding of Lemma 15.16): when the unit of the cut is carried by `ι` to the seed of `w` cut by the
position. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_unit_readsL₂ {w : Matrix Y Unit ℂ}
    (hw : (carrierData R P hV hp pP).PassesLiterally w)
    (hD : (Sh.sh s).S.X.DF.unit ≫ ι =
      (carrierData R P hV hp pP).seed hw ≫ unitLeft (Sh.sh s).S.G.p (FO R hV hp P pP)) :
    PaddingPresentations.ReadsL₂
      (PaddingPresentations.unit (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
        (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e))
      (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd)
      (InducedCategory.homMk (Sh.sh s).S.X.unitP) (Coord.ofMat (X := 𝟙_ Coord) (Y := ⟨Y⟩) w) :=
  wordPadding_unit_readsL₂ R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e) hw
    (Sh.sh s).S.X.DF.unit (InducedCategory.homMk (Sh.sh s).S.X.unitP) hD
    (by
      have e := (Sh.sh s).S.X.whiskerLeft_unitPL (Sh.sh s).S.he
      simp only [EndAlgebra.FrobeniusProbe.unitPhiL, Category.assoc] at e
      exact e.symm)

end ExtShore

end SymPlGH.Evaluation.Odd.Fine
