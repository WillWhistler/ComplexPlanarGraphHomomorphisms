module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCablePasses
public import SymPlGH.Evaluation.Odd.Record.StrandCableNatural

/-!
# The host passing a letter by the record cable of its two strands (Lemmas 15.16 and 15.17)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 15.16 (the passage of the host is the cable of the strands of its two vacua).

* `cable_comp_adjoint_cable`: in a monoidal category, **the cable of two partial isometries followed by the cable of
  their adjoints is the projection of the two strands** beside the letter;
* `RecordDatum.wordRd_strandCable`: the reading of the record cable of two strands (`RecordDatum.strandCable`);
* `RecordDatum.RecordVacua.blockCable_eq_strandCable`: **for block passages absorbing the projections of the blocks,
  the record cable of the blocks with their projections reads as the cable of the block passages**
  (`RecordVacua.blockCable`);
* `RecordDatum.RecordVacua.turnedCut_element_of_strands`: the turned actions of the host on the unit cut by a block are
  the actions of one element of the middle pair (`RecordVacua.turnedCut_element`), when the passages of the host
  through `d` and `dᵛ` after the projection of the vacuum are the record cables of the blocks with projections `P_t`,
  `P_f`, the block passages are partial isometries with these projections, and the projection of the vacuum lies under
  the projection `P_t ⊗ P_f` of the two blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Monoidal

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B₁ B₂ Y : C}

/-- **The cable of two partial isometries followed by the cable of their adjoints is the projection of the two
strands** beside the letter: for `p_i q_i = P_i ▷ Y` and `q_i p_i = Y ◁ P_i`. -/
theorem cable_comp_adjoint_cable {p₁ : B₁ ⊗ Y ⟶ Y ⊗ B₁} {p₂ : B₂ ⊗ Y ⟶ Y ⊗ B₂} {q₁ : Y ⊗ B₁ ⟶ B₁ ⊗ Y}
    {q₂ : Y ⊗ B₂ ⟶ B₂ ⊗ Y} {P₁ : B₁ ⟶ B₁} {P₂ : B₂ ⟶ B₂} (h₁ : p₁ ≫ q₁ = P₁ ▷ Y) (h₂ : p₂ ≫ q₂ = P₂ ▷ Y) :
    ((α_ B₁ B₂ Y).hom ≫ (B₁ ◁ p₂) ≫ (α_ B₁ Y B₂).inv ≫ (p₁ ▷ B₂) ≫ (α_ Y B₁ B₂).hom) ≫
        ((α_ Y B₁ B₂).inv ≫ (q₁ ▷ B₂) ≫ (α_ B₁ Y B₂).hom ≫ (B₁ ◁ q₂) ≫ (α_ B₁ B₂ Y).inv) =
      (P₁ ⊗ₘ P₂) ▷ Y := by
  have e1 : ((α_ B₁ B₂ Y).hom ≫ (B₁ ◁ p₂) ≫ (α_ B₁ Y B₂).inv ≫ (p₁ ▷ B₂) ≫ (α_ Y B₁ B₂).hom) ≫
        ((α_ Y B₁ B₂).inv ≫ (q₁ ▷ B₂) ≫ (α_ B₁ Y B₂).hom ≫ (B₁ ◁ q₂) ≫ (α_ B₁ B₂ Y).inv) =
      (α_ B₁ B₂ Y).hom ≫ (B₁ ◁ p₂) ≫ (α_ B₁ Y B₂).inv ≫ ((p₁ ≫ q₁) ▷ B₂) ≫ (α_ B₁ Y B₂).hom ≫
        (B₁ ◁ q₂) ≫ (α_ B₁ B₂ Y).inv := by
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  have e2 : (B₁ ◁ p₂) ≫ (α_ B₁ Y B₂).inv ≫ ((P₁ ▷ Y) ▷ B₂) ≫ (α_ B₁ Y B₂).hom =
      (P₁ ▷ (B₂ ⊗ Y)) ≫ (B₁ ◁ p₂) := by
    rw [← MonoidalCategory.associator_inv_naturality_left_assoc, Iso.inv_hom_id, Category.comp_id,
      ← whisker_exchange]
  rw [e1, h₁, reassoc_of% e2, ← MonoidalCategory.whiskerLeft_comp_assoc, h₂]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight]
  monoidal

/-- **The cable of two strands with their projections is the cable of the passages** when the passages absorb the
projections: `(P₁ ▷ Y) p₁ = p₁` and `p₂ (Y ◁ P₂) = p₂`. -/
theorem cable_absorb {p₁ : B₁ ⊗ Y ⟶ Y ⊗ B₁} {p₂ : B₂ ⊗ Y ⟶ Y ⊗ B₂} {P₁ : B₁ ⟶ B₁} {P₂ : B₂ ⟶ B₂}
    (h₁ : (P₁ ▷ Y) ≫ p₁ = p₁) (h₂ : p₂ ≫ (Y ◁ P₂) = p₂) :
    (α_ B₁ B₂ Y).hom ≫ (P₁ ⊗ₘ p₂) ≫ (α_ B₁ Y B₂).inv ≫ (p₁ ⊗ₘ P₂) ≫ (α_ Y B₁ B₂).hom =
      (α_ B₁ B₂ Y).hom ≫ (B₁ ◁ p₂) ≫ (α_ B₁ Y B₂).inv ≫ (p₁ ▷ B₂) ≫ (α_ Y B₁ B₂).hom := by
  calc (α_ B₁ B₂ Y).hom ≫ (P₁ ⊗ₘ p₂) ≫ (α_ B₁ Y B₂).inv ≫ (p₁ ⊗ₘ P₂) ≫ (α_ Y B₁ B₂).hom
      = (α_ B₁ B₂ Y).hom ≫ (B₁ ◁ p₂) ≫ (α_ B₁ Y B₂).inv ≫ (((P₁ ▷ Y) ≫ p₁) ▷ B₂) ≫ ((Y ⊗ B₁) ◁ P₂) ≫
          (α_ Y B₁ B₂).hom := by
        rw [MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        monoidal
    _ = (α_ B₁ B₂ Y).hom ≫ (B₁ ◁ (p₂ ≫ (Y ◁ P₂))) ≫ (α_ B₁ Y B₂).inv ≫ (p₁ ▷ B₂) ≫ (α_ Y B₁ B₂).hom := by
        rw [h₁, ← whisker_exchange_assoc]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
    _ = _ := by rw [h₂]

end Monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The reading of the record cable of two strands.** -/
theorem wordRd_strandCable {a b u : List (Fin R.letters)} {Pa : R.OMap a a} {La : R.OMap (a ++ u) (u ++ a)}
    {Pb : R.OMap b b} {Lb : R.OMap (b ++ u) (u ++ b)} (hPa : R.OBimod laws Pa) (hLa : R.OBimod laws La)
    (hPb : R.OBimod laws Pb) (hLb : R.OBimod laws Lb) :
    wordRd laws (strandCable laws Pa La Pb Lb) =
      eqToHom (congrArg (WordCat.mk (laws := laws)) (List.append_assoc a b u)) ≫
        (wordRd laws Pa ⊗ₘ wordRd laws Lb) ≫
          eqToHom (congrArg (WordCat.mk (laws := laws)) (List.append_assoc a u b).symm) ≫
            (wordRd laws La ⊗ₘ wordRd laws Pb) ≫
              eqToHom (congrArg (WordCat.mk (laws := laws)) (List.append_assoc u a b)) := by
  unfold strandCable
  rw [wordRd_ocast, wordRd_ocomp laws (obimod_otensor hPa hLb)
      (obimod_ocast _ _ (obimod_otensor hLa hPb)), wordRd_ocast, wordRd_otensor laws hPa hLb,
    wordRd_otensor laws hLa hPb]
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]

namespace RecordVacua

set_option hygiene false in
local notation "Bw" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

/-- **The record cable of the blocks with their projections reads as the cable of the block passages** when the
passages absorb the projections. -/
theorem blockCable_eq_strandCable {d : Fin R.letters} (c : Fin R.letters)
    {Pt Pf : R.OMap [d, R.dual d, d, R.dual d] [d, R.dual d, d, R.dual d]}
    {p₁ p₂ : R.OMap ([d, R.dual d, d, R.dual d] ++ [c]) ([c] ++ [d, R.dual d, d, R.dual d])}
    (hPt : R.OBimod laws Pt) (hPf : R.OBimod laws Pf) (hp₁ : R.OBimod laws p₁) (hp₂ : R.OBimod laws p₂)
    (h₁ : (wordRd laws Pt ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws p₁ = wordRd laws p₁)
    (h₂ : wordRd laws p₂ ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws Pf) = wordRd laws p₂) :
    wordRd laws (strandCable laws Pt p₁ Pf p₂) = blockCable c (wordRd laws p₁) (wordRd laws p₂) := by
  rw [wordRd_strandCable hPt hp₁ hPf hp₂]
  exact cable_absorb (B₁ := Bw) (B₂ := Bw) (Y := (⟨[c]⟩ : WordCat laws)) h₁ h₂

variable {X : RecordVacua laws} (hX : X.RecordLaws) {d : Fin R.letters} {B : X.BlockLetterActs d} (hB : B.Obimod)
  (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
include hX hB hε

/-- **The turned actions of the host on the unit cut by a block are the actions of one element of the middle pair**,
when the passages of the host through `d` and `dᵛ` after the projection of the vacuum are the record cables of the
blocks with projections `Pj true`, `Pj false`, the block passages are partial isometries with these projections
absorbing them, the projection of the vacuum lies under the projection of the two blocks, and the passage of the first
block is natural for the chart action of the second through crosses `c`, `c'` agreeing on the cut unit. -/
theorem turnedCut_element_of_strands (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (Pj : Bool → R.OMap [d, R.dual d, d, R.dual d] [d, R.dual d, d, R.dual d]) (hPj : ∀ b, R.OBimod laws (Pj b))
    (hS : (X.rE v ▷ (⟨[d]⟩ : WordCat laws)) ≫ X.rP v d =
      (X.rE v ▷ (⟨[d]⟩ : WordCat laws)) ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ [d]) hH)) ≫
        wordRd laws (strandCable laws (Pj true) (B.passD v true) (Pj false) (B.passD v false)) ≫
          eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([d] ++ ·) hH.symm)))
    (hSv : (X.rE v ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫ X.rP v (R.dual d) =
      (X.rE v ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫
        eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ [R.dual d]) hH)) ≫
        wordRd laws (strandCable laws (Pj true) (B.passDv v true) (Pj false) (B.passDv v false)) ≫
          eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([R.dual d] ++ ·) hH.symm)))
    (ha₁ : ∀ b, (wordRd laws (Pj b) ▷ (⟨[d]⟩ : WordCat laws)) ≫ wordRd laws (B.passD v b) = wordRd laws (B.passD v b))
    (ha₂ : ∀ b, wordRd laws (B.passD v b) ≫ ((⟨[d]⟩ : WordCat laws) ◁ wordRd laws (Pj b)) = wordRd laws (B.passD v b))
    (hv₁ : ∀ b, (wordRd laws (Pj b) ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫ wordRd laws (B.passDv v b) =
      wordRd laws (B.passDv v b))
    (hv₂ : ∀ b, wordRd laws (B.passDv v b) ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ wordRd laws (Pj b)) =
      wordRd laws (B.passDv v b))
    (hvu : ∀ b, wordRd laws (B.passDv v b) ≫ (wordDagger laws).adjoint (wordRd laws (B.passDv v b)) =
      wordRd laws (Pj b) ▷ (⟨[R.dual d]⟩ : WordCat laws))
    (hEE : X.rE v ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH) ≫
        (wordRd laws (Pj true) ⊗ₘ wordRd laws (Pj false)) =
      X.rE v ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH))
    (c c' : Bw ⊗ Bw ⟶ Bw ⊗ Bw)
    (hN : letI := P
      (Bw ◁ SymPlGH.Decision.Spaces.Pair.chartActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (B.chart v false))) ≫ wordRd laws (B.passD v true) =
      (α_ Bw (⟨[d]⟩ : WordCat laws) Bw).inv ≫ (wordRd laws (B.passD v true) ▷ Bw) ≫
        (α_ (⟨[d]⟩ : WordCat laws) Bw Bw).hom ≫ ((⟨[d]⟩ : WordCat laws) ◁ c) ≫
        (α_ (⟨[d]⟩ : WordCat laws) Bw Bw).inv ≫
        (SymPlGH.Decision.Spaces.Pair.chartActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (B.chart v false)) ▷ Bw))
    (hN' : letI := P
      (SymPlGH.Decision.Spaces.Pair.chartActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (B.chart v true)) ▷ Bw) ≫
        (wordDagger laws).adjoint (wordRd laws (B.passDv v false)) =
      (α_ Bw (⟨[R.dual d]⟩ : WordCat laws) Bw).hom ≫
        (Bw ◁ (wordDagger laws).adjoint (wordRd laws (B.passDv v false))) ≫
        (α_ Bw Bw (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ (c' ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫
        (α_ Bw Bw (⟨[R.dual d]⟩ : WordCat laws)).hom ≫
        (Bw ◁ SymPlGH.Decision.Spaces.Pair.chartActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (B.chart v true))))
    (hc : blockImage v hH (X.rU v ≫ X.rQ v i) ≫ c = blockImage v hH (X.rU v ≫ X.rQ v i) ≫ c') :
    letI := P
    (λ_ (⟨[d]⟩ : WordCat laws)).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ (⟨[d]⟩ : WordCat laws)) ≫
        wordRd laws (X.turnedSideRU B v hH) =
        SymPlGH.Decision.Spaces.Pair.elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (blockImage v hH (X.rU v ≫ X.rQ v i) ≫
            SymPlGH.Decision.Spaces.Pair.twoBlockChart (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ c
              (wordRd laws (B.chart v true)) (wordRd laws (B.chart v false))) ∧
      (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫
          wordRd laws (X.turnedSideLU B v hH) =
        SymPlGH.Decision.Spaces.Pair.elementActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (blockImage v hH (X.rU v ≫ X.rQ v i) ≫
            SymPlGH.Decision.Spaces.Pair.twoBlockChart (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ c
              (wordRd laws (B.chart v true)) (wordRd laws (B.chart v false))) := by
  have e1 := blockCable_eq_strandCable d (hPj true) (hPj false) (hB.passD v true) (hB.passD v false) (ha₁ true)
    (ha₂ false)
  have e2 := blockCable_eq_strandCable (R.dual d) (hPj true) (hPj false) (hB.passDv v true) (hB.passDv v false)
    (hv₁ true) (hv₂ false)
  rw [e1] at hS
  rw [e2] at hSv
  have hu := cable_comp_adjoint_cable (B₁ := Bw) (B₂ := Bw) (Y := (⟨[R.dual d]⟩ : WordCat laws)) (hvu true)
    (hvu false)
  rw [← adjoint_blockCable] at hu
  have hE : blockImage v hH (X.rU v ≫ X.rQ v i) ≫ (wordRd laws (Pj true) ⊗ₘ wordRd laws (Pj false)) =
      blockImage v hH (X.rU v ≫ X.rQ v i) := by
    have ha : X.rU v ≫ X.rQ v i = (X.rU v ≫ X.rQ v i) ≫ X.rE v := by rw [Category.assoc, hX.Q_supp]
    unfold blockImage
    rw [ha, Category.assoc, Category.assoc, Category.assoc, hEE]
    simp only [Category.assoc]
  exact turnedCut_element hX hB P hε v i hH hS hSv _ hu hE c c' hN hN' hc

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
