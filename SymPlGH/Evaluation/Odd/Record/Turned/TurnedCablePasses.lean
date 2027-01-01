module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTwoBlockSides
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCutMirrors

/-!
# The cut unit passing the cables of the block passages (Lemma 15.16)

Lemma 15.16 (the passage of the host is the cable of the strands of its two vacua),
Lemma 15.17.

For a host of two blocks whose passage through a letter, after the projection of the vacuum, is the cable of the
passages of its blocks (`RecordVacua.blockCable`, the block `false` first; adjoint `RecordVacua.adjoint_blockCable`),
the image (`RecordVacua.blockImage`) of the unit cut by a block passes that cable
(`RecordVacua.cutUnit_cable`); through `dᵛ`, when the cable of the block passages is unitary on the range of a
projection fixing the cut unit, the cut unit also returns over `dᵛ` by the adjoint cable
(`RecordVacua.cutUnit_cable_adjoint`). These are the premises `hP` and `hP'` of
`RecordVacua.turnedSides_element`; with them the turned actions on the cut unit are the actions of one element of the
middle pair (`RecordVacua.turnedCut_element`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

set_option hygiene false in
local notation "Bw" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

variable {X : RecordVacua laws} (hX : X.RecordLaws) {d : Fin R.letters}
include hX

omit hX in
/-- **The cable of the block passages through a letter** `c`: the block `false` passes first, then the block
`true`. -/
def blockCable (c : Fin R.letters)
    (p₁ p₂ : (⟨[d, R.dual d, d, R.dual d] ++ [c]⟩ : WordCat laws) ⟶ ⟨[c] ++ [d, R.dual d, d, R.dual d]⟩) :
    (⟨[d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ (⟨[c]⟩ : WordCat laws) ⟶
      (⟨[c]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]⟩ :=
  (α_ Bw Bw (⟨[c]⟩ : WordCat laws)).hom ≫ (Bw ◁ p₂) ≫ (α_ Bw (⟨[c]⟩ : WordCat laws) Bw).inv ≫ (p₁ ▷ Bw) ≫
    (α_ (⟨[c]⟩ : WordCat laws) Bw Bw).hom

omit hX in
/-- The image of an element of the host on the two blocks. -/
abbrev blockImage (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (a : 𝟙_ (WordCat laws) ⟶ X.rH v) : 𝟙_ (WordCat laws) ⟶ Bw ⊗ Bw :=
  a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH)

/-- **The unit cut by a block passes the cable of the block passages** (Lemma 15.16): when the passage of the host
through `c`, after the projection of the vacuum, is the cable of the block passages, the image of the cut unit on the
two blocks passes the cable. -/
theorem cutUnit_cable (v : X.V) (i : X.ι v) (c : Fin R.letters)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (p₁ p₂ : (⟨[d, R.dual d, d, R.dual d] ++ [c]⟩ : WordCat laws) ⟶ ⟨[c] ++ [d, R.dual d, d, R.dual d]⟩)
    (hcab : (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
      (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ [c]) hH)) ≫
        blockCable c p₁ p₂ ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([c] ++ ·) hH.symm))) :
    (blockImage v hH (X.rU v ≫ X.rQ v i) ▷ (⟨[c]⟩ : WordCat laws)) ≫ blockCable c p₁ p₂ =
      (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫
        ((⟨[c]⟩ : WordCat laws) ◁ blockImage v hH (X.rU v ≫ X.rQ v i)) := by
  have ha : (X.rU v ≫ X.rQ v i) ≫ X.rE v = X.rU v ≫ X.rQ v i := by rw [Category.assoc, hX.Q_supp]
  have h1 := cutUnit_pass hX v i c
  have h2 : ((X.rU v ≫ X.rQ v i) ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
      ((X.rU v ≫ X.rQ v i) ▷ (⟨[c]⟩ : WordCat laws)) ≫
        eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ [c]) hH)) ≫
        blockCable c p₁ p₂ ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([c] ++ ·) hH.symm)) := by
    conv_lhs => rw [← ha, MonoidalCategory.comp_whiskerRight, Category.assoc, hcab]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, ha]
  have hL := whiskerRight_eqToHom_word (laws := laws) hH (X.rU v ≫ X.rQ v i) [c]
  have hR := whiskerLeft_eqToHom_word (laws := laws) hH (X.rU v ≫ X.rQ v i) [c]
  rw [h1, ← Category.assoc ((X.rU v ≫ X.rQ v i) ▷ (⟨[c]⟩ : WordCat laws)), hL] at h2
  unfold blockImage
  rw [← hR]
  calc _ = (((X.rU v ≫ X.rQ v i) ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH)) ▷ (⟨[c]⟩ : WordCat laws)) ≫
        blockCable c p₁ p₂ ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([c] ++ ·) hH.symm)) ≫
          eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([c] ++ ·) hH)) := by
        rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
    _ = _ := by
        rw [reassoc_of% h2]
        simp only [Category.assoc]

/-- **The image of the cut unit returns over a letter by the adjoint cable** when it passes the cable and the cable
is unitary on the range of a projection `E₂` of the blocks fixing the image. -/
theorem cutUnit_cable_adjoint (v : X.V) (i : X.ι v) (c : Fin R.letters)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (p₁ p₂ : (⟨[d, R.dual d, d, R.dual d] ++ [c]⟩ : WordCat laws) ⟶ ⟨[c] ++ [d, R.dual d, d, R.dual d]⟩)
    (hcab : (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
      (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ [c]) hH)) ≫
        blockCable c p₁ p₂ ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([c] ++ ·) hH.symm)))
    (E₂ : Bw ⊗ Bw ⟶ Bw ⊗ Bw)
    (hu : blockCable c p₁ p₂ ≫ (wordDagger laws).adjoint (blockCable c p₁ p₂) = E₂ ▷ (⟨[c]⟩ : WordCat laws))
    (hE : blockImage v hH (X.rU v ≫ X.rQ v i) ≫ E₂ = blockImage v hH (X.rU v ≫ X.rQ v i)) :
    ((⟨[c]⟩ : WordCat laws) ◁ blockImage v hH (X.rU v ≫ X.rQ v i)) ≫
        (wordDagger laws).adjoint (blockCable c p₁ p₂) =
      (ρ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (λ_ (⟨[c]⟩ : WordCat laws)).inv ≫
        (blockImage v hH (X.rU v ≫ X.rQ v i) ▷ (⟨[c]⟩ : WordCat laws)) := by
  have h := cutUnit_cable hX v i c hH p₁ p₂ hcab
  have h2 := congrArg (· ≫ (wordDagger laws).adjoint (blockCable c p₁ p₂)) h
  rw [Category.assoc] at h2
  rw [hu, ← MonoidalCategory.comp_whiskerRight, hE] at h2
  rw [h2]
  simp

omit hX in
/-- The adjoint of the cable of the block passages is the cable of the returns, the block `true` first. -/
theorem adjoint_blockCable (c : Fin R.letters)
    (p₁ p₂ : (⟨[d, R.dual d, d, R.dual d] ++ [c]⟩ : WordCat laws) ⟶ ⟨[c] ++ [d, R.dual d, d, R.dual d]⟩) :
    (wordDagger laws).adjoint (blockCable c p₁ p₂) =
      (α_ (⟨[c]⟩ : WordCat laws) Bw Bw).inv ≫ ((wordDagger laws).adjoint p₁ ▷ Bw) ≫
        (α_ Bw (⟨[c]⟩ : WordCat laws) Bw).hom ≫ (Bw ◁ (wordDagger laws).adjoint p₂) ≫
          (α_ Bw Bw (⟨[c]⟩ : WordCat laws)).inv := by
  have ha : ∀ A B C' : WordCat laws, (wordDagger laws).adjoint (α_ A B C').inv = (α_ A B C').hom := fun A B C' => by
    rw [← (wordDagger laws).adjoint_associator, (wordDagger laws).adjoint_adjoint]
  simp only [blockCable, (wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerLeft,
    (wordDagger laws).adjoint_whiskerRight, (wordDagger laws).adjoint_associator, ha, Category.assoc]

variable {B : X.BlockLetterActs d} (hB : B.Obimod) (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
  (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
include hB hε

/-- **The turned actions of the host on the unit cut by a block are the actions of one element of the middle pair**
(Lemmas 15.16 and 15.17): when the passages of the host through `d` and `dᵛ`, after the projection of the
vacuum, are the cables of the block passages, the cable through `dᵛ` is unitary on the range of a projection `E₂` fixing
the image `a'` of the cut unit on the blocks, and the passage of the first block is natural for the chart action of
the second through crosses `c`, `c'` agreeing on `a'`. -/
theorem turnedCut_element (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hcab : (X.rE v ▷ (⟨[d]⟩ : WordCat laws)) ≫ X.rP v d =
      (X.rE v ▷ (⟨[d]⟩ : WordCat laws)) ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ [d]) hH)) ≫
        blockCable d (wordRd laws (B.passD v true)) (wordRd laws (B.passD v false)) ≫
          eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([d] ++ ·) hH.symm)))
    (hcabv : (X.rE v ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫ X.rP v (R.dual d) =
      (X.rE v ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫
        eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ [R.dual d]) hH)) ≫
        blockCable (R.dual d) (wordRd laws (B.passDv v true)) (wordRd laws (B.passDv v false)) ≫
          eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([R.dual d] ++ ·) hH.symm)))
    (E₂ : Bw ⊗ Bw ⟶ Bw ⊗ Bw)
    (hu : blockCable (R.dual d) (wordRd laws (B.passDv v true)) (wordRd laws (B.passDv v false)) ≫
      (wordDagger laws).adjoint (blockCable (R.dual d) (wordRd laws (B.passDv v true))
        (wordRd laws (B.passDv v false))) = E₂ ▷ (⟨[R.dual d]⟩ : WordCat laws))
    (hE : blockImage v hH (X.rU v ≫ X.rQ v i) ≫ E₂ = blockImage v hH (X.rU v ≫ X.rQ v i))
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
  have hP := cutUnit_cable hX v i d hH _ _ hcab
  have hP' := cutUnit_cable_adjoint hX v i (R.dual d) hH _ _ hcabv E₂ hu hE
  rw [adjoint_blockCable] at hP'
  exact turnedSides_element B hB P hε v hH (X.rU v ≫ X.rQ v i) c c' hP hN hP' hN' hc

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
