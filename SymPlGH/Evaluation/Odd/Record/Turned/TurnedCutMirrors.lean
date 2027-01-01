module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedPairs
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedBlockMatesOf
public import SymPlGH.Decision.Spaces.Pair.PairWordMates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mirror laws of the turned fused actions of the cut unit of a block (Section 15)

Lemma 15.17 (the turned actions on `[d, dᵛ]` directly, on `[dᵛ, d]` through the half-passage),
Lemmas 15.17 and 15.18.

* `unit_act_pairL`, `unit_act_pairR`, `unit_act_passAct`, `unit_act_backAct`: an element beside a pair word acts by
  the pair forms on one letter of the pair; through the passage over the other letter when the element passes it;
* `RecordVacua.cutUnit_pass_adjoint`: **the unit cut by a block returns over every letter by the adjoint passage**
  (`pass_unit`, `pass_cut`, `pass_unitary`);
* `RecordVacua.cutUnit_turnedSideR`, `RecordVacua.cutUnit_turnedSideL`: the turned actions cut by the block on the cut
  unit are the scaled uncut ones;
* `RecordVacua.cutUnit_turnedFusedLact`, `RecordVacua.cutUnit_turnedFusedRact`: **the turned fused actions of the cut
  unit act on one letter of the pair word**, the left one on `d` and the right one on `dᵛ`;
* `RecordVacua.turnedFused_mirrors`: **the mirror laws of the turned fused actions of the cut unit**: when the uncut
  turned actions of the host on the cut unit are the right and left actions of one element `u` of the middle pair
  whose right action is self-adjoint, and the scale is real, the left turned fused action is the adjoint of the mate of
  the right one and conversely, for the nested pairing of the pair word (`RecordDatum.fusedSelfPairing`) of a pairing
  of `[dᵛ]` with `[d]` and its transpose.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair (elementActR elementActL elementActRStar pairWord_mirrors_false
  pairWord_mirrors_true)

section PairForms

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {H x y : C} (a : 𝟙_ C ⟶ H)

/-- **An element beside a pair word acts on its first letter by the pair form.** -/
theorem unit_act_pairL (l : H ⊗ x ⟶ x) :
    (λ_ (x ⊗ y)).inv ≫ (a ▷ (x ⊗ y)) ≫ pairL l y = ((λ_ x).inv ≫ (a ▷ x) ≫ l) ▷ y := by
  unfold pairL
  simp only [MonoidalCategory.comp_whiskerRight]
  monoidal

/-- **An element beside a pair word acts on its last letter by the pair form.** -/
theorem unit_act_pairR (r : y ⊗ H ⟶ y) :
    (ρ_ (x ⊗ y)).inv ≫ ((x ⊗ y) ◁ a) ≫ pairR x r = x ◁ ((ρ_ y).inv ≫ (y ◁ a) ≫ r) := by
  unfold pairR
  simp only [MonoidalCategory.whiskerLeft_comp]
  monoidal

/-- **An element passing the first letter acts on the last one through the passage.** -/
theorem unit_act_passAct {px : H ⊗ x ⟶ x ⊗ H} (K : H ⊗ y ⟶ y)
    (h : (a ▷ x) ≫ px = (λ_ x).hom ≫ (ρ_ x).inv ≫ (x ◁ a)) :
    (λ_ (x ⊗ y)).inv ≫ (a ▷ (x ⊗ y)) ≫ passAct px K = x ◁ ((λ_ y).inv ≫ (a ▷ y) ≫ K) := by
  calc (λ_ (x ⊗ y)).inv ≫ (a ▷ (x ⊗ y)) ≫ passAct px K
      = (λ_ (x ⊗ y)).inv ≫ (α_ (𝟙_ C) x y).inv ≫ (((a ▷ x) ≫ px) ▷ y) ≫ (α_ x H y).hom ≫ (x ◁ K) := by
        unfold passAct
        simp only [MonoidalCategory.comp_whiskerRight]
        monoidal
    _ = (λ_ (x ⊗ y)).inv ≫ (α_ (𝟙_ C) x y).inv ≫ (((λ_ x).hom ≫ (ρ_ x).inv ≫ (x ◁ a)) ▷ y) ≫
          (α_ x H y).hom ≫ (x ◁ K) := by rw [h]
    _ = x ◁ ((λ_ y).inv ≫ (a ▷ y) ≫ K) := by
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
        monoidal

/-- **An element returning over the last letter acts on the first one through the return.** -/
theorem unit_act_backAct {py' : y ⊗ H ⟶ H ⊗ y} (K : x ⊗ H ⟶ x)
    (h : (y ◁ a) ≫ py' = (ρ_ y).hom ≫ (λ_ y).inv ≫ (a ▷ y)) :
    (ρ_ (x ⊗ y)).inv ≫ ((x ⊗ y) ◁ a) ≫ backAct py' K = ((ρ_ x).inv ≫ (x ◁ a) ≫ K) ▷ y := by
  calc (ρ_ (x ⊗ y)).inv ≫ ((x ⊗ y) ◁ a) ≫ backAct py' K
      = (ρ_ (x ⊗ y)).inv ≫ (α_ x y (𝟙_ C)).hom ≫ (x ◁ ((y ◁ a) ≫ py')) ≫ (α_ x H y).inv ≫ (K ▷ y) := by
        unfold backAct
        simp only [MonoidalCategory.whiskerLeft_comp]
        monoidal
    _ = (ρ_ (x ⊗ y)).inv ≫ (α_ x y (𝟙_ C)).hom ≫ (x ◁ ((ρ_ y).hom ≫ (λ_ y).inv ≫ (a ▷ y))) ≫
          (α_ x H y).inv ≫ (K ▷ y) := by rw [h]
    _ = ((ρ_ x).inv ≫ (x ◁ a) ≫ K) ▷ y := by
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
        monoidal

end PairForms

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} (hX : X.RecordLaws)
include hX

/-- **The unit cut by a block returns over every letter by the adjoint passage.** -/
theorem cutUnit_pass_adjoint (v : X.V) (i : X.ι v) (c : Fin R.letters) :
    ((⟨[c]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫ (wordDagger laws).adjoint (X.rP v c) =
      (ρ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (λ_ (⟨[c]⟩ : WordCat laws)).inv ≫
        ((X.rU v ≫ X.rQ v i) ▷ (⟨[c]⟩ : WordCat laws)) := by
  have hcut : (wordDagger laws).adjoint (X.rP v c) ≫ (X.rQ v i ▷ (⟨[c]⟩ : WordCat laws)) =
      ((⟨[c]⟩ : WordCat laws) ◁ X.rQ v i) ≫ (wordDagger laws).adjoint (X.rP v c) := by
    have h := congrArg (wordDagger laws).adjoint (hX.pass_cut c v i)
    rw [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerRight,
      (wordDagger laws).adjoint_whiskerLeft, hX.Q_adj] at h
    exact h
  have hu : ((⟨[c]⟩ : WordCat laws) ◁ X.rU v) ≫ (wordDagger laws).adjoint (X.rP v c) =
      (ρ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (λ_ (⟨[c]⟩ : WordCat laws)).inv ≫ (X.rU v ▷ (⟨[c]⟩ : WordCat laws)) := by
    have h1 : X.rU v ▷ (⟨[c]⟩ : WordCat laws) =
        (X.rU v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c ≫ (wordDagger laws).adjoint (X.rP v c) := by
      rw [hX.pass_unitary, ← MonoidalCategory.comp_whiskerRight, hX.unit_supp]
    rw [h1, reassoc_of% (hX.pass_unit c v)]
    simp
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hcut, reassoc_of% hu,
    MonoidalCategory.comp_whiskerRight]

variable {d : Fin R.letters} {B : X.BlockLetterActs d} (hB : B.Obimod) (ξ : L.K)
include hB

/-- **The turned left action on `d` cut by a block, on the cut unit**, is the scaled uncut action. -/
theorem cutUnit_turnedSideR (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    (λ_ (⟨[d]⟩ : WordCat laws)).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ (⟨[d]⟩ : WordCat laws)) ≫
        wordRd laws (X.turnedSideR B ξ v i hH) =
      L.complexEmbedding ξ • ((λ_ (⟨[d]⟩ : WordCat laws)).inv ≫
        ((X.rU v ≫ X.rQ v i) ▷ (⟨[d]⟩ : WordCat laws)) ≫ wordRd laws (X.turnedSideRU B v hH)) := by
  have ha : ((X.rU v ≫ X.rQ v i) ▷ (⟨[d]⟩ : WordCat laws)) ≫ (X.rQ v i ▷ (⟨[d]⟩ : WordCat laws)) ≫
      (X.rE v ▷ (⟨[d]⟩ : WordCat laws)) = (X.rU v ≫ X.rQ v i) ▷ (⟨[d]⟩ : WordCat laws) := by
    simp only [← MonoidalCategory.comp_whiskerRight, Category.assoc, hX.Q_supp, hX.Q_idem]
  rw [wordRd_turnedSideR_eq hX hB v i hH, wholeTurnedR]
  simp only [Linear.comp_smul]
  rw [reassoc_of% ha]

/-- **The turned right action on `dᵛ` cut by a block, on the cut unit**, is the scaled uncut action. -/
theorem cutUnit_turnedSideL (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v j)) ≫
        wordRd laws (X.turnedSideL B ξ v j hH) =
      L.complexEmbedding ξ • ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v j)) ≫ wordRd laws (X.turnedSideLU B v hH)) := by
  have ha : ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v j)) ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ X.rQ v j) ≫
      ((⟨[R.dual d]⟩ : WordCat laws) ◁ X.rE v) = (⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v j) := by
    simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc, hX.Q_supp, hX.Q_idem]
  rw [wordRd_turnedSideL_eq hX hB v j hH, wholeTurnedL]
  simp only [Linear.comp_smul]
  rw [reassoc_of% ha]

/-- **The left turned fused action of the cut unit acts on the letter `d` of the pair word.** -/
theorem cutUnit_turnedFusedLact (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ((λ_ (⟨[fusedX R d true, fusedY R d true]⟩ : WordCat laws)).inv ≫
        ((X.rU v ≫ X.rQ v i) ▷ (⟨[fusedX R d true, fusedY R d true]⟩ : WordCat laws)) ≫
          wordRd laws (X.turnedFusedLact B ξ v i hH true) =
        ((λ_ (⟨[d]⟩ : WordCat laws)).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ (⟨[d]⟩ : WordCat laws)) ≫
          wordRd laws (X.turnedSideR B ξ v i hH)) ▷ (⟨[R.dual d]⟩ : WordCat laws)) ∧
    ((λ_ (⟨[fusedX R d false, fusedY R d false]⟩ : WordCat laws)).inv ≫
        ((X.rU v ≫ X.rQ v i) ▷ (⟨[fusedX R d false, fusedY R d false]⟩ : WordCat laws)) ≫
          wordRd laws (X.turnedFusedLact B ξ v i hH false) =
        (⟨[R.dual d]⟩ : WordCat laws) ◁ ((λ_ (⟨[d]⟩ : WordCat laws)).inv ≫
          ((X.rU v ≫ X.rQ v i) ▷ (⟨[d]⟩ : WordCat laws)) ≫ wordRd laws (X.turnedSideR B ξ v i hH))) := by
  constructor
  · rw [wordRd_turnedFusedLact_true hB]
    exact unit_act_pairL (x := (⟨[d]⟩ : WordCat laws)) (y := (⟨[R.dual d]⟩ : WordCat laws)) _ _
  · rw [wordRd_turnedFusedLact_false hB]
    exact unit_act_passAct (x := (⟨[R.dual d]⟩ : WordCat laws)) (y := (⟨[d]⟩ : WordCat laws)) _ _
      (cutUnit_pass hX v i (R.dual d))

/-- **The right turned fused action of the cut unit acts on the letter `dᵛ` of the pair word.** -/
theorem cutUnit_turnedFusedRact (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ((ρ_ (⟨[fusedX R d true, fusedY R d true]⟩ : WordCat laws)).inv ≫
        ((⟨[fusedX R d true, fusedY R d true]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v j)) ≫
          wordRd laws (X.turnedFusedRact B ξ v j hH true) =
        (⟨[d]⟩ : WordCat laws) ◁ ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
          ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v j)) ≫ wordRd laws (X.turnedSideL B ξ v j hH))) ∧
    ((ρ_ (⟨[fusedX R d false, fusedY R d false]⟩ : WordCat laws)).inv ≫
        ((⟨[fusedX R d false, fusedY R d false]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v j)) ≫
          wordRd laws (X.turnedFusedRact B ξ v j hH false) =
        ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v j)) ≫
          wordRd laws (X.turnedSideL B ξ v j hH)) ▷ (⟨[d]⟩ : WordCat laws)) := by
  constructor
  · rw [wordRd_turnedFusedRact_true hB]
    exact unit_act_pairR (x := (⟨[d]⟩ : WordCat laws)) (y := (⟨[R.dual d]⟩ : WordCat laws)) _ _
  · rw [wordRd_turnedFusedRact_false hB]
    exact unit_act_backAct (x := (⟨[R.dual d]⟩ : WordCat laws)) (y := (⟨[d]⟩ : WordCat laws)) _ _
      (cutUnit_pass_adjoint hX v j d)

/-- **The mirror laws of the turned fused actions of the cut unit** (Section 15): when the uncut turned
actions of the host on the unit cut by the block `i` are the right and left actions of one element `u` of the middle
pair `[dᵛ, d]`, the right action of `u` is self-adjoint and the scale is real, then on each side `b` the left turned
fused action of the cut unit is the adjoint of the mate of the right one and conversely, for a pairing of the pair word
with itself equal to the nested pairing of a pairing `P` of `[dᵛ]` with `[d]` and its transpose `Q`. -/
theorem turnedFused_mirrors (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (Q : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (hQη : Q.coevaluation' = (wordDagger laws).adjoint P.evaluation')
    (hQε : Q.evaluation' = (wordDagger laws).adjoint P.coevaluation')
    (u : 𝟙_ (WordCat laws) ⟶ (⟨[R.dual d]⟩ : WordCat laws) ⊗ ⟨[d]⟩)
    (hRU : (λ_ (⟨[d]⟩ : WordCat laws)).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ (⟨[d]⟩ : WordCat laws)) ≫
      wordRd laws (X.turnedSideRU B v hH) = elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ u)
    (hLU : (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫
      wordRd laws (X.turnedSideLU B v hH) = elementActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ u)
    (hstar : elementActRStar (wordDagger laws) (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ u =
      elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ u)
    (hξ : Star.star (L.complexEmbedding ξ) = L.complexEmbedding ξ) (b : Bool)
    (Pr : ExactPairing (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⟨[fusedX R d b, fusedY R d b]⟩)
    (hPr : Pr = fusedSelfPairing d Q P b) :
    letI : HasRightDual (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) := ⟨⟨[fusedX R d b, fusedY R d b]⟩⟩
    (λ_ _).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ _) ≫ wordRd laws (X.turnedFusedLact B ξ v i hH b) =
        (wordDagger laws).adjoint (((ρ_ _).inv ≫ (_ ◁ (X.rU v ≫ X.rQ v i)) ≫
          wordRd laws (X.turnedFusedRact B ξ v i hH b))ᘁ) ∧
      (ρ_ _).inv ≫ (_ ◁ (X.rU v ≫ X.rQ v i)) ≫ wordRd laws (X.turnedFusedRact B ξ v i hH b) =
        (wordDagger laws).adjoint (((λ_ _).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ _) ≫
          wordRd laws (X.turnedFusedLact B ξ v i hH b))ᘁ) := by
  subst hPr
  have hR := cutUnit_turnedSideR hX hB ξ v i hH
  have hL := cutUnit_turnedSideL hX hB ξ v i hH
  rw [hRU] at hR
  rw [hLU] at hL
  obtain ⟨hlt, hlf⟩ := cutUnit_turnedFusedLact hX hB ξ v i hH
  obtain ⟨hrt, hrf⟩ := cutUnit_turnedFusedRact hX hB ξ v i hH
  cases b
  · exact pairWord_mirrors_false (wordDagger laws) P Q hQη hQε _ rfl rfl u hstar _ hξ
      (hlf.trans (congrArg ((⟨[R.dual d]⟩ : WordCat laws) ◁ ·) hR))
      (hrf.trans (congrArg (· ▷ (⟨[d]⟩ : WordCat laws)) hL))
  · exact pairWord_mirrors_true (wordDagger laws) P Q hQη hQε _ rfl rfl u hstar _ hξ
      (hlt.trans (congrArg (· ▷ (⟨[R.dual d]⟩ : WordCat laws)) hR))
      (hrt.trans (congrArg ((⟨[d]⟩ : WordCat laws) ◁ ·) hL))

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
