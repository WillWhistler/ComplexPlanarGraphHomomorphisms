module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedFlips

/-!
# Realized detectors through words and cables of conjugated passages (Section 15)

Lemma 15.16 (the passage of a realized detector through a word is the cabled passage
through its realization word, restricted to the realization), Section 15 (realized detectors), Lemma 15.17 (the
passage of a code through its own word, carried to the word of its realization list).

* `Realized.Compresses.pass_word`: the passage of a realized detector through every word is the passage of the
  compressed letter passages through the word;
* `Realized.Compresses.natural_of_rincl`: a map of words compatible with the realizations is natural for the detector
  (on the passed side);
* `bitCab`: the cable of passages through the letters of a list; `bitCab_pass`: the cable of the passages of a detector
  through the letters is its passage through the word of the list; `bitCab_conj`: the cable of passages conjugated by a
  section `ι` with retraction `r` is the conjugated cable, cut by `r ι` on the source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains

universe u v

section Cables

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {U W : 𝒞} {ι : U ⟶ W} {r : W ⟶ U}

/-- **The empty cable of a conjugated passage**: cut by `r ι` on the source, the unitors of `W` are the conjugated
unitors of `U`. -/
theorem conjCab_nil :
    ((r ≫ ι) ▷ 𝟙_ 𝒞) ≫ (ρ_ W).hom ≫ (λ_ W).inv = (r ▷ 𝟙_ 𝒞) ≫ ((ρ_ U).hom ≫ (λ_ U).inv) ≫ (𝟙_ 𝒞 ◁ ι) := by
  simp only [Category.assoc]
  rw [rightUnitor_naturality_assoc, rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality]
  simp only [Category.assoc]

/-- **One step of the cable of conjugated passages** (`ι ≫ r = 𝟙`): if the cable through `T` of the passages of `W`
cut by `r ι` is the conjugated cable of `U`, so is the cable through `ℓ ⊗ T` with the conjugated passage
`(r ▷ ℓ) ≫ P ≫ (ℓ ◁ ι)` through `ℓ`. -/
theorem conjCab_cons (hι : ι ≫ r = 𝟙 U) {ℓ T : 𝒞} (P : U ⊗ ℓ ⟶ ℓ ⊗ U) {cW : W ⊗ T ⟶ T ⊗ W} {cU : U ⊗ T ⟶ T ⊗ U}
    (ih : ((r ≫ ι) ▷ T) ≫ cW = (r ▷ T) ≫ cU ≫ (T ◁ ι)) :
    ((r ≫ ι) ▷ (ℓ ⊗ T)) ≫ ((α_ W ℓ T).inv ≫ (((r ▷ ℓ) ≫ P ≫ (ℓ ◁ ι)) ▷ T) ≫ (α_ ℓ W T).hom ≫ (ℓ ◁ cW) ≫
        (α_ ℓ T W).inv) =
      (r ▷ (ℓ ⊗ T)) ≫ ((α_ U ℓ T).inv ≫ (P ▷ T) ≫ (α_ ℓ U T).hom ≫ (ℓ ◁ cU) ≫ (α_ ℓ T U).inv) ≫
        ((ℓ ⊗ T) ◁ ι) := by
  have e' : (r ≫ ι) ≫ r = r := by rw [Category.assoc, hι, Category.comp_id]
  have e'' : ι ▷ T = (ι ▷ T) ≫ ((r ≫ ι) ▷ T) := by
    rw [← comp_whiskerRight, ← Category.assoc, hι, Category.id_comp]
  have e₃ : (ι ▷ T) ≫ (r ▷ T) = 𝟙 _ := by
    rw [← comp_whiskerRight, hι, id_whiskerRight]
  calc _ = (α_ W ℓ T).inv ≫ (((((r ≫ ι) ≫ r) ▷ ℓ) ≫ P ≫ (ℓ ◁ ι)) ▷ T) ≫ (α_ ℓ W T).hom ≫ (ℓ ◁ cW) ≫
          (α_ ℓ T W).inv := by monoidal
    _ = (α_ W ℓ T).inv ≫ (((r ▷ ℓ) ≫ P) ▷ T) ≫ (α_ ℓ U T).hom ≫ (ℓ ◁ ((ι ▷ T) ≫ cW)) ≫
          (α_ ℓ T W).inv := by rw [e']; monoidal
    _ = (α_ W ℓ T).inv ≫ (((r ▷ ℓ) ≫ P) ▷ T) ≫ (α_ ℓ U T).hom ≫ (ℓ ◁ (cU ≫ (T ◁ ι))) ≫
          (α_ ℓ T W).inv := by rw [e'', Category.assoc, ih, reassoc_of% e₃]
    _ = _ := by monoidal

end Cables

section Detector

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The passage of a detector through a word with a section fixes a product on the range** (Lemma 15.17): for a
section `ι : U ⟶ W` with retraction `r`, natural for a detector on `U`, a passage `c` of `W` through itself that cut
by `r ι` is the passage of the detector through `W` conjugated by `ι`, and a product `μ` with
`(e ⊗ e) c_U μ = (e ⊗ e) μ` for the passage `c_U` of the detector through `U`, the passage `c` fixes
`a (r ⊗ r) μ ι` on the range of `r e ι`. -/
theorem conjCab_mul (X : DetectorPassage d) {W : C} {ι : X.obj ⟶ W} {r : W ⟶ X.obj} (hι : ι ≫ r = 𝟙 X.obj)
    (hn : X.Natural ι) {c : W ⊗ W ⟶ W ⊗ W} (hc : ((r ≫ ι) ▷ W) ≫ c = (r ▷ W) ≫ X.pass W ≫ (W ◁ ι))
    {e : X.obj ⟶ X.obj} {μ : X.obj ⊗ X.obj ⟶ X.obj} (hμ : (e ⊗ₘ e) ≫ X.pass X.obj ≫ μ = (e ⊗ₘ e) ≫ μ) (a : ℂ) :
    ((r ≫ e ≫ ι) ⊗ₘ (r ≫ e ≫ ι)) ≫ c ≫ (a • ((r ⊗ₘ r) ≫ μ ≫ ι)) =
      ((r ≫ e ≫ ι) ⊗ₘ (r ≫ e ≫ ι)) ≫ (a • ((r ⊗ₘ r) ≫ μ ≫ ι)) := by
  have hK : (ι ⊗ₘ ι) ≫ c = X.pass X.obj ≫ (ι ⊗ₘ ι) := by
    have h1 : (ι ▷ W) ≫ c = X.pass W ≫ (W ◁ ι) := by
      have e1 : ι ▷ W = (ι ▷ W) ≫ ((r ≫ ι) ▷ W) := by
        rw [← comp_whiskerRight, ← Category.assoc, hι, Category.id_comp]
      rw [e1, Category.assoc, hc, ← Category.assoc, ← comp_whiskerRight, hι, id_whiskerRight, Category.id_comp]
    have hn' : (X.obj ◁ ι) ≫ X.pass W = X.pass X.obj ≫ (ι ▷ X.obj) := hn
    rw [MonoidalCategory.tensorHom_def', Category.assoc, h1, reassoc_of% hn', MonoidalCategory.whisker_exchange]
  have hιι : (ι ⊗ₘ ι) ≫ (r ⊗ₘ r) = 𝟙 _ := by rw [tensorHom_comp_tensorHom, hι, id_tensorHom_id]
  have hs : (r ≫ e ≫ ι) ⊗ₘ (r ≫ e ≫ ι) = (r ⊗ₘ r) ≫ (e ⊗ₘ e) ≫ (ι ⊗ₘ ι) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  rw [hs]
  simp only [Category.assoc, Linear.comp_smul]
  rw [reassoc_of% hK, reassoc_of% hιι, reassoc_of% hμ]

end Detector

section Realized

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} {A : Realized D L} {X : DetectorPassage (AWords.dagger d A.obj)}
  {p : ∀ b, Passage d (aread A.obj X.obj) (D.letter b)}

/-- **The passage of a realized detector through every word is the passage of the compressed letter passages
through the word.** -/
theorem Realized.Compresses.pass_word (hC : A.Compresses X p) :
    ∀ T : FreeMonoidalCategory L, (X.pass T).hom = ((A.rLetters hC.rule).word T).map
  | .of l => hC.pass l
  | .unit => congrArg InducedCategory.Hom.hom X.unit
  | .tensor T T' => by
    have h := congrArg InducedCategory.Hom.hom (X.tensor T T')
    refine h.trans ?_
    change (α_ _ _ _).inv ≫ ((X.pass T).hom ▷ aread A.obj T') ≫ (α_ _ _ _).hom ≫
      (aread A.obj T ◁ (X.pass T').hom) ≫ (α_ _ _ _).inv = _
    rw [Realized.Compresses.pass_word hC T, Realized.Compresses.pass_word hC T']
    rfl

/-- **A map of words compatible with the realizations is natural for a realized detector**: if the realization of
the target after `g` is the realization of the source followed by the coherence of equal realization words. -/
theorem Realized.Compresses.natural_of_rincl (hC : A.Compresses X p) {U W : AWords A.obj} (g : U ⟶ W)
    (hUW : A.rword U = A.rword W)
    (hg : g.hom ≫ A.rincl W = A.rincl U ≫ eqToHom (congrArg D.wordObj hUW)) : X.Natural g := by
  have key : ∀ (T T' : List Bool) (h : T = T'),
      (aread A.obj X.obj ◁ eqToHom (congrArg D.wordObj h)) ≫ (D.cablePassage p T').map =
        (D.cablePassage p T).map ≫ (eqToHom (congrArg D.wordObj h) ▷ aread A.obj X.obj) := by
    intro T T' h
    subst h
    simp
  unfold DetectorPassage.Natural
  apply InducedCategory.hom_ext
  change (aread A.obj X.obj ◁ g.hom) ≫ (X.pass W).hom = (X.pass U).hom ≫ (g.hom ▷ aread A.obj X.obj)
  rw [hC.pass_word, hC.pass_word]
  have hU := A.relates_rincl hC.rule U
  have hW := A.relates_rincl hC.rule W
  unfold Passage.Relates at hU hW
  have h2 : ((aread A.obj X.obj ◁ g.hom) ≫ ((A.rLetters hC.rule).word W).map) ≫ (A.rincl W ▷ aread A.obj X.obj) =
      (((A.rLetters hC.rule).word U).map ≫ (g.hom ▷ aread A.obj X.obj)) ≫ (A.rincl W ▷ aread A.obj X.obj) := by
    simp only [Category.assoc]
    rw [← hW, ← MonoidalCategory.whiskerLeft_comp_assoc, hg, MonoidalCategory.whiskerLeft_comp_assoc,
      key (A.rword U) (A.rword W) hUW, reassoc_of% hU, ← comp_whiskerRight, ← comp_whiskerRight, hg]
  have h3 := congrArg (· ≫ (d.adjoint (A.rincl W) ▷ aread A.obj X.obj)) h2
  simp only [Category.assoc, ← comp_whiskerRight, A.rincl_iso, id_whiskerRight, Category.comp_id] at h3
  exact h3

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
