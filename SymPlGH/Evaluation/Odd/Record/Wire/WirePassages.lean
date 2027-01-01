module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireLines
public import SymPlGH.Decision.Spaces.Pair.EnvelopeEmbeddingLaws
public import SymPlGH.Decision.Compile.Bal.OddCol.Inputs
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized passages of the lift detectors through the words of the wires (Section 44)

Each detector `X` has a passage `r^X_T : X T → T X` through every product `T` of
`W` and `Wᵛ`, cabled from its passage through the letters; sums are formal, and the table carries the
detectors (Lemma 15.16).

* `aAmbientPassIso_embedding`: the passage of a detector of the ambient through a one-summand object is the image of
  the passage of its word through that word, between the tensorators of the embedding;
* `aDetector_natural_μIso`, `aDetector_natural_εIso`: **the tensorator and the unit comparison of the embedding are
  natural for every detector of the ambient**;
* `tabPassages_aDetector`: **the realized passage of a detector of the ambient through a carrier word, carried to the
  realization of the word, is the realization of the cabled passage of its word through the carrier word**, between
  the unitaries of the one-summand objects;
* `wireWords_rword`, `wireWords_rincl`: the realization words and inclusions of the lift alphabet at the words of the
  wires are the words of the chain datum and the readings `wireRead`;
* `wire_word_map`: **the passage of a lift detector through a word of the wires is the passage of the lift through
  the word of the chain datum, read through `wireRead`**;
* `wireWords_tup`: **the tuple bound at the realized passages of the lift detectors through the words of the wires**
  from the tuple bound at the realized passages of the lifts through the words of the chain datum.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile.Bal.OddCol

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section Ambient

variable {L : Type} {f : L → C}

local notation "E" => Mat_.embedding (AWords f)

/-- The passage of a detector of the ambient through a one-summand object is the image of the passage of its word
through that word, between the tensorators of the embedding. -/
theorem aAmbientPassIso_embedding {w : AWords f} (p : ALetters d f (aread f w)) (v : AWords f) :
    (aAmbientPassIso p ((E).obj v)).hom =
      (Functor.Monoidal.μIso (E) w v).hom ≫ (E).map (aWordPassIso p v).hom ≫ (Functor.Monoidal.μIso (E) v w).inv := by
  have hμ : (Functor.Monoidal.μIso (E) w v).hom = route (X := (E).obj w ⊗ (E).obj v) (Y := (E).obj (w ⊗ v))
      (Equiv.prodUnique Unit Unit) (fun _ => 𝟙 _) := rfl
  have hμ' : (Functor.Monoidal.μIso (E) v w).hom = route (X := (E).obj v ⊗ (E).obj w) (Y := (E).obj (v ⊗ w))
      (Equiv.prodUnique Unit Unit) (fun _ => 𝟙 _) := rfl
  have hπ : (E).map (aWordPassIso p v).hom = route (X := (E).obj (w ⊗ v)) (Y := (E).obj (v ⊗ w))
      (Equiv.refl _) (fun _ => (aWordPassIso p v).hom) := by
    apply Mat_.hom_ext (C := AWords f)
    rintro ⟨⟩ ⟨⟩
    exact (route_apply (C := AWords f) (X := (E).obj (w ⊗ v)) (Y := (E).obj (v ⊗ w)) (Equiv.refl _)
      (fun _ => (aWordPassIso p v).hom) PUnit.unit).symm
  rw [← Category.assoc, Iso.eq_comp_inv, hμ, hμ', hπ]
  unfold aAmbientPassIso routeIso
  dsimp only
  rw [route_trans, route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The tensorator of the embedding is natural for every detector of the ambient.** -/
theorem aDetector_natural_μIso {w : AWords f} (q : ALetters d f (aread f w)) (A B : AWords f) :
    (aDetector q).Natural (Functor.Monoidal.μIso (E) A B).hom :=
  aNatural_route (U := (E).obj A ⊗ (E).obj B) (V := (E).obj (A ⊗ B)) q (Equiv.prodUnique Unit Unit)
    (fun _ => 𝟙 _) (fun _ => DetectorPassage.natural_id _)

/-- **The unit comparison of the embedding is natural for every detector of the ambient.** -/
theorem aDetector_natural_εIso {w : AWords f} (q : ALetters d f (aread f w)) :
    (aDetector q).Natural (Functor.Monoidal.εIso (E)).hom :=
  DetectorPassage.natural_id _

variable {act' : ActualClass (AWords.dagger d f)} {G₀ : BimFunctor d F}

/-- **The realized passage of a detector of the ambient through a carrier word, carried to the realization of the
word, is the realization of the cabled passage of its word through the carrier word**, between the unitaries of the
one-summand objects. -/
theorem tabPassages_aDetector {D : ChainData (AWords.dagger d f) act'} (Tl : TwistLines D (aWordsRealization G₀ f))
    (m : ℕ) (ll : Fin m → Tl.Gl) (lw : Fin m → List Bool)
    (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ (aWordsRealization G₀ f).obj (D.wordObj (lw i)))
    {w : AWords f} (p : ALetters d f (aread f w)) (T : List Bool) :
    ((tabPassages (aAmbientRealization G₀ f) (E) (aWordsRealization G₀ f).envelopeEmbeddingIso
        (aWordsRealization G₀ f).envelopeEmbeddingIso_unitary Tl m ll lw lst (aDetector p)).pass T).map =
      (((aWordsRealization G₀ f).envelopeEmbeddingIso w).hom ▷ _) ≫
        (G₀.realizePassage (p.word (D.wordObj T))).map ≫
          (_ ◁ ((aWordsRealization G₀ f).envelopeEmbeddingIso w).inv) := by
  change (_ ◁ ((aWordsRealization G₀ f).envelopeEmbeddingIso (D.wordObj T)).inv) ≫
      (((aWordsRealization G₀ f).envelope.μ ((E).obj w) ((E).obj (D.wordObj T))).hom ≫
        (aWordsRealization G₀ f).envelope.map (aAmbientPassIso p ((E).obj (D.wordObj T))).hom ≫
        ((aWordsRealization G₀ f).envelope.μ ((E).obj (D.wordObj T)) ((E).obj w)).inv) ≫
      (((aWordsRealization G₀ f).envelopeEmbeddingIso (D.wordObj T)).hom ▷ _) = _
  rw [aAmbientPassIso_embedding]
  exact (aWordsRealization G₀ f).envelope_conj_embedding (aWordPassIso p (D.wordObj T)).hom

end Ambient

/-- **The realization of a passage read through a map of the passed words** is the realized passage read through the
realization of the map. -/
theorem _root_.SymPlGH.Decision.Spaces.Pair.BimFunctor.realizePassage_conj (G₀ : BimFunctor d F) {Xo M M' : C}
    (p : Passage d Xo M) (p' : Passage d Xo M') (r : M' ⟶ M)
    (hp : p'.map = (Xo ◁ r) ≫ p.map ≫ (d.adjoint r ▷ Xo)) :
    (G₀.realizePassage p').map = (G₀.obj Xo ◁ G₀.map r) ≫ (G₀.realizePassage p).map ≫
      (G₀.map (d.adjoint r) ▷ G₀.obj Xo) := by
  change (G₀.μ Xo M').hom ≫ G₀.map p'.map ≫ (G₀.μ M' Xo).inv =
    (G₀.obj Xo ◁ G₀.map r) ≫ ((G₀.μ Xo M).hom ≫ G₀.map p.map ≫ (G₀.μ M Xo).inv) ≫
      (G₀.map (d.adjoint r) ▷ G₀.obj Xo)
  rw [hp, G₀.map_comp, G₀.map_comp, G₀.map_whiskerLeft', G₀.map_whiskerRight']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

section Lifts

variable {act : ActualClass d} {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (kP kQ : Pk)

/-- The realization words of the lift alphabet at the words of the wires are the words of the chain datum. -/
theorem wireWords_rword : ∀ T : List Bool,
    (liftAlphabet real ru X hru fix).rword ((wireWordsChainData X kP kQ).wordObj T) = T
  | [] => rfl
  | false :: T => congrArg (false :: ·) (wireWords_rword T)
  | true :: T => congrArg (true :: ·) (wireWords_rword T)

omit [D.FamilyLaws S] in
private theorem rincl_cons (b : Bool) {M : C} {R T : List Bool} (h : R = T) (r : M ⟶ D.wordObj R)
    (t : M ⟶ D.wordObj T) (hrt : r ≫ eqToHom (congrArg D.wordObj h) = t) :
    (((ρ_ (D.letter b)).inv ⊗ₘ r) ≫ (D.appendIso [b] R).inv) ≫
      eqToHom (congrArg D.wordObj (congrArg (b :: ·) h)) = D.letter b ◁ t := by
  subst h
  rw [eqToHom_refl, Category.comp_id] at hrt
  subst hrt
  rw [eqToHom_refl, Category.comp_id]
  change ((ρ_ (D.letter b)).inv ⊗ₘ r) ≫ (α_ (D.letter b) (𝟙_ C) (D.wordObj R)).hom ≫
    (D.letter b ◁ (λ_ (D.wordObj R)).hom) = D.letter b ◁ r
  monoidal

/-- **The realization inclusions of the lift alphabet at the words of the wires are the readings `wireRead`.** -/
theorem wireWords_rincl : ∀ T : List Bool,
    (liftAlphabet real ru X hru fix).rincl ((wireWordsChainData X kP kQ).wordObj T) ≫
      eqToHom (congrArg D.wordObj (wireWords_rword real ru X hru fix kP kQ T)) = wireRead X kP kQ T
  | [] => by
    change 𝟙 _ ≫ eqToHom (rfl : D.wordObj [] = D.wordObj []) = 𝟙 _
    rw [eqToHom_refl, Category.comp_id]
  | false :: T => rincl_cons false (wireWords_rword real ru X hru fix kP kQ T) _ _ (wireWords_rincl T)
  | true :: T => rincl_cons true (wireWords_rword real ru X hru fix kP kQ T) _ _ (wireWords_rincl T)

omit [D.FamilyLaws S] in
private theorem cable_transport {Xo M : C} (q : ∀ b, Passage d Xo (D.letter b)) {R T : List Bool} (h : R = T)
    (r : M ⟶ D.wordObj R) (t : M ⟶ D.wordObj T) (hrt : r ≫ eqToHom (congrArg D.wordObj h) = t) :
    (Xo ◁ r) ≫ (D.cablePassage q R).map ≫ (d.adjoint r ▷ Xo) =
      (Xo ◁ t) ≫ (D.cablePassage q T).map ≫ (d.adjoint t ▷ Xo) := by
  subst h
  rw [eqToHom_refl, Category.comp_id] at hrt
  subst hrt
  rfl

variable (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **The passage of a lift detector through a word of the wires is the passage of the lift through the word of the
chain datum, read through `wireRead`.** -/
theorem wire_word_map (y : Ξ) (T : List Bool) :
    (((liftFamily real ru X hru fix hut law).letters y).word ((wireWordsChainData X kP kQ).wordObj T)).map =
      ((X y).range ◁ wireRead X kP kQ T) ≫ ((X y).wordPassage T).map ≫
        (d.adjoint (wireRead X kP kQ T) ▷ (X y).range) := by
  unfold DetectorFamily.letters
  rw [Realized.word_map]
  exact cable_transport _ (wireWords_rword real ru X hru fix kP kQ T) _ _ (wireWords_rincl real ru X hru fix kP kQ T)

variable {G₀ : BimFunctor d F} (Tl : TwistLines D G₀)

/-- The passages of the lift detectors through the words of the wires, carried to the realizations of the words,
are the realized passages of the lifts through the words of the chain datum conjugated by the unitaries of the
one-summand objects and by `wireRead`. -/
theorem wireWords_pass {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G₀.obj (D.wordObj (lw i))) (y : Ξ) (T : List Bool) :
    ((tabPassages (aAmbientRealization G₀ (lobj X)) (Mat_.embedding (AWords (lobj X)))
        (aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso
        (aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso_unitary (Tl.toWireWords X kP kQ) m ll lw
        (wireLeaves X kP kQ Tl lst) (liftDetector real ru X hru fix hut law y)).pass T).map =
      (((aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso (FreeMonoidalCategory.of (.inr (.inr y)))).hom ▷ _) ≫
        (G₀.obj (X y).range ◁ G₀.map (wireRead X kP kQ T)) ≫ (G₀.realizePassage ((X y).wordPassage T)).map ≫
        (adj (G₀.map (wireRead X kP kQ T)) ▷ G₀.obj (X y).range) ≫
        (_ ◁ ((aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso (FreeMonoidalCategory.of (.inr (.inr y)))).inv) := by
  have h := G₀.realizePassage_conj ((X y).wordPassage T)
    (((liftFamily real ru X hru fix hut law).letters y).word ((wireWordsChainData X kP kQ).wordObj T))
    (wireRead X kP kQ T) (wire_word_map real ru X hru fix kP kQ hut law y T)
  rw [G₀.map_adjoint] at h
  have h' : (((aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso (FreeMonoidalCategory.of (.inr (.inr y)))).hom ▷
      G₀.obj (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj T))) ≫
      (G₀.realizePassage (Xo := (X y).range)
        (((liftFamily real ru X hru fix hut law).letters y).word ((wireWordsChainData X kP kQ).wordObj T))).map ≫
      (G₀.obj (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj T)) ◁
        ((aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso (FreeMonoidalCategory.of (.inr (.inr y)))).inv) =
      (((aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso (FreeMonoidalCategory.of (.inr (.inr y)))).hom ▷ _) ≫
        (G₀.obj (X y).range ◁ G₀.map (wireRead X kP kQ T)) ≫ (G₀.realizePassage ((X y).wordPassage T)).map ≫
        (adj (G₀.map (wireRead X kP kQ T)) ▷ G₀.obj (X y).range) ≫
        (_ ◁ ((aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso (FreeMonoidalCategory.of (.inr (.inr y)))).inv) := by
    rw [h]
    refine congrArg (_ ≫ ·) ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  exact (tabPassages_aDetector (Tl.toWireWords X kP kQ) m ll lw (wireLeaves X kP kQ Tl lst)
    (w := FreeMonoidalCategory.of (.inr (.inr y))) ((liftFamily real ru X hru fix hut law).letters y) T).trans h'

/-- **The tuple bound at the realized passages of the lift detectors through the words of the
wires** (Theorem 44.4), from
the tuple bound at the realized passages of the lifts through the words of the chain datum. -/
theorem wireWords_tup {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G₀.obj (D.wordObj (lw i))) {n : ℕ}
    (htup : WordPassages.LineTuples (fun y => Tl.wordPassages (m := m) (ll := ll) (lw := lw) (lst := lst)
      (fun T => (X y).wordPassage T)) n) :
    WordPassages.LineTuples (fun y => tabPassages (aAmbientRealization G₀ (lobj X))
      (Mat_.embedding (AWords (lobj X))) (aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso
      (aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso_unitary (Tl.toWireWords X kP kQ) m ll lw
      (wireLeaves X kP kQ Tl lst) (liftDetector real ru X hru fix hut law y)) n :=
  wireLines_tuples X kP kQ Tl _ _
    (fun y => (aWordsRealization G₀ (lobj X)).envelopeEmbeddingIso (FreeMonoidalCategory.of (.inr (.inr y))))
    (fun y T => wireWords_pass real ru X hru fix kP kQ hut law Tl lst y T) htup

end Lifts

end SymPlGH.Evaluation.Odd.Detectors.Alpha
