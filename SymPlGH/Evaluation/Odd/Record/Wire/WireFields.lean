module

public import SymPlGH.Evaluation.Odd.Record.Wire.WirePassages
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Wires

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inputs of the odd columns on the words of the wires of the lift detectors (Section 44)

Section 44 (C is the category whose objects are the products of W and W^v, K included,
and the orthogonal ranges of projections on finite sums of them),
Lemma 15.16.

For the lift detectors of a family of total-zero lifts, with the category of the words of the table the words over
the alphabet of the lift detectors (`AWords (lobj X)`), its one-summand embedding into the ambient, the chain datum on
the words of the wires (`wireWordsChainData`) with the scalar closure of the actual maps of the words, and the twisted
lines of a chain datum read on the words of the wires (`TwistLines.toWireWords`):

* `wireWords_dagE`, `wireWords_μE_natural`, `wireWords_εE_natural`: the embedding is a dagger tensor functor whose
  tensorator and unit comparison are natural for the detectors;
* `wireWords_letter_eq`: the wires of the natural category of the lift detectors are the images of the letters;
* `wireWords_cup_natural`: **the images of the cups of the letters are natural for the detectors**;
* `natural_of_conj`, `wireWords_rule`: **the projection rule** (Lemma 15.16) on the words of the wires, from the
  projection rule of the passages of the lifts through the words of the chain datum;
* `wireWords_amb`: **the products of two expressions on one line are realized maps of the scalar closure of the
  actual maps of the words**, from the products over the chain datum.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **Naturality through a passage read through a unitary of the passed words**: a map of the read word whose
conjugate is natural for the passage is natural for the read passage. -/
theorem natural_of_conj {Xo M M' : C} (p : Passage d Xo M) (p' : Passage d Xo M') (ω : M' ⟶ M)
    (hω : ω ≫ d.adjoint ω = 𝟙 _) (hp : p'.map = (Xo ◁ ω) ≫ p.map ≫ (d.adjoint ω ▷ Xo)) (f : M' ⟶ M')
    (hf : (Xo ◁ (d.adjoint ω ≫ f ≫ ω)) ≫ p.map = p.map ≫ ((d.adjoint ω ≫ f ≫ ω) ▷ Xo)) :
    (Xo ◁ f) ≫ p'.map = p'.map ≫ (f ▷ Xo) := by
  have e1 : f ≫ ω = ω ≫ (d.adjoint ω ≫ f ≫ ω) := by rw [← Category.assoc ω, hω, Category.id_comp]
  have e2 : (d.adjoint ω ≫ f ≫ ω) ≫ d.adjoint ω = d.adjoint ω ≫ f := by
    simp only [Category.assoc, hω, Category.comp_id]
  have key : (Xo ◁ f) ≫ (Xo ◁ ω) = (Xo ◁ ω) ≫ (Xo ◁ (d.adjoint ω ≫ f ≫ ω)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (Xo ◁ ·) e1
  have key2 : ((d.adjoint ω ≫ f ≫ ω) ▷ Xo) ≫ (d.adjoint ω ▷ Xo) = (d.adjoint ω ▷ Xo) ≫ (f ▷ Xo) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, e2]
  rw [hp]
  calc (Xo ◁ f) ≫ (Xo ◁ ω) ≫ p.map ≫ (d.adjoint ω ▷ Xo)
      = ((Xo ◁ f) ≫ (Xo ◁ ω)) ≫ p.map ≫ (d.adjoint ω ▷ Xo) := (Category.assoc _ _ _).symm
    _ = ((Xo ◁ ω) ≫ (Xo ◁ (d.adjoint ω ≫ f ≫ ω))) ≫ p.map ≫ (d.adjoint ω ▷ Xo) := by rw [key]
    _ = (Xo ◁ ω) ≫ ((Xo ◁ (d.adjoint ω ≫ f ≫ ω)) ≫ p.map) ≫ (d.adjoint ω ▷ Xo) := by
        simp only [Category.assoc]
    _ = (Xo ◁ ω) ≫ (p.map ≫ ((d.adjoint ω ≫ f ≫ ω) ▷ Xo)) ≫ (d.adjoint ω ▷ Xo) := by rw [hf]
    _ = (Xo ◁ ω) ≫ p.map ≫ (((d.adjoint ω ≫ f ≫ ω) ▷ Xo) ≫ (d.adjoint ω ▷ Xo)) := by
        simp only [Category.assoc]
    _ = (Xo ◁ ω) ≫ p.map ≫ ((d.adjoint ω ▷ Xo) ≫ (f ▷ Xo)) := by rw [key2]
    _ = ((Xo ◁ ω) ≫ p.map ≫ (d.adjoint ω ▷ Xo)) ≫ (f ▷ Xo) := by simp only [Category.assoc]

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {act : ActualClass d} {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (kP kQ : Pk)

local notation "Ew" => Mat_.embedding (AWords (lobj X))

/-- **The one-summand embedding of the words of the lift alphabet is a dagger tensor functor.** -/
theorem wireWords_dagE : DaggerTensorFunctor (AWords.dagger d (lobj X)) (aAmbientDagger d (lobj X)) (Ew) :=
  Envelope.embedding_dagger_tensor (AWords.dagger d (lobj X))

/-- **The tensorator of the embedding is natural for the lift detectors.** -/
theorem wireWords_μE_natural (y : Ξ) (A B : AWords (lobj X)) :
    (liftDetector real ru X hru fix hut law y).Natural (Functor.Monoidal.μIso (Ew) A B).hom :=
  aDetector_natural_μIso _ A B

/-- **The unit comparison of the embedding is natural for the lift detectors.** -/
theorem wireWords_εE_natural (y : Ξ) :
    (liftDetector real ru X hru fix hut law y).Natural (Functor.Monoidal.εIso (Ew)).hom :=
  aDetector_natural_εIso _

/-- **The wires of the natural category of the lift detectors are the images of the letters of the chain datum on the
words of the wires.** -/
theorem wireWords_letter_eq (u : Bool) :
    (liftWireObj real ru X hru fix hut law u).obj = (Ew).obj ((wireWordsChainData X kP kQ).letter (!u)) := by
  cases u <;> rfl

/-- **The images of the cups of the letters are natural for the lift detectors** (Section 44): the cap and the cup
of the wires are natural for the passages on words (`capWW_natural`, `cupWW_natural`). -/
theorem wireWords_cup_natural (b : Bool) (y : Ξ) :
    (liftDetector real ru X hru fix hut law y).Natural
      ((Ew).map (SymPlGH.Decision.Spaces.Pair.letterCup (wireWordsChainData X kP kQ) b)) := by
  cases b
  · show (liftDetector real ru X hru fix hut law y).Natural
      ((Ew).map ((AWords.dagger d (lobj X)).adjoint (capWW X)))
    exact aAmbient_natural (w' := FreeMonoidalCategory.of (Sum.inr (Sum.inr y))) _ _
      (DetectorPassage.natural_adjoint (capWW_natural real ru X hru fix hut law y))
  · show (liftDetector real ru X hru fix hut law y).Natural ((Ew).map (cupWW X))
    exact aAmbient_natural (w' := FreeMonoidalCategory.of (Sum.inr (Sum.inr y))) _ _
      (cupWW_natural real ru X hru fix hut law y)

/-- **The projection rule on the words of the wires** (Lemma 15.16): the image of an actual idempotent of a word of
the wires, up to a nonzero scale, is natural for the lift detectors, when the actual idempotents of the words of the
chain datum, up to a nonzero scale, are natural for the passages of the lifts. -/
theorem wireWords_rule
    (hrule : ∀ (y : Ξ) (T : List Bool) (A : D.wordObj T ⟶ D.wordObj T) (c : ℂ), A ∈ act.actual → c ≠ 0 →
      (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A → WordNatural (X y).wordPassage (c⁻¹ • A))
    (y : Ξ) (T : List Bool) (A : (wireWordsChainData X kP kQ).wordObj T ⟶ (wireWordsChainData X kP kQ).wordObj T)
    (s : ℂ) (hA : A ∈ (aWordsAct act (lobj X)).scaleClosure.actual) (_ : s ≠ 0)
    (hidem : (s⁻¹ • A) ≫ (s⁻¹ • A) = s⁻¹ • A) :
    (liftDetector real ru X hru fix hut law y).Natural ((Ew).map (s⁻¹ • A)) := by
  refine aAmbient_natural _ _ ?_
  rcases hA with rfl | ⟨c, g, hg, rfl⟩
  · rw [smul_zero]
    exact DetectorPassage.natural_zero
  rw [smul_smul] at hidem ⊢
  by_cases ht : s⁻¹ * c = 0
  · rw [ht, zero_smul]
    exact DetectorPassage.natural_zero
  have hgi : ((s⁻¹ * c) • g.hom) ≫ ((s⁻¹ * c) • g.hom) = (s⁻¹ * c) • g.hom :=
    congrArg (fun k => k.hom) hidem
  have hω := wireRead_iso X kP kQ T
  have hB : d.adjoint (wireRead X kP kQ T) ≫ ((s⁻¹ * c) • g.hom) ≫ wireRead X kP kQ T =
      (s⁻¹ * c)⁻¹⁻¹ • (d.adjoint (wireRead X kP kQ T) ≫ g.hom ≫ wireRead X kP kQ T) := by
    rw [inv_inv, Linear.smul_comp, Linear.comp_smul]
  have hidemB : ((s⁻¹ * c)⁻¹⁻¹ • (d.adjoint (wireRead X kP kQ T) ≫ g.hom ≫ wireRead X kP kQ T)) ≫
      ((s⁻¹ * c)⁻¹⁻¹ • (d.adjoint (wireRead X kP kQ T) ≫ g.hom ≫ wireRead X kP kQ T)) =
      (s⁻¹ * c)⁻¹⁻¹ • (d.adjoint (wireRead X kP kQ T) ≫ g.hom ≫ wireRead X kP kQ T) := by
    rw [← hB]
    simp only [Category.assoc, reassoc_of% hω]
    rw [reassoc_of% hgi]
  have hnat := hrule y T (d.adjoint (wireRead X kP kQ T) ≫ g.hom ≫ wireRead X kP kQ T) (s⁻¹ * c)⁻¹
    (act.comp_mem (act.adjoint_mem (wireRead_actual X kP kQ T)) (act.comp_mem hg (wireRead_actual X kP kQ T)))
    (inv_ne_zero ht) hidemB
  rw [← hB] at hnat
  unfold DetectorPassage.Natural
  ext
  exact natural_of_conj ((X y).wordPassage T) _ (wireRead X kP kQ T) hω
    (wire_word_map real ru X hru fix kP kQ hut law y T) ((s⁻¹ * c) • g.hom) hnat

variable {G₀ : BimFunctor d F} (Tl : TwistLines D G₀)

/-- **The products of two expressions on one line over the words of the wires are realized maps of the scalar
closure of the actual maps of the words** (Section 44), when the products over the chain datum vanish or are realized
actual maps up to scale. -/
theorem wireWords_amb {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G₀.obj (D.wordObj (lw i))}
    (hmix : Tl.RealMixed (m := m) (ll := ll) (lw := lw) (lst := lst)) (g : (Tl.toWireWords X kP kQ).Gl)
    (e e' : LineExpr ((Tl.toWireWords X kP kQ).lineData m ll lw (wireLeaves X kP kQ Tl lst)) g) :
    ∃ A : (wireWordsChainData X kP kQ).wordObj e'.wd ⟶ (wireWordsChainData X kP kQ).wordObj e.wd,
      A ∈ (aWordsAct act (lobj X)).scaleClosure.actual ∧
        adj e'.ev ≫ e.ev = (aWordsRealization G₀ (lobj X)).map A :=
  wireLines_amb X kP kQ Tl hmix g e e'

end SymPlGH.Evaluation.Odd.Detectors.Alpha
