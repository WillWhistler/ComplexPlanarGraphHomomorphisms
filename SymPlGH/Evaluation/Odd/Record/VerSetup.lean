module

public import SymPlGH.Evaluation.Odd.Record.VerBraiding
public import SymPlGH.Decision.Spaces.Pair.RangeRigid
public import SymPlGH.Decision.Spaces.Pair.Letter
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.VerificationLinear
public import SymPlGH.Decision.Spaces.Pair.ListRealization

/-!
# The verification category satisfies the hypotheses of Theorem 13.32 on its ranges

Lemmas 15.16 and 15.17 (the symmetric verification category, its dualities, sums and
ranges; the endomorphisms of the unit at a verification component are scalars), Theorem 13.32 and Lemma 43.6 (central
letters, their conjugates and the ranges of central words).

Each letter `[a]` is self-dual through its algebra structure: the cup `Δ η = μ^* η` and the cap
`ε μ = η^* μ` (`VWord.coev`, `VWord.ev`); the snake equations are the named hypothesis
`VWord.LetterSnakes`. The words of pieces realize the lists of letters (`VWord.listRealization`), so every map
of the verification category commutes with the cabled half-braidings (`VWord.isCentral_all`), the unit is nonzero
at a nonzero component (`VWord.unit_ne_zero`; a component with `ζ_α(e) = 1` is nonzero,
`VComponent.e_ne_zero_of_reading`), and
its endomorphisms are scalars when the closed diagrams are (`VWord.unit_scalar`). Together these give the
data of the central letters (`VWord.pairSetup`), hence a symmetric right rigid positive category of ranges
(`Pair.PairSetup.rigid`, `Pair.PairSetup.setting`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws}

/-- The cup of a letter: `Δ η = μ^* η`. -/
def coev (a : Fin D.G.pieces) : 𝟙_ (VWord laws D) ⟶ letter a ⊗ letter a :=
  ofDiag (.comp (.adj (.mul a)) (.unit a))

/-- The cap of a letter: `ε μ = η^* μ`. -/
def ev (a : Fin D.G.pieces) : letter a ⊗ letter a ⟶ 𝟙_ (VWord laws D) :=
  ofDiag (.comp (.adj (.unit a)) (.mul a))

variable (D) in
/-- **The snake equations of the letters** (Section 15): the cup `μ^* η` and the cap `η^* μ`
of each letter algebra are a duality. -/
structure LetterSnakes : Prop where
  zig : ∀ a : Fin D.G.pieces,
    letter a ◁ coev a ≫ (α_ _ _ _).inv ≫ ev a ▷ letter a = (ρ_ _).hom ≫ (λ_ _).inv
  zag : ∀ a : Fin D.G.pieces,
    coev a ▷ letter a ≫ (α_ _ _ _).hom ≫ letter a ◁ ev a = (λ_ _).hom ≫ (ρ_ _).inv

/-- The realisation of the tree of a word is the word. -/
theorem real_treeOf : ∀ l : List (Fin D.G.pieces),
    real (fun a : Fin D.G.pieces => letter (D := D) a) (treeOf l) = (⟨l⟩ : VWord laws D)
  | [] => rfl
  | a :: l => by
    change letter a ⊗ real (fun a : Fin D.G.pieces => letter (D := D) a) (treeOf l) = _
    rw [real_treeOf l]
    rfl

variable (D) in
/-- **The words of pieces realize the lists of letters**: the tensor product is the concatenation, and the
associator and the unitors are identifications of equal words. -/
abbrev listRealization : ListRealization (fun a : Fin D.G.pieces => letter (D := D) a) where
  obj l := ⟨l⟩
  real_treeOf := real_treeOf
  obj_append _ _ := rfl
  assoc X Y W := ⟨_, associator_hom' X Y W⟩
  leftUnitor X := ⟨_, leftUnitor_hom' X⟩
  exhaustive Y := ⟨Y.word, rfl⟩

/-- The right unitor is a transport. -/
theorem rightUnitor_eqToHom (X : VWord laws D) : ∃ h : X ⊗ 𝟙_ (VWord laws D) = X, (ρ_ X).hom = eqToHom h :=
  ⟨_, rightUnitor_hom' X⟩

variable (H : CrossingLaws D)

/-- **Every map of the verification category is central**: it commutes with the cabled half-braidings
at every word. -/
theorem isCentral_all {U W : Word (Fin D.G.pieces)}
    (f : real (fun a : Fin D.G.pieces => letter (D := D) a) U ⟶ real (fun a => letter a) W) :
    IsCentral (centralLetters H) f :=
  (listRealization D).isCentral_all (centralLetters H) f

omit H

/-- The bimodule morphism of a scalar multiple is the complex scalar multiple. -/
theorem openedHom_smul {u v : List (Fin R.letters)} (c : L.K) (f : R.OMap u v) (hf : R.OBimod laws f)
    (hcf : R.OBimod laws (c • f)) :
    R.openedHom laws (c • f) hcf = L.complexEmbedding c • R.openedHom laws f hf := by
  apply Chains.BimHom.ext
  change R.unitValC laws (c • f) = L.complexEmbedding c • R.unitValC laws f
  ext p q
  simp [unitValC, atUnit_smul]

/-- **The endomorphisms of the unit are scalars** when the closed diagrams are scalars on `e`. -/
theorem unit_scalar (hscal : ∀ d : VDiag D.G [] [], ∃ c : L.K,
      d.phys laws D.e = c • ocut R D.e (projWord laws D.G.proj []))
    (f : 𝟙_ (VWord laws D) ⟶ 𝟙_ (VWord laws D)) : ∃ c : ℂ, f = c • 𝟙 _ := by
  obtain ⟨f, hf⟩ := f
  suffices h : ∃ c : ℂ, f = c • D.rd (.id []) by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, Subtype.ext hc⟩
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hscal d
    refine ⟨L.complexEmbedding c, ?_⟩
    have hb : R.OBimod laws (ocut R D.e (projWord laws D.G.proj ([] : List (Fin D.G.pieces)))) :=
      obimod_phys_cut D.hG D.he D.hee D.hes D.hep (VDiag.id ([] : List (Fin D.G.pieces)))
    have hcb : R.OBimod laws (c • ocut R D.e (projWord laws D.G.proj ([] : List (Fin D.G.pieces)))) :=
      obimod_smul c hb
    change R.openedHom laws _ _ = _
    rw [VComponent.openedHom_congr hc _ hcb, openedHom_smul c _ hb]
    rfl
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨c1, hc1⟩ := h1
    obtain ⟨c2, hc2⟩ := h2
    exact ⟨c1 + c2, by rw [hc1, hc2, add_smul]⟩
  | smul c x _ h1 =>
    obtain ⟨c1, hc1⟩ := h1
    exact ⟨c * c1, by rw [hc1, smul_smul]⟩

/-- **The unit is nonzero** at a nonzero component. -/
theorem unit_ne_zero (he : D.e ≠ 0) : 𝟙 (𝟙_ (VWord laws D)) ≠ 0 := by
  intro h
  have h1 : R.unitValC laws (ocut R D.e (projWord laws D.G.proj [])) = 0 :=
    congrArg (fun f : 𝟙_ (VWord laws D) ⟶ 𝟙_ (VWord laws D) => Chains.BimCat.mat (hom f)) h
  have h2 : R.unitValC laws (projWord laws D.G.proj ([] : List (Fin D.G.pieces))) = 1 := by
    change R.unitValC laws (oid laws ([] : List (Fin R.letters))) = 1
    rw [unitValC, oid_eq_leftExtend, atUnit_leftExtend, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [unitValC_ocut] at h1
  rw [h2, Matrix.mul_one] at h1
  have h3 : R.leftMul D.e = 0 := by
    ext i j
    have := congrFun (congrFun h1 (i, ())) (j, ())
    simp only [leftMulC, Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply_eq, mul_one,
      Matrix.zero_apply] at this
    exact (map_eq_zero_iff _ L.complexEmbedding.injective).1 this
  exact he (by rw [← leftMul_mulVec_unit laws D.e, h3, Matrix.zero_mulVec])

variable (H : CrossingLaws D) (S : LetterSnakes D)

/-- The letters are self-dual through their algebra structure. -/
def centralDuals : CentralDuals (centralLetters H) where
  conj a := a
  coev := coev
  ev := ev
  coev_central a := isCentral_all H (U := .empty) (W := .tensor (.letter a) (.letter a)) (coev a)
  ev_central a := isCentral_all H (U := .tensor (.letter a) (.letter a)) (W := .empty) (ev a)
  zig := S.zig
  zag := S.zag

/-- **The data of the central letters of the verification category** (Section 15). -/
def pairSetup (he : D.e ≠ 0)
    (hscal : ∀ d : VDiag D.G [] [], ∃ c : L.K, d.phys laws D.e = c • ocut R D.e (projWord laws D.G.proj [])) :
    PairSetup (monoidalDagger (D := D)) (fun a : Fin D.G.pieces => letter (D := D) a) where
  Z := centralLetters H
  Q := centralDuals H S
  rows := rowState
  fin := finiteDimensional
  ne := unit_ne_zero he
  hcu f _ := unit_scalar hscal f

end VWord

end SymPlGH.Evaluation.Odd.Record
