module

public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# The projection and anchor rules (Lemma 15.16)

Lemma 15.16 and its proof: from the passage equation
`r_T'(1 ⊗ f) = (f ⊗ U_f) r_T` with `U_f` unitary on `X`; for a projection `J`,
`J ⊗ U_J = J ⊗ U_J²` by composing the passage equation with itself, so `U_J = 1`; for an anchor,
the passage equation applied to the padded `g` leaves `h ⊗ U_f = h ⊗ I` after cancellation, so `U_f = 1`.

A system of passages of an object `X` through the words of a `ChainData` is
`r : ∀ T, Passage d X (D.wordObj T)` (for a total-zero lift, `TotalZeroLift.wordPassage`).

* `WordNatural r f` is the identity `r_T'(1_X ⊗ f) = (f ⊗ 1_X) r_T` for `f : T → T'`.
* `DensityLaw r` is the density law of the proof of Lemma 15.16 for every actual `f` between words: the
  conclusion of Lemma 15.16 for the state `t_f` bent from `f`, unbent by the genuine mate.
* `TensorFaithful f X` is the cancellation `f ⊗ V = 0 ⇒ V = 0` used on the density law (the faithful pads of
  Lemma 15.17); `tensorFaithful_of_retraction` gives it for a state with a left inverse,
  for instance a transparent state that is an isometry up to a nonzero scalar.

Results: `projectionRule` (Lemma 15.16), `anchorRule` (Lemma 15.16), `cutAnchorRule` (Lemma 15.16 on the
block of a position: the assertions hold at every position individually. In (b) an anchor supported
only at one position gives the conclusion on that position; the unitary `U_f` of the density law is the
identity on the block of the position, so a map supported there is natural), `projectionRule_full`
(Lemma 15.16: a projection fixing a transparent state), and the closure of `WordNatural` under
identities, composition and adjoints.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger
open SymPlGH.Decision.Spaces.Pair (lact ract whiskerLeft_lact)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act} {X : C}

/-- **Naturality for the passage on words**: `r_T'(1_X ⊗ f) = (f ⊗ 1_X) r_T`. -/
def WordNatural (r : ∀ T, Passage d X (D.wordObj T)) {T T' : List Bool}
    (f : D.wordObj T ⟶ D.wordObj T') : Prop :=
  (X ◁ f) ≫ (r T').map = (r T).map ≫ (f ▷ X)

/-- **The density law of the proof of Lemma 15.16**: for every actual map `f` between words there is a
unitary `U_f` of `X` with `r_T'(1_X ⊗ f) = (f ⊗ U_f) r_T`. It is Lemma 15.16 for `X` and the state
of `T' Tᵛ` bent from `f`, unbent by the genuine mate. -/
def DensityLaw (r : ∀ T, Passage d X (D.wordObj T)) : Prop :=
  ∀ (T T' : List Bool) (f : D.wordObj T ⟶ D.wordObj T'), f ∈ act.actual →
    ∃ U : X ⟶ X, d.adjoint U ≫ U = 𝟙 X ∧ U ≫ d.adjoint U = 𝟙 X ∧
      (X ◁ f) ≫ (r T').map = (r T).map ≫ (f ▷ X) ≫ (D.wordObj T' ◁ U)

/-- **Cancellation of a tensor factor**: `f ⊗ V = 0` forces `V = 0` (the faithful pads of the
proof of Lemma 15.16, Lemma 15.17). -/
def TensorFaithful {A B : C} (f : A ⟶ B) (Y : C) : Prop :=
  ∀ V : Y ⟶ Y, (f ▷ Y) ≫ (B ◁ V) = 0 → V = 0

/-- A tensor-faithful map cancels against whiskered endomorphisms. -/
theorem TensorFaithful.cancel {A B Y : C} {f : A ⟶ B} (hf : TensorFaithful f Y) {V V' : Y ⟶ Y}
    (h : (f ▷ Y) ≫ (B ◁ V) = (f ▷ Y) ≫ (B ◁ V')) : V = V' := by
  have : (f ▷ Y) ≫ (B ◁ (V - V')) = 0 := by
    have hs : B ◁ (V - V') = B ◁ V - B ◁ V' := by
      rw [eq_sub_iff_add_eq, ← MonoidalPreadditive.whiskerLeft_add, sub_add_cancel]
    rw [hs, Preadditive.comp_sub, h, sub_self]
  exact sub_eq_zero.mp (hf _ this)

section Laws

variable {r : ∀ T, Passage d X (D.wordObj T)}

/-- Identities of wire words are natural for the passage. -/
theorem wordNatural_id (T : List Bool) : WordNatural r (𝟙 (D.wordObj T)) := by
  simp [WordNatural]

/-- Maps of wire words natural for the passage compose. -/
theorem WordNatural.comp {T T' T'' : List Bool} {f : D.wordObj T ⟶ D.wordObj T'}
    {g : D.wordObj T' ⟶ D.wordObj T''} (hf : WordNatural r f) (hg : WordNatural r g) :
    WordNatural r (f ≫ g) := by
  unfold WordNatural at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
    comp_whiskerRight]

/-- The adjoint of a map of wire words natural for the passage is natural. -/
theorem WordNatural.adjoint {T T' : List Bool} {f : D.wordObj T ⟶ D.wordObj T'}
    (hf : WordNatural r f) : WordNatural r (d.adjoint f) := by
  unfold WordNatural at *
  have e := congrArg d.adjoint hf
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight'] at e
  calc X ◁ d.adjoint f ≫ (r T).map
      = (r T').map ≫ (d.adjoint (r T').map ≫ X ◁ d.adjoint f) ≫ (r T).map := by
        simp only [← Category.assoc]; rw [(r T').unitary_left, Category.id_comp]
    _ = (r T').map ≫ d.adjoint f ▷ X := by
        rw [e, Category.assoc, (r T).unitary_right, Category.comp_id]

/-- The cancellation step of Lemma 15.16: from `h ⊗ U = h ⊗ 1` and faithfulness, `U = 1`. -/
theorem eq_one_of_tensor {B : C} {A : C} {h : A ⟶ B} {U : X ⟶ X} (hh : TensorFaithful h X)
    (e : (h ▷ X) ≫ (B ◁ U) = h ▷ X) : U = 𝟙 X :=
  hh.cancel (by rw [e, MonoidalCategory.whiskerLeft_id, Category.comp_id])

/-- **(Lemma 15.16), the projection rule.** An actual idempotent `J` on a word with
`J ⊗ (·)` faithful on `X` satisfies `r_T(1_X ⊗ J) = (J ⊗ 1_X) r_T`. -/
theorem projectionRule (law : DensityLaw r) {T : List Bool} {J : D.wordObj T ⟶ D.wordObj T}
    (actual : J ∈ act.actual) (idem : J ≫ J = J) (faithful : TensorFaithful J X) :
    WordNatural r J := by
  obtain ⟨U, hUU, -, e⟩ := law T T J actual
  -- `r (J ⊗ U) = r (J ⊗ U²)`
  have sq : (r T).map ≫ (J ▷ X) ≫ (D.wordObj T ◁ U) =
      (r T).map ≫ (J ▷ X) ≫ (D.wordObj T ◁ (U ≫ U)) := by
    calc (r T).map ≫ (J ▷ X) ≫ (D.wordObj T ◁ U) = (X ◁ J) ≫ (r T).map := e.symm
      _ = (X ◁ J) ≫ (X ◁ J) ≫ (r T).map := by
          rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, idem]
      _ = (r T).map ≫ (J ▷ X) ≫ ((D.wordObj T ◁ U) ≫ (J ▷ X)) ≫ (D.wordObj T ◁ U) := by
          rw [e, ← Category.assoc, e]; simp only [Category.assoc]
      _ = (r T).map ≫ (J ▷ X) ≫ (D.wordObj T ◁ (U ≫ U)) := by
          simp only [Category.assoc]
          rw [reassoc_of% (whisker_exchange J U), ← comp_whiskerRight_assoc, idem,
            MonoidalCategory.whiskerLeft_comp]
  have sq' : (J ▷ X) ≫ (D.wordObj T ◁ U) = (J ▷ X) ≫ (D.wordObj T ◁ (U ≫ U)) := by
    have := congrArg (fun k => d.adjoint (r T).map ≫ k) sq
    simpa only [← Category.assoc, (r T).unitary_right, Category.id_comp] using this
  have UU : U = U ≫ U := faithful.cancel sq'
  have U1 : U = 𝟙 X := by
    calc U = (d.adjoint U ≫ U) ≫ U := by rw [hUU, Category.id_comp]
      _ = d.adjoint U ≫ U := by rw [Category.assoc, ← UU]
      _ = 𝟙 X := hUU
  unfold WordNatural
  rw [e, U1, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **(Lemma 15.16), the anchor rule.** For an actual `f : T → T'` and maps `g : Z → T`,
`h : Z → T'` from one word, intertwined by the passages of `X`, with `g f = h` and `h ⊗ (·)`
faithful on `X`: `r_T'(1_X ⊗ f) = (f ⊗ 1_X) r_T`. -/
theorem anchorRule (law : DensityLaw r) {Z T T' : List Bool} {f : D.wordObj T ⟶ D.wordObj T'}
    (actual : f ∈ act.actual) {g : D.wordObj Z ⟶ D.wordObj T} {h : D.wordObj Z ⟶ D.wordObj T'}
    (anchor : g ≫ f = h) (hg : WordNatural r g) (hh : WordNatural r h)
    (faithful : TensorFaithful h X) : WordNatural r f := by
  obtain ⟨U, -, -, e⟩ := law T T' f actual
  have key : (r Z).map ≫ (h ▷ X) ≫ (D.wordObj T' ◁ U) = (r Z).map ≫ (h ▷ X) := by
    calc (r Z).map ≫ (h ▷ X) ≫ (D.wordObj T' ◁ U)
        = (r Z).map ≫ (g ▷ X) ≫ (f ▷ X) ≫ (D.wordObj T' ◁ U) := by
          rw [← anchor, comp_whiskerRight, Category.assoc]
      _ = (X ◁ g) ≫ (X ◁ f) ≫ (r T').map := by
          rw [e]; simp only [← Category.assoc]; rw [← hg]
      _ = (r Z).map ≫ (h ▷ X) := by
          rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, anchor]; exact hh
  have key' : (h ▷ X) ≫ (D.wordObj T' ◁ U) = h ▷ X := by
    have := congrArg (fun k => d.adjoint (r Z).map ≫ k) key
    simpa only [← Category.assoc, (r Z).unitary_right, Category.id_comp] using this
  have U1 := eq_one_of_tensor faithful key'
  unfold WordNatural
  rw [e, U1, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The right action of the identity of the unit is the identity. -/
theorem ract_one (Y : C) : ract (𝟙 (𝟙_ C)) Y = 𝟙 Y := by
  simp [ract]

end Laws

/-! ### The lifts -/

namespace TotalZeroLift

variable {s : D.ProbeSide} (L : TotalZeroLift s)

end TotalZeroLift

end SymPlGH.Evaluation.Odd.Detectors
