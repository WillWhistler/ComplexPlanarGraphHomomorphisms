module

public import SymPlGH.Paper.Section17GradingCut
public import SymPlGH.Evaluation.Symmetric.PairLabelSupport

/-!
# Section 17.6, the step "Slots, and closures as traces", part (ii): the product is onto with the wire `ε₀`

With the wire `ε₀` present the face labels are the pairs `{b, ε₀ b}`, and the coordinate space of a wire between two
face labels is the sum of its even and its odd part: the labels of the regular fibre are the pairs `(c, s)` of a face
label `c ∈ J₀` and an exponent `s` of the fermion. Lemma 17.15(a) makes the product of the parts of grades `γ` and
`γ'` onto the part of grade `γγ'` when the face label between the two wires is summed with both exponents.

* `fibre_coisometry_span_pairs`: when the part of grade `γ` has the pair support `σ` (it joins a label of the pair `a`
  only to labels of the pair `σ a`, of either exponent), every vector in the range of the part of grade `γγ'` between
  `(a, s)` and `l'` is a combination of the products `μ(π_γ ξ ⊗ π_γ' ζ)` of point vectors joined at the two labels
  `(σ a, false)` and `(σ a, true)` of the face label `σ a`;
* `comp_fibre_coisometry_span_pairs`: the same along a reading followed by a dagger tensor functor, for the images of
  the scaled pins, when they are a scaled coisometry in the source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.Palette
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open Matrix

universe u v u' v'

/-! ## In the coordinates of a regular fibre over the pairs -/

section Fibre

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (Pl : PointedLabels d (J₀ × Bool)) {A : Word L}

/-- **The product of the parts of two grades is onto the part of their product at one face label with both
exponents** (Section 17.6, the step "Slots, and closures as traces", part (ii) with the wire `ε₀`; Lemma 17.15(a) in
the coordinates): when the part of grade `γ` has the pair support `σ`, every vector in the range of the part of grade
`γγ'` between `(a, s)` and `l'` is a combination of the products `μ(π_γ ξ ⊗ π_γ' ζ)` of point vectors `ξ` between
`(a, s)` and `(σ a, s')` and `ζ` between `(σ a, s')` and `l'`, over both exponents `s'`. -/
theorem fibre_coisometry_span_pairs (m : Rd.w A ⊗ Rd.w A ⟶ Rd.w A) (pa pb pab : Rd.w A ⟶ Rd.w A) (N : ℂ)
    (hco : N • (d.adjoint ((pa ⊗ₘ pb) ≫ m) ≫ ((pa ⊗ₘ pb) ≫ m)) = pab) {σ : J₀ → J₀}
    (hσ : Pl.PairLabelSupport pa σ) (a : J₀) (s : Bool) (l' : J₀ × Bool)
    (v : Pl.Idx (a, s) (Rd.w A ⊗ Pl.obj l') → ℂ) :
    ∃ c : (Σ s' : Bool, Pl.Idx (a, s) (Rd.w A ⊗ Pl.obj (σ a, s')) × Pl.Idx (σ a, s') (Rd.w A ⊗ Pl.obj l')) → ℂ,
      Rd.fibreMor Pl pab (a, s) l' *ᵥ v = ∑ x, c x • (Rd.fibreMor Pl ((Rd.e A A).hom ≫ m) (a, s) l' *ᵥ
        (Rd.fibreJ Pl A A (a, s) l' *ᵥ relTensorVec (σ a, x.1)
          (Rd.fibreMor Pl pa (a, s) (σ a, x.1) *ᵥ Pi.single x.2.1 1)
          (Rd.fibreMor Pl pb (σ a, x.1) l' *ᵥ Pi.single x.2.2 1))) := by
  obtain ⟨c, hc⟩ := fibre_coisometry_span Rd Pl m pa pb pab N hco (a, s) l' v
  refine ⟨fun x => c ⟨(σ a, x.1), x.2⟩, ?_⟩
  rw [hc, Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_eq_single (σ a)]
  · intro k _ hk
    refine Finset.sum_eq_zero fun s' _ => ?_
    dsimp only
    rw [Rd.fibreMor_eq_zero_of_pairLabel Pl hσ s s' hk]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : relTensorVec (I₁ := fun k => Pl.Idx (a, s) (Rd.w A ⊗ Pl.obj k))
        (I₂ := fun k => Pl.Idx k (Rd.w A ⊗ Pl.obj l')) (k, s')
        ((0 : Matrix (Pl.Idx (a, s) (Rd.w A ⊗ Pl.obj (k, s'))) (Pl.Idx (a, s) (Rd.w A ⊗ Pl.obj (k, s'))) ℂ) *ᵥ
          Pi.single x.1 1)
        (Rd.fibreMor Pl pb (k, s') l' *ᵥ Pi.single x.2 1) = 0 := by
      funext y
      simp only [relTensorVec, Matrix.zero_mulVec, Pi.zero_apply, zero_mul]
      split_ifs <;> rfl
    rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Fibre

/-! ## Along a reading followed by a dagger tensor functor -/

section Comp

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
  {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']
  {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} (R : GeneratedReading d (statePalette P words))
  (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
  (map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f))
  (μ_unitary : ∀ X Y : Q, d'.adjoint (Functor.Monoidal.μIso Φ X Y).hom = (Functor.Monoidal.μIso Φ X Y).inv)
  (ε_unitary : d'.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv)
  (faithful : ∀ {X Y : Word (PLetter L.period)} (f : (statePalette P words).homSpan X Y),
    Φ.map (R.G f) = 0 → R.G f = 0)
  [∀ X Y : Q', FiniteDimensional ℂ (X ⟶ Y)] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (Pl : PointedLabels d' (J₀ × Bool))

set_option hygiene false in
local notation "Rc" => R.comp Φ map_adjoint μ_unitary ε_unitary faithful

set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The product is onto at one face label with both exponents, along a reading followed by a dagger tensor
functor** (Section 17.6, the step "Slots, and closures as traces", part (ii) with the wire `ε₀`): when the image of
the scaled pin of `γ` has the pair support `σ`, every vector in the range of the image of the scaled pin of `γγ'`
between `(a, s)` and `l'` is a combination of the products `μ(π_γ ξ ⊗ π_γ' ζ)` of point vectors joined at
`(σ a, false)` and `(σ a, true)`. -/
theorem comp_fibre_coisometry_span_pairs {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) (c k : ℂ)
    {mulIdx : Fin D → Fin D → Fin D}
    (hco : CoisometryFamily P words R (fun t => c • statePinA P words R O t) k mulIdx) (γ γ' : Fin D)
    {σ : J₀ → J₀} (hσ : Pl.PairLabelSupport (Φ.map (c • statePinA P words R O γ)) σ) (a : J₀) (s : Bool)
    (l' : J₀ × Bool) (v : Pl.Idx (a, s) ((Rc).w αA ⊗ Pl.obj l') → ℂ) :
    ∃ cf : (Σ s' : Bool, Pl.Idx (a, s) ((Rc).w αA ⊗ Pl.obj (σ a, s')) × Pl.Idx (σ a, s') ((Rc).w αA ⊗ Pl.obj l')) →
        ℂ,
      (Rc).fibreMor Pl (Φ.map (c • statePinA P words R O (mulIdx γ γ'))) (a, s) l' *ᵥ v =
        ∑ x, cf x • ((Rc).fibreMor Pl (((Rc).e _ _).hom ≫ mulReadA P words (Rc)) (a, s) l' *ᵥ
          ((Rc).fibreJ Pl _ _ (a, s) l' *ᵥ
            relTensorVec (σ a, x.1) ((Rc).fibreMor Pl (Φ.map (c • statePinA P words R O γ)) (a, s) (σ a, x.1) *ᵥ
                Pi.single x.2.1 1)
              ((Rc).fibreMor Pl (Φ.map (c • statePinA P words R O γ')) (σ a, x.1) l' *ᵥ Pi.single x.2.2 1))) :=
  fibre_coisometry_span_pairs (Rc) Pl _ _ _ _ k
    (comp_coisometry P words R Φ map_adjoint μ_unitary ε_unitary faithful O c k hco γ γ') hσ a s l' v

end Comp

end SymPlGH.Paper.Section17
