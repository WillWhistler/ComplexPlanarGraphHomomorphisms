module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyPairCross
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua

/-!
# The realized words of two total-zero lifts through the powers of their probes (Section 15)

Lemma 15.16 (the construction of the lift: the range of the projection `P_B` on the
power of the probe, with the passages of the power restricted to it; the realizations of the probes in
words of `W`, `Wᵛ`).

For the detector family of the total-zero lifts and two lifts `a`, `b`, realized by `K = ι_a ⊗ ι_b`,
`ι = incl ≫ powIncl`:

* `liftPair_range`: the range projection `Kᴴ K` is the product of the projections `P_B` carried to the realization
  words of the powers, `(Kᴴ K) = A (powInclᴴ P_a powIncl ⊗ powInclᴴ P_b powIncl) A⁻¹`;
* `liftPair_realPass`: the passage of the realized word through a word `T` is the cable of the passages of the
  powers of the two probes, cut by the projections and carried to the realization words.

Both forms involve only the projections, the realizations of the powers and the passages of the probes, not the
ranges of the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- The passage of a lift through a letter is natural for its inclusion into the power of the probe. -/
theorem liftLetter_incl_objNatural (x : Ξ) (c : Bool) :
    ObjNatural ((X x).letterPassage c) ((S (side x)).powerPassage c (X x).n) (X x).incl := by
  have h := ObjNatural.adjoint (ObjNatural.compress _ (X x).incl (X x).incl_iso ((X x).passes c))
  rw [LiftDagger.adjoint_adjoint'] at h
  exact h

/-- The passages of the powers of the probes of two lifts through a letter, the second first. -/
abbrev powPairQ (a b : Ξ) (c : Bool) :
    Passage d ((S (side a)).power (X a).n ⊗ (S (side b)).power (X b).n) (D.letter c) :=
  ((S (side a)).powerPassage c (X a).n).tensorLeft ((S (side b)).powerPassage c (X b).n)

/-- **The range projection of the realized word of two lifts** is the product of the projections of the lifts
carried to the realization words of the powers. -/
theorem liftPair_range (a b : Ξ) :
    (liftFamily real ru X hru fix hut law).pairRange a b =
      (D.appendIso _ _).hom ≫ ((d.adjoint (powIncl real (side a) (X a).n) ≫ (X a).proj ≫
        powIncl real (side a) (X a).n) ⊗ₘ (d.adjoint (powIncl real (side b) (X b).n) ≫ (X b).proj ≫
          powIncl real (side b) (X b).n)) ≫ (D.appendIso _ _).inv := by
  change d.adjoint ((((X a).incl ≫ powIncl real (side a) (X a).n) ⊗ₘ ((X b).incl ≫ powIncl real (side b) (X b).n)) ≫
      (D.appendIso _ _).inv) ≫ ((((X a).incl ≫ powIncl real (side a) (X a).n) ⊗ₘ
        ((X b).incl ≫ powIncl real (side b) (X b).n)) ≫ (D.appendIso _ _).inv) = _
  rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', adjoint_comp',
    adjoint_comp']
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, TotalZeroLift.proj]

/-- **The passage of the realized word of two lifts through a word** is the cable of the passages of the powers of
the two probes, cut by the projections of the lifts and carried to the realization words of the powers. -/
theorem liftPair_realPass (a b : Ξ) (T : List Bool) :
    (liftFamily real ru X hru fix hut law).pairRealPass a b T =
      (((D.appendIso _ _).hom ≫ ((d.adjoint (powIncl real (side a) (X a).n) ≫ (X a).proj) ⊗ₘ
          (d.adjoint (powIncl real (side b) (X b).n) ≫ (X b).proj))) ▷ D.wordObj T) ≫
        (D.cablePassage (powPairQ X a b) T).map ≫
        (D.wordObj T ◁ ((((X a).proj ≫ powIncl real (side a) (X a).n) ⊗ₘ ((X b).proj ≫
          powIncl real (side b) (X b).n)) ≫ (D.appendIso _ _).inv)) := by
  have hn := objNatural_cablePassage (fun c => ObjNatural.tensor (liftLetter_incl_objNatural X a c)
    (liftLetter_incl_objNatural X b c)) T
  unfold ObjNatural at hn
  have hi : ((X a).incl ⊗ₘ (X b).incl) ≫ d.adjoint ((X a).incl ⊗ₘ (X b).incl) = 𝟙 _ := by
    rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', tensorHom_comp_tensorHom, (X a).incl_iso, (X b).incl_iso,
      id_tensorHom_id]
  have hc : (D.cablePassage (fun c => ((X a).letterPassage c).tensorLeft ((X b).letterPassage c)) T).map =
      (((X a).incl ⊗ₘ (X b).incl) ▷ D.wordObj T) ≫ (D.cablePassage (powPairQ X a b) T).map ≫
        (D.wordObj T ◁ d.adjoint ((X a).incl ⊗ₘ (X b).incl)) := by
    rw [reassoc_of% hn, ← whiskerLeft_comp, hi, whiskerLeft_id, Category.comp_id]
  change ((d.adjoint ((((X a).incl ≫ powIncl real (side a) (X a).n) ⊗ₘ ((X b).incl ≫ powIncl real (side b) (X b).n)) ≫
      (D.appendIso _ _).inv)) ▷ D.wordObj T) ≫
      (D.cablePassage (fun c => ((X a).letterPassage c).tensorLeft ((X b).letterPassage c)) T).map ≫
      (D.wordObj T ◁ ((((X a).incl ≫ powIncl real (side a) (X a).n) ⊗ₘ
        ((X b).incl ≫ powIncl real (side b) (X b).n)) ≫ (D.appendIso _ _).inv)) = _
  have e₁ : d.adjoint ((((X a).incl ≫ powIncl real (side a) (X a).n) ⊗ₘ
      ((X b).incl ≫ powIncl real (side b) (X b).n)) ≫ (D.appendIso _ _).inv) ≫ ((X a).incl ⊗ₘ (X b).incl) =
      (D.appendIso _ _).hom ≫ ((d.adjoint (powIncl real (side a) (X a).n) ≫ (X a).proj) ⊗ₘ
        (d.adjoint (powIncl real (side b) (X b).n) ≫ (X b).proj)) := by
    rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', adjoint_comp',
      adjoint_comp']
    simp only [Category.assoc, tensorHom_comp_tensorHom, TotalZeroLift.proj]
  have e₂ : d.adjoint ((X a).incl ⊗ₘ (X b).incl) ≫ ((((X a).incl ≫ powIncl real (side a) (X a).n) ⊗ₘ
      ((X b).incl ≫ powIncl real (side b) (X b).n)) ≫ (D.appendIso _ _).inv) =
      (((X a).proj ≫ powIncl real (side a) (X a).n) ⊗ₘ ((X b).proj ≫ powIncl real (side b) (X b).n)) ≫
        (D.appendIso _ _).inv := by
    rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', ← Category.assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc, TotalZeroLift.proj]
  rw [hc]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp, e₁, e₂]

end SymPlGH.Evaluation.Odd.Detectors.Alpha
