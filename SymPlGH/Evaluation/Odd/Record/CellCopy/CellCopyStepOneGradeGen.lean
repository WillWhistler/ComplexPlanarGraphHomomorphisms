module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyFamTransport
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPairCrossSymm
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyGradeCut
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamBothSymm

/-!
# Generic statements for the cut of the transported passage of the grade code (Section 15)

See Section 15.

* `realize_wordCross_sub`, `stepOne_cut_algebra`, `comp_sub_of_factor`, `factor_of_eqToHom`,
  `realized_cross_range_comm`, `adjoint_range_self`, `stepOne_cut_absorb`: categorical algebra;
* `pairRealPass_cut_of_sub`: **the cut of the realized passage of the word of two lifts through a lift**, over an
  abstract lift family.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger
open scoped Kronecker

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **The realized passage through a realized object whose realization lies in the range of a larger realization**
is the realized passage through the larger one, cut by the range of the smaller one on both sides. -/
theorem realize_wordCross_sub {A B B' : C} (p : ∀ b, Passage d A (D.letter b)) {wA w : List Bool}
    (iA : A ⟶ D.wordObj wA) (i : B ⟶ D.wordObj w) (k : B' ⟶ D.wordObj w) (hk : k ≫ d.adjoint i ≫ i = k) :
    d.adjoint ((iA ⊗ₘ k) ≫ (D.appendIso wA w).inv) ≫ wordCross D p k ≫ ((k ⊗ₘ iA) ≫ (D.appendIso w wA).inv) =
      ((D.appendIso wA w).hom ≫ (𝟙 _ ⊗ₘ (d.adjoint k ≫ k)) ≫ (D.appendIso wA w).inv) ≫
        (d.adjoint ((iA ⊗ₘ i) ≫ (D.appendIso wA w).inv) ≫ wordCross D p i ≫
          ((i ⊗ₘ iA) ≫ (D.appendIso w wA).inv)) ≫
        ((D.appendIso w wA).hom ≫ ((d.adjoint k ≫ k) ⊗ₘ 𝟙 _) ≫ (D.appendIso w wA).inv) := by
  have hk' : d.adjoint i ≫ i ≫ d.adjoint k = d.adjoint k := by
    have := congrArg d.adjoint hk
    simpa only [adjoint_comp', adjoint_adjoint', Category.assoc] using this
  unfold wordCross
  simp only [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', Category.assoc,
    Iso.inv_hom_id_assoc, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, tensorHom_comp_tensorHom]
  rw [hk, reassoc_of% hk']

end Generic

section Algebra

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞}

/-- **The cut of a passage from the symmetry of the crossings** (generic): if, after `Π ⊗ E`, the passage `F` read
through `i`, `i'` is the adjoint of `R`, and `R` is the cut of `S` by `1 ⊗ Π` and `Π ⊗ 1`, then after the projection
`Π ⊗ E` the passage is `Sᴴ` followed by `1 ⊗ Π`. -/
theorem stepOne_cut_algebra {W W' P Q : 𝒞} (i : W ≅ P ⊗ Q) (i' : W' ≅ Q ⊗ P) (Pi : P ⟶ P) (E : Q ⟶ Q)
    (hPi : Pi ≫ Pi = Pi) (hE : E ≫ E = E) (hPa : d.adjoint Pi = Pi)
    (hi : d.adjoint i.hom = i.inv) (hi' : d.adjoint i'.hom = i'.inv)
    (F : P ⊗ Q ⟶ Q ⊗ P) (R Ss : W' ⟶ W) (Sa : W ⟶ W')
    (hcore : i.hom ≫ (Pi ⊗ₘ E) ≫ F ≫ i'.inv = d.adjoint R)
    (hG : R = (i'.hom ≫ (𝟙 Q ⊗ₘ Pi) ≫ i'.inv) ≫ Ss ≫ (i.hom ≫ (Pi ⊗ₘ 𝟙 Q) ≫ i.inv))
    (hS : d.adjoint Ss = Sa) :
    (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ (i.hom ≫ F ≫ i'.inv) =
      (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ Sa ≫ (i'.hom ≫ (𝟙 Q ⊗ₘ Pi) ≫ i'.inv) := by
  have hia : d.adjoint i.inv = i.hom := by rw [← hi, d.adjoint_adjoint]
  have hia' : d.adjoint i'.inv = i'.hom := by rw [← hi', d.adjoint_adjoint]
  have e1 : (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ (i.hom ≫ F ≫ i'.inv) = d.adjoint R := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact hcore
  have hRR : (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) = i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, hPi, hE]
  have hR0 : (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ (i.hom ≫ (Pi ⊗ₘ 𝟙 Q) ≫ i.inv) = i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, hPi, Category.comp_id]
  have e2 : d.adjoint R = (i.hom ≫ (Pi ⊗ₘ 𝟙 Q) ≫ i.inv) ≫ Sa ≫ (i'.hom ≫ (𝟙 Q ⊗ₘ Pi) ≫ i'.inv) := by
    rw [hG]
    simp only [adjoint_comp', SymPlGH.Tensor.Symmetry.adjoint_tensorHom', hPa, d.adjoint_id, hi, hi', hia, hia',
      hS, Category.assoc]
  calc (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ (i.hom ≫ F ≫ i'.inv) =
        (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ ((i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ (i.hom ≫ F ≫ i'.inv)) := by
          rw [← Category.assoc _ _ (i.hom ≫ F ≫ i'.inv), hRR]
    _ = (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ ((i.hom ≫ (Pi ⊗ₘ 𝟙 Q) ≫ i.inv) ≫ Sa ≫
          (i'.hom ≫ (𝟙 Q ⊗ₘ Pi) ≫ i'.inv)) := by rw [e1, e2]
    _ = _ := by rw [← Category.assoc _ (i.hom ≫ (Pi ⊗ₘ 𝟙 Q) ≫ i.inv), hR0]

/-- A factorization up to a coherence of an object with itself is a factorization. -/
theorem factor_of_eqToHom {X Z Y : 𝒞} (k : X ⟶ Y) (j : X ⟶ Z) (i : Z ⟶ Y) (h : Y = Y)
    (e : j ≫ i = k ≫ eqToHom h) : j ≫ i = k := by
  rw [eqToHom_refl, Category.comp_id] at e
  exact e

/-- **The range of a realized sub-object passes a realized crossing** (generic): if the range projection of `j`
passes the crossing `Wm` of `X` through `Sq`, the range projection of `j ≫ i` on the realization word passes the
realized crossing. -/
theorem realized_cross_range_comm {X Sq R Wx Ws W₁ W₂ : 𝒞} (uX : X ⟶ Wx) (i : Sq ⟶ Ws) (j : R ⟶ Sq)
    (k : R ⟶ Ws) (hk : j ≫ i = k)
    (iL : W₁ ≅ Wx ⊗ Ws) (iR : W₂ ≅ Ws ⊗ Wx) (Wm : X ⊗ Sq ⟶ Sq ⊗ X)
    (hiL : d.adjoint iL.inv = iL.hom) (hi : i ≫ d.adjoint i = 𝟙 Sq)
    (rule : (X ◁ (d.adjoint j ≫ j)) ≫ Wm = Wm ≫ ((d.adjoint j ≫ j) ▷ X)) :
    (iL.hom ≫ (𝟙 Wx ⊗ₘ (d.adjoint k ≫ k)) ≫ iL.inv) ≫
        (d.adjoint ((uX ⊗ₘ i) ≫ iL.inv) ≫ Wm ≫ ((i ⊗ₘ uX) ≫ iR.inv)) =
      (d.adjoint ((uX ⊗ₘ i) ≫ iL.inv) ≫ Wm ≫ ((i ⊗ₘ uX) ≫ iR.inv)) ≫
        (iR.hom ≫ ((d.adjoint k ≫ k) ⊗ₘ 𝟙 Wx) ≫ iR.inv) := by
  subst hk
  have r' : (d.adjoint uX ⊗ₘ (d.adjoint i ≫ d.adjoint j ≫ j)) ≫ Wm =
      (d.adjoint uX ⊗ₘ d.adjoint i) ≫ Wm ≫ ((d.adjoint j ≫ j) ▷ X) := by
    calc (d.adjoint uX ⊗ₘ (d.adjoint i ≫ d.adjoint j ≫ j)) ≫ Wm =
          ((d.adjoint uX ⊗ₘ d.adjoint i) ≫ (X ◁ (d.adjoint j ≫ j))) ≫ Wm := by
            rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      _ = (d.adjoint uX ⊗ₘ d.adjoint i) ≫ Wm ≫ ((d.adjoint j ≫ j) ▷ X) := by rw [Category.assoc, rule]
  have r2 : ((d.adjoint j ≫ j) ▷ X) ≫ (i ⊗ₘ uX) = (d.adjoint j ≫ j ≫ i) ⊗ₘ uX := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
  simp only [adjoint_comp', hiL, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, reassoc_of% hi, hi]
  rw [reassoc_of% r', reassoc_of% r2]

/-- The range projection of a map is self-adjoint. -/
theorem adjoint_range_self {X Y : 𝒞} (f : X ⟶ Y) : d.adjoint (d.adjoint f ≫ f) = d.adjoint f ≫ f := by
  rw [d.adjoint_comp, d.adjoint_adjoint]

/-- **The cut of a passage from the symmetry of the crossings, absorbed** (generic): as `stepOne_cut_algebra`, when
moreover `S` intertwines `1 ⊗ Π` and `Π ⊗ 1`, after `Π ⊗ E` the passage is `Sᴴ`. -/
theorem stepOne_cut_absorb {W W' P Q : 𝒞} (i : W ≅ P ⊗ Q) (i' : W' ≅ Q ⊗ P) (Pi : P ⟶ P) (E : Q ⟶ Q)
    (hPi : Pi ≫ Pi = Pi) (hPa : d.adjoint Pi = Pi) (hi : d.adjoint i.hom = i.inv) (hi' : d.adjoint i'.hom = i'.inv)
    (F : P ⊗ Q ⟶ Q ⊗ P) (Ss : W' ⟶ W) (Sa : W ⟶ W')
    (hcut : (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ (i.hom ≫ F ≫ i'.inv) =
      (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ Sa ≫ (i'.hom ≫ (𝟙 Q ⊗ₘ Pi) ≫ i'.inv))
    (hcomm : (i'.hom ≫ (𝟙 Q ⊗ₘ Pi) ≫ i'.inv) ≫ Ss = Ss ≫ (i.hom ≫ (Pi ⊗ₘ 𝟙 Q) ≫ i.inv))
    (hS : d.adjoint Ss = Sa) :
    (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ (i.hom ≫ F ≫ i'.inv) = (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ Sa := by
  have hia : d.adjoint i.inv = i.hom := by rw [← hi, d.adjoint_adjoint]
  have hia' : d.adjoint i'.inv = i'.hom := by rw [← hi', d.adjoint_adjoint]
  have h2 : Sa ≫ (i'.hom ≫ (𝟙 Q ⊗ₘ Pi) ≫ i'.inv) = (i.hom ≫ (Pi ⊗ₘ 𝟙 Q) ≫ i.inv) ≫ Sa := by
    have := congrArg d.adjoint hcomm
    simpa only [adjoint_comp', SymPlGH.Tensor.Symmetry.adjoint_tensorHom', hPa, d.adjoint_id, hi, hi', hia, hia',
      hS, Category.assoc] using this
  have hR0 : (i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv) ≫ (i.hom ≫ (Pi ⊗ₘ 𝟙 Q) ≫ i.inv) = i.hom ≫ (Pi ⊗ₘ E) ≫ i.inv := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, hPi, Category.comp_id]
  rw [hcut, h2, ← Category.assoc, hR0]

end Algebra

section ZGen

open SymPlGH.Evaluation.Odd.Detectors.Alpha

universe u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

include fix in
/-- **The cut of the realized passage of a word of two lifts through a lift by the passage of the lift through a
larger realized object** (generic, Section 15): for symmetric crossings, a realization `i` of an object `Sq` whose range
contains the realization of the word `a b` (`j ≫ i` is its inclusion) and whose range projection of `j` passes the
passage of `x` through `Sq`, after the range of the word beside the range of `x` the realized passage of the word
through the realization word of `x` is the adjoint of the realized passage of `x` through `Sq`. -/
theorem pairRealPass_cut_of_sub (symm : LiftSymm real X) (a b x : Ξ) {Sq : C} (i : Sq ⟶ D.wordObj
      ((liftAlphabet real ru X hru fix).rword ((liftFamily real ru X hru fix hut law).pairW a b)))
    (hi : i ≫ d.adjoint i = 𝟙 Sq) (j : (X a).range ⊗ (X b).range ⟶ Sq)
    (e : j ≫ i = (liftFamily real ru X hru fix hut law).pairIncl a b)
    (rule : ((X x).range ◁ (d.adjoint j ≫ j)) ≫ wordCross D (X x).letterPassage i =
      wordCross D (X x).letterPassage i ≫ ((d.adjoint j ≫ j) ▷ (X x).range)) :
    ((D.appendIso _ _).hom ≫ ((liftFamily real ru X hru fix hut law).pairRange a b ⊗ₘ
        (d.adjoint (lincl real X (.inr (.inr x))) ≫ lincl real X (.inr (.inr x)))) ≫ (D.appendIso _ _).inv) ≫
      ((D.appendIso _ _).hom ≫ (liftFamily real ru X hru fix hut law).pairRealPass a b (lword real X (.inr (.inr x))) ≫
        (D.appendIso _ _).inv) =
    ((D.appendIso _ _).hom ≫ ((liftFamily real ru X hru fix hut law).pairRange a b ⊗ₘ
        (d.adjoint (lincl real X (.inr (.inr x))) ≫ lincl real X (.inr (.inr x)))) ≫ (D.appendIso _ _).inv) ≫
      d.adjoint (d.adjoint ((lincl real X (.inr (.inr x)) ⊗ₘ i) ≫ (D.appendIso _ _).inv) ≫
        wordCross D (X x).letterPassage i ≫ ((i ⊗ₘ lincl real X (.inr (.inr x))) ≫ (D.appendIso _ _).inv)) := by
  have core := liftFamily_pairRealPass_symm real ru X hru fix hut law symm a b x
  have wm := Realized.word_map (liftAlphabet real ru X hru fix) ((liftFamily real ru X hru fix hut law).rule x)
    ((liftFamily real ru X hru fix hut law).pairW a b)
  have hs : (j ≫ i) ≫ d.adjoint i ≫ i = j ≫ i := by
    rw [Category.assoc, ← Category.assoc i, hi, Category.id_comp]
  have hk := (congrArg (fun t => t ≫ d.adjoint i ≫ i) e).symm.trans (hs.trans e)
  have g := realize_wordCross_sub D (X x).letterPassage (lincl real X (.inr (.inr x))) i
    ((liftFamily real ru X hru fix hut law).pairIncl a b) hk
  have hG := (congrArg (fun t => d.adjoint ((liftAlphabet real ru X hru fix).rincl
      (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (.inr (.inr x)))
        ((liftFamily real ru X hru fix hut law).pairW a b))) ≫ t ≫
      (liftAlphabet real ru X hru fix).rincl (FreeMonoidalCategory.tensor
        ((liftFamily real ru X hru fix hut law).pairW a b) (FreeMonoidalCategory.of (.inr (.inr x))))) wm).trans g
  have alg := stepOne_cut_algebra (d := d) (D.appendIso _ _) (D.appendIso _ _)
    ((liftFamily real ru X hru fix hut law).pairRange a b)
    (d.adjoint (lincl real X (.inr (.inr x))) ≫ lincl real X (.inr (.inr x)))
    ((liftFamily real ru X hru fix hut law).pairRange_idem a b)
    (range_idem ((liftAlphabet real ru X hru fix).ι_iso (.inr (.inr x))))
    (adjoint_range_self (d := d) ((liftFamily real ru X hru fix hut law).pairIncl a b))
    (D.appendIso_adjoint _ _) (D.appendIso_adjoint _ _)
    ((liftFamily real ru X hru fix hut law).pairRealPass a b (lword real X (.inr (.inr x)))) _ _ _ core hG rfl
  have comm := realized_cross_range_comm (d := d) (lincl real X (.inr (.inr x))) i j
    ((liftFamily real ru X hru fix hut law).pairIncl a b) e (D.appendIso _ _) (D.appendIso _ _)
    (wordCross D (X x).letterPassage i) (D.appendIso_adjoint_inv _ _) hi rule
  exact stepOne_cut_absorb (d := d) (D.appendIso _ _) (D.appendIso _ _)
    ((liftFamily real ru X hru fix hut law).pairRange a b)
    (d.adjoint (lincl real X (.inr (.inr x))) ≫ lincl real X (.inr (.inr x)))
    ((liftFamily real ru X hru fix hut law).pairRange_idem a b)
    (adjoint_range_self (d := d) ((liftFamily real ru X hru fix hut law).pairIncl a b))
    (D.appendIso_adjoint _ _) (D.appendIso_adjoint _ _)
    ((liftFamily real ru X hru fix hut law).pairRealPass a b (lword real X (.inr (.inr x)))) _ _ alg comm rfl

end ZGen

end SymPlGH.Evaluation.Odd.Record
