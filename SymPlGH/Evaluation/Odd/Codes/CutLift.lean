module

public import SymPlGH.Evaluation.Odd.Codes.CutCheck
public import SymPlGH.Evaluation.Odd.Codes.LiftedCode

/-!
# Lifted codes whose laws are checked at the matching cut (Section 15)

Section 15 (every structural map at the matching cut lifts to the transported objects over the chains,
naturally for the passages through `W` and `Wᵛ` and for the other neutral lifts, and an equation between such
lifted maps holds when it holds at the matching cut: both sides intertwine the passage through `eW`, and tensoring
with `eW` is faithful), Lemma 15.17 (the product and unit squares of `J` are composites of the structural
squares, so `J` and its structure lift).

`CutLift N B σ E`: actual products and units on members of the symmetric neutral family, natural
for the passages through the letters (the lifted structural maps), on neutral objects, with a
letter `W` reaching every point from the cut `E` (`BlockReading.CutReaches`), whose laws hold in
the blocks at the points of `E`. Every law of `LiftedCodeFamily` is an equation between maps of
neutral objects both of whose sides intertwine the cabled passages through `W` (built from the
passages of the codes, the crossings of the family, the associator and the unitors), so it holds
by the checking rule `BlockReading.eq_of_cut` (`CutLift.family`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {Λ : Type} {letter : Λ → C}

/-- **Lifted structural maps with their laws at the matching cut.** -/
structure CutLift (N : SymmetricNeutralFamily act letter) (B : BlockReading d)
    (σ : Type) (E : Set B.Pt) where
  mem : σ → N.ι
  mul : ∀ s, N.obj (mem s) ⊗ N.obj (mem s) ⟶ N.obj (mem s)
  unit : ∀ s, 𝟙_ C ⟶ N.obj (mem s)
  mul_actual : ∀ s, mul s ∈ act.actual
  unit_actual : ∀ s, unit s ∈ act.actual
  /-- The lifts are natural for the passages through the letters. -/
  letter_mul : ∀ s b, (mul s ▷ letter b) ≫ (N.letterPassage (mem s) b).map =
    (α_ _ _ _).hom ≫ (_ ◁ (N.letterPassage (mem s) b).map) ≫ (α_ _ _ _).inv ≫
      ((N.letterPassage (mem s) b).map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mul s)
  letter_unit : ∀ s b, (λ_ _).inv ≫ (unit s ▷ letter b) ≫ (N.letterPassage (mem s) b).map =
    (ρ_ _).inv ≫ (_ ◁ unit s)
  size : σ → ℕ
  /-- The codes sit on neutral objects. -/
  neutral : ∀ s, B.neutral (N.obj (mem s))
  /-- A letter reaching every point from the cut. -/
  wire : Λ
  reaches : B.CutReaches (letter wire) E
  /-- The laws at the points of the cut. -/
  cut_assoc : ∀ s, ∀ α ∈ E, B.read ((mul s ▷ N.obj (mem s)) ≫ mul s) α α =
    B.read ((α_ _ _ _).hom ≫ (N.obj (mem s) ◁ mul s) ≫ mul s) α α
  cut_unit_mul : ∀ s, ∀ α ∈ E,
    B.read ((λ_ _).inv ≫ (unit s ▷ N.obj (mem s)) ≫ mul s) α α = B.read (𝟙 (N.obj (mem s))) α α
  cut_mul_unit : ∀ s, ∀ α ∈ E,
    B.read ((ρ_ _).inv ≫ (N.obj (mem s) ◁ unit s) ≫ mul s) α α = B.read (𝟙 (N.obj (mem s))) α α
  cut_special : ∀ s, ∀ α ∈ E,
    B.read (d.adjoint (mul s) ≫ mul s) α α = B.read (𝟙 (N.obj (mem s))) α α
  cut_frobenius : ∀ s, ∀ α ∈ E,
    B.read ((N.obj (mem s) ◁ d.adjoint (mul s)) ≫ (α_ _ _ _).inv ≫ (mul s ▷ N.obj (mem s))) α α =
      B.read (mul s ≫ d.adjoint (mul s)) α α
  cut_comm : ∀ s, ∀ α ∈ E,
    B.read ((N.cross (mem s) (mem s)).map ≫ mul s) α α = B.read (mul s) α α
  cut_cross_mul : ∀ s t, ∀ α ∈ E,
    B.read ((mul s ▷ N.obj (mem t)) ≫ (N.cross (mem s) (mem t)).map) α α =
      B.read ((α_ _ _ _).hom ≫ (N.obj (mem s) ◁ (N.cross (mem s) (mem t)).map) ≫ (α_ _ _ _).inv ≫
        ((N.cross (mem s) (mem t)).map ▷ N.obj (mem s)) ≫ (α_ _ _ _).hom ≫
          (N.obj (mem t) ◁ mul s)) α α
  cut_cross_unit : ∀ s t, ∀ α ∈ E,
    B.read ((λ_ _).inv ≫ (unit s ▷ N.obj (mem t)) ≫ (N.cross (mem s) (mem t)).map) α α =
      B.read ((ρ_ _).inv ≫ (N.obj (mem t) ◁ unit s)) α α
  cut_braid : ∀ s t u, ∀ α ∈ E,
    B.read (((N.cross (mem s) (mem t)).map ▷ N.obj (mem u)) ≫ (α_ _ _ _).hom ≫
      (N.obj (mem t) ◁ (N.cross (mem s) (mem u)).map) ≫ (α_ _ _ _).inv ≫
        ((N.cross (mem t) (mem u)).map ▷ N.obj (mem s)) ≫ (α_ _ _ _).hom) α α =
    B.read ((α_ _ _ _).hom ≫ (N.obj (mem s) ◁ (N.cross (mem t) (mem u)).map) ≫ (α_ _ _ _).inv ≫
      ((N.cross (mem s) (mem u)).map ▷ N.obj (mem t)) ≫ (α_ _ _ _).hom ≫
        (N.obj (mem u) ◁ (N.cross (mem s) (mem t)).map)) α α
  cut_fixesCopy : ∀ s, ∀ α ∈ E,
    B.read (d.adjoint (mul s) ≫ (N.cross (mem s) (mem s)).map) α α = B.read (d.adjoint (mul s)) α α
  cut_unit_norm : ∀ s, ∀ α ∈ E,
    B.read (unit s ≫ d.adjoint (unit s)) α α = B.read (((size s : ℂ)) • 𝟙 (𝟙_ C)) α α

namespace CutLift

open SymPlGH.Evaluation.Odd.Structure.Passage

variable {N : SymmetricNeutralFamily act letter} {B : BlockReading d} {σ : Type}
  {E : Set B.Pt} (L : CutLift N B σ E)

/-- The passage of the code `s` through the reaching letter. -/
abbrev P (s : σ) : Passage d (N.obj (L.mem s)) (letter L.wire) :=
  N.letterPassage (L.mem s) L.wire

/-- The multiplication of each lifted code intertwines the passages of the matching cut. -/
theorem hm (s : σ) : Intertwines ((L.P s).tensorLeft (L.P s)) (L.P s) (L.mul s) :=
  intertwines_of_mul_square (L.letter_mul s L.wire)

/-- The unit of each lifted code intertwines the passages of the matching cut. -/
theorem hu (s : σ) : Intertwines (ofUnit (letter L.wire)) (L.P s) (L.unit s) :=
  intertwines_of_unit_square (L.letter_unit s L.wire)

/-- The crossings of the lifted codes intertwine the passages of the matching cut. -/
theorem hc (s t : σ) : Intertwines ((L.P s).tensorLeft (L.P t)) ((L.P t).tensorLeft (L.P s))
    (N.cross (L.mem s) (L.mem t)).map :=
  N.cross_passage (L.mem s) (L.mem t) L.wire

/-- **The lifted code family** (Section 15): every law holds because it holds
at the matching cut. -/
def family : LiftedCodeFamily N σ where
  mem := L.mem
  mul := L.mul
  unit := L.unit
  mul_assoc s := B.eq_of_cut
    (B.neutral_tensor (B.neutral_tensor (L.neutral s) (L.neutral s)) (L.neutral s)) (L.neutral s)
    (((L.hm s).whiskerRight (L.P s)).comp (L.hm s))
    ((Intertwines.assoc_hom (L.P s) (L.P s) (L.P s)).comp
      ((Intertwines.whiskerLeft (L.P s) (L.hm s)).comp (L.hm s)))
    L.reaches (L.cut_assoc s)
  unit_mul s := B.eq_of_cut (L.neutral s) (L.neutral s)
    ((Intertwines.leftUnitor_inv (L.P s)).comp (((L.hu s).whiskerRight (L.P s)).comp (L.hm s)))
    (Intertwines.id (L.P s)) L.reaches (L.cut_unit_mul s)
  mul_unit s := B.eq_of_cut (L.neutral s) (L.neutral s)
    ((Intertwines.rightUnitor_inv (L.P s)).comp
      ((Intertwines.whiskerLeft (L.P s) (L.hu s)).comp (L.hm s)))
    (Intertwines.id (L.P s)) L.reaches (L.cut_mul_unit s)
  special s := B.eq_of_cut (L.neutral s) (L.neutral s)
    ((L.hm s).adjoint.comp (L.hm s)) (Intertwines.id (L.P s)) L.reaches (L.cut_special s)
  frobenius s := B.eq_of_cut
    (B.neutral_tensor (L.neutral s) (L.neutral s)) (B.neutral_tensor (L.neutral s) (L.neutral s))
    ((Intertwines.whiskerLeft (L.P s) (L.hm s).adjoint).comp
      ((Intertwines.assoc_inv (L.P s) (L.P s) (L.P s)).comp ((L.hm s).whiskerRight (L.P s))))
    ((L.hm s).comp (L.hm s).adjoint) L.reaches (L.cut_frobenius s)
  mul_actual := L.mul_actual
  unit_actual := L.unit_actual
  comm s := B.eq_of_cut (B.neutral_tensor (L.neutral s) (L.neutral s)) (L.neutral s)
    ((L.hc s s).comp (L.hm s)) (L.hm s) L.reaches (L.cut_comm s)
  cross_mul s t := B.eq_of_cut
    (B.neutral_tensor (B.neutral_tensor (L.neutral s) (L.neutral s)) (L.neutral t))
    (B.neutral_tensor (L.neutral t) (L.neutral s))
    (((L.hm s).whiskerRight (L.P t)).comp (L.hc s t))
    ((Intertwines.assoc_hom (L.P s) (L.P s) (L.P t)).comp
      ((Intertwines.whiskerLeft (L.P s) (L.hc s t)).comp
        ((Intertwines.assoc_inv (L.P s) (L.P t) (L.P s)).comp
          (((L.hc s t).whiskerRight (L.P s)).comp
            ((Intertwines.assoc_hom (L.P t) (L.P s) (L.P s)).comp
              (Intertwines.whiskerLeft (L.P t) (L.hm s)))))))
    L.reaches (L.cut_cross_mul s t)
  cross_unit s t := B.eq_of_cut (L.neutral t) (B.neutral_tensor (L.neutral t) (L.neutral s))
    ((Intertwines.leftUnitor_inv (L.P t)).comp (((L.hu s).whiskerRight (L.P t)).comp (L.hc s t)))
    ((Intertwines.rightUnitor_inv (L.P t)).comp (Intertwines.whiskerLeft (L.P t) (L.hu s)))
    L.reaches (L.cut_cross_unit s t)
  braid s t u := B.eq_of_cut
    (B.neutral_tensor (B.neutral_tensor (L.neutral s) (L.neutral t)) (L.neutral u))
    (B.neutral_tensor (L.neutral u) (B.neutral_tensor (L.neutral t) (L.neutral s)))
    (((L.hc s t).whiskerRight (L.P u)).comp
      ((Intertwines.assoc_hom (L.P t) (L.P s) (L.P u)).comp
        ((Intertwines.whiskerLeft (L.P t) (L.hc s u)).comp
          ((Intertwines.assoc_inv (L.P t) (L.P u) (L.P s)).comp
            (((L.hc t u).whiskerRight (L.P s)).comp
              (Intertwines.assoc_hom (L.P u) (L.P t) (L.P s)))))))
    ((Intertwines.assoc_hom (L.P s) (L.P t) (L.P u)).comp
      ((Intertwines.whiskerLeft (L.P s) (L.hc t u)).comp
        ((Intertwines.assoc_inv (L.P s) (L.P u) (L.P t)).comp
          (((L.hc s u).whiskerRight (L.P t)).comp
            ((Intertwines.assoc_hom (L.P u) (L.P s) (L.P t)).comp
              (Intertwines.whiskerLeft (L.P u) (L.hc s t)))))))
    L.reaches (L.cut_braid s t u)
  fixesCopy s := B.eq_of_cut (L.neutral s) (B.neutral_tensor (L.neutral s) (L.neutral s))
    ((L.hm s).adjoint.comp (L.hc s s)) (L.hm s).adjoint L.reaches (L.cut_fixesCopy s)
  letter_mul := L.letter_mul
  letter_unit := L.letter_unit
  size := L.size
  unit_norm s := B.eq_of_cut B.neutral_unit B.neutral_unit
    ((L.hu s).comp (L.hu s).adjoint) ((Intertwines.id _).smul _) L.reaches (L.cut_unit_norm s)

end CutLift

end SymPlGH.Evaluation.Odd.Codes
