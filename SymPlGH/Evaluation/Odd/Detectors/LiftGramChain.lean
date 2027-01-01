module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPair
public import SymPlGH.Evaluation.Odd.Detectors.FineLifts
public import SymPlGH.Evaluation.Odd.Fine.LiftGram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram identity of the pair lifts at the chain data (Section 44)

Section 44 (the identity `s(1_D m)(Π 1_D)(1_D m^*) = 1_{D D}` of Lemma 15.16(b), transferred
to the full chain).

* `copySandwich A`: the matrix `(1 ⊗ m)(A ⊗ 1)(1 ⊗ m^*)` on `I × I` for the COPY product `m` of `I`;
* `ProductCoordinates Φ`: coordinates of `P²` which are linear, unital and carry the COPY product of the
  coordinates to the product of the probe: the sandwich of `Φ.map A` by the product of the probe is
  `Φ.map (copySandwich A)`, both read on `P ⊗ P`;
* `gram_of_powerCoordinates`: lifts of a natural actual projection `A` with `s · copySandwich A = 1`
  satisfy `Gram`; `pairLift_gram`: the pair lifts of a fine strand satisfy it with `s` the number of
  atoms of its maximal code (`FineCodeData.totalZeroPair_gram`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.CopyPartition
open scoped Matrix Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- The sandwich `(1 ⊗ m)(A ⊗ 1)(1 ⊗ m^*)` of a matrix on `L × L` by the COPY product of `L`. -/
def copySandwich {L : Type} [Fintype L] [DecidableEq L] (A : Matrix (L × L) (L × L) ℂ) :
    Matrix (L × L) (L × L) ℂ :=
  ((1 : Matrix L L ℂ) ⊗ₖ (coordinateCopy (C := L))ᴴ) *
    (A ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
    ((1 : Matrix L L ℂ) ⊗ₖ coordinateCopy (C := L))

/-- The square `P ⊗ (P ⊗ 𝟙)` of a probe read as `P ⊗ P`. -/
def _root_.SymPlGH.Evaluation.Odd.Chains.ChainData.ProbeSide.squareEnd {D : ChainData d act} (s : D.ProbeSide)
    (f : s.power 2 ⟶ s.power 2) : s.probe.obj ⊗ s.probe.obj ⟶ s.probe.obj ⊗ s.probe.obj :=
  (s.probe.obj ◁ (ρ_ _).inv) ≫ f ≫ (s.probe.obj ◁ (ρ_ _).hom)

/-- The square `P ⊗ (P ⊗ 𝟙)` of the probe of a side read as `P ⊗ P`. -/
abbrev squareEnd {D : ChainData d act} (b : Bool) (f : (D.side b).power 2 ⟶ (D.side b).power 2) :
    (D.side b).probe.obj ⊗ (D.side b).probe.obj ⟶ (D.side b).probe.obj ⊗ (D.side b).probe.obj :=
  (D.side b).squareEnd f

/-- **Coordinates of `P²` carrying the COPY product to the product of the probe** (Section 15:
the Frobenius structure of the free presentation of the probe is that of the physical probe). -/
structure ProductCoordinates {D : ChainData d act} {s : D.ProbeSide} {L : Type} [Fintype L] [DecidableEq L]
    (Φ : ProbeCoordinates s 2 (L × L)) : Prop where
  map_one : Φ.map 1 = 𝟙 _
  map_smul : ∀ (c : ℂ) (A : Matrix (L × L) (L × L) ℂ), Φ.map (c • A) = c • Φ.map A
  product : ∀ A, Φ.natural A →
    (s.probe.obj ◁ d.adjoint s.probe.mul) ≫ (α_ _ _ _).inv ≫
      (s.squareEnd (Φ.map A) ▷ s.probe.obj) ≫ (α_ _ _ _).hom ≫
        (s.probe.obj ◁ s.probe.mul) = s.squareEnd (Φ.map (copySandwich A))

/-- The square reading of the chain is the identity. -/
theorem powRead_two {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type}
    {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x))) (b : Pk) : powRead X b 2 = 𝟙 _ := by
  simp only [powRead]
  erw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id]
  rfl

/-- **The Gram identity at the chain data from the coordinates of the probe of each lift**: lifts of natural actual
projections `A x` of coordinates of the squares of their probes with `s x · copySandwich (A x) = 1` satisfy
`Gram`. -/
theorem gram_of_coordinates {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type}
    {side : Ξ → Pk} {L : Ξ → Type} [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)]
    (Φ : ∀ x, ProbeCoordinates (S (side x)) 2 (L x × L x)) (Ψ : ∀ x, ProductCoordinates (Φ x))
    (A : ∀ x, Matrix (L x × L x) (L x × L x) ℂ) (hn : ∀ x, (Φ x).natural (A x)) (hb : ∀ x, (Φ x).bank (A x))
    (herm : ∀ x, (A x)ᴴ = A x) (idem : ∀ x, A x * A x = A x) (s : Ξ → ℝ) (hs : ∀ x, 0 < s x)
    (gram : ∀ x, (s x : ℂ) • copySandwich (A x) = 1) :
    Gram (S := S) (side := side) (fun x => (Φ x).lift (A x) (hn x) (hb x) (herm x) (idem x)) (fun _ => rfl) := by
  intro x
  refine ⟨s x, hs x, ?_⟩
  have e : (d.adjoint (liftSquare (fun x => (Φ x).lift (A x) (hn x) (hb x) (herm x) (idem x)) (fun _ => rfl) x).hom ≫
      (liftSquare (fun x => (Φ x).lift (A x) (hn x) (hb x) (herm x) (idem x)) (fun _ => rfl) x).hom) =
        (S (side x)).squareEnd ((Φ x).map (A x)) := by
    change d.adjoint ((((Φ x).lift (A x) (hn x) (hb x) (herm x) (idem x)).incl ≫
        powRead (fun x => (Φ x).lift (A x) (hn x) (hb x) (herm x) (idem x)) (side x) 2) ≫
        𝟙 _ ≫ ((S (side x)).probe.obj ◁ (ρ_ _).hom)) ≫
      ((((Φ x).lift (A x) (hn x) (hb x) (herm x) (idem x)).incl ≫
        powRead (fun x => (Φ x).lift (A x) (hn x) (hb x) (herm x) (idem x)) (side x) 2) ≫
        𝟙 _ ≫ ((S (side x)).probe.obj ◁ (ρ_ _).hom)) = _
    erw [powRead_two, Category.comp_id, Category.id_comp]
    erw [adjoint_comp', adjoint_whiskerLeft', adjoint_rightUnitor_hom, ChainData.ProbeSide.squareEnd,
      ← (Φ x).lift_proj (A x) (hn x) (hb x) (herm x) (idem x)]
    simp only [TotalZeroLift.proj]
    erw [Category.assoc, Category.assoc]
    rfl
  erw [e, (Ψ x).product (A x) (hn x)]
  have hsm : ∀ (c : ℂ) (f : (S (side x)).power 2 ⟶ (S (side x)).power 2),
      c • (S (side x)).squareEnd f = (S (side x)).squareEnd (c • f) := fun c f => by
    unfold ChainData.ProbeSide.squareEnd
    erw [Linear.smul_comp, Linear.comp_smul]
  rw [hsm, ← (Ψ x).map_smul, gram x, (Ψ x).map_one, ChainData.ProbeSide.squareEnd]
  erw [Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]

end SymPlGH.Evaluation.Odd.Detectors
