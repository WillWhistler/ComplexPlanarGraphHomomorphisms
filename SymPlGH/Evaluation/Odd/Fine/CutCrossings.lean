module

public import SymPlGH.Evaluation.Odd.Fine.HostCableLaws

/-!
# The crossings of a cut (Lemmas 15.16 and 15.17)

Lemma 15.16 (the braid relations; the passage of `D ⊗ D` through every word `Y`,
cabled from `c_(D,Y)`, is natural for `R`; the double passage of `K` through every word is the
identity, the monodromy having its coefficients in `K ⊗ K`; the opened positions are covariant at the same
position under `F(R)` and every `F(c_(D,Y))`; both unit flips and
COPY naturality on both strands), Lemma 15.17 (the words of total grade zero in the
symmetric family).

The datum on a cut `K : CutStrands R` from which the symmetric family of the vacuum pieces is formed:

* `DetectorPassage.MulFlip X m T`: a product `m` of a detector passes `T` as the cable of its two inputs,
  `(m ▷ T) c_T = c^{(2)}_T (T ◁ m)`; it holds on the unit and is closed under tensor products.
* `CutStrands.strand`: the two strands, `true = D_R`, `false = D_L`.
* `CutDetectors K`: the passages of the two strands through every object, cabled, trivial on the unit,
  unitary; `CutDetectors.X p` the detector of the strand `p`.
* `CutCrossingsCore K`: the twist `τ` as the passage of `D_L` through `D_R` and its adjoint as the passage back;
  naturality in the passed slot for the products, units and positions of both strands and for each other
  (the braid relations); in the passing slot the unit flip, the product law and the covariance of the
  vacuum projection of the passing strand (Lemma 13.3); the trivial monodromy of the vacuum of each strand with
  that strand on either side.
* `CutCrossings K`: these, with the closed arrows natural for both strands scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A product of a detector passes `T` as the cable of its two inputs**:
`(m ▷ T) c_T = c^{(2)}_T (T ◁ m)`, `c^{(2)}` the cable of the detector with itself. -/
def DetectorPassage.MulFlip (X : DetectorPassage d) (m : X.obj ⊗ X.obj ⟶ X.obj) (T : C) : Prop :=
  (m ▷ T) ≫ X.pass T = DetectorPassage.cablePass X X T ≫ (T ◁ m)

/-- The flip of a multiplication passes to tensor products. -/
theorem DetectorPassage.MulFlip.tensor {X : DetectorPassage d} {m : X.obj ⊗ X.obj ⟶ X.obj} {T T' : C}
    (h : X.MulFlip m T) (h' : X.MulFlip m T') : X.MulFlip m (T ⊗ T') := by
  unfold DetectorPassage.MulFlip at *
  first | rw [X.tensor, DetectorPassage.cablePass_tensor] | (rw [X.tensor]; dsimp only; rw [DetectorPassage.cablePass_tensor])
  calc (m ▷ (T ⊗ T')) ≫ (α_ _ _ _).inv ≫ (X.pass T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ X.pass T') ≫
        (α_ _ _ _).inv
      = (α_ _ _ _).inv ≫ (((m ▷ T) ≫ X.pass T) ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ X.pass T') ≫
          (α_ _ _ _).inv := by monoidal
    _ = (α_ _ _ _).inv ≫ ((DetectorPassage.cablePass X X T ≫ (T ◁ m)) ▷ T') ≫ (α_ _ _ _).hom ≫
          (T ◁ X.pass T') ≫ (α_ _ _ _).inv := by rw [h]
    _ = (α_ _ _ _).inv ≫ (DetectorPassage.cablePass X X T ▷ T') ≫ (α_ _ _ _).hom ≫
          (T ◁ ((m ▷ T') ≫ X.pass T')) ≫ (α_ _ _ _).inv := by monoidal
    _ = (α_ _ _ _).inv ≫ (DetectorPassage.cablePass X X T ▷ T') ≫ (α_ _ _ _).hom ≫
          (T ◁ (DetectorPassage.cablePass X X T' ≫ (T' ◁ m))) ≫ (α_ _ _ _).inv := by rw [h']
    _ = ((α_ _ _ _).inv ≫ (DetectorPassage.cablePass X X T ▷ T') ≫ (α_ _ _ _).hom ≫
          (T ◁ DetectorPassage.cablePass X X T') ≫ (α_ _ _ _).inv) ≫ ((T ⊗ T') ◁ m) := by monoidal

/-- Every multiplication flips through the unit. -/
theorem DetectorPassage.mulFlip_unit (X : DetectorPassage d) (m : X.obj ⊗ X.obj ⟶ X.obj) :
    X.MulFlip m (𝟙_ C) := by
  unfold DetectorPassage.MulFlip
  rw [X.unit]
  unfold DetectorPassage.cablePass
  rw [X.unit]
  monoidal

/-- **An endomorphism of a detector is carried through `T` by the passage**: `(e ▷ T) c_T = c_T (T ◁ e)`. -/
def DetectorPassage.EndoFlip (X : DetectorPassage d) (e : X.obj ⟶ X.obj) (T : C) : Prop :=
  (e ▷ T) ≫ X.pass T = X.pass T ≫ (T ◁ e)

/-- The flip of an endomorphism passes to tensor products. -/
theorem DetectorPassage.EndoFlip.tensor {X : DetectorPassage d} {e : X.obj ⟶ X.obj} {T T' : C}
    (h : X.EndoFlip e T) (h' : X.EndoFlip e T') : X.EndoFlip e (T ⊗ T') := by
  unfold DetectorPassage.EndoFlip at *
  rw [X.tensor]
  calc (e ▷ (T ⊗ T')) ≫ (α_ _ _ _).inv ≫ (X.pass T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ X.pass T') ≫
        (α_ _ _ _).inv
      = (α_ _ _ _).inv ≫ (((e ▷ T) ≫ X.pass T) ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ X.pass T') ≫
          (α_ _ _ _).inv := by monoidal
    _ = (α_ _ _ _).inv ≫ ((X.pass T ≫ (T ◁ e)) ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ X.pass T') ≫
          (α_ _ _ _).inv := by rw [h]
    _ = (α_ _ _ _).inv ≫ (X.pass T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ ((e ▷ T') ≫ X.pass T')) ≫
          (α_ _ _ _).inv := by monoidal
    _ = (α_ _ _ _).inv ≫ (X.pass T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ (X.pass T' ≫ (T' ◁ e))) ≫
          (α_ _ _ _).inv := by rw [h']
    _ = ((α_ _ _ _).inv ≫ (X.pass T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ X.pass T') ≫ (α_ _ _ _).inv) ≫
          ((T ⊗ T') ◁ e) := by monoidal

/-- Every endomorphism flips through the unit. -/
theorem DetectorPassage.endoFlip_unit (X : DetectorPassage d) (e : X.obj ⟶ X.obj) :
    X.EndoFlip e (𝟙_ C) := by
  unfold DetectorPassage.EndoFlip
  rw [X.unit]
  calc (e ▷ 𝟙_ C) ≫ (ρ_ X.obj).hom ≫ (λ_ X.obj).inv = (ρ_ X.obj).hom ≫ e ≫ (λ_ X.obj).inv := by
        rw [← Category.assoc, MonoidalCategory.rightUnitor_naturality, Category.assoc]
    _ = ((ρ_ X.obj).hom ≫ (λ_ X.obj).inv) ≫ (𝟙_ C ◁ e) := by
        rw [Category.assoc, MonoidalCategory.leftUnitor_inv_naturality]

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

/-- The two strands of a cut: `true` is `D_R`, `false` is `D_L`. -/
def CutStrands.strand (K : CutStrands R) : Bool → StrandComponent R
  | true => K.KR
  | false => K.KL

/-- **The passages of the two strands of a cut through every object** Lemma 15.16, Lemma 13.19: cabled
over tensor products, trivial on the unit, unitary. -/
structure CutDetectors (K : CutStrands R) where
  pass : ∀ (p : Bool) (T : C), (K.strand p).A.obj ⊗ T ⟶ T ⊗ (K.strand p).A.obj
  tensor : ∀ p T T', pass p (T ⊗ T') =
    (α_ _ _ _).inv ≫ pass p T ▷ T' ≫ (α_ _ _ _).hom ≫ T ◁ pass p T' ≫ (α_ _ _ _).inv
  unit : ∀ p, pass p (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv
  unitary : ∀ p T, D.adjoint (pass p T) ≫ pass p T = 𝟙 _
  unitary' : ∀ p T, pass p T ≫ D.adjoint (pass p T) = 𝟙 _

/-- The detector of the strand `p`. -/
def CutDetectors.X {K : CutStrands R} (P : CutDetectors K) (p : Bool) : DetectorPassage D where
  obj := (K.strand p).A.obj
  pass := P.pass p
  tensor := P.tensor p
  unit := P.unit p
  unitary := P.unitary p
  unitary' := P.unitary' p

/-- **The crossings of a cut up to the closed arrows** (Lemma 15.16): the passages of
the two strands through every object, the passage of `D_L` through `D_R` being the twist `τ` and that of
`D_R` through `D_L` its adjoint; natural in the passed slot for the products, units and positions of both
strands and for each other (the braid relations); in the passing slot flipping the unit, natural for the
product and keeping the vacuum of the passing strand; the vacuum of each strand of trivial monodromy
with that strand. -/
structure CutCrossingsCore (K : CutStrands R) extends CutDetectors K where
  twist : pass false (K.strand true).A.obj = K.τ
  twistBack : pass true (K.strand false).A.obj = D.adjoint K.τ
  natMul : ∀ p p', (toCutDetectors.X p).Natural (K.strand p').A.mul
  natUnit : ∀ p p', (toCutDetectors.X p).Natural (K.strand p').A.unit
  natProj : ∀ p p' (g : (K.strand p').ι), (toCutDetectors.X p).Natural ((K.strand p').proj g)
  braid : ∀ p p' (T : C), (toCutDetectors.X p).Natural (pass p' T)
  flipUnit : ∀ p (T : C), (toCutDetectors.X p).UnitFlip (K.strand p).A.unit T
  flipMul : ∀ p (T : C), (toCutDetectors.X p).MulFlip (K.strand p).A.mul T
  flipVac : ∀ p (T : C), (toCutDetectors.X p).EndoFlip ((K.strand p).proj (K.strand p).vac) T
  vacuumLeft : ∀ p, ((K.strand p).proj (K.strand p).vac ▷ (K.strand p).A.obj) ≫
      pass p (K.strand p).A.obj ≫ pass p (K.strand p).A.obj =
    (K.strand p).proj (K.strand p).vac ▷ (K.strand p).A.obj
  vacuumRight : ∀ p, ((K.strand p).A.obj ◁ (K.strand p).proj (K.strand p).vac) ≫
      pass p (K.strand p).A.obj ≫ pass p (K.strand p).A.obj =
    (K.strand p).A.obj ◁ (K.strand p).proj (K.strand p).vac

/-- **The crossings of a cut** (Lemmas 15.16 and 15.17): the crossings up to the
closed arrows (`CutCrossingsCore`), with the closed arrows natural for both strands scalars. -/
structure CutCrossings (K : CutStrands R) extends CutCrossingsCore K where
  scalar : ∀ z : 𝟙_ C ⟶ 𝟙_ C, (∀ p, (toCutDetectors.X p).Natural z) → ∃ a : ℂ, z = a • 𝟙 _

/-- The crossings of a cut up to the closed arrows. -/
instance {K : CutStrands R} : Coe (CutCrossings K) (CutCrossingsCore K) := ⟨CutCrossings.toCutCrossingsCore⟩

end SymPlGH.Evaluation.Odd.Fine
