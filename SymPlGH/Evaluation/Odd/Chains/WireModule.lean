module

public import SymPlGH.Evaluation.Odd.Chains.TransportedModule

/-!
# The cut wire as a module over its endomorphism algebra (Section 15)

Lemma 15.16 and its proof (with `a := q / h_R` and `d := a^(-1/2) ev_M : Mᵛ M → K`, the left action `act_M`;
with `d = k^(-1/2) ev_M` and `E_z = M Mᵛ`, the product `1_M d 1_(Mᵛ)` has unit `√k coev_M`).

`E = M Mᵛ` acts on `M` by contracting `Mᵛ M` with `d` (`EndAlgebra.wireAct`). With the snake identity
of `d` and the unit of `E` (`EndAlgebra.Snake`), this is a dagger module (`EndAlgebra.wireModule`).
A probe `D` with a host passage through `E` and a splitting `P` of `Mᵛ ⊗_E (D M)` is a
`DescendedProbe`; its Morita factor `χ = b_0^* : D M → M P` is unitary (`DescendedProbe.chi_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

variable (A : EndAlgebra d)

/-- The snake identity of the normalised evaluation `d` with the unit of `E` (Section 15: the
unit `√k coev_M` against `d = k^(-1/2) ev_M`). -/
def Snake : Prop :=
  (λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) ≫ (ρ_ A.M).hom = 𝟙 A.M

/-- The action of `E = M Mᵛ` on `M`: contract `Mᵛ M` by `d`. -/
def wireAct : (A.M ⊗ A.Md) ⊗ A.M ⟶ A.M :=
  (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) ≫ (ρ_ A.M).hom

/-- The action of the endomorphism algebra `M ⊗ Mᵛ` on the wire is associative. -/
theorem wireAct_assoc : (A.mul ▷ A.M) ≫ A.wireAct =
    (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).hom ≫ ((A.M ⊗ A.Md) ◁ A.wireAct) ≫ A.wireAct := by
  have ex : (A.ev ▷ (A.Md ⊗ A.M)) ≫ (𝟙_ C ◁ A.ev) = ((A.Md ⊗ A.M) ◁ A.ev) ≫ (A.ev ▷ 𝟙_ C) :=
    (MonoidalCategory.whisker_exchange A.ev A.ev).symm
  have l : (A.mul ▷ A.M) ≫ A.wireAct =
      (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).hom ≫ (α_ A.M A.Md ((A.M ⊗ A.Md) ⊗ A.M)).hom ≫
        (A.M ◁ (A.Md ◁ (α_ A.M A.Md A.M).hom)) ≫ (A.M ◁ (α_ A.Md A.M (A.Md ⊗ A.M)).inv) ≫
        (A.M ◁ ((A.ev ▷ (A.Md ⊗ A.M)) ≫ (𝟙_ C ◁ A.ev))) ≫ (A.M ◁ (λ_ (𝟙_ C)).hom) ≫ (ρ_ A.M).hom := by
    unfold mul wireAct; monoidal
  have r : (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).hom ≫ ((A.M ⊗ A.Md) ◁ A.wireAct) ≫ A.wireAct =
      (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).hom ≫ (α_ A.M A.Md ((A.M ⊗ A.Md) ⊗ A.M)).hom ≫
        (A.M ◁ (A.Md ◁ (α_ A.M A.Md A.M).hom)) ≫ (A.M ◁ (α_ A.Md A.M (A.Md ⊗ A.M)).inv) ≫
        (A.M ◁ (((A.Md ⊗ A.M) ◁ A.ev) ≫ (A.ev ▷ 𝟙_ C))) ≫ (A.M ◁ (λ_ (𝟙_ C)).hom) ≫ (ρ_ A.M).hom := by
    unfold wireAct; monoidal
  rw [l, r, ex]

/-- Under the snake identity, the action of `M ⊗ Mᵛ` on the wire is unital. -/
theorem wireAct_unit (h : A.Snake) : (λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ A.wireAct = 𝟙 A.M := h

/-- Under the snake identity, the adjoint wire action is the inverse left unitor, then the
    comultiplied unit on the first factor, then the associator and the wire action on the last
    factors. -/
theorem wireAct_adjoint (h : A.Snake) :
    d.adjoint A.wireAct = (λ_ A.M).inv ≫ ((A.unit ≫ d.adjoint A.mul) ▷ A.M) ≫
      (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).hom ≫ ((A.M ⊗ A.Md) ◁ A.wireAct) := by
  have ex : (d.adjoint A.ev ▷ (A.Md ⊗ A.M)) ≫ ((A.Md ⊗ A.M) ◁ A.ev) =
      (𝟙_ C ◁ A.ev) ≫ (d.adjoint A.ev ▷ 𝟙_ C) :=
    (MonoidalCategory.whisker_exchange (d.adjoint A.ev) A.ev).symm
  have r : (λ_ A.M).inv ≫ ((A.unit ≫ d.adjoint A.mul) ▷ A.M) ≫
      (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).hom ≫ ((A.M ⊗ A.Md) ◁ A.wireAct) =
      (λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ (A.M ◁ (λ_ (A.Md ⊗ A.M)).inv) ≫
        (A.M ◁ ((d.adjoint A.ev ▷ (A.Md ⊗ A.M)) ≫ ((A.Md ⊗ A.M) ◁ A.ev))) ≫
        (A.M ◁ (ρ_ (A.Md ⊗ A.M)).hom) ≫ (α_ A.M A.Md A.M).inv := by
    unfold mul wireAct
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_associator_inv, d.adjoint_leftUnitor]
    monoidal
  rw [r, ex]
  have s : (λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ (A.M ◁ (λ_ (A.Md ⊗ A.M)).inv) ≫
      (A.M ◁ ((𝟙_ C ◁ A.ev) ≫ (d.adjoint A.ev ▷ 𝟙_ C))) ≫ (A.M ◁ (ρ_ (A.Md ⊗ A.M)).hom) ≫
      (α_ A.M A.Md A.M).inv =
      ((λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) ≫ (ρ_ A.M).hom) ≫
        (ρ_ A.M).inv ≫ (A.M ◁ d.adjoint A.ev) ≫ (α_ A.M A.Md A.M).inv := by
    monoidal
  rw [s, h, Category.id_comp]
  unfold wireAct
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator, d.adjoint_rightUnitor,
    Category.assoc]

/-- **The cut wire `M` as a dagger module over `E = M Mᵛ`** (Section 15). -/
def wireModule (hl : A.Laws) (h : A.Snake) : DaggerModule (A.toFrobenius hl) where
  obj := A.M
  act := A.wireAct
  act_assoc := A.wireAct_assoc
  act_unit := A.wireAct_unit h
  act_adjoint := A.wireAct_adjoint h

/-- **The descended probe** (Section 15): a probe `D` with its host passage through `E = M Mᵛ`,
given through the inverse passage `c: E ⊗ D → D ⊗ E` natural for the product, the unit and the
coproduct of `E` (Section 15: the S-host is natural for the composition, unit and adjoint of `E_p`),
and a splitting `ι: P → Mᵛ ⊗ (D ⊗ M)` of the balancing projection of `Mᵛ ⊗_E (D M)`. -/
structure DescendedProbe (hl : A.Laws) (hs : A.Snake) where
  D : C
  c : Passage d (A.M ⊗ A.Md) D
  c_mul : c.MulNatural (A.toFrobenius hl)
  c_unit : c.UnitFlip (A.toFrobenius hl)
  c_comul : ComulNatural (A.toFrobenius hl) c
  P : C
  ι : P ⟶ A.Md ⊗ (D ⊗ A.M)
  iso : ι ≫ d.adjoint ι = 𝟙 P
  range : d.adjoint ι ≫ ι =
    balancing ((A.wireModule hl hs).transport c c_mul c_unit c_comul)

namespace DescendedProbe

variable {A} {hl : A.Laws} {hs : A.Snake} (X : A.DescendedProbe hl hs)

/-- The action `b_0 : M (Mᵛ (D M)) → D M` of `E` on `D M`, reassociated. -/
def b0 : A.M ⊗ (A.Md ⊗ (X.D ⊗ A.M)) ⟶ X.D ⊗ A.M :=
  descentAction ((A.wireModule hl hs).transport X.c X.c_mul X.c_unit X.c_comul)

/-- The Morita factor `χ = b_0^* : D M → M P` (Section 15). -/
def chi : X.D ⊗ A.M ⟶ A.M ⊗ X.P := d.adjoint X.b0 ≫ (A.M ◁ d.adjoint X.ι)

/-- **`χ` is unitary** (Lemma 15.16 and its proof: the map `χ := b_0^* : D M → M P` is a unitary Morita
factor). -/
theorem chi_unitary : X.chi ≫ d.adjoint X.chi = 𝟙 (X.D ⊗ A.M) ∧
    d.adjoint X.chi ≫ X.chi = 𝟙 (A.M ⊗ X.P) := by
  have h := moritaDescent ((A.wireModule hl hs).transport X.c X.c_mul X.c_unit X.c_comul) X.ι X.iso
    X.range
  have adj : d.adjoint X.chi = (A.M ◁ X.ι) ≫ X.b0 := by
    simp only [chi, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint]
  rw [adj]
  exact ⟨h.1, h.2⟩

end DescendedProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
