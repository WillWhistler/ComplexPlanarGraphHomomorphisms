module

public import SymPlGH.Evaluation.Odd.Chains.CutAction
public import SymPlGH.Evaluation.Odd.Chains.HostInverse

/-!
# The right action of a passing algebra on a word, from its passage and its left action (Lemma 15.17)

See Section 15.

In a `ℂ`-linear monoidal dagger category, let `N` be a special dagger Frobenius algebra with a unitary self-passage
`c`, and `S` an object with a unitary passage `P : N ⊗ S → S ⊗ N` and a left action `l : N ⊗ S → S`:

* `MoritaRealize.act P l := P^* l : S ⊗ N → S`, the right action `l r^(-1)` of the text;
* `MoritaRealize.act_assoc`: it is associative for the braided opposite product `m° = c^* m` when `l` is associative,
  the passage of `N` through the action is its passage through `N` by `c` and then through `S` (the action square),
  and `P` passes `m°`;
* `MoritaRealize.act_unit`: it is unital when `l` is unital and `P` flips the unit;
* `MoritaRealize.act_dagger`: its adjoint inserts the coproduct of the unit of `m°` when the adjoint of `l` inserts
  that of `N`;
* `MoritaRealize.braidedOp`: the braided opposite `(N, c^* m, η)` of a special dagger Frobenius algebra with a
  unitary self-passage natural for the product and the unit on both slots and satisfying the braid relation is a
  special dagger Frobenius algebra (the lifted opposite of Lemma 15.17); `act_rDagger`, `act_rightTrace`: the right
  action is a dagger action of it on the end algebra of `S`, read by the right trace.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.MoritaRealize

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Act

variable {N : FrobeniusAlgebra d} {S : C}

/-- **The right action of a passing algebra** (Lemma 15.17, proof: `l r^(-1)`): pass back through `S`, then act on
the left. -/
def act (P : Passage d N.obj S) (l : N.obj ⊗ S ⟶ S) : S ⊗ N.obj ⟶ S := d.adjoint P.map ≫ l

/-- The square of a passage of `N` through `S` for a product `mo` of `N`, read on the adjoint: passing back a product
is passing back the two factors in turn and multiplying. -/
theorem adjoint_mulSquare (P : Passage d N.obj S) {mo : N.obj ⊗ N.obj ⟶ N.obj}
    (hmo : (mo ▷ S) ≫ P.map = (α_ N.obj N.obj S).hom ≫ (N.obj ◁ P.map) ≫ (α_ N.obj S N.obj).inv ≫
      (P.map ▷ N.obj) ≫ (α_ S N.obj N.obj).hom ≫ (S ◁ mo)) :
    (S ◁ mo) ≫ d.adjoint P.map = (α_ S N.obj N.obj).inv ≫ (d.adjoint P.map ▷ N.obj) ≫ (α_ N.obj S N.obj).hom ≫
      (N.obj ◁ d.adjoint P.map) ≫ (α_ N.obj N.obj S).inv ≫ (mo ▷ S) := by
  set L := (α_ N.obj N.obj S).hom ≫ (N.obj ◁ P.map) ≫ (α_ N.obj S N.obj).inv ≫ (P.map ▷ N.obj) ≫
    (α_ S N.obj N.obj).hom with hL
  set L' := (α_ S N.obj N.obj).inv ≫ (d.adjoint P.map ▷ N.obj) ≫ (α_ N.obj S N.obj).hom ≫
    (N.obj ◁ d.adjoint P.map) ≫ (α_ N.obj N.obj S).inv with hL'
  have h' : (mo ▷ S) ≫ P.map = L ≫ (S ◁ mo) := by rw [hmo, hL]; simp only [Category.assoc]
  have e1 : L' ≫ L = 𝟙 _ := by
    rw [hL, hL']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, P.unitary_right, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, P.unitary_right,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  calc (S ◁ mo) ≫ d.adjoint P.map = (L' ≫ L) ≫ (S ◁ mo) ≫ d.adjoint P.map := by
        rw [e1, Category.id_comp]
    _ = L' ≫ ((mo ▷ S) ≫ P.map) ≫ d.adjoint P.map := by
        rw [h']; simp only [Category.assoc]
    _ = L' ≫ (mo ▷ S) := by simp only [Category.assoc, P.unitary_left, Category.comp_id]
    _ = _ := by rw [hL']; simp only [Category.assoc]

/-- The action square of a passage, read on the adjoint: passing back through the action is passing back through
`S`, then back through `N` by the reverse self-passage, then acting. -/
theorem adjoint_actSquare (P : Passage d N.obj S) {l : N.obj ⊗ S ⟶ S} (c : Passage d N.obj N.obj)
    (hsq : (N.obj ◁ l) ≫ P.map = (α_ N.obj N.obj S).inv ≫ (c.map ▷ S) ≫ (α_ N.obj N.obj S).hom ≫
      (N.obj ◁ P.map) ≫ (α_ N.obj S N.obj).inv ≫ (l ▷ N.obj)) :
    (l ▷ N.obj) ≫ d.adjoint P.map = (α_ N.obj S N.obj).hom ≫ (N.obj ◁ d.adjoint P.map) ≫
      (α_ N.obj N.obj S).inv ≫ (d.adjoint c.map ▷ S) ≫ (α_ N.obj N.obj S).hom ≫ (N.obj ◁ l) := by
  set K := (α_ N.obj N.obj S).inv ≫ (c.map ▷ S) ≫ (α_ N.obj N.obj S).hom ≫ (N.obj ◁ P.map) ≫
    (α_ N.obj S N.obj).inv with hK
  set K' := (α_ N.obj S N.obj).hom ≫ (N.obj ◁ d.adjoint P.map) ≫ (α_ N.obj N.obj S).inv ≫
    (d.adjoint c.map ▷ S) ≫ (α_ N.obj N.obj S).hom with hK'
  have h' : (N.obj ◁ l) ≫ P.map = K ≫ (l ▷ N.obj) := by rw [hsq, hK]; simp only [Category.assoc]
  have e1 : K' ≫ K = 𝟙 _ := by
    rw [hK, hK']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, c.unitary_right, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, P.unitary_right,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
  calc (l ▷ N.obj) ≫ d.adjoint P.map = (K' ≫ K) ≫ (l ▷ N.obj) ≫ d.adjoint P.map := by
        rw [e1, Category.id_comp]
    _ = K' ≫ ((N.obj ◁ l) ≫ P.map) ≫ d.adjoint P.map := by
        rw [h']; simp only [Category.assoc]
    _ = K' ≫ (N.obj ◁ l) := by simp only [Category.assoc, P.unitary_left, Category.comp_id]
    _ = _ := by rw [hK']; simp only [Category.assoc]

/-- **The opposite module law** (Lemma 15.17): `l r^*` is associative for the braided opposite product `c^* m`. -/
theorem act_assoc (P : Passage d N.obj S) {l : N.obj ⊗ S ⟶ S} (c : Passage d N.obj N.obj)
    (hla : (N.mul ▷ S) ≫ l = (α_ N.obj N.obj S).hom ≫ (N.obj ◁ l) ≫ l)
    (hsq : (N.obj ◁ l) ≫ P.map = (α_ N.obj N.obj S).inv ≫ (c.map ▷ S) ≫ (α_ N.obj N.obj S).hom ≫
      (N.obj ◁ P.map) ≫ (α_ N.obj S N.obj).inv ≫ (l ▷ N.obj))
    (hmo : ((d.adjoint c.map ≫ N.mul) ▷ S) ≫ P.map = (α_ N.obj N.obj S).hom ≫ (N.obj ◁ P.map) ≫
      (α_ N.obj S N.obj).inv ≫ (P.map ▷ N.obj) ≫ (α_ S N.obj N.obj).hom ≫ (S ◁ (d.adjoint c.map ≫ N.mul))) :
    (S ◁ (d.adjoint c.map ≫ N.mul)) ≫ act P l = (α_ S N.obj N.obj).inv ≫ (act P l ▷ N.obj) ≫ act P l := by
  unfold act
  rw [← Category.assoc, adjoint_mulSquare P hmo]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [hla, reassoc_of% (adjoint_actSquare P c hsq)]

/-- **The unit law of the right action**: `l r^*` is unital when `l` is unital and the passage flips the unit. -/
theorem act_unit (P : Passage d N.obj S) {l : N.obj ⊗ S ⟶ S}
    (hlu : (λ_ S).inv ≫ (N.unit ▷ S) ≫ l = 𝟙 S) (hpu : P.UnitFlip N) :
    (ρ_ S).inv ≫ (S ◁ N.unit) ≫ act P l = 𝟙 S := by
  unfold act
  unfold Passage.UnitFlip at hpu
  rw [← Category.assoc (ρ_ S).inv, ← hpu]
  simp only [Category.assoc]
  rw [← Category.assoc P.map, P.unitary_left, Category.id_comp, hlu]

end Act

section Opposite

variable (N : FrobeniusAlgebra d)

/-- **The braid relation of a self-passage** on three strands. -/
def BraidRel (c : Passage d N.obj N.obj) : Prop :=
  (c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ c.map) ≫ (α_ N.obj N.obj N.obj).inv ≫ (c.map ▷ N.obj) =
    (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ c.map) ≫ (α_ N.obj N.obj N.obj).inv ≫ (c.map ▷ N.obj) ≫
      (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ c.map) ≫ (α_ N.obj N.obj N.obj).inv

variable {N}

/-- The braid relation of the reverse self-passage. -/
theorem braidRel_adjoint {c : Passage d N.obj N.obj} (hb : BraidRel N c) :
    (d.adjoint c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫
        (α_ N.obj N.obj N.obj).inv ≫ (d.adjoint c.map ▷ N.obj) =
      (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫ (α_ N.obj N.obj N.obj).inv ≫
        (d.adjoint c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫
        (α_ N.obj N.obj N.obj).inv := by
  have h := congrArg d.adjoint hb
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, Category.assoc] at h
  exact h

/-- The comultiplication of the passing strand before the self-passage: `c (1 ⊗ m^*) = (m^* ⊗ 1)` then the two
passages, from the product square on the passing slot. -/
theorem comul_pass {c : Passage d N.obj N.obj} (hcm : c.MulNatural N) :
    c.map ≫ (N.obj ◁ d.adjoint N.mul) = (d.adjoint N.mul ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫
      (N.obj ◁ c.map) ≫ (α_ N.obj N.obj N.obj).inv ≫ (c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom := by
  unfold Passage.MulNatural at hcm
  set G := (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ c.map) ≫ (α_ N.obj N.obj N.obj).inv ≫ (c.map ▷ N.obj) ≫
    (α_ N.obj N.obj N.obj).hom with hG
  have hG' : d.adjoint G ≫ G = 𝟙 _ := by
    rw [hG]
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_associator_inv, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, c.unitary_right, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, c.unitary_right,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  have h1 : (N.mul ▷ N.obj) ≫ c.map = G ≫ (N.obj ◁ N.mul) := by rw [hcm, hG]; simp only [Category.assoc]
  have h2 := congrArg d.adjoint h1
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at h2
  calc c.map ≫ (N.obj ◁ d.adjoint N.mul) = c.map ≫ (N.obj ◁ d.adjoint N.mul) ≫ d.adjoint G ≫ G := by
        rw [hG', Category.comp_id]
    _ = c.map ≫ (d.adjoint c.map ≫ (d.adjoint N.mul ▷ N.obj)) ≫ G := by
        rw [h2]; simp only [Category.assoc]
    _ = (d.adjoint N.mul ▷ N.obj) ≫ G := by
        rw [← Category.assoc, ← Category.assoc c.map, c.unitary_left, Category.id_comp]
    _ = _ := by rw [hG]

/-- The product square of the reverse self-passage on the passing slot (from the square of `c` through the
product). -/
theorem rev_mul {c : Passage d N.obj N.obj} (hct : c.ThroughMul N) :
    (N.mul ▷ N.obj) ≫ d.adjoint c.map = (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫
      (α_ N.obj N.obj N.obj).inv ≫ (d.adjoint c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ N.mul) := by
  have h := Passage.reverse_mulNatural N c hct
  unfold Passage.MulNatural at h
  dsimp only [Passage.reverse] at h
  exact h

/-- The square of the reverse self-passage through the product (from the product square of `c`). -/
theorem rev_through {c : Passage d N.obj N.obj} (hcm : c.MulNatural N) :
    (N.obj ◁ N.mul) ≫ d.adjoint c.map = (α_ N.obj N.obj N.obj).inv ≫ (d.adjoint c.map ▷ N.obj) ≫
      (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫ (α_ N.obj N.obj N.obj).inv ≫ (N.mul ▷ N.obj) := by
  have h := Passage.reverse_throughMul N c hcm
  unfold Passage.ThroughMul at h
  dsimp only [Passage.reverse] at h
  exact h

/-- The braided opposite product is associative. -/
theorem op_mul_assoc {c : Passage d N.obj N.obj} (hcm : c.MulNatural N) (hct : c.ThroughMul N)
    (hb : BraidRel N c) :
    ((d.adjoint c.map ≫ N.mul) ▷ N.obj) ≫ d.adjoint c.map ≫ N.mul =
      (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ (d.adjoint c.map ≫ N.mul)) ≫ d.adjoint c.map ≫ N.mul := by
  have D2 := rev_mul hct
  have D3 := rev_through hcm
  have hY := braidRel_adjoint hb
  calc ((d.adjoint c.map ≫ N.mul) ▷ N.obj) ≫ d.adjoint c.map ≫ N.mul
      = (d.adjoint c.map ▷ N.obj) ≫ ((N.mul ▷ N.obj) ≫ d.adjoint c.map) ≫ N.mul := by
        rw [MonoidalCategory.comp_whiskerRight]; simp only [Category.assoc]
    _ = (d.adjoint c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫
          (α_ N.obj N.obj N.obj).inv ≫ (d.adjoint c.map ▷ N.obj) ≫
          ((α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ N.mul) ≫ N.mul) := by
        rw [D2]; simp only [Category.assoc]
    _ = ((d.adjoint c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫
          (α_ N.obj N.obj N.obj).inv ≫ (d.adjoint c.map ▷ N.obj)) ≫ (N.mul ▷ N.obj) ≫ N.mul := by
        rw [← N.mul_assoc]; simp only [Category.assoc]
    _ = ((α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫ (α_ N.obj N.obj N.obj).inv ≫
          (d.adjoint c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫
          (α_ N.obj N.obj N.obj).inv) ≫ (N.mul ▷ N.obj) ≫ N.mul := by
        rw [hY]
    _ = (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫ ((α_ N.obj N.obj N.obj).inv ≫
          (d.adjoint c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫
          (α_ N.obj N.obj N.obj).inv ≫ (N.mul ▷ N.obj)) ≫ N.mul := by
        simp only [Category.assoc]
    _ = _ := by
        rw [← D3, MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]

/-- The unit of `N` is a left unit of the braided opposite product. -/
theorem op_unit_mul {c : Passage d N.obj N.obj} (hcv : c.ThroughUnit N) :
    (λ_ N.obj).inv ≫ (N.unit ▷ N.obj) ≫ d.adjoint c.map ≫ N.mul = 𝟙 N.obj := by
  have h := Passage.reverse_unitFlip N c hcv
  unfold Passage.UnitFlip at h
  dsimp only [Passage.reverse] at h
  calc (λ_ N.obj).inv ≫ (N.unit ▷ N.obj) ≫ d.adjoint c.map ≫ N.mul
      = ((λ_ N.obj).inv ≫ (N.unit ▷ N.obj) ≫ d.adjoint c.map) ≫ N.mul := by simp only [Category.assoc]
    _ = 𝟙 N.obj := by rw [h, Category.assoc, N.mul_unit]

/-- The unit of `N` is a right unit of the braided opposite product. -/
theorem op_mul_unit {c : Passage d N.obj N.obj} (hcu : c.UnitFlip N) :
    (ρ_ N.obj).inv ≫ (N.obj ◁ N.unit) ≫ d.adjoint c.map ≫ N.mul = 𝟙 N.obj := by
  have h := Passage.reverse_throughUnit N c hcu
  unfold Passage.ThroughUnit at h
  dsimp only [Passage.reverse] at h
  calc (ρ_ N.obj).inv ≫ (N.obj ◁ N.unit) ≫ d.adjoint c.map ≫ N.mul
      = ((ρ_ N.obj).inv ≫ (N.obj ◁ N.unit) ≫ d.adjoint c.map) ≫ N.mul := by simp only [Category.assoc]
    _ = 𝟙 N.obj := by rw [h, Category.assoc, N.unit_mul]

/-- The braided opposite product is special. -/
theorem op_special (c : Passage d N.obj N.obj) :
    d.adjoint (d.adjoint c.map ≫ N.mul) ≫ d.adjoint c.map ≫ N.mul = 𝟙 N.obj := by
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc c.map, c.unitary_left,
    Category.id_comp, N.special]

/-- Three self-passages followed by their three reverses, in the order of the braid relation, cancel. -/
theorem braid_cancel {c : Passage d N.obj N.obj} (hb : BraidRel N c) :
    (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ c.map) ≫ (α_ N.obj N.obj N.obj).inv ≫ (c.map ▷ N.obj) ≫
        (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ c.map) ≫ (α_ N.obj N.obj N.obj).inv ≫
        (d.adjoint c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ d.adjoint c.map) ≫
        (α_ N.obj N.obj N.obj).inv ≫ (d.adjoint c.map ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom =
      (α_ N.obj N.obj N.obj).hom := by
  unfold BraidRel at hb
  rw [← reassoc_of% hb]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, c.unitary_left, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, c.unitary_left,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, c.unitary_left, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

/-- The braided opposite product satisfies the Frobenius law. -/
theorem op_frobenius {c : Passage d N.obj N.obj} (hcm : c.MulNatural N) (hct : c.ThroughMul N)
    (hb : BraidRel N c) :
    (N.obj ◁ d.adjoint (d.adjoint c.map ≫ N.mul)) ≫ (α_ N.obj N.obj N.obj).inv ≫
        ((d.adjoint c.map ≫ N.mul) ▷ N.obj) =
      (d.adjoint c.map ≫ N.mul) ≫ d.adjoint (d.adjoint c.map ≫ N.mul) := by
  have D1 := comul_pass hcm
  have D2 := rev_mul hct
  have hfa := frobenius_adj N
  have he := braid_cancel hb
  rw [d.adjoint_comp, d.adjoint_adjoint]
  have key : c.map ≫ ((N.obj ◁ (d.adjoint N.mul ≫ c.map)) ≫ (α_ N.obj N.obj N.obj).inv ≫
      ((d.adjoint c.map ≫ N.mul) ▷ N.obj)) ≫ d.adjoint c.map = N.mul ≫ d.adjoint N.mul := by
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [reassoc_of% D1, D2, reassoc_of% he, hfa]
  have conj : ∀ f : N.obj ⊗ N.obj ⟶ N.obj ⊗ N.obj, f = d.adjoint c.map ≫ (c.map ≫ f ≫ d.adjoint c.map) ≫ c.map := by
    intro f
    rw [← Category.assoc (d.adjoint c.map), ← Category.assoc (d.adjoint c.map), c.unitary_right, Category.id_comp,
      Category.assoc, c.unitary_right, Category.comp_id]
  rw [conj ((N.obj ◁ (d.adjoint N.mul ≫ c.map)) ≫ (α_ N.obj N.obj N.obj).inv ≫ ((d.adjoint c.map ≫ N.mul) ▷ N.obj)),
    key]
  simp only [Category.assoc]

/-- **The braided opposite** `(N, c^* m, η)` (Lemma 15.17: the lifted opposite) of a special dagger Frobenius algebra
with a unitary self-passage natural for the product and the unit on both slots and satisfying the braid relation. -/
def braidedOp (c : Passage d N.obj N.obj) (hcm : c.MulNatural N) (hct : c.ThroughMul N) (hcu : c.UnitFlip N)
    (hcv : c.ThroughUnit N) (hb : BraidRel N c) : FrobeniusAlgebra d where
  obj := N.obj
  mul := d.adjoint c.map ≫ N.mul
  unit := N.unit
  mul_assoc := op_mul_assoc hcm hct hb
  unit_mul := op_unit_mul hcv
  mul_unit := op_mul_unit hcu
  special := op_special c
  frobenius := op_frobenius hcm hct hb


end Opposite

section EndAlg

variable (A : EndAlgebra d) {N : FrobeniusAlgebra d} (P : Passage d N.obj A.M) {l : N.obj ⊗ A.M ⟶ A.M}
  {c : Passage d N.obj N.obj} (hcm : c.MulNatural N) (hct : c.ThroughMul N) (hcu : c.UnitFlip N)
  (hcv : c.ThroughUnit N) (hb : BraidRel N c)

end EndAlg

end SymPlGH.Evaluation.Odd.Chains.MoritaRealize
