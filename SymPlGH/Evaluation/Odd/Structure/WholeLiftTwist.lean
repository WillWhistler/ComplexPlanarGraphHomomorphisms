module

public import SymPlGH.Evaluation.Odd.Structure.WholeLiftOpposite
public import SymPlGH.Evaluation.Odd.Chains.BraidedStrands
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftProductPassages
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockFacts

/-!
# The whole lift of an ordered pair of vacuum blocks (Lemmas 15.16 and 15.17)

Lemma 15.17 (the lifted opposite `T_i := h_i ^B_i^o`; the endomorphisms `End_R(Y) = U' (x)_R T_i`,
the product chart of the neutral
left action of `T_i` and the turned right action, `U'` the neutral object with the opposite
product), Lemma 15.16 (the hexagons hold by cabling, the braid identity by the naturality at each
other's passages; the passage
of the host through itself is the cable of the passages of its two factors).

A family of vacuum blocks with their crossings (`BlockFamily`): vacuum blocks `X_k`, each supported on an
endomorphism `s_k` of the unit, a unitary crossing `c_{kl}` of each through each, the crossing of a block with itself
its self-passage, the crossings involutive
(`c_{kl} c_{lk} = 1`), natural for the product and the unit of the crossing block, and satisfying the braid relations
(`c_{kl}` passes `X_n` along `c_{kn}` and `c_{ln}`). For an ordered pair `a, b`:

* `BlockFamily.twistPassage`: the crossing `c_{ba}` twists the braided opposite of `X_a` with `X_b`
  (`Fine.TwistPassage`), so `BlockFamily.wholeAlg a b`, the twisted product `X_a^op ⊗_{c_{ba}} X_b`, is a special
  dagger Frobenius algebra;
* `BlockFamily.wholeCross`: the crossing of the whole lift of `a, b` through that of `a', b'`, the cable of the four
  crossings of the blocks; its adjoint is the opposite crossing (`wholeCross_adjoint`, so it is involutive), it is
  natural for the product and the unit of the crossing lift (`wholeCross_mulNatural`, `wholeCross_unitFlip`), and the
  crossings of three whole lifts satisfy the braid relation (`wholeCross_braid`);
* `BlockFamily.whole a b`: **the whole lift as a vacuum block** of dimension `d_a d_b` supported on `s_a s_b`, with
  its self-crossing as self-passage; its separability projection is the tensor product of those of the two factors:
  the self-crossing
  followed by the product is the twist followed by the products formed with the self-passages (`cable_twist_mul`), and
  in the separability diagram of a twisted product the middle crossing of the cup is cancelled by the crossing of the
  product and the cup of the second factor passes the first (`sepDiagram_twist`);
* `BlockFamily.Passes`: passages of the blocks through an object natural for the products and the units and braided
  with the crossings; they give passages of the whole lifts with the same laws (`Passes.whole`,
  `Passes.whole_mulNatural`, `Passes.whole_unitFlip`, `Passes.wholeCross_passes`), natural for the maps of carriers
  natural for those of the blocks (`Passes.whole_passNatural`), and cabled over products (`Passes.cable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-! ### Passages of twisted products and of opposites -/

/-- A passage natural for the product of a vacuum passage and passing its self-passage is natural for the product
of the braided opposite. -/
theorem VacuumPassage.mulNatural_op (V : VacuumPassage D) {Z : C} {p : Passage D V.obj Z}
    (hp : p.MulNatural V.toFrobeniusAlgebra) (hc : ObjNatural (p.tensorLeft p) (p.tensorLeft p) V.self.map) :
    p.MulNatural V.op.toFrobeniusAlgebra := by
  have h : ObjNatural (p.tensorLeft p) p (D.adjoint V.self.map ≫ V.mul) := by
    rw [V.self_adjoint]
    exact hc.comp ((mulNatural_iff _ _).1 hp)
  exact (mulNatural_iff V.op.toFrobeniusAlgebra p).2 h

/-- The adjoint of the passage of a product is the cable of the reverse passages. -/
theorem adjoint_tensorLeft_map {A B Z : C} (p : Passage D A Z) (q : Passage D B Z) :
    D.adjoint (p.tensorLeft q).map = (p.reverse.cable q.reverse).map := by
  simp only [Passage.tensorLeft, Passage.cable, Passage.reverse, adjoint_comp', adjoint_whiskerLeft',
    adjoint_whiskerRight', LiftDagger.adjoint_associator_hom, LiftDagger.adjoint_associator_inv,
    Category.assoc]

/-- The adjoint of a cable is the passage of the product of the reverse passages. -/
theorem adjoint_cable_map {A Z₁ Z₂ : C} (p : Passage D A Z₁) (q : Passage D A Z₂) :
    D.adjoint (p.cable q).map = (p.reverse.tensorLeft q.reverse).map := by
  simp only [Passage.tensorLeft, Passage.cable, Passage.reverse, adjoint_comp', adjoint_whiskerLeft',
    adjoint_whiskerRight', LiftDagger.adjoint_associator_hom, LiftDagger.adjoint_associator_inv,
    Category.assoc]

/-! ### The separability projection of a twisted product -/

/-- **The separability diagram of a twisted product factors** (the cancellation of the middle inverse crossings):
for cups `w_R`, `w_L`, products `m_R'`, `m_R`, `m_L'`, `m_L` and a twist `τ` with left inverse `σ`, when `τ` passes
`m_R'` in the passed slot and the cup `w_L` passes `A` along `τ`, the diagram of the twisted product is the tensor
product of the two diagrams. -/
theorem sepDiagram_twist {A B : C} (wR : 𝟙_ C ⟶ A ⊗ A) (wL : 𝟙_ C ⟶ B ⊗ B) (mR' mR : A ⊗ A ⟶ A)
    (mL' mL : B ⊗ B ⟶ B) (τ : B ⊗ A ⟶ A ⊗ B) (σ : A ⊗ B ⟶ B ⊗ A)
    (ha : (B ◁ mR') ≫ τ = (α_ B A A).inv ≫ (τ ▷ A) ≫ (α_ A B A).hom ≫ (A ◁ τ) ≫ (α_ A A B).inv ≫ (mR' ▷ B))
    (hb : σ ≫ τ = 𝟙 (A ⊗ B))
    (hc : (wL ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ τ) ≫ (α_ B A B).inv ≫ (τ ▷ B) ≫ (α_ A B B).hom =
      (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ wL)) :
    (λ_ (A ⊗ B)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (wR ⊗ₘ wL) ≫ twist A B σ) ▷ (A ⊗ B)) ≫
        (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom ≫ ((A ⊗ B) ◁ (twist A B τ ≫ (mR' ⊗ₘ mL'))) ≫ twist A B τ ≫
          (mR ⊗ₘ mL) =
      ((λ_ A).inv ≫ (wR ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ mR') ≫ mR) ⊗ₘ
        ((λ_ B).inv ≫ (wL ▷ B) ≫ (α_ B B B).hom ≫ (B ◁ mL') ≫ mL) := by
  unfold twist
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ (A ⊗ A) ◁ wL ▷ (A ⊗ B) ⊗≫ A ◁ σ ▷ B ▷ (A ⊗ B) ⊗≫
        (A ⊗ B ⊗ A) ◁ τ ▷ B ⊗≫ (A ⊗ B) ◁ mR' ▷ (B ⊗ B) ⊗≫ A ◁ ((B ⊗ A) ◁ mL' ≫ τ ▷ B) ⊗≫
        mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ (A ⊗ A) ◁ wL ▷ (A ⊗ B) ⊗≫ A ◁ σ ▷ B ▷ (A ⊗ B) ⊗≫
        (A ⊗ B ⊗ A) ◁ τ ▷ B ⊗≫ (A ⊗ B) ◁ mR' ▷ (B ⊗ B) ⊗≫ A ◁ (τ ▷ (B ⊗ B) ≫ (A ⊗ B) ◁ mL') ⊗≫
        mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ (A ⊗ A) ◁ wL ▷ (A ⊗ B) ⊗≫ A ◁ σ ▷ B ▷ (A ⊗ B) ⊗≫
        (A ⊗ B ⊗ A) ◁ τ ▷ B ⊗≫ A ◁ (B ◁ mR' ≫ τ) ▷ (B ⊗ B) ⊗≫ (A ⊗ A ⊗ B) ◁ mL' ⊗≫
        mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ (A ⊗ A) ◁ wL ▷ (A ⊗ B) ⊗≫ A ◁ σ ▷ B ▷ (A ⊗ B) ⊗≫
        (A ⊗ B ⊗ A) ◁ τ ▷ B ⊗≫
        A ◁ ((α_ B A A).inv ≫ τ ▷ A ≫ (α_ A B A).hom ≫ A ◁ τ ≫ (α_ A A B).inv ≫ mR' ▷ B) ▷ (B ⊗ B) ⊗≫
        (A ⊗ A ⊗ B) ◁ mL' ⊗≫ mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by rw [ha]
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ (A ⊗ A) ◁ wL ▷ (A ⊗ B) ⊗≫ A ◁ σ ▷ B ▷ (A ⊗ B) ⊗≫
        A ◁ ((B ⊗ A) ◁ τ ▷ B ≫ τ ▷ ((A ⊗ B) ⊗ B)) ⊗≫ (A ⊗ A) ◁ τ ▷ (B ⊗ B) ⊗≫
        A ◁ mR' ▷ B ▷ (B ⊗ B) ⊗≫ (A ⊗ A ⊗ B) ◁ mL' ⊗≫ mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ (A ⊗ A) ◁ wL ▷ (A ⊗ B) ⊗≫ A ◁ σ ▷ B ▷ (A ⊗ B) ⊗≫
        A ◁ (τ ▷ ((B ⊗ A) ⊗ B) ≫ (A ⊗ B) ◁ τ ▷ B) ⊗≫ (A ⊗ A) ◁ τ ▷ (B ⊗ B) ⊗≫
        A ◁ mR' ▷ B ▷ (B ⊗ B) ⊗≫ (A ⊗ A ⊗ B) ◁ mL' ⊗≫ mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ (A ⊗ A) ◁ wL ▷ (A ⊗ B) ⊗≫ A ◁ (σ ≫ τ) ▷ ((B ⊗ A) ⊗ B) ⊗≫
        (A ⊗ A ⊗ B) ◁ τ ▷ B ⊗≫ (A ⊗ A) ◁ τ ▷ (B ⊗ B) ⊗≫
        A ◁ mR' ▷ B ▷ (B ⊗ B) ⊗≫ (A ⊗ A ⊗ B) ◁ mL' ⊗≫ mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫
        (A ⊗ A) ◁ (wL ▷ A ≫ (α_ B B A).hom ≫ B ◁ τ ≫ (α_ B A B).inv ≫ τ ▷ B ≫ (α_ A B B).hom) ▷ B ⊗≫
        A ◁ mR' ▷ B ▷ (B ⊗ B) ⊗≫ (A ⊗ A ⊗ B) ◁ mL' ⊗≫ mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by
        rw [hb]; monoidal
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ (A ⊗ A) ◁ ((λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ wL) ▷ B ⊗≫
        A ◁ mR' ▷ B ▷ (B ⊗ B) ⊗≫ (A ⊗ A ⊗ B) ◁ mL' ⊗≫ mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by rw [hc]
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ A ◁ ((A ⊗ A) ◁ wL ▷ B ≫ mR' ▷ ((B ⊗ B) ⊗ B)) ⊗≫
        (A ⊗ A ⊗ B) ◁ mL' ⊗≫ mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ A ◁ (mR' ▷ (𝟙_ C ⊗ B) ≫ A ◁ wL ▷ B) ⊗≫
        (A ⊗ A ⊗ B) ◁ mL' ⊗≫ mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ A ◁ mR' ▷ B ⊗≫ (A ⊗ A) ◁ wL ▷ B ⊗≫
        ((A ⊗ A) ◁ B ◁ mL' ≫ mR ▷ (B ⊗ B)) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ A ◁ mR' ▷ B ⊗≫ (A ⊗ A) ◁ wL ▷ B ⊗≫
        (mR ▷ (B ⊗ B ⊗ B) ≫ A ◁ B ◁ mL') ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ A ◁ mR' ▷ B ⊗≫ ((A ⊗ A) ◁ wL ▷ B ≫ mR ▷ ((B ⊗ B) ⊗ B)) ⊗≫
        A ◁ B ◁ mL' ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ wR ▷ (A ⊗ B) ⊗≫ A ◁ mR' ▷ B ⊗≫ (mR ▷ (𝟙_ C ⊗ B) ≫ A ◁ wL ▷ B) ⊗≫
        A ◁ B ◁ mL' ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- **The cable of the crossings followed by the twisted product** is the twist followed by the products formed
with the self-passages: the crossing of the first factor through the second factor of the passed pair is undone by
the twist of the product. -/
theorem cable_twist_mul {A B : C} (cRR : Passage D A A) (cRL : Passage D A B) (τ : Passage D B A)
    (cLL : Passage D B B) (hb : cRL.map ≫ τ.map = 𝟙 (A ⊗ B)) (mR : A ⊗ A ⟶ A) (mL : B ⊗ B ⟶ B) :
    ((cRR.cable cRL).tensorLeft (τ.cable cLL)).map ≫ twist A B τ.map ≫ (mR ⊗ₘ mL) =
      twist A B τ.map ≫ ((cRR.map ≫ mR) ⊗ₘ (cLL.map ≫ mL)) := by
  simp only [Passage.cable, Passage.tensorLeft]
  unfold twist
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ A ◁ τ.map ▷ B ⊗≫ (A ⊗ A) ◁ cLL.map ⊗≫ cRR.map ▷ (B ⊗ B) ⊗≫
        A ◁ (cRL.map ≫ τ.map) ▷ B ⊗≫ mR ▷ (B ⊗ B) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ τ.map ▷ B ⊗≫ ((A ⊗ A) ◁ cLL.map ≫ (cRR.map ≫ mR) ▷ (B ⊗ B)) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by
        rw [hb]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ τ.map ▷ B ⊗≫ ((cRR.map ≫ mR) ▷ (B ⊗ B) ≫ A ◁ cLL.map) ⊗≫ A ◁ mL ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-! ### A family of vacuum blocks with their crossings -/

/-- **A family of vacuum blocks with their crossings** (Lemmas 15.16 and 15.17): vacuum blocks, each
supported on an endomorphism of the unit, with a unitary crossing of each through each, the crossing of a block with
itself its self-passage, the crossings involutive, natural for the product and the unit of the crossing block, and
satisfying the braid relations. -/
structure BlockFamily (D : MonoidalDagger C) (κ : Type) where
  /-- The support of a block. -/
  supp : κ → (𝟙_ C ⟶ 𝟙_ C)
  blk : ∀ k, VacuumBlockAt D (supp k)
  cross : ∀ k l, Passage D (blk k).obj (blk l).obj
  cross_self : ∀ k, (cross k k).map = (blk k).self.map
  cross_inv : ∀ k l, (cross k l).map ≫ (cross l k).map = 𝟙 _
  cross_mul : ∀ k l, (cross k l).MulNatural (blk k).toFrobeniusAlgebra
  cross_unit : ∀ k l, (cross k l).UnitFlip (blk k).toFrobeniusAlgebra
  cross_braid : ∀ k l n, ObjNatural ((cross k n).tensorLeft (cross l n)) ((cross l n).tensorLeft (cross k n))
    (cross k l).map

namespace BlockFamily

variable {κ : Type} (F : BlockFamily D κ)

/-- The adjoint of a crossing is the opposite crossing. -/
theorem cross_adjoint (k l : κ) : D.adjoint (F.cross k l).map = (F.cross l k).map := by
  calc D.adjoint (F.cross k l).map = D.adjoint (F.cross k l).map ≫ (F.cross k l).map ≫ (F.cross l k).map := by
        rw [F.cross_inv, Category.comp_id]
    _ = (F.cross l k).map := by rw [← Category.assoc, (F.cross k l).unitary_right, Category.id_comp]

/-- The reverse of the crossing from `k` to `l` is the crossing from `l` to `k`. -/
theorem reverse_cross_map (k l : κ) : (F.cross k l).reverse.map = (F.cross l k).map := F.cross_adjoint k l

/-- The braid relation of the self-passage of a block with its crossing through another block. -/
theorem self_braid_cross (k n : κ) :
    ObjNatural ((F.cross k n).tensorLeft (F.cross k n)) ((F.cross k n).tensorLeft (F.cross k n))
      (F.blk k).self.map := by
  rw [← F.cross_self k]
  exact F.cross_braid k k n

/-- The crossings natural for the braided opposite of the crossing block. -/
theorem cross_mulNatural_op (k l : κ) : (F.cross k l).MulNatural (F.blk k).op.toFrobeniusAlgebra :=
  (F.blk k).toVacuumPassage.mulNatural_op (F.cross_mul k l) (F.self_braid_cross k l)

/-- **The crossing `c_{ba}` twists the braided opposite of `X_a` with `X_b`.** -/
theorem twistPassage (a b : κ) :
    TwistPassage (F.blk a).op.toFrobeniusAlgebra (F.blk b).toFrobeniusAlgebra (F.cross b a).map where
  unitary := (F.cross b a).unitary_right
  unitary' := (F.cross b a).unitary_left
  natR := by
    have h := Passage.reverse_throughMul (F.blk a).op.toFrobeniusAlgebra (F.cross a b) (F.cross_mulNatural_op a b)
    unfold Passage.ThroughMul at h
    have e : (Passage.reverse (F.cross a b) : Passage D (F.blk b).obj (F.blk a).op.obj).map = (F.cross b a).map :=
      F.cross_adjoint a b
    rw [e] at h
    rw [h]
    simp only [Category.assoc]
  natL' := by
    have h := Passage.reverse_throughMul (F.blk b).toFrobeniusAlgebra (F.cross b a) (F.cross_mul b a)
    unfold Passage.ThroughMul at h
    simp only [Category.assoc] at h ⊢
    exact h
  unitR := by
    have h := Passage.reverse_throughUnit (F.blk a).op.toFrobeniusAlgebra (F.cross a b) (F.cross_unit a b)
    unfold Passage.ThroughUnit at h
    have e : (Passage.reverse (F.cross a b) : Passage D (F.blk b).obj (F.blk a).op.obj).map = (F.cross b a).map :=
      F.cross_adjoint a b
    rw [e] at h
    rw [Category.assoc, ← h, Iso.hom_inv_id_assoc]
  unitL' := by
    have h := Passage.reverse_throughUnit (F.blk b).toFrobeniusAlgebra (F.cross b a) (F.cross_unit b a)
    unfold Passage.ThroughUnit at h
    show ((F.blk a).obj ◁ (F.blk b).unit) ≫ D.adjoint (F.cross b a).map =
      ((ρ_ (F.blk a).obj).hom ≫ (λ_ (F.blk a).obj).inv) ≫ ((F.blk b).unit ▷ (F.blk a).obj)
    rw [Category.assoc, ← h, Iso.hom_inv_id_assoc]
    rfl

/-- **The whole algebra of the ordered pair `a, b`** (Lemma 15.17: `A = T_a T_b^op` with `T_a = X_a^op`): the twisted
product of the braided opposite of `X_a` with `X_b` through the crossing `c_{ba}`. -/
abbrev wholeAlg (a b : κ) : FrobeniusAlgebra D :=
  twistAlgebra (F.blk a).op.toFrobeniusAlgebra (F.blk b).toFrobeniusAlgebra (F.twistPassage a b)

/-- **The crossing of two whole lifts**: the whole lift of `a, b` passes that of `a', b'`, the block `b` first. -/
def wholeCross (a b a' b' : κ) : Passage D ((F.blk a).obj ⊗ (F.blk b).obj) ((F.blk a').obj ⊗ (F.blk b').obj) :=
  ((F.cross a a').cable (F.cross a b')).tensorLeft ((F.cross b a').cable (F.cross b b'))

/-- A crossing of two blocks passes the product of two blocks. -/
theorem cross_passes (k l a' b' : κ) :
    ObjNatural (((F.cross k a').cable (F.cross k b')).tensorLeft ((F.cross l a').cable (F.cross l b')))
      (((F.cross l a').cable (F.cross l b')).tensorLeft ((F.cross k a').cable (F.cross k b'))) (F.cross k l).map :=
  ObjNatural.congr (tensorLeft_cable_map _ _ _ _).symm (tensorLeft_cable_map _ _ _ _).symm
    (ObjNatural.cable (F.cross_braid k l a') (F.cross_braid k l b'))

/-- **The crossing of whole lifts is natural for the product of the crossing lift.** -/
theorem wholeCross_mulNatural (a b a' b' : κ) : (F.wholeCross a b a' b').MulNatural (F.wholeAlg a b) :=
  tensorLeft_mulNatural_twist (F.twistPassage a b)
    (cable_mulNatural _ (F.cross_mulNatural_op a a') (F.cross_mulNatural_op a b'))
    (cable_mulNatural _ (F.cross_mul b a') (F.cross_mul b b')) (F.cross_passes b a a' b')

/-- **The crossing of whole lifts flips the unit of the crossing lift.** -/
theorem wholeCross_unitFlip (a b a' b' : κ) : (F.wholeCross a b a' b').UnitFlip (F.wholeAlg a b) :=
  tensorLeft_unitFlip_twist (F.twistPassage a b)
    (cable_unitFlip (F.blk a).op.toFrobeniusAlgebra (F.cross_unit a a') (F.cross_unit a b'))
    (cable_unitFlip _ (F.cross_unit b a') (F.cross_unit b b'))

/-- **The adjoint of the crossing of two whole lifts is the opposite crossing.** -/
theorem wholeCross_adjoint (a b a' b' : κ) :
    D.adjoint (F.wholeCross a b a' b').map = (F.wholeCross a' b' a b).map := by
  unfold wholeCross
  rw [adjoint_tensorLeft_map, tensorLeft_cable_map]
  refine Detectors.cable_map_congr ?_ ?_
  · show D.adjoint ((F.cross a a').cable (F.cross a b')).map = _
    rw [adjoint_cable_map]
    exact tensorLeft_maps_congr (F.reverse_cross_map a a') (F.reverse_cross_map a b')
  · show D.adjoint ((F.cross b a').cable (F.cross b b')).map = _
    rw [adjoint_cable_map]
    exact tensorLeft_maps_congr (F.reverse_cross_map b a') (F.reverse_cross_map b b')

/-- **The crossings of whole lifts are involutive** (Section 15). -/
theorem wholeCross_inv (a b a' b' : κ) :
    (F.wholeCross a b a' b').map ≫ (F.wholeCross a' b' a b).map = 𝟙 _ := by
  rw [← F.wholeCross_adjoint a b a' b']
  exact (F.wholeCross a b a' b').unitary_left

/-- The crossing of a block with a whole lift passes another whole lift. -/
theorem cableCross_passes (k a' b' a'' b'' : κ) :
    ObjNatural (((F.cross k a'').cable (F.cross k b'')).tensorLeft (F.wholeCross a' b' a'' b''))
      ((F.wholeCross a' b' a'' b'').tensorLeft ((F.cross k a'').cable (F.cross k b'')))
      ((F.cross k a').cable (F.cross k b')).map :=
  Record.objNatural_cable_map (F.cross_passes k a' a'' b'') (F.cross_passes k b' a'' b'')

/-- **The braid relation of the crossings of three whole lifts** (Lemma 15.16). -/
theorem wholeCross_braid (a b a' b' a'' b'' : κ) :
    ObjNatural ((F.wholeCross a b a'' b'').tensorLeft (F.wholeCross a' b' a'' b''))
      ((F.wholeCross a' b' a'' b'').tensorLeft (F.wholeCross a b a'' b'')) (F.wholeCross a b a' b').map :=
  Record.objNatural_tensorLeft_map (F.cableCross_passes a a' b' a'' b'') (F.cableCross_passes b a' b' a'' b'')

/-- The self-passage of a block followed by the product of its braided opposite is its product. -/
theorem self_opMul (k : κ) : (F.blk k).self.map ≫ (F.blk k).op.mul = (F.blk k).mul := by
  show (F.blk k).self.map ≫ D.adjoint (F.blk k).self.map ≫ (F.blk k).mul = _
  rw [(F.blk k).self_adjoint, reassoc_of% (F.blk k).toVacuumPassage.self_invol]

/-- **The self-crossing of a whole lift followed by its product** is the twist followed by the product of `X_a`
and the opposite product of `X_b`. -/
theorem wholeCross_mul (a b : κ) :
    (F.wholeCross a b a b).map ≫ (F.wholeAlg a b).mul =
      twist (F.blk a).obj (F.blk b).obj (F.cross b a).map ≫
        ((F.blk a).mul ⊗ₘ ((F.blk b).self.map ≫ (F.blk b).mul)) := by
  have h := cable_twist_mul (F.cross a a) (F.cross a b) (F.cross b a) (F.cross b b) (F.cross_inv a b)
    (F.blk a).op.mul (F.blk b).mul
  rw [F.cross_self, F.cross_self, F.self_opMul] at h
  exact h

/-- The cup of the second block passes the first along the crossing. -/
theorem cup_passes (a b : κ) :
    (((F.blk b).unit ≫ D.adjoint (F.blk b).mul) ▷ (F.blk a).obj) ≫ (α_ _ _ _).hom ≫
        ((F.blk b).obj ◁ (F.cross b a).map) ≫ (α_ _ _ _).inv ≫ ((F.cross b a).map ▷ (F.blk b).obj) ≫
          (α_ _ _ _).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((F.blk a).obj ◁ ((F.blk b).unit ≫ D.adjoint (F.blk b).mul)) := by
  have h := ((unitFlip_iff _ _).1 (F.cross_unit b a)).comp ((mulNatural_iff _ _).1 (F.cross_mul b a)).adjoint
  unfold ObjNatural at h
  simp only [Passage.tensorLeft, Passage.ofUnit] at h
  simpa only [Category.assoc] using h

/-- The crossing `c_{ba}` passes the product of `X_a` in the passed slot. -/
theorem cross_throughMul (a b : κ) :
    ((F.blk b).obj ◁ (F.blk a).mul) ≫ (F.cross b a).map = (α_ _ _ _).inv ≫ ((F.cross b a).map ▷ (F.blk a).obj) ≫
      (α_ _ _ _).hom ≫ ((F.blk a).obj ◁ (F.cross b a).map) ≫ (α_ _ _ _).inv ≫ ((F.blk a).mul ▷ (F.blk b).obj) := by
  have h := Passage.reverse_throughMul (F.blk a).toFrobeniusAlgebra (F.cross a b) (F.cross_mul a b)
  unfold Passage.ThroughMul at h
  rw [F.reverse_cross_map] at h
  exact h

theorem smul_tensorHom_wl (r : ℂ) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    MonoidalCategory.tensorHom_def]

theorem tensorHom_smul_wl (r : ℂ) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    MonoidalCategory.tensorHom_def]

/-- **The whole lift of the ordered pair `a, b`** (Lemma 15.17: `A = T_a T_b^op`, Lemma 15.17): the
twisted product of the
braided opposite of `X_a` with `X_b`, its self-crossing as self-passage, a vacuum block of dimension `d_a d_b`
supported on the composite of the supports of the two blocks; its separability projection is the tensor product of
those of the two factors (the middle inverse crossings cancel). -/
def whole (a b : κ) : VacuumBlockAt D (F.supp a ≫ F.supp b) where
  toFrobeniusAlgebra := F.wholeAlg a b
  self := F.wholeCross a b a b
  self_adjoint := F.wholeCross_adjoint a b a b
  self_mul := F.wholeCross_mulNatural a b a b
  self_unit := F.wholeCross_unitFlip a b a b
  self_braid := by
    have h := F.wholeCross_braid a b a b a b
    unfold ObjNatural at h
    simp only [Passage.tensorLeft, Category.assoc] at h
    exact h
  dB := (F.blk a).dB * (F.blk b).dB
  dB_pos := mul_pos (F.blk a).dB_pos (F.blk b).dB_pos
  unit_norm := by
    show ((λ_ (𝟙_ C)).inv ≫ ((F.blk a).unit ⊗ₘ (F.blk b).unit)) ≫
      D.adjoint ((λ_ (𝟙_ C)).inv ≫ ((F.blk a).unit ⊗ₘ (F.blk b).unit)) = _
    rw [D.adjoint_comp, Fine.adjoint_tensorHom', LiftDagger.adjoint_leftUnitor_inv, Category.assoc,
      ← Category.assoc ((F.blk a).unit ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom, (F.blk a).unit_norm,
      (F.blk b).unit_norm, smul_tensorHom_wl, tensorHom_smul_wl]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [SymPlGH.Evaluation.Odd.Fine.leftUnitor_inv_tensorHom_hom]
    push_cast
    rfl
  neutral := by
    have hmul := F.wholeCross_mul a b
    have hcup : (F.wholeAlg a b).unit ≫ D.adjoint (F.wholeAlg a b).mul = (λ_ (𝟙_ C)).inv ≫
        (((F.blk a).unit ≫ D.adjoint (F.blk a).op.mul) ⊗ₘ ((F.blk b).unit ≫ D.adjoint (F.blk b).mul)) ≫
          twist (F.blk a).obj (F.blk b).obj (D.adjoint (F.cross b a).map) := by
      show ((λ_ (𝟙_ C)).inv ≫ ((F.blk a).unit ⊗ₘ (F.blk b).unit)) ≫
        D.adjoint (twist (F.blk a).obj (F.blk b).obj (F.cross b a).map ≫ ((F.blk a).op.mul ⊗ₘ (F.blk b).mul)) = _
      rw [D.adjoint_comp, twist_adjoint, Fine.adjoint_tensorHom', Category.assoc,
        ← Category.assoc ((F.blk a).unit ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom]
    have hR : (λ_ (F.blk a).obj).inv ≫ (((F.blk a).unit ≫ D.adjoint (F.blk a).op.mul) ▷ (F.blk a).obj) ≫
        (α_ _ _ _).hom ≫ ((F.blk a).obj ◁ (F.blk a).mul) ≫ (F.blk a).op.mul =
        (((F.blk a).dB : ℂ))⁻¹ • (D.adjoint (F.blk a).unit ≫ (F.blk a).unit) := by
      have h := (F.blk a).op.neutral
      unfold sepMorW at h
      rw [F.self_opMul] at h
      exact h
    have hL : (λ_ (F.blk b).obj).inv ≫ (((F.blk b).unit ≫ D.adjoint (F.blk b).mul) ▷ (F.blk b).obj) ≫
        (α_ _ _ _).hom ≫ ((F.blk b).obj ◁ ((F.blk b).self.map ≫ (F.blk b).mul)) ≫ (F.blk b).mul =
        (((F.blk b).dB : ℂ))⁻¹ • (D.adjoint (F.blk b).unit ≫ (F.blk b).unit) := by
      have h := (F.blk b).neutral
      unfold sepMorW at h
      exact h
    show sepMorW D (F.wholeAlg a b).mul (F.wholeAlg a b).unit (F.wholeCross a b a b).map =
      (((F.blk a).dB * (F.blk b).dB : ℝ) : ℂ)⁻¹ •
        (D.adjoint ((λ_ (𝟙_ C)).inv ≫ ((F.blk a).unit ⊗ₘ (F.blk b).unit)) ≫
          (λ_ (𝟙_ C)).inv ≫ ((F.blk a).unit ⊗ₘ (F.blk b).unit))
    unfold sepMorW
    rw [hcup, hmul]
    dsimp only [wholeAlg, twistAlgebra, twistedMul]
    rw [sepDiagram_twist _ _ (F.blk a).mul (F.blk a).op.mul ((F.blk b).self.map ≫ (F.blk b).mul) (F.blk b).mul
      (F.cross b a).map (D.adjoint (F.cross b a).map) (F.cross_throughMul a b) (F.cross b a).unitary_right
      (F.cup_passes a b), hR, hL, smul_tensorHom_wl, tensorHom_smul_wl, smul_smul, D.adjoint_comp,
      Fine.adjoint_tensorHom', LiftDagger.adjoint_leftUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom]
    push_cast
    rw [mul_inv]

/-! ### Passages of the whole lifts through other objects -/

/-- **Passages of the blocks through an object** (Lemmas 15.16 and 15.17): a passage of each block through `Z`,
natural for the product and the unit of the block, the crossings of the blocks passing `Z`. -/
structure Passes (Z : C) where
  pass : ∀ k, Passage D (F.blk k).obj Z
  mul : ∀ k, (pass k).MulNatural (F.blk k).toFrobeniusAlgebra
  unit : ∀ k, (pass k).UnitFlip (F.blk k).toFrobeniusAlgebra
  braid : ∀ k l, ObjNatural ((pass k).tensorLeft (pass l)) ((pass l).tensorLeft (pass k)) (F.cross k l).map

variable {F}

/-- **The passage of a whole lift through an object**: the block `b` passes first, then the block `a`. -/
def Passes.whole {Z : C} (P : F.Passes Z) (a b : κ) : Passage D ((F.blk a).obj ⊗ (F.blk b).obj) Z :=
  (P.pass a).tensorLeft (P.pass b)

/-- **The passage of a whole lift is natural for its product.** -/
theorem Passes.whole_mulNatural {Z : C} (P : F.Passes Z) (a b : κ) :
    (P.whole a b).MulNatural (F.wholeAlg a b) := by
  have hself : ObjNatural ((P.pass a).tensorLeft (P.pass a)) ((P.pass a).tensorLeft (P.pass a))
      (F.blk a).self.map := by
    rw [← F.cross_self a]
    exact P.braid a a
  exact tensorLeft_mulNatural_twist (F.twistPassage a b)
    ((F.blk a).toVacuumPassage.mulNatural_op (P.mul a) hself) (P.mul b) (P.braid b a)

/-- **The passage of a whole lift flips its unit.** -/
theorem Passes.whole_unitFlip {Z : C} (P : F.Passes Z) (a b : κ) : (P.whole a b).UnitFlip (F.wholeAlg a b) :=
  tensorLeft_unitFlip_twist (F.twistPassage a b) (P.unit a) (P.unit b)

/-- **The mixed braid relation**: the crossing of two whole lifts passes an object along their passages. -/
theorem Passes.wholeCross_passes {Z : C} (P : F.Passes Z) (a b a' b' : κ) :
    ObjNatural ((P.whole a b).tensorLeft (P.whole a' b')) ((P.whole a' b').tensorLeft (P.whole a b))
      (F.wholeCross a b a' b').map :=
  Record.objNatural_tensorLeft_map (Record.objNatural_cable_map (P.braid a a') (P.braid a b'))
    (Record.objNatural_cable_map (P.braid b a') (P.braid b b'))

/-- **Maps of carriers natural for the passages of both blocks are natural for the passage of the whole lift.** -/
theorem passNatural_tensorLeft {A B Z Z' : C} {p : Passage D A Z} {p' : Passage D A Z'} {q : Passage D B Z}
    {q' : Passage D B Z'} {g : Z ⟶ Z'} (hp : PassNatural p p' g) (hq : PassNatural q q' g) :
    PassNatural (p.tensorLeft q) (p'.tensorLeft q') g := by
  unfold PassNatural at *
  simp only [Passage.tensorLeft]
  calc _ = 𝟙 _ ⊗≫ A ◁ (B ◁ g ≫ q'.map) ⊗≫ p'.map ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (q.map ≫ g ▷ B) ⊗≫ p'.map ▷ B ⊗≫ 𝟙 _ := by rw [hq]
    _ = 𝟙 _ ⊗≫ A ◁ q.map ⊗≫ (A ◁ g ≫ p'.map) ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ q.map ⊗≫ (p.map ≫ g ▷ A) ▷ B ⊗≫ 𝟙 _ := by rw [hp]
    _ = _ := by monoidal

/-- **Passages of the blocks through a product of two objects**: the cables of the passages. -/
def Passes.cable {Z₁ Z₂ : C} (P₁ : F.Passes Z₁) (P₂ : F.Passes Z₂) : F.Passes (Z₁ ⊗ Z₂) where
  pass k := (P₁.pass k).cable (P₂.pass k)
  mul k := cable_mulNatural _ (P₁.mul k) (P₂.mul k)
  unit k := cable_unitFlip _ (P₁.unit k) (P₂.unit k)
  braid k l := ObjNatural.congr (tensorLeft_cable_map _ _ _ _).symm (tensorLeft_cable_map _ _ _ _).symm
    (ObjNatural.cable (P₁.braid k l) (P₂.braid k l))

end BlockFamily

end SymPlGH.Evaluation.Odd.Structure
