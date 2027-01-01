module

public import SymPlGH.Evaluation.Odd.Chains.ChainR

/-!
# The own-shore positions commute with the descended probe (in the proof of Lemma 15.16)

Lemma 15.16 and its proof: for every left position `i`, `l := z^L_i` satisfies `l P = P l`. Indeed `l`
commutes with `N` (Theorem 15.11) and acts centrally on `calA`, so it commutes with `pP = Pp = P_p` through
the `pK`-bimodule map `u`; `b` maps `P ⊗_K Np` onto `Np ⊗_K pP`, and transporting through the `K`-bimodule map
`b`, `(l x − x l) ⊗ n p = 0` for all `x` in `P` and `n` in `N`; tensoring on the right with `Np` is faithful,
since `N p N = N` and `K` embeds unitally in `N`, so `l x = x l`.

`FrobeniusProbe.unitCommutes_left`: if `l` commutes with `N` and with `D`, `p` commutes with `P`, `b`
is unitary, `p` is full in `N` (`h' μ (r_p ⊗ 1) μ^* = 1`, Lemma 15.16) and the unit of `N` has a
retraction, then `l P = P l`. The proof follows the text: left and right `l` pass `b`; on `Pp ≅ D`
they agree; `b` is invertible; and `− ⊗ N` followed by the right action of `p` is faithful by
fullness and the retraction of the unit.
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

/-- **Faithfulness of `− ⊗ N` read through the right action of a full idempotent** (Proof Step 8):
`f ⊗ 1_N` is determined by `(f ⊗ 1)(1 ⊗ r_p)` when `h' μ (r_p ⊗ 1) μ^* = 1`, and `f` by `f ⊗ 1_N`
when the unit of `N` has a retraction. -/
theorem eq_of_whiskerRight_unitRight {N : FrobeniusAlgebra d} {P P' : C} (p : 𝟙_ C ⟶ 𝟙_ C) (h' : ℂ)
    (full : h' • (d.adjoint N.mul ≫ (unitRight p N.obj ▷ N.obj) ≫ N.mul) = 𝟙 N.obj)
    (e : N.obj ⟶ 𝟙_ C) (split : N.unit ≫ e = 𝟙 (𝟙_ C)) {f g : P ⟶ P'}
    (hfg : (f ▷ N.obj) ≫ (P' ◁ unitRight p N.obj) = (g ▷ N.obj) ≫ (P' ◁ unitRight p N.obj)) :
    f = g := by
  have expand : ∀ k : P ⟶ P', k ▷ N.obj = h' • ((P ◁ d.adjoint N.mul) ≫
      (α_ P N.obj N.obj).inv ≫ (((k ▷ N.obj) ≫ (P' ◁ unitRight p N.obj)) ▷ N.obj) ≫
      (α_ P' N.obj N.obj).hom ≫ (P' ◁ N.mul)) := by
    intro k
    calc k ▷ N.obj = (k ▷ N.obj) ≫ (P' ◁ (h' • (d.adjoint N.mul ≫
          (unitRight p N.obj ▷ N.obj) ≫ N.mul))) := by
          rw [full, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = h' • ((k ▷ N.obj) ≫ (P' ◁ d.adjoint N.mul) ≫ (P' ◁ (unitRight p N.obj ▷ N.obj)) ≫
          (P' ◁ N.mul)) := by
          rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
          simp only [MonoidalCategory.whiskerLeft_comp]
      _ = _ := by
          congr 1
          rw [← MonoidalCategory.whisker_exchange_assoc]
          monoidal
  have hN : f ▷ N.obj = g ▷ N.obj := by rw [expand f, expand g, hfg]
  calc f = (ρ_ P).inv ≫ (P ◁ N.unit) ≫ (f ▷ N.obj) ≫ (P' ◁ e) ≫ (ρ_ P').hom := by
        rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          split, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        simp
    _ = (ρ_ P).inv ≫ (P ◁ N.unit) ≫ (g ▷ N.obj) ≫ (P' ◁ e) ≫ (ρ_ P').hom := by rw [hN]
    _ = g := by
        rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          split, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        simp

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
  {G : X.SeedData} {Rd : X.RightActionData}

/-- **The own-shore positions commute with the descended probe** (in the proof of Lemma 15.16). -/
theorem unitCommutes_left (l : 𝟙_ C ⟶ 𝟙_ C) (lN : UnitCommutes l Rd.N.obj)
    (lD : UnitCommutes l X.DF.obj) (pP : UnitCommutes G.p X.P)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _) (h' : ℂ)
    (full : h' • (d.adjoint Rd.N.mul ≫ (unitRight G.p Rd.N.obj ▷ Rd.N.obj) ≫ Rd.N.mul) =
      𝟙 Rd.N.obj)
    (e : Rd.N.obj ⟶ 𝟙_ C) (split : Rd.N.unit ≫ e = 𝟙 (𝟙_ C)) : UnitCommutes l X.P := by
  have lN' : unitLeft l Rd.N.obj = unitRight l Rd.N.obj := lN
  have lD' : unitLeft l X.DF.obj = unitRight l X.DF.obj := lD
  have pP' : unitLeft G.p X.P = unitRight G.p X.P := pP
  -- left and right `l` pass `b`
  have bL : (unitLeft l X.P ▷ Rd.N.obj) ≫ Rd.b = Rd.b ≫ (Rd.N.obj ◁ unitLeft l X.P) := by
    have a : unitLeft l X.P ▷ Rd.N.obj = unitLeft l (X.P ⊗ Rd.N.obj) := by unfold unitLeft; monoidal
    have c : unitLeft l (Rd.N.obj ⊗ X.P) = Rd.N.obj ◁ unitLeft l X.P := by
      have : unitLeft l (Rd.N.obj ⊗ X.P) = unitLeft l Rd.N.obj ▷ X.P := by
        unfold unitLeft; monoidal
      rw [this, lN']; unfold unitRight unitLeft; monoidal
    rw [a, unitLeft_natural, c]
  have bR : (unitRight l X.P ▷ Rd.N.obj) ≫ Rd.b = Rd.b ≫ (Rd.N.obj ◁ unitRight l X.P) := by
    have a : unitRight l X.P ▷ Rd.N.obj = unitRight l (X.P ⊗ Rd.N.obj) := by
      have : unitRight l X.P ▷ Rd.N.obj = X.P ◁ unitLeft l Rd.N.obj := by
        unfold unitRight unitLeft; monoidal
      rw [this, lN']; unfold unitRight; monoidal
    have c : unitRight l (Rd.N.obj ⊗ X.P) = Rd.N.obj ◁ unitRight l X.P := by
      unfold unitRight; monoidal
    rw [a, unitRight_natural, c]
  have bp : (X.P ◁ unitRight G.p Rd.N.obj) ≫ Rd.b = Rd.b ≫ (Rd.N.obj ◁ unitRight G.p X.P) := by
    have a : X.P ◁ unitRight G.p Rd.N.obj = unitRight G.p (X.P ⊗ Rd.N.obj) := by
      unfold unitRight; monoidal
    have c : unitRight G.p (Rd.N.obj ⊗ X.P) = Rd.N.obj ◁ unitRight G.p X.P := by
      unfold unitRight; monoidal
    rw [a, unitRight_natural, c]
  -- on `Pp` they agree
  have corner : unitRight G.p X.P ≫ unitLeft l X.P = unitRight G.p X.P ≫ unitRight l X.P := by
    rw [← pP', ← G.gauge_range]
    simp only [Category.assoc]
    rw [← unitLeft_natural, ← unitRight_natural, lD']
  have key : ∀ k : X.P ⟶ X.P, (k ▷ Rd.N.obj) ≫ Rd.b = Rd.b ≫ (Rd.N.obj ◁ k) →
      (k ▷ Rd.N.obj) ≫ (X.P ◁ unitRight G.p Rd.N.obj) =
        Rd.b ≫ (Rd.N.obj ◁ (unitRight G.p X.P ≫ k)) ≫ d.adjoint Rd.b := by
    intro k hk
    calc (k ▷ Rd.N.obj) ≫ (X.P ◁ unitRight G.p Rd.N.obj)
        = (X.P ◁ unitRight G.p Rd.N.obj) ≫ ((k ▷ Rd.N.obj) ≫ Rd.b) ≫ d.adjoint Rd.b := by
          rw [Category.assoc, hu.1, Category.comp_id, MonoidalCategory.whisker_exchange]
      _ = ((X.P ◁ unitRight G.p Rd.N.obj) ≫ Rd.b) ≫ (Rd.N.obj ◁ k) ≫ d.adjoint Rd.b := by
          rw [hk]; simp only [Category.assoc]
      _ = _ := by rw [bp]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  show unitLeft l X.P = unitRight l X.P
  apply eq_of_whiskerRight_unitRight G.p h' full e split
  rw [key _ bL, key _ bR, corner]

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
