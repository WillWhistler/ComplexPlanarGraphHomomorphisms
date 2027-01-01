module

public import SymPlGH.Evaluation.Odd.Chains.ChainR
public import SymPlGH.Evaluation.Odd.Chains.CornerPassage
public import SymPlGH.Evaluation.Odd.Chains.RightPassage

/-!
# The left square of the corner passage from the S-host (in the proof of Lemma 15.16)

See Lemma 15.16. Let the corner algebra `A` act on `M` through `j_A : A → M Mᵛ` (`λ_A = (j_A ⊗ 1) d_M`), and let
the S-host carry `j_A` past the probe by a unitary `R : A D → D A`:
`(j_A ⊗ 1_D) c = R (1_D ⊗ j_A)`. Then:

* `chiL_hostSquare`: `χ` satisfies the left `A`-square with the twist `R`, since `χ` is `E`-linear
  (`chiL_linear`);
* `cornerPass_leftSquare`: the corner passage satisfies the left `A`-square with the twist
  `b_A = (u^* ⊗ 1) R^* (1 ⊗ u)`, `u` the seed gauge (the hypothesis `hsq` of `hΓ_of_corner`).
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

namespace EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}

/-- The left action of the corner algebra on `M` through `j_A : A → M Mᵛ`. -/
def lamOf {Aobj : C} (jA : Aobj ⟶ A.M ⊗ A.Md) : Aobj ⊗ A.M ⟶ A.M := (jA ▷ A.M) ≫ A.wireAct

/-- **`χ` intertwines the left `A`-action twisted by the host's `R` with the plain one.** -/
theorem chiL_hostSquare {Aobj : C} (jA : Aobj ⟶ A.M ⊗ A.Md) (RL : Aobj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ Aobj)
    (host : (jA ▷ X.DF.obj) ≫ X.c.map = RL ≫ (X.DF.obj ◁ jA)) :
    (α_ Aobj X.DF.obj A.M).inv ≫ (RL ▷ A.M) ≫ (α_ X.DF.obj Aobj A.M).hom ≫
        (X.DF.obj ◁ lamOf jA) ≫ X.chiL =
      (Aobj ◁ X.chiL) ≫ (α_ Aobj A.M X.P).inv ≫ (lamOf jA ▷ X.P) := by
  have lin := X.chiL_linear
  have e1 : (jA ▷ (X.DF.obj ⊗ A.M)) ≫ transportRaw X.c A.wireAct =
      (α_ Aobj X.DF.obj A.M).inv ≫ (RL ▷ A.M) ≫ (α_ X.DF.obj Aobj A.M).hom ≫
        (X.DF.obj ◁ lamOf jA) := by
    unfold transportRaw lamOf
    rw [MonoidalCategory.associator_inv_naturality_left_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, host, MonoidalCategory.comp_whiskerRight_assoc,
      MonoidalCategory.associator_naturality_middle_assoc, MonoidalCategory.whiskerLeft_comp]
  have e2 : (jA ▷ (X.DF.obj ⊗ A.M)) ≫ ((A.M ⊗ A.Md) ◁ X.chiL) ≫ wireOn X.P =
      (Aobj ◁ X.chiL) ≫ (α_ Aobj A.M X.P).inv ≫ (lamOf jA ▷ X.P) := by
    unfold wireOn lamOf
    rw [← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.associator_inv_naturality_left_assoc,
      MonoidalCategory.comp_whiskerRight]
  calc (α_ Aobj X.DF.obj A.M).inv ≫ (RL ▷ A.M) ≫ (α_ X.DF.obj Aobj A.M).hom ≫
        (X.DF.obj ◁ lamOf jA) ≫ X.chiL
      = ((jA ▷ (X.DF.obj ⊗ A.M)) ≫ transportRaw X.c A.wireAct) ≫ X.chiL := by
        rw [e1]; simp only [Category.assoc]
    _ = (jA ▷ (X.DF.obj ⊗ A.M)) ≫ ((A.M ⊗ A.Md) ◁ X.chiL) ≫ wireOn X.P := by
        rw [Category.assoc, lin]
    _ = _ := e2

variable (G : X.SeedData)

/-- The twist of the corner passage on the corner algebra: `b_A = (u^* ⊗ 1) R^* (1 ⊗ u)`. -/
def bAOf {Aobj : C} (RL : Aobj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ Aobj) : X.P ⊗ Aobj ⟶ Aobj ⊗ X.P :=
  (d.adjoint G.gauge ▷ Aobj) ≫ d.adjoint RL ≫ (Aobj ◁ G.gauge)

/-- **The left `A`-square of the corner passage** (the hypothesis `hsq` of `hΓ_of_corner`). -/
theorem cornerPass_leftSquare {Aobj : C} (jA : Aobj ⟶ A.M ⊗ A.Md)
    (RL : Aobj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ Aobj) (RLu' : d.adjoint RL ≫ RL = 𝟙 _)
    (host : (jA ▷ X.DF.obj) ≫ X.c.map = RL ≫ (X.DF.obj ◁ jA)) :
    (X.P ◁ lamOf jA) ≫ G.cornerPass = (α_ X.P Aobj A.M).inv ≫ (bAOf G RL ▷ A.M) ≫
      (α_ Aobj X.P A.M).hom ≫ (Aobj ◁ G.cornerPass) ≫ (α_ Aobj A.M X.P).inv ≫ (lamOf jA ▷ X.P) := by
  have sq := chiL_hostSquare jA RL host
  have hX : ((α_ X.DF.obj Aobj A.M).inv ≫ (d.adjoint RL ▷ A.M) ≫ (α_ Aobj X.DF.obj A.M).hom) ≫
      ((α_ Aobj X.DF.obj A.M).inv ≫ (RL ▷ A.M) ≫ (α_ X.DF.obj Aobj A.M).hom) = 𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, RLu', MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  have inv : (X.DF.obj ◁ lamOf jA) ≫ X.chiL = (α_ X.DF.obj Aobj A.M).inv ≫ (d.adjoint RL ▷ A.M) ≫
      (α_ Aobj X.DF.obj A.M).hom ≫ (Aobj ◁ X.chiL) ≫ (α_ Aobj A.M X.P).inv ≫ (lamOf jA ▷ X.P) := by
    calc (X.DF.obj ◁ lamOf jA) ≫ X.chiL
        = (((α_ X.DF.obj Aobj A.M).inv ≫ (d.adjoint RL ▷ A.M) ≫ (α_ Aobj X.DF.obj A.M).hom) ≫
            ((α_ Aobj X.DF.obj A.M).inv ≫ (RL ▷ A.M) ≫ (α_ X.DF.obj Aobj A.M).hom)) ≫
            (X.DF.obj ◁ lamOf jA) ≫ X.chiL := by rw [hX, Category.id_comp]
      _ = ((α_ X.DF.obj Aobj A.M).inv ≫ (d.adjoint RL ▷ A.M) ≫ (α_ Aobj X.DF.obj A.M).hom) ≫
            ((α_ Aobj X.DF.obj A.M).inv ≫ (RL ▷ A.M) ≫ (α_ X.DF.obj Aobj A.M).hom ≫
            (X.DF.obj ◁ lamOf jA) ≫ X.chiL) := by simp only [Category.assoc]
      _ = _ := by rw [sq]; simp only [Category.assoc]
  have giso := G.gauge_isometry
  have giso' : (Aobj ◁ (G.gauge ▷ A.M)) ≫ (Aobj ◁ (d.adjoint G.gauge ▷ A.M)) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight, giso,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  unfold SeedData.cornerPass bAOf
  rw [MonoidalCategory.whisker_exchange_assoc, inv]
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [MonoidalCategory.associator_naturality_middle_assoc, reassoc_of% giso',
    MonoidalCategory.associator_inv_naturality_left_assoc]

variable (Rd : X.RightActionData)

/-- `b_A^* b_A` is the range projection of the gauge on `P`. -/
theorem bAOf_adj_mul {Aobj : C} (RL : Aobj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ Aobj)
    (RLu : RL ≫ d.adjoint RL = 𝟙 _) :
    d.adjoint (bAOf G RL) ≫ bAOf G RL = Aobj ◁ unitLeft G.p X.P := by
  unfold bAOf
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
    Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, G.gauge_isometry, MonoidalCategory.id_whiskerRight,
    Category.id_comp, reassoc_of% RLu, ← MonoidalCategory.whiskerLeft_comp, G.gauge_range]

/-- **`b` compresses to the twist on the corner of `P`**: the compression of the restriction, on
the range of the gauge. -/
theorem b_compress' {Aobj : C} (iA : Aobj ⟶ Rd.N.obj) (bA : X.P ⊗ Aobj ⟶ Aobj ⊗ X.P)
    (hres : (X.P ◁ iA) ≫ Rd.b = bA ≫ (iA ▷ X.P)) (bu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _)
    (hbA : d.adjoint bA ≫ bA = Aobj ◁ unitLeft G.p X.P) :
    (X.P ◁ d.adjoint iA) ≫ bA = Rd.b ≫ (d.adjoint iA ▷ X.P) ≫ (Aobj ◁ unitLeft G.p X.P) := by
  have adjres := congrArg d.adjoint hres
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at adjres
  calc (X.P ◁ d.adjoint iA) ≫ bA = Rd.b ≫ d.adjoint Rd.b ≫ (X.P ◁ d.adjoint iA) ≫ bA := by
        rw [← Category.assoc Rd.b, bu, Category.id_comp]
    _ = Rd.b ≫ (d.adjoint iA ▷ X.P) ≫ d.adjoint bA ≫ bA := by
        rw [← Category.assoc (d.adjoint Rd.b), adjres, Category.assoc]
    _ = _ := by rw [hbA]

/-- **The left square of the compressed action** from the square on the corner algebra and the
compression of `b` on the range of the gauge (the field `hΓ` of the chain squares). -/
theorem hΓ_of_corner' {Aobj : C} (κ : Rd.N.obj ⟶ Aobj) (lamA : Aobj ⊗ A.M ⟶ A.M)
    (bA : X.P ⊗ Aobj ⟶ Aobj ⊗ X.P)
    (hsq : (X.P ◁ lamA) ≫ G.cornerPass = (α_ X.P Aobj A.M).inv ≫ (bA ▷ A.M) ≫
      (α_ Aobj X.P A.M).hom ≫ (Aobj ◁ G.cornerPass) ≫ (α_ Aobj A.M X.P).inv ≫ (lamA ▷ X.P))
    (hb : (X.P ◁ κ) ≫ bA = Rd.b ≫ (κ ▷ X.P) ≫ (Aobj ◁ unitLeft G.p X.P)) :
    (X.P ◁ ((κ ▷ A.M) ≫ lamA)) ≫ G.cornerPass = (α_ X.P Rd.N.obj A.M).inv ≫ (Rd.b ▷ A.M) ≫
      (α_ Rd.N.obj X.P A.M).hom ≫ (Rd.N.obj ◁ G.cornerPass) ≫ (α_ Rd.N.obj A.M X.P).inv ≫
      (((κ ▷ A.M) ≫ lamA) ▷ X.P) := by
  have supp : (unitLeft G.p X.P ▷ A.M) ≫ G.cornerPass = G.cornerPass := by
    unfold SeedData.cornerPass
    rw [← MonoidalCategory.comp_whiskerRight_assoc, G.gaugeAdj_supp]
  have hb2 : (X.P ◁ κ) ≫ bA = Rd.b ≫ (κ ▷ X.P) ≫ (Aobj ◁ unitLeft G.p X.P) := hb
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hsq,
    MonoidalCategory.associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, hb2]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [MonoidalCategory.associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    supp, MonoidalCategory.associator_naturality_left_assoc, ← MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.associator_inv_naturality_left_assoc]

end EndAlgebra.FrobeniusProbe

end SymPlGH.Evaluation.Odd.Chains
