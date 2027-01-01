module

public import SymPlGH.Evaluation.Odd.Chains.ChainCornerRestrict
public import SymPlGH.Evaluation.Odd.Chains.MoritaWire

/-!
# The right square of `χ` on the corner from the corner passage (in the proof of Lemma 15.16)

See Lemma 15.16.

Let `ιp : Mp → M` be the corner of the wire with its right action `r_p` of the corner algebra `A`
(`(ιp ⊗ 1)(1 ⊗ i_A) r = r_p ιp`), and suppose that `χ` restricted to `D ⊗ Mp` is a passage
`c_p : D ⊗ Mp → Mp ⊗ D` followed by `ιp ⊗ u`, `u` the seed gauge, and that `c_p` satisfies the right
`A`-square with a twist `b_D`.

* `hsq_of_corner`: then `χ` satisfies the right `A`-square on the corner with the twist
  `b_A = (u^* ⊗ 1) b_D (1 ⊗ u)`, the hypothesis `hsq` of `b_restrict_corner`;
* `hfac_of_corner`: for the corner algebra `A = pNp` and `pP = Pp`, `b` maps `P ⊗ A` into `A ⊗ P`
  (the hypothesis `hfac`);
* `hunique_of_corner`: with the gauge onto `pP` and the cancellation of the corner right action,
  dictionaries on `A` are determined on `D ⊗ Mp ⊗ A` (the hypothesis `hunique`);
* `b_restrict_of_corner`: hence `(1 ⊗ i_A) b = b_A (i_A ⊗ 1)`.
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
  (Rd : X.RightActionData) (G : X.SeedData)

/-- **The right square of `χ` on the corner** (in the proof of Lemma 15.16): from the corner passage `c_p` with its
right square, the corner action `r_p` and the gauge `u`, with the twist `b_A = (u^* ⊗ 1) b_D (1 ⊗ u)`
on the range of `u`. -/
theorem hsq_of_corner {Aobj Mp : C} (iA : Aobj ⟶ Rd.N.obj) (ιp : Mp ⟶ A.M) (rS : Mp ⊗ Aobj ⟶ Mp)
    (hrS : (ιp ▷ Aobj) ≫ (A.M ◁ iA) ≫ Rd.r = rS ≫ ιp)
    (cS : X.DF.obj ⊗ Mp ⟶ Mp ⊗ X.DF.obj)
    (hχ : (X.DF.obj ◁ ιp) ≫ X.chiL = cS ≫ (ιp ⊗ₘ G.gauge))
    (bD : X.DF.obj ⊗ Aobj ⟶ Aobj ⊗ X.DF.obj)
    (hsqS : (X.DF.obj ◁ rS) ≫ cS = (α_ X.DF.obj Mp Aobj).inv ≫ (cS ▷ Aobj) ≫ (α_ Mp X.DF.obj Aobj).hom ≫
      (Mp ◁ bD) ≫ (α_ Mp Aobj X.DF.obj).inv ≫ (rS ▷ X.DF.obj)) :
    (X.DF.obj ◁ ((ιp ▷ Aobj) ≫ (A.M ◁ iA) ≫ Rd.r)) ≫ X.chiL =
      (α_ X.DF.obj Mp Aobj).inv ≫ (((X.DF.obj ◁ ιp) ≫ X.chiL) ▷ Aobj) ≫ (α_ A.M X.P Aobj).hom ≫
        (A.M ◁ ((d.adjoint G.gauge ▷ Aobj) ≫ bD ≫ (Aobj ◁ G.gauge))) ≫ (α_ A.M Aobj X.P).inv ≫
          (((A.M ◁ iA) ≫ Rd.r) ▷ X.P) := by
  have giso := G.gauge_isometry
  have K : ((ιp ⊗ₘ G.gauge) ▷ Aobj) ≫ (α_ A.M X.P Aobj).hom ≫
      (A.M ◁ ((d.adjoint G.gauge ▷ Aobj) ≫ bD ≫ (Aobj ◁ G.gauge))) ≫ (α_ A.M Aobj X.P).inv ≫
        (((A.M ◁ iA) ≫ Rd.r) ▷ X.P) =
      (α_ Mp X.DF.obj Aobj).hom ≫ (Mp ◁ bD) ≫ (α_ Mp Aobj X.DF.obj).inv ≫ (rS ▷ X.DF.obj) ≫
        (ιp ⊗ₘ G.gauge) := by
    have hg : (G.gauge ▷ Aobj) ≫ (d.adjoint G.gauge ▷ Aobj) = 𝟙 _ := by
      rw [← MonoidalCategory.comp_whiskerRight, giso, MonoidalCategory.id_whiskerRight]
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [MonoidalCategory.associator_naturality_middle_assoc,
      MonoidalCategory.associator_naturality_left_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc (A.M) (G.gauge ▷ Aobj), hg,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whisker_exchange_assoc,
      MonoidalCategory.associator_inv_naturality_left_assoc,
      MonoidalCategory.associator_inv_naturality_right_assoc]
    have tail : (ιp ▷ Aobj) ▷ X.P ≫ (A.M ◁ iA) ▷ X.P ≫ Rd.r ▷ X.P = rS ▷ X.P ≫ ιp ▷ X.P := by
      rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
        ← MonoidalCategory.comp_whiskerRight, hrS]
    rw [tail, MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whisker_exchange]
  calc (X.DF.obj ◁ ((ιp ▷ Aobj) ≫ (A.M ◁ iA) ≫ Rd.r)) ≫ X.chiL
      = ((X.DF.obj ◁ rS) ≫ cS) ≫ (ιp ⊗ₘ G.gauge) := by
        rw [hrS, MonoidalCategory.whiskerLeft_comp, Category.assoc, hχ, Category.assoc]
    _ = (α_ X.DF.obj Mp Aobj).inv ≫ (cS ▷ Aobj) ≫ ((α_ Mp X.DF.obj Aobj).hom ≫ (Mp ◁ bD) ≫
          (α_ Mp Aobj X.DF.obj).inv ≫ (rS ▷ X.DF.obj) ≫ (ιp ⊗ₘ G.gauge)) := by
        rw [hsqS]; simp only [Category.assoc]
    _ = _ := by
        rw [← K, hχ]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]

section Units

variable (p : 𝟙_ C ⟶ 𝟙_ C)

private theorem uL_tensor (X Y : C) : unitLeft p (X ⊗ Y) = unitLeft p X ▷ Y :=
  SymPlGH.Evaluation.Odd.Chains.MoritaWire.unitLeft_tensor ..

private theorem uR_whisker (X Y : C) : unitRight p X ▷ Y = X ◁ unitLeft p Y :=
  SymPlGH.Evaluation.Odd.Chains.MoritaWire.unitRight_whisker ..

private theorem uR_tensor (X Y : C) : unitRight p (X ⊗ Y) = X ◁ unitRight p Y := by
  unfold unitRight; monoidal

end Units

/-- **`b` maps `P ⊗ A` into `A ⊗ P`** (in the proof of Lemma 15.16): for the corner algebra `A = pNp` (an isometry
`i_A` with range the cut of `N` by `p` on both sides) and `pP = Pp`, `b` followed by the range
projection of `A ⊗ P` agrees with `b` on `P ⊗ A`; so `b` restricted to `P ⊗ A` factors through
`A ⊗ P` (the hypothesis `hfac` of `b_restrict_corner`). -/
theorem hfac_of_corner {Aobj : C} (iA : Aobj ⟶ Rd.N.obj) (p : 𝟙_ C ⟶ 𝟙_ C)
    (hrange : d.adjoint iA ≫ iA = unitLeft p Rd.N.obj ≫ unitRight p Rd.N.obj)
    (hAl : iA ≫ unitLeft p Rd.N.obj = iA) (hAr : iA ≫ unitRight p Rd.N.obj = iA)
    (pP : UnitCommutes p X.P) :
    (X.P ◁ iA) ≫ Rd.b = ((X.P ◁ iA) ≫ Rd.b ≫ (d.adjoint iA ▷ X.P)) ≫ (iA ▷ X.P) := by
  have pP' : unitLeft p X.P = unitRight p X.P := pP
  have hl : Rd.b ≫ (unitLeft p Rd.N.obj ▷ X.P) = (X.P ◁ unitLeft p Rd.N.obj) ≫ Rd.b := by
    rw [← uL_tensor, ← unitLeft_natural, uL_tensor, pP', uR_whisker]
  have hr : Rd.b ≫ (unitRight p Rd.N.obj ▷ X.P) = (X.P ◁ unitRight p Rd.N.obj) ≫ Rd.b := by
    rw [uR_whisker, pP', ← uR_tensor, ← unitRight_natural, uR_tensor]
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.comp_whiskerRight, hrange,
    MonoidalCategory.comp_whiskerRight, reassoc_of% hl, ← MonoidalCategory.whiskerLeft_comp_assoc, hAl,
    hr, ← MonoidalCategory.whiskerLeft_comp_assoc, hAr]

/-- **Dictionaries on the corner algebra are determined on the corner** (Lemma 15.16): with `χ` on `D ⊗ Mp` the corner
passage `c_p` (a coisometry) followed by `ιp ⊗ u`, `ιp` an isometry, the gauge `u` onto `pP` with `pP ⊗ A = P ⊗ A`,
and the cancellation of the corner right action (`hinj`, the Morita cancellation of `Mp` over `A`), the reads of two
dictionaries agree only if they are equal (the hypothesis `hunique` of `b_restrict_corner`). -/
theorem hunique_of_corner {Aobj Mp : C} (iA : Aobj ⟶ Rd.N.obj) (ιp : Mp ⟶ A.M)
    (hιp : ιp ≫ d.adjoint ιp = 𝟙 Mp) (rS : Mp ⊗ Aobj ⟶ Mp)
    (hrS : (ιp ▷ Aobj) ≫ (A.M ◁ iA) ≫ Rd.r = rS ≫ ιp)
    (cS : X.DF.obj ⊗ Mp ⟶ Mp ⊗ X.DF.obj)
    (hχ : (X.DF.obj ◁ ιp) ≫ X.chiL = cS ≫ (ιp ⊗ₘ G.gauge))
    (hcS : d.adjoint cS ≫ cS = 𝟙 _)
    (hinj : ∀ β β' : X.DF.obj ⊗ Aobj ⟶ Aobj ⊗ X.P,
      (Mp ◁ β) ≫ (α_ Mp Aobj X.P).inv ≫ (rS ▷ X.P) = (Mp ◁ β') ≫ (α_ Mp Aobj X.P).inv ≫ (rS ▷ X.P) →
        β = β')
    (hsupp : unitLeft G.p X.P ▷ Aobj = 𝟙 _) :
    ∀ β β' : X.P ⊗ Aobj ⟶ Aobj ⊗ X.P, cornerDictRead Rd iA ιp β = cornerDictRead Rd iA ιp β' → β = β' := by
  have key : ∀ γ : X.P ⊗ Aobj ⟶ Aobj ⊗ X.P, cornerDictRead Rd iA ιp γ =
      (cS ▷ Aobj) ≫ (α_ Mp X.DF.obj Aobj).hom ≫
        ((Mp ◁ ((G.gauge ▷ Aobj) ≫ γ)) ≫ (α_ Mp Aobj X.P).inv ≫ (rS ▷ X.P)) ≫ (ιp ▷ X.P) := by
    intro γ
    unfold cornerDictRead RightMorita.lift
    rw [hχ]
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [MonoidalCategory.associator_naturality_middle_assoc,
      MonoidalCategory.associator_naturality_left_assoc]
    congr 2
    rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalCategory.whisker_exchange_assoc]
    rw [MonoidalCategory.associator_inv_naturality_left_assoc,
      MonoidalCategory.associator_inv_naturality_middle_assoc]
    have t : (Mp ◁ iA) ▷ X.P ≫ (ιp ▷ Rd.N.obj) ▷ X.P ≫ Rd.r ▷ X.P = rS ▷ X.P ≫ ιp ▷ X.P := by
      rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
        ← MonoidalCategory.comp_whiskerRight, ← Category.assoc, MonoidalCategory.whisker_exchange,
        Category.assoc, hrS]
    rw [t]
  intro β β' h
  rw [key, key] at h
  have h1 := congrArg (fun F => (α_ Mp X.DF.obj Aobj).inv ≫ (d.adjoint cS ▷ Aobj) ≫ F ≫
    (d.adjoint ιp ▷ X.P)) h
  simp only [Category.assoc] at h1
  rw [← MonoidalCategory.comp_whiskerRight, hιp, MonoidalCategory.id_whiskerRight, Category.comp_id,
    ← MonoidalCategory.comp_whiskerRight_assoc, hcS, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hcS, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc] at h1
  have h2 := hinj _ _ h1
  have h3 := congrArg (fun F => (d.adjoint G.gauge ▷ Aobj) ≫ F) h2
  simp only [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, G.gauge_range, hsupp,
    Category.id_comp] at h3
  exact h3

/-- **`b` restricts on the corner algebra to the twist of the corner passage** (Lemma 15.16): from the corner passage
`c_p` of `χ` with its right square (twist `b_D`), the corner action, the corner algebra `A = pNp`, `pP = Pp`, the
support of the gauge and the cancellation of the corner right action, `(1 ⊗ i_A) b = b_A (i_A ⊗ 1)` with
`b_A = (u^* ⊗ 1) b_D (1 ⊗ u)`. -/
theorem b_restrict_of_corner {Aobj Mp : C} (iA : Aobj ⟶ Rd.N.obj) (ιp : Mp ⟶ A.M)
    (hιp : ιp ≫ d.adjoint ιp = 𝟙 Mp) (rS : Mp ⊗ Aobj ⟶ Mp)
    (hrS : (ιp ▷ Aobj) ≫ (A.M ◁ iA) ≫ Rd.r = rS ≫ ιp)
    (cS : X.DF.obj ⊗ Mp ⟶ Mp ⊗ X.DF.obj)
    (hχ : (X.DF.obj ◁ ιp) ≫ X.chiL = cS ≫ (ιp ⊗ₘ G.gauge))
    (hcS : d.adjoint cS ≫ cS = 𝟙 _)
    (bD : X.DF.obj ⊗ Aobj ⟶ Aobj ⊗ X.DF.obj)
    (hsqS : (X.DF.obj ◁ rS) ≫ cS = (α_ X.DF.obj Mp Aobj).inv ≫ (cS ▷ Aobj) ≫ (α_ Mp X.DF.obj Aobj).hom ≫
      (Mp ◁ bD) ≫ (α_ Mp Aobj X.DF.obj).inv ≫ (rS ▷ X.DF.obj))
    (hinj : ∀ β β' : X.DF.obj ⊗ Aobj ⟶ Aobj ⊗ X.P,
      (Mp ◁ β) ≫ (α_ Mp Aobj X.P).inv ≫ (rS ▷ X.P) = (Mp ◁ β') ≫ (α_ Mp Aobj X.P).inv ≫ (rS ▷ X.P) →
        β = β')
    (hsupp : unitLeft G.p X.P ▷ Aobj = 𝟙 _)
    (hrange : d.adjoint iA ≫ iA = unitLeft G.p Rd.N.obj ≫ unitRight G.p Rd.N.obj)
    (hAl : iA ≫ unitLeft G.p Rd.N.obj = iA) (hAr : iA ≫ unitRight G.p Rd.N.obj = iA)
    (pP : UnitCommutes G.p X.P) :
    (X.P ◁ iA) ≫ Rd.b = ((d.adjoint G.gauge ▷ Aobj) ≫ bD ≫ (Aobj ◁ G.gauge)) ≫ (iA ▷ X.P) :=
  b_restrict_corner Rd iA _ ιp (hsq_of_corner Rd G iA ιp rS hrS cS hχ bD hsqS) _
    (hfac_of_corner Rd iA G.p hrange hAl hAr pP)
    (hunique_of_corner Rd G iA ιp hιp rS hrS cS hχ hcS hinj hsupp)

end EndAlgebra.FrobeniusProbe

end SymPlGH.Evaluation.Odd.Chains
