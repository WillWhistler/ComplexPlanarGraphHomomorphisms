module

public import SymPlGH.Evaluation.Odd.Chains.HostRL
public import SymPlGH.Evaluation.Odd.Chains.HostCable

/-!
# The S-host on the second strand of the host, and the cable of a chain on a mixed host chart (Section 15)

See Section 15.

On the slice `u ⊗ A'` of the host `Z ≅ cA ⊗ A'` (the unit of the passing strand tensored with the second strand) the
cabled passage `(I ⊗ S)(R ⊗ I)` is `S`, because `R` passes the unit:

* `hostPass_unitSlice_left`, `ShoreHost.host_unitSlice_left`: the S-host on the slice `u ⊗ A'` is `S`;
* `ShoreHost.host_mixed`: **the mixed host square**: for `jB : B → M Mᵛ` with `jB s = θ (u ⊗ A') φ` and `S` keeping the
  range of `θ`, the adjoint corner passage carries `E ⊗ jB` to `jB ⊗ E` through the restriction of `S`;
* `SeedData.gauge_host_cornerCable_of`, `SeedData.gauge_host_cable_of`: the cable of the corner passage (of the chain
  and its mate) on `u ⊗ jA`, for a chart `jA : B → M Mᵛ` of any object.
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

/-- **The cabled passage on the slice `u ⊗ A'` of its second strand is `S`**, when the first passage flips the unit
`u` of the passing strand. -/
theorem hostPass_unitSlice_left {D A' : C} (R : D ⊗ D ⟶ D ⊗ D) (S : D ⊗ A' ⟶ A' ⊗ D) (uD : 𝟙_ C ⟶ D)
    (hR : (ρ_ D).inv ≫ (D ◁ uD) ≫ R = (λ_ D).inv ≫ (uD ▷ D)) :
    (D ◁ ((λ_ A').inv ≫ (uD ▷ A'))) ≫ hostPass R S = S ≫ (((λ_ A').inv ≫ (uD ▷ A')) ▷ D) := by
  calc (D ◁ ((λ_ A').inv ≫ (uD ▷ A'))) ≫ hostPass R S
      = (((ρ_ D).inv ≫ (D ◁ uD) ≫ R) ▷ A') ≫ (α_ D D A').hom ≫ (D ◁ S) ≫ (α_ D A' D).inv := by
        unfold hostPass
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
    _ = (((λ_ D).inv ≫ (uD ▷ D)) ▷ A') ≫ (α_ D D A').hom ≫ (D ◁ S) ≫ (α_ D A' D).inv := by rw [hR]
    _ = (λ_ (D ⊗ A')).inv ≫ (uD ▷ (D ⊗ A')) ≫ (D ◁ S) ≫ (α_ D A' D).inv := by monoidal
    _ = (λ_ (D ⊗ A')).inv ≫ (𝟙_ C ◁ S) ≫ (uD ▷ (A' ⊗ D)) ≫ (α_ D A' D).inv := by
        rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = S ≫ (λ_ (A' ⊗ D)).inv ≫ (uD ▷ (A' ⊗ D)) ≫ (α_ D A' D).inv := by
        rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    _ = S ≫ (((λ_ A').inv ≫ (uD ▷ A')) ▷ D) := by monoidal

namespace ShoreHost

variable {A : EndAlgebra d} (H : ShoreHost A)
  {A' : C} (R : Passage d H.cA.obj H.cA.obj) (S : Passage d H.cA.obj A')
  (φ : H.cA.obj ⊗ A' ≅ H.Z.obj) (hφ : d.adjoint φ.hom = φ.inv)
  (hc : H.c = Passage.reverse (conjPassage φ hφ (hostPassage R S))) (uD : 𝟙_ C ⟶ H.cA.obj)
  (hR : (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uD) ≫ R.map = (λ_ H.cA.obj).inv ≫ (uD ▷ H.cA.obj))

include hc hR in
/-- **On the slice `u ⊗ A'`, the adjoint host passage is `S`.** -/
theorem host_unitSlice_left :
    (H.cA.obj ◁ ((λ_ A').inv ≫ (uD ▷ A') ≫ φ.hom)) ≫ d.adjoint H.c.map =
      S.map ≫ (((λ_ A').inv ≫ (uD ▷ A') ≫ φ.hom) ▷ H.cA.obj) := by
  rw [hc]
  change (H.cA.obj ◁ ((λ_ A').inv ≫ (uD ▷ A') ≫ φ.hom)) ≫ d.adjoint (d.adjoint
      ((H.cA.obj ◁ φ.inv) ≫ hostPass R.map S.map ≫ (φ.hom ▷ H.cA.obj))) = _
  rw [d.adjoint_adjoint]
  have e : (H.cA.obj ◁ ((λ_ A').inv ≫ (uD ▷ A') ≫ φ.hom)) ≫ (H.cA.obj ◁ φ.inv) =
      H.cA.obj ◁ ((λ_ A').inv ≫ (uD ▷ A')) := by
    rw [← MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, e, ← Category.assoc, hostPass_unitSlice_left R.map S.map uD hR, Category.assoc,
    ← MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]

include hc hR in
/-- **The mixed host square**: for `jB : B → M Mᵛ` with `jB s = θ (u ⊗ A') φ`, and `S` carrying `cA ⊗ θ` to
`g' (θ ⊗ cA)`, the adjoint corner passage `(k ⊗ 1)(1 ⊗ s) c^*(1 ⊗ k^*)(s^* ⊗ 1)` of the S-host carries `E ⊗ jB` to
`jB ⊗ E` through `(k ⊗ 1) g' (1 ⊗ k^*)`. -/
theorem host_mixed {B : C} (jB : B ⟶ A.M ⊗ A.Md) (θ : B ⟶ A')
    (hj : jB ≫ H.s = θ ≫ (λ_ A').inv ≫ (uD ▷ A') ≫ φ.hom) (g' : H.cA.obj ⊗ B ⟶ B ⊗ H.cA.obj)
    (hθ : (H.cA.obj ◁ θ) ≫ S.map = g' ≫ (θ ▷ H.cA.obj)) :
    (H.E ◁ jB) ≫ (H.k ▷ (A.M ⊗ A.Md)) ≫ (H.cA.obj ◁ H.s) ≫ d.adjoint H.c.map ≫
        (H.Z.obj ◁ d.adjoint H.k) ≫ (d.adjoint H.s ▷ H.E) =
      ((H.k ▷ B) ≫ g' ≫ (B ◁ d.adjoint H.k)) ≫ (jB ▷ H.E) := by
  have slice := H.host_unitSlice_left R S φ hφ hc uD hR
  set Y := (λ_ A').inv ≫ (uD ▷ A') ≫ φ.hom with hY
  have hjs : jB ≫ H.s ≫ d.adjoint H.s = jB := by rw [H.sr, Category.comp_id]
  rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hj,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% slice, reassoc_of% hθ,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.comp_whiskerRight, ← hj, Category.assoc, hjs]
  simp only [Category.assoc]

end ShoreHost

namespace EndAlgebra.FrobeniusProbe.SeedData

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (G : X.SeedData)

/-- **The cable of the corner passage and its mate on a chart of any object**: for `jA : B → M Mᵛ` with
`(1 ⊗ jA) c_p^* = gB (jA ⊗ 1)`, the cable on `u ⊗ jA` is `gB (jA ⊗ u)`. -/
theorem gauge_host_cornerCable_of (hsd : A.SnakeDual) {B : C} (jA : B ⟶ A.M ⊗ A.Md)
    (gB : X.DF.obj ⊗ B ⟶ B ⊗ X.DF.obj)
    (h1 : (X.DF.obj ◁ jA) ≫ d.adjoint X.c.map = gB ≫ (jA ▷ X.DF.obj)) :
    (G.gauge ⊗ₘ jA) ≫ (α_ X.P A.M A.Md).inv ≫ (G.cornerPass ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom ≫
        (A.M ◁ wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass) ≫
        (α_ A.M A.Md X.P).inv =
      gB ≫ (jA ⊗ₘ G.gauge) := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, gauge_cornerCable G hsd, reassoc_of% h1,
    ← MonoidalCategory.tensorHom_def]

/-- **The cable of the chain and its mate through `W Wᵛ` on a chart of any object** into the cut wire. -/
theorem gauge_host_cable_of (hsd : A.SnakeDual) {W Wd : C} {j : A.M ⟶ W} {jd : A.Md ⟶ Wd}
    (R : X.P ⊗ W ⟶ W ⊗ X.P) (Rv : X.P ⊗ Wd ⟶ Wd ⊗ X.P)
    (hR : (X.P ◁ j) ≫ R = G.cornerPass ≫ (j ▷ X.P))
    (hM : (X.P ◁ jd) ≫ Rv = wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass ≫ (jd ▷ X.P))
    {B : C} (jA : B ⟶ A.M ⊗ A.Md) (gB : X.DF.obj ⊗ B ⟶ B ⊗ X.DF.obj)
    (h1 : (X.DF.obj ◁ jA) ≫ d.adjoint X.c.map = gB ≫ (jA ▷ X.DF.obj)) :
    (G.gauge ⊗ₘ (jA ≫ (j ⊗ₘ jd))) ≫
        ((α_ X.P W Wd).inv ≫ (R ▷ Wd) ≫ (α_ W X.P Wd).hom ≫ (W ◁ Rv) ≫ (α_ W Wd X.P).inv) =
      gB ≫ ((jA ≫ (j ⊗ₘ jd)) ⊗ₘ G.gauge) := by
  have hc := cable_pad hR hM
  have e : (G.gauge ⊗ₘ (jA ≫ (j ⊗ₘ jd))) = (G.gauge ⊗ₘ jA) ≫ (X.P ◁ (j ⊗ₘ jd)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e, Category.assoc, hc, ← Category.assoc, gauge_host_cornerCable_of G hsd jA gB h1, Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

end EndAlgebra.FrobeniusProbe.SeedData

end SymPlGH.Evaluation.Odd.Chains
