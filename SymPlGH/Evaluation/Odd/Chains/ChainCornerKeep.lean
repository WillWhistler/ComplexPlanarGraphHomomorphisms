module

public import SymPlGH.Evaluation.Odd.Chains.ChainCornerSquare
public import SymPlGH.Evaluation.Odd.Chains.SeedCurry
public import SymPlGH.Evaluation.Odd.Chains.ShoreAssembly

/-!
# `χ` on the corner from the corner of the host passage (Lemma 15.16 Steps 3–4)

See the proof of Lemma 15.16: `Y` is `End(Y)` applied to `|.><w|`, with
`c^(e_λ ⊗ |y><w|) = c(e_λ ⊗ y) ⊗ <w|` because `c` fixes `w`; and `χ` restricted to `D ⊗ pWp` and `F(U c U^*)` are
two passages of `D` through `pWp` whose cables are both `I ⊗ U c^ U^*`.

For the seed `v : 1 → M` of the corner, the map `a_v : E → M`, `e ↦ e v`, sends the curry
`x ⊗ ⟨v|` of `x ∈ M` to `x v^* v = x p`. Since `χ` is linear for the action of `E = M Mᵛ` transported
by the host passage `c` and `χ (d ⊗ v) = v ⊗ u(d)` (the seed gauge), `χ` transports `c` along `a_v`:

* `FrobeniusProbe.chiL_seedAct`: `c (1_D ⊗ a_v) χ = a_v ⊗ u` on `E ⊗ D`;
* `FrobeniusProbe.chiL_corner`: if `ιp : Mp → M` lies in `M p` and the inverse host passage keeps the
  curries of `Mp`, acting there as `c_p : D ⊗ Mp → Mp ⊗ D`, then `χ (1_D ⊗ ιp) = c_p (ιp ⊗ u)`
  (the hypothesis `hχ` of `b_restrict_of_corner`);
* `FrobeniusProbe.b_restrict_of_keep`: `b_restrict_of_corner` with `hχ` supplied in this way;
* `HostCorner.host_keep`, `ShoreHost.host_keep`: the corner of the S-host keeps the curries once the
  inverse of the passage `c` of `Z` through `D'` keeps their images `j s` in `Z` together with `k`.

No uniqueness of Morita factors is needed: the corner identity is read off the seed directly.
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

/-- The action of `E = M Mᵛ` on a state `w : 1 → M`: `e ↦ e w`. -/
def seedAct (w : 𝟙_ C ⟶ A.M) : A.M ⊗ A.Md ⟶ A.M :=
  (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ w) ≫ A.wireAct

/-- The curry `x ↦ x ⊗ ⟨w|` of a map `ι : Mp → M` against a state `w : 1 → M`. -/
def seedCurry (w : 𝟙_ C ⟶ A.M) {Mp : C} (ι : Mp ⟶ A.M) : Mp ⟶ A.M ⊗ A.Md :=
  ι ≫ (ρ_ A.M).inv ≫ (A.M ◁ A.bra w)

variable {A}

/-- **The curry acts back as the right action of `w^* w`**: `(x ⊗ ⟨w|) w = x (w^* w)`. -/
theorem seedCurry_seedAct (hs : A.Snake) (w : 𝟙_ C ⟶ A.M) {Mp : C} (ι : Mp ⟶ A.M) :
    A.seedCurry w ι ≫ A.seedAct w = ι ≫ unitRight (w ≫ d.adjoint w) A.M := by
  have e : A.seedCurry w ι ≫ A.seedAct w =
      ι ≫ (ρ_ A.M).inv ≫ (A.M ◁ ((λ_ (𝟙_ C)).inv ≫ (A.bra w ⊗ₘ w) ≫ A.ev)) ≫ (ρ_ A.M).hom := by
    unfold seedCurry seedAct wireAct
    rw [MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    congr 1
    monoidal
  rw [e, MonoidalCategory.tensorHom_def', Category.assoc,
    ← MonoidalCategory.leftUnitor_inv_naturality_assoc,
    bra_ev w hs]
  unfold unitRight
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end EndAlgebra

namespace EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}

/-- **`χ` transports the host passage along the seed** (in the proof of Lemma 15.16): for the seed data `G`,
`c (1_D ⊗ a_v) χ = a_v ⊗ u` on `E ⊗ D`, with `a_v : e ↦ e v` and `u` the seed gauge. -/
theorem chiL_seedAct (G : X.SeedData) :
    X.c.map ≫ (X.DF.obj ◁ A.seedAct G.v) ≫ X.chiL = A.seedAct G.v ⊗ₘ G.gauge := by
  have lin := X.chiL_linear
  have sd := G.gauge_seed
  unfold MoritaDict.SeedPasses at sd
  have L : ((A.M ⊗ A.Md) ◁ ((ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v))) ≫ transportRaw X.c A.wireAct =
      X.c.map ≫ (X.DF.obj ◁ A.seedAct G.v) := by
    have ex : ((A.M ⊗ A.Md) ◁ ((ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v))) ≫
        (α_ (A.M ⊗ A.Md) X.DF.obj A.M).inv ≫ (X.c.map ▷ A.M) =
        X.c.map ≫ (ρ_ (X.DF.obj ⊗ (A.M ⊗ A.Md))).inv ≫ ((X.DF.obj ⊗ (A.M ⊗ A.Md)) ◁ G.v) := by
      calc ((A.M ⊗ A.Md) ◁ ((ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v))) ≫
            (α_ (A.M ⊗ A.Md) X.DF.obj A.M).inv ≫ (X.c.map ▷ A.M)
          = (ρ_ ((A.M ⊗ A.Md) ⊗ X.DF.obj)).inv ≫ (((A.M ⊗ A.Md) ⊗ X.DF.obj) ◁ G.v) ≫
              (X.c.map ▷ A.M) := by monoidal
        _ = (ρ_ ((A.M ⊗ A.Md) ⊗ X.DF.obj)).inv ≫ (X.c.map ▷ 𝟙_ C) ≫
              ((X.DF.obj ⊗ (A.M ⊗ A.Md)) ◁ G.v) := by rw [MonoidalCategory.whisker_exchange]
        _ = _ := by rw [MonoidalCategory.rightUnitor_inv_naturality_assoc]
    unfold transportRaw seedAct
    rw [reassoc_of% ex]
    congr 1
    monoidal
  have R : ((A.M ⊗ A.Md) ◁ ((ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v) ≫ X.chiL)) ≫ wireOn X.P =
      A.seedAct G.v ⊗ₘ G.gauge := by
    rw [sd]
    unfold wireOn seedAct
    rw [MonoidalCategory.tensorHom_def']
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.comp_whiskerRight]
    congr 1
    monoidal
  calc X.c.map ≫ (X.DF.obj ◁ A.seedAct G.v) ≫ X.chiL
      = ((A.M ⊗ A.Md) ◁ ((ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v))) ≫ transportRaw X.c A.wireAct ≫
          X.chiL := by rw [← reassoc_of% L]
    _ = _ := by
        rw [lin, ← R]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **`χ` on the corner from the corner of the host passage** (Lemma 15.16 Steps 3–4): if `ιp : Mp → M`
lies in `M p` and the inverse host passage `c^*` keeps the curries `x ⊗ ⟨v|` of `Mp`, acting on them as
`c_p : D ⊗ Mp → Mp ⊗ D`, then `χ (1_D ⊗ ιp) = c_p (ιp ⊗ u)`. -/
theorem chiL_corner (G : X.SeedData) {Mp : C} (ιp : Mp ⟶ A.M)
    (hιr : ιp ≫ unitRight G.p A.M = ιp) (cS : X.DF.obj ⊗ Mp ⟶ Mp ⊗ X.DF.obj)
    (hkeep : (X.DF.obj ◁ A.seedCurry G.v ιp) ≫ d.adjoint X.c.map =
      cS ≫ (A.seedCurry G.v ιp ▷ X.DF.obj)) :
    (X.DF.obj ◁ ιp) ≫ X.chiL = cS ≫ (ιp ⊗ₘ G.gauge) := by
  have hι : A.seedCurry G.v ιp ≫ A.seedAct G.v = ιp := by
    rw [seedCurry_seedAct hs, G.v_norm, hιr]
  have hc : (X.DF.obj ◁ A.seedAct G.v) ≫ X.chiL = d.adjoint X.c.map ≫ (A.seedAct G.v ⊗ₘ G.gauge) := by
    rw [← chiL_seedAct G, ← Category.assoc (d.adjoint X.c.map), X.c.unitary_right, Category.id_comp]
  calc (X.DF.obj ◁ ιp) ≫ X.chiL
      = (X.DF.obj ◁ A.seedCurry G.v ιp) ≫ (X.DF.obj ◁ A.seedAct G.v) ≫ X.chiL := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hι]
    _ = cS ≫ (A.seedCurry G.v ιp ▷ X.DF.obj) ≫ (A.seedAct G.v ⊗ₘ G.gauge) := by
        rw [hc, ← Category.assoc, hkeep, Category.assoc]
    _ = cS ≫ (ιp ⊗ₘ G.gauge) := by
        rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, hι,
          Category.id_comp]

/-- **`b` restricts on the corner algebra to the twist of the corner passage** (in the proof of Lemma 15.16), with
the corner identity of `χ` supplied by the corner of the host passage (`chiL_corner`). -/
theorem b_restrict_of_keep (Rd : X.RightActionData) (G : X.SeedData) {Aobj Mp : C}
    (iA : Aobj ⟶ Rd.N.obj) (ιp : Mp ⟶ A.M) (hιp : ιp ≫ d.adjoint ιp = 𝟙 Mp)
    (hιr : ιp ≫ unitRight G.p A.M = ιp) (rS : Mp ⊗ Aobj ⟶ Mp)
    (hrS : (ιp ▷ Aobj) ≫ (A.M ◁ iA) ≫ Rd.r = rS ≫ ιp)
    (cS : X.DF.obj ⊗ Mp ⟶ Mp ⊗ X.DF.obj)
    (hkeep : (X.DF.obj ◁ A.seedCurry G.v ιp) ≫ d.adjoint X.c.map =
      cS ≫ (A.seedCurry G.v ιp ▷ X.DF.obj))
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
  b_restrict_of_corner Rd G iA ιp hιp rS hrS cS (chiL_corner G ιp hιr cS hkeep) hcS bD hsqS hinj hsupp
    hrange hAl hAr pP

end EndAlgebra.FrobeniusProbe

namespace HostCorner

variable {A : EndAlgebra d} (H : HostCorner A)

/-- **The S-host keeps a family of curries** when the inverse of the passage of `Z` through `D'` keeps
their images in `Z`: if `(k ⊗ j s) c^* = c_p (j s ⊗ k)`, then `(1_D ⊗ j) c_E^* = c_p (j ⊗ 1_D)`. -/
theorem host_keep {Mp : C} (j : Mp ⟶ A.M ⊗ A.Md) (cS : H.DF.obj ⊗ Mp ⟶ Mp ⊗ H.DF.obj)
    (h : (H.k ⊗ₘ (j ≫ H.s)) ≫ d.adjoint H.c.map = cS ≫ ((j ≫ H.s) ⊗ₘ H.k)) :
    (H.DF.obj ◁ j) ≫ d.adjoint H.host.map = cS ≫ (j ▷ H.DF.obj) := by
  have hm : d.adjoint H.host.map = (H.k ▷ (A.M ⊗ A.Md)) ≫ (H.D' ◁ H.s) ≫ d.adjoint H.c.map ≫
      (H.Z.obj ◁ d.adjoint H.k) ≫ (d.adjoint H.s ▷ H.DF.obj) := by
    change d.adjoint H.corner.map = _
    rw [PassageCorner.adjoint_map, PassageCorner.adjoint_c0]
    simp only [Category.assoc]
    rfl
  rw [hm, MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.tensorHom_def_assoc, reassoc_of% h, ← MonoidalCategory.tensorHom_def',
    MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, H.sr, Category.comp_id, H.kiso,
    MonoidalCategory.tensorHom_id]

end HostCorner

namespace ShoreHost

variable {A : EndAlgebra d} (H : ShoreHost A)

/-- **The S-host of the host data keeps a family of curries** (Lemma 15.16 Steps 2–3): if the inverse of the
passage `c = F(c^S)` keeps the images `j s` of the curries in `Z` together with the splitting `k` of
`p calA`, acting there as `c_p`, then the S-host keeps the curries, acting as `c_p`. -/
theorem host_keep {Mp : C} (j : Mp ⟶ A.M ⊗ A.Md) (cS : H.E ⊗ Mp ⟶ Mp ⊗ H.E)
    (h : (H.k ⊗ₘ (j ≫ H.s)) ≫ d.adjoint H.c.map = cS ≫ ((j ≫ H.s) ⊗ₘ H.k)) :
    (H.corner.DF.obj ◁ j) ≫ d.adjoint H.corner.host.map = cS ≫ (j ▷ H.corner.DF.obj) :=
  H.corner.host_keep j cS h

end ShoreHost

end SymPlGH.Evaluation.Odd.Chains
