module

public import SymPlGH.Evaluation.Odd.Chains.HostMixed
public import SymPlGH.Evaluation.Odd.Chains.HostCablePad

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cable of the chain of a shore on the host version of the corner of the other probe (Section 15)

See Lemma 15.16 (the S-host `c^S = (I ⊗ S)(R_L ⊗ I)`), (c), (f) (`eP = Pe = e calA`).

* `unitLeft_tensor_of_commutes`, `corner_keep_two`, `corner_keep_one`: a map between tensor products of objects on
  which a central idempotent `e` acts equally on both sides keeps the corners cut by `e`;
* `mixed_cable_corner`: the corner algebra of a cable read on the gauge and on a chart whose host square is
  `(k ⊗ 1) g' (1 ⊗ k^*)`;
* `ShoreHost.host_mixed_corner`: the mixed host square of `ShoreHost.host_mixed` for the adjoint of the corner
  passage of the S-host;
* `ShorePackages.mixed_host_cable`, `BimCat.shoreDataT_mixed_host_cable`: the cable of the chain and its mate
  through `W Wᵛ` on the seed gauge and on a chart of any object carried into `W Wᵛ`;
* `ShorePackages.mixed_corner`, `BimCat.shoreDataT_mixed_corner`: **read on the corner `e calA` of the probe, that
  cable is the cut `(j_Z ⊗ 1) g' (1 ⊗ j_Z^*)` of the mixed host square**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **On a tensor product whose left factor sees `e` equally on both sides, `e` acts on each factor.** -/
theorem unitLeft_tensor_of_commutes {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) {X : C} (hX : UnitCommutes e X) (Y : C) :
    (unitLeft e X ⊗ₘ unitLeft e Y) = unitLeft e (X ⊗ Y) := by
  rw [MonoidalCategory.tensorHom_def, unitLeft_whiskerRight, ← MoritaWire.unitRight_whisker,
    ← unitLeft_eq_unitRight hX, unitLeft_whiskerRight, unitLeft_idem' he]

/-- **A map of tensor products keeps the corners cut by `e`** on both factors. -/
theorem corner_keep_two {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) {X Y A B : C} (hX : UnitCommutes e X)
    (hY : UnitCommutes e Y) (jX : A ⟶ X) (jY : B ⟶ Y) (rX : d.adjoint jX ≫ jX = unitLeft e X)
    (rY : d.adjoint jY ≫ jY = unitLeft e Y) (iX : jX ≫ d.adjoint jX = 𝟙 A) (iY : jY ≫ d.adjoint jY = 𝟙 B)
    (t : X ⊗ Y ⟶ Y ⊗ X) :
    (jX ⊗ₘ jY) ≫ t ≫ ((d.adjoint jY ≫ jY) ⊗ₘ (d.adjoint jX ≫ jX)) = (jX ⊗ₘ jY) ≫ t := by
  have hjX : jX ≫ unitLeft e X = jX := by rw [← rX, ← Category.assoc, iX, Category.id_comp]
  have hjY : jY ≫ unitLeft e Y = jY := by rw [← rY, ← Category.assoc, iY, Category.id_comp]
  rw [rX, rY, unitLeft_tensor_of_commutes he hY, ← unitLeft_natural, ← unitLeft_tensor_of_commutes he hX,
    ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hjX, hjY]

/-- **A map of tensor products keeps the corner cut by `e` on the second factor**, when `e` acts equally on both
sides of the first. -/
theorem corner_keep_one {e : 𝟙_ C ⟶ 𝟙_ C} {X Y B : C} (hX : UnitCommutes e X)
    (jY : B ⟶ Y) (rY : d.adjoint jY ≫ jY = unitLeft e Y) (iY : jY ≫ d.adjoint jY = 𝟙 B) (t : X ⊗ Y ⟶ Y ⊗ X) :
    (X ◁ jY) ≫ t ≫ ((d.adjoint jY ≫ jY) ▷ X) = (X ◁ jY) ≫ t := by
  have hjY : jY ≫ unitLeft e Y = jY := by rw [← rY, ← Category.assoc, iY, Category.id_comp]
  rw [rY, unitLeft_whiskerRight, ← unitLeft_natural, ← unitLeft_whiskerRight, unitLeft_eq_unitRight hX,
    MoritaWire.unitRight_whisker, ← MonoidalCategory.whiskerLeft_comp_assoc, hjY]

/-- **The corner algebra of a cable on a mixed host chart**: if `inc = (j_Z k^* e) u` and
`(u ⊗ a) Cw = (k ⊗ 1) g' (1 ⊗ k^*) (a ⊗ u)`, and `g'` keeps the corner `e Z` on `j_Z ⊗ 1`, then on `inc ⊗ a` the map
`Cw` is `(j_Z ⊗ 1) g' (1 ⊗ j_Z^*)` followed by `a ⊗ inc`. -/
theorem mixed_cable_corner {D Z A Pp Y B : C} {e p : 𝟙_ C ⟶ 𝟙_ C} (k : D ⟶ Z) (jZ : A ⟶ Z) (u : D ⟶ Pp)
    (a : B ⟶ Y) (inc : A ⟶ Pp) (Cw : Pp ⊗ Y ⟶ Y ⊗ Pp) (g' : Z ⊗ B ⟶ B ⊗ Z)
    (hkr : d.adjoint k ≫ k = unitLeft p Z) (hpe : p ≫ e = e) (he : e ≫ e = e)
    (hjZ : d.adjoint jZ ≫ jZ = unitLeft e Z) (hjiso : jZ ≫ d.adjoint jZ = 𝟙 A)
    (hinc : inc = (jZ ≫ d.adjoint k ≫ unitLeft e D) ≫ u)
    (hc : (u ⊗ₘ a) ≫ Cw = ((k ▷ B) ≫ g' ≫ (B ◁ d.adjoint k)) ≫ (a ⊗ₘ u))
    (hge : (jZ ▷ B) ≫ g' ≫ (B ◁ unitLeft e Z) = (jZ ▷ B) ≫ g') :
    (inc ⊗ₘ a) ≫ Cw = ((jZ ▷ B) ≫ g' ≫ (B ◁ d.adjoint jZ)) ≫ (a ⊗ₘ inc) := by
  have hjz : jZ ≫ unitLeft e Z = jZ := by rw [← hjZ, ← Category.assoc, hjiso, Category.id_comp]
  have h1 : (jZ ≫ d.adjoint k ≫ unitLeft e D) ≫ k = jZ := by
    rw [Category.assoc, Category.assoc, unitLeft_natural, ← Category.assoc (d.adjoint k), hkr, unitLeft_comp, hpe,
      hjz]
  have h2 : d.adjoint jZ ≫ jZ ≫ d.adjoint k ≫ unitLeft e D = unitLeft e Z ≫ d.adjoint k := by
    rw [← Category.assoc, hjZ, ← Category.assoc, unitLeft_natural, Category.assoc, unitLeft_idem' he,
      ← unitLeft_natural]
  calc (inc ⊗ₘ a) ≫ Cw = ((jZ ≫ d.adjoint k ≫ unitLeft e D) ▷ B) ≫ ((u ⊗ₘ a) ≫ Cw) := by
        rw [hinc, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
          MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
    _ = (jZ ▷ B) ≫ g' ≫ (B ◁ d.adjoint k) ≫ (a ⊗ₘ u) := by
        rw [hc]
        simp only [Category.assoc]
        rw [← MonoidalCategory.comp_whiskerRight_assoc, h1]
    _ = (jZ ▷ B) ≫ g' ≫ (B ◁ unitLeft e Z) ≫ (B ◁ d.adjoint k) ≫ (a ⊗ₘ u) := by
        rw [reassoc_of% hge]
    _ = _ := by
        rw [hinc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h2]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
          ← MonoidalCategory.id_tensorHom]
        simp only [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

/-- **An isometric inclusion of the corner cut by `e` is fixed by every coarser position on both sides.** -/
theorem corner_fix {e p : 𝟙_ C ⟶ 𝟙_ C} (hpe : p ≫ e = e) {E X : C} (j : E ⟶ X) (hj : j ≫ d.adjoint j = 𝟙 E)
    (hr : d.adjoint j ≫ j = unitLeft e X) (hX : UnitCommutes e X) :
    j ≫ unitLeft p X = j ∧ j ≫ unitRight p X = j := by
  have hje : j ≫ unitLeft e X = j := by rw [← hr, ← Category.assoc, hj, Category.id_comp]
  have hep : e ≫ p = e := by rw [ChainData.unit_scalar_comm, hpe]
  have hRc : unitRight e X ≫ unitRight p X = unitRight (e ≫ p) X := by
    unfold unitRight
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  refine ⟨?_, ?_⟩
  · calc j ≫ unitLeft p X = (j ≫ unitLeft e X) ≫ unitLeft p X := by rw [hje]
      _ = j := by rw [Category.assoc, unitLeft_comp, hep, hje]
  · calc j ≫ unitRight p X = (j ≫ unitLeft e X) ≫ unitRight p X := by rw [hje]
      _ = j := by rw [Category.assoc, unitLeft_eq_unitRight hX, hRc, hep, ← unitLeft_eq_unitRight hX, hje]

/-- **The corner cut by `e` sees every coarser position as the identity on both sides.** -/
theorem corner_units {e p : 𝟙_ C ⟶ 𝟙_ C} (hpe : p ≫ e = e) {E X : C} (j : E ⟶ X) (hj : j ≫ d.adjoint j = 𝟙 E)
    (hr : d.adjoint j ≫ j = unitLeft e X) (hX : UnitCommutes e X) :
    unitLeft p E = 𝟙 E ∧ unitRight p E = 𝟙 E := by
  obtain ⟨h1, h2⟩ := corner_fix (d := d) hpe j hj hr hX
  constructor
  · calc unitLeft p E = unitLeft p E ≫ j ≫ d.adjoint j := by rw [hj, Category.comp_id]
      _ = 𝟙 E := by rw [← Category.assoc, unitLeft_natural, h1, hj]
  · calc unitRight p E = unitRight p E ≫ j ≫ d.adjoint j := by rw [hj, Category.comp_id]
      _ = 𝟙 E := by rw [← Category.assoc, unitRight_natural, h2, hj]

/-- Moving the last factor of a scaled composite out of the scalar. -/
theorem smul_comp_tail {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : C} (c : ℂ) (a : X₀ ⟶ X₁) (b₁ : X₁ ⟶ X₂) (b₂ : X₂ ⟶ X₃)
    (b₃ : X₃ ⟶ X₄) (s : X₄ ⟶ X₅) (t : X₅ ⟶ X₆) :
    (c • (a ≫ b₁ ≫ b₂ ≫ b₃ ≫ s)) ≫ t = (c • (a ≫ b₁ ≫ b₂ ≫ b₃)) ≫ s ≫ t := by
  rw [Linear.smul_comp, Linear.smul_comp]
  simp only [Category.assoc]

/-- A square of whiskered maps survives a scalar on the whiskered map. -/
theorem smul_square {X A B : C} (c : ℂ) (t : B ⟶ A) (S : X ⊗ A ⟶ A ⊗ X) (g' : X ⊗ B ⟶ B ⊗ X)
    (h : (X ◁ t) ≫ S = g' ≫ (t ▷ X)) : (X ◁ (c • t)) ≫ S = g' ≫ ((c • t) ▷ X) := by
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, h]

namespace ShoreHost

variable {A : EndAlgebra d} (H : ShoreHost A)

variable {A' : C} (R : Passage d H.cA.obj H.cA.obj) (S : Passage d H.cA.obj A')
  (φ : H.cA.obj ⊗ A' ≅ H.Z.obj) (hφ : d.adjoint φ.hom = φ.inv)
  (hc : H.c = Passage.reverse (conjPassage φ hφ (hostPassage R S))) (uD : 𝟙_ C ⟶ H.cA.obj)
  (hR : (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uD) ≫ R.map = (λ_ H.cA.obj).inv ≫ (uD ▷ H.cA.obj))

include hc hR in
/-- **The mixed host square for the corner passage** of the S-host (`ShoreHost.host_mixed`). -/
theorem host_mixed_corner {B : C} (jB : B ⟶ A.M ⊗ A.Md) (θ : B ⟶ A')
    (hj : jB ≫ H.s = θ ≫ (λ_ A').inv ≫ (uD ▷ A') ≫ φ.hom) (g' : H.cA.obj ⊗ B ⟶ B ⊗ H.cA.obj)
    (hθ : (H.cA.obj ◁ θ) ≫ S.map = g' ≫ (θ ▷ H.cA.obj)) :
    (H.E ◁ jB) ≫ d.adjoint H.corner.host.map = ((H.k ▷ B) ≫ g' ≫ (B ◁ d.adjoint H.k)) ≫ (jB ▷ H.E) := by
  show (H.E ◁ jB) ≫ d.adjoint ((H.s ▷ H.E) ≫ ((H.Z.obj ◁ H.k) ≫ H.c.map ≫ (H.cA.obj ◁ d.adjoint H.s)) ≫
    (d.adjoint H.k ▷ (A.M ⊗ A.Md))) = _
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_adjoint, d.adjoint_adjoint]
  simp only [Category.assoc]
  exact (H.host_mixed R S φ hφ hc uD hR jB θ hj g' hθ).trans (by simp only [Category.assoc])

end ShoreHost

end Generic

namespace BimCat.ShorePackages

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp) (Q : ShoreSquares S)

/-- **The cable of the chain of a shore and its mate through `W Wᵛ` on the seed gauge and on a chart `jB` of any
object carried into `W Wᵛ`** (Section 15): for `(1 ⊗ jB) c_p^* = gB (jB ⊗ 1)`, the cable is `gB (jB ⊗ u)`. -/
theorem mixed_host_cable {B : BimCat F} (jB : B ⟶ (S.toShoreData Q).A.M ⊗ (S.toShoreData Q).A.Md)
    (gB : (S.toShoreData Q).X.DF.obj ⊗ B ⟶ B ⊗ (S.toShoreData Q).X.DF.obj)
    (h1 : ((S.toShoreData Q).X.DF.obj ◁ jB) ≫ adj (S.toShoreData Q).X.c.map =
      gB ≫ (jB ▷ (S.toShoreData Q).X.DF.obj)) :
    ((S.toShoreData Q).G.gauge ⊗ₘ (jB ≫ (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)))) ≫
        ((S.toShoreData Q).chainPassage.cable (S.toShoreData Q).matePassage).map =
      gB ≫ ((jB ≫ (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar))) ⊗ₘ (S.toShoreData Q).G.gauge) :=
  EndAlgebra.FrobeniusProbe.SeedData.gauge_host_cable_of (S.toShoreData Q).G (cutEnd_snakeDual S.hc)
    (S.toShoreData Q).chainPassage.map (S.toShoreData Q).matePassage.map (S.chain_pad Q) (S.mate_pad Q) jB gB h1

/-- **The cable of the chain of a shore and its mate through `W Wᵛ`, read on the corner `e calA` of its probe and on
a chart `jB` of another corner with the mixed host square `(k ⊗ 1) g' (1 ⊗ k^*)`, is the cut
`(j_Z ⊗ 1) g' (1 ⊗ j_Z^*)`** (Lemma 15.16). -/
theorem mixed_corner {B : BimCat F} (jB : B ⟶ S.A.M ⊗ S.A.Md) (g' : S.H.cA.obj ⊗ B ⟶ B ⊗ S.H.cA.obj)
    (h1 : ((S.toShoreData Q).X.DF.obj ◁ jB) ≫ adj (S.toShoreData Q).X.c.map =
      ((S.H.k ▷ B) ≫ g' ≫ (B ◁ adj S.H.k)) ≫ (jB ▷ (S.toShoreData Q).X.DF.obj))
    {e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} (SD : CentralSplit S.probe.DF)
    (SP : CentralSplit (S.probe.toFrobeniusP' (cutEnd_evNorm S.htr S.hca S.hc))) (SZ : CentralSplit S.H.cA)
    (rD : adj SD.j ≫ SD.j = unitLeft e S.probe.DF.obj) (rP : adj SP.j ≫ SP.j = unitLeft e S.probe.P)
    (rZ : adj SZ.j ≫ SZ.j = unitLeft e S.H.cA.obj) (hpe : S.H.p ≫ e = e) (he : e ≫ e = e)
    (hge : (SZ.j ▷ B) ≫ g' ≫ (B ◁ unitLeft e S.H.cA.obj) = (SZ.j ▷ B) ≫ g') :
    (probeFineIncl (cutEnd_evNorm S.htr S.hca S.hc) S.seedData SD SP SZ (k := S.H.k) ⊗ₘ
        (jB ≫ (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)))) ≫
        ((S.toShoreData Q).chainPassage.cable (S.toShoreData Q).matePassage).map =
      ((SZ.j ▷ B) ≫ g' ≫ (B ◁ adj SZ.j)) ≫
        ((jB ≫ (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar))) ⊗ₘ
          probeFineIncl (cutEnd_evNorm S.htr S.hca S.hc) S.seedData SD SP SZ (k := S.H.k)) :=
  mixed_cable_corner (d := bimMonoidalDagger (F := F)) S.H.k SZ.j (S.toShoreData Q).G.gauge
    (jB ≫ (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar))) _ _ g' S.H.krange hpe he rZ SZ.iso
    (S.probeFineIncl_gauge Q SD SP SZ rD rP) (S.mixed_host_cable Q jB _ h1) hge

end BimCat.ShorePackages

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {W W' : BimCat F} {seed : 𝟙_ (BimCat F) ⟶ W} {seed' : 𝟙_ (BimCat F) ⟶ W'}
  {dim : DimData (bimMonoidalDagger (F := F))}
  {hL hR : ℕ} {zL : Fin hL → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {zR : Fin hR → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  {xL : K} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}
  (SR : ShorePackages xL hxL W' iL sL cR seed' dim zR zL) (QR : ShoreSquares SR)
  (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) (hseed : seed' ≫ u = seed)
  (hs : seed ≫ bimMonoidalDagger.adjoint seed = 𝟙 (𝟙_ (BimCat F)))

/-- **The cable of the chain of the mirror shore and its mate through `W Wᵛ`, read on `W` along `u`, on the seed
gauge and on a chart of any object** (Lemma 15.16). -/
theorem shoreDataT_mixed_host_cable {B : BimCat F}
    (jB : B ⟶ (shoreDataT SR QR u hu hu' hseed hs).A.M ⊗ (shoreDataT SR QR u hu hu' hseed hs).A.Md)
    (gB : (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ⊗ B ⟶ B ⊗ (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj)
    (h1 : ((shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ◁ jB) ≫ adj (shoreDataT SR QR u hu hu' hseed hs).X.c.map =
      gB ≫ (jB ▷ (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj)) :
    ((shoreDataT SR QR u hu hu' hseed hs).G.gauge ⊗ₘ
        (jB ≫ ((cutι xL hxL W' iL sL ≫ u) ⊗ₘ conjHom (cutι xL hxL W' iL sL ≫ u)))) ≫
        ((shoreDataT SR QR u hu hu' hseed hs).chainPassage.cable (shoreDataT SR QR u hu hu' hseed hs).matePassage).map =
      gB ≫ ((jB ≫ ((cutι xL hxL W' iL sL ≫ u) ⊗ₘ conjHom (cutι xL hxL W' iL sL ≫ u))) ⊗ₘ
        (shoreDataT SR QR u hu hu' hseed hs).G.gauge) :=
  EndAlgebra.FrobeniusProbe.SeedData.gauge_host_cable_of (shoreDataT SR QR u hu hu' hseed hs).G
    (cutEnd_snakeDual SR.hc) (shoreDataT SR QR u hu hu' hseed hs).chainPassage.map
    (shoreDataT SR QR u hu hu' hseed hs).matePassage.map (shoreDataT_whiskerLeft_chain SR QR u hu hu' hseed hs)
    (shoreDataT_mate_pad SR QR u hu hu' hseed hs) jB gB h1

/-- **The cable of the chain of the mirror shore and its mate through `W Wᵛ`, read on `W` along `u`, on the corner
`e calD` of its probe and on a chart `jB` of another corner with the mixed host square, is the cut of that square**
(Lemma 15.16). -/
theorem shoreDataT_mixed_corner {B : BimCat F} (jB : B ⟶ SR.A.M ⊗ SR.A.Md)
    (g' : SR.H.cA.obj ⊗ B ⟶ B ⊗ SR.H.cA.obj)
    (h1 : ((shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ◁ jB) ≫ adj (shoreDataT SR QR u hu hu' hseed hs).X.c.map =
      ((SR.H.k ▷ B) ≫ g' ≫ (B ◁ adj SR.H.k)) ≫ (jB ▷ (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj))
    {e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} (SD : CentralSplit SR.probe.DF)
    (SP : CentralSplit (SR.probe.toFrobeniusP' (cutEnd_evNorm SR.htr SR.hca SR.hc))) (SZ : CentralSplit SR.H.cA)
    (rD : adj SD.j ≫ SD.j = unitLeft e SR.probe.DF.obj) (rP : adj SP.j ≫ SP.j = unitLeft e SR.probe.P)
    (rZ : adj SZ.j ≫ SZ.j = unitLeft e SR.H.cA.obj) (hpe : SR.H.p ≫ e = e) (he : e ≫ e = e)
    (hge : (SZ.j ▷ B) ≫ g' ≫ (B ◁ unitLeft e SR.H.cA.obj) = (SZ.j ▷ B) ≫ g') :
    (probeFineIncl (cutEnd_evNorm SR.htr SR.hca SR.hc) SR.seedData SD SP SZ (k := SR.H.k) ⊗ₘ
        (jB ≫ ((cutι xL hxL W' iL sL ≫ u) ⊗ₘ conjHom (cutι xL hxL W' iL sL ≫ u)))) ≫
        ((shoreDataT SR QR u hu hu' hseed hs).chainPassage.cable (shoreDataT SR QR u hu hu' hseed hs).matePassage).map =
      ((SZ.j ▷ B) ≫ g' ≫ (B ◁ adj SZ.j)) ≫
        ((jB ≫ ((cutι xL hxL W' iL sL ≫ u) ⊗ₘ conjHom (cutι xL hxL W' iL sL ≫ u))) ⊗ₘ
          probeFineIncl (cutEnd_evNorm SR.htr SR.hca SR.hc) SR.seedData SD SP SZ (k := SR.H.k)) :=
  mixed_cable_corner (d := bimMonoidalDagger (F := F)) SR.H.k SZ.j (shoreDataT SR QR u hu hu' hseed hs).G.gauge
    (jB ≫ ((cutι xL hxL W' iL sL ≫ u) ⊗ₘ conjHom (cutι xL hxL W' iL sL ≫ u))) _ _ g' SR.H.krange hpe he rZ SZ.iso
    (shoreDataT_probeFineIncl_gauge SR QR u hu hu' hseed hs SD SP SZ rD rP)
    (shoreDataT_mixed_host_cable SR QR u hu hu' hseed hs jB _ h1) hge

end BimCat

end SymPlGH.Evaluation.Odd.Chains
