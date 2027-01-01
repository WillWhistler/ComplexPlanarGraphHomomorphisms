module

public import SymPlGH.Evaluation.Odd.Fine.SHostPairCable
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCorner
public import SymPlGH.Evaluation.Odd.Chains.PairChainPasses
public import SymPlGH.Evaluation.Odd.Chains.DescentChainNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# Corner values of passages of squares as openings of carrier maps (Lemma 15.16, on matching corners)

Lemma 15.16 (on matching corners the neutral crossing through a fine probe is the native
one), Lemma 15.16 (the construction of the lift: `P_B` acts on the two letters of the probe through
the free presentation of
the cut).

For carriers `P`, `Pc` at a passing component, isometries `ψ : A → F(P)`, `ψc : Ac → F(Pc)` whose ranges are the
action of a central idempotent `z` commuting with `F(P)`, a carrier map `Q` of `P ⊗ P` and a passage `g` of `P`
through `Pc`:

* `Alpha.tensorLeftMap_two`: the passage of `A (A 𝟙)` factor after factor is the cable over `A A`;
* `pairCut_comp_tensor`: the cut of a carrier map of the pair is intertwined by `ψ ⊗ ψ` with its opening;
* `cornerPairMat`: the matrix `(1 ⊗ Q) c_g (Q ⊗ 1)` of the cable of `g` over the pair cut by `Q` on both sides;
* `cornerPow_carrier`: **if `ν` is intertwined by `ψ ⊗ ψc` with the opening of `g`, the passage of the square,
  factor after factor, cut by the corner of `Q` on both sides, is carried by the cut maps of the square and of the
  passed letter to the opening of `cornerPairMat g Q`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The passage of `A (A 𝟙)` factor after factor is the cable over `A A`**, through the right unitor
(`cornerPassPow f 2` unfolded). -/
theorem tensorLeftMap_two {A B : C} (f : A ⊗ B ⟶ B ⊗ A) :
    tensorLeftMap f (tensorLeftMap f ((λ_ B).hom ≫ (ρ_ B).inv)) =
      ((A ◁ (ρ_ A).hom) ▷ B) ≫ Chains.passCable f f ≫ (B ◁ (A ◁ (ρ_ A).inv)) := by
  have hr : f ▷ 𝟙_ C = (ρ_ (A ⊗ B)).hom ≫ f ≫ (ρ_ (B ⊗ A)).inv := by
    rw [← Category.assoc, ← MonoidalCategory.rightUnitor_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  unfold tensorLeftMap
  rw [hr]
  unfold Chains.passCable
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hx : f ▷ (A ⊗ 𝟙_ C) ≫ (B ⊗ A) ◁ (ρ_ A).hom = (A ⊗ B) ◁ (ρ_ A).hom ≫ f ▷ A :=
    (MonoidalCategory.whisker_exchange _ _).symm
  calc _ = (α_ A (A ⊗ 𝟙_ C) B).hom ≫ A ◁ (α_ A (𝟙_ C) B).hom ≫ A ◁ A ◁ (λ_ B).hom ≫ A ◁ A ◁ (ρ_ B).inv ≫
        A ◁ (α_ A B (𝟙_ C)).inv ≫ A ◁ (ρ_ (A ⊗ B)).hom ≫ A ◁ f ≫ A ◁ (ρ_ (B ⊗ A)).inv ≫
        A ◁ (α_ B A (𝟙_ C)).hom ≫ (α_ A B (A ⊗ 𝟙_ C)).inv ≫
        (f ▷ (A ⊗ 𝟙_ C) ≫ (B ⊗ A) ◁ (ρ_ A).hom) ≫ (B ⊗ A) ◁ (ρ_ A).inv ≫ (α_ B A (A ⊗ 𝟙_ C)).hom := by
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc]
    _ = _ := by
        rw [hx]
        monoidal

/-- **The passage of `A 𝟙` factor after factor**, through the right unitor (`cornerPassPow f 1` unfolded). -/
theorem tensorLeftMap_one {A B : C} (f : A ⊗ B ⟶ B ⊗ A) :
    tensorLeftMap f ((λ_ B).hom ≫ (ρ_ B).inv) = ((ρ_ A).hom ▷ B) ≫ f ≫ (B ◁ (ρ_ A).inv) := by
  have hr : f ▷ 𝟙_ C = (ρ_ (A ⊗ B)).hom ≫ f ≫ (ρ_ (B ⊗ A)).inv := by
    rw [← Category.assoc, ← MonoidalCategory.rightUnitor_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  unfold tensorLeftMap
  rw [hr]
  monoidal

/-- **Assembly of a cut cable**: a passage of a square read through a cut map `sq` on both sides, cut by an
endomorphism `π` that `sq` carries to `cQ`, with the comparisons natural for `cQ`. -/
theorem cut_cable_assemble {A Ac F Fc H₁ H₂ : C} (sq : A ⟶ F) (ψc : Ac ⟶ Fc) (π : A ⟶ A)
    (L : A ⊗ Ac ⟶ Ac ⊗ A) (Φ₁ : Fc ⊗ F ⟶ H₁) (Φ₂ : F ⊗ Fc ⟶ H₂) (cQ : F ⟶ F) (cQ₁ : H₁ ⟶ H₁)
    (cQ₂ : H₂ ⟶ H₂) (cC : H₂ ⟶ H₁)
    (hsq : π ≫ sq = sq ≫ cQ) (hL : L ≫ (ψc ⊗ₘ sq) ≫ Φ₁ = (sq ⊗ₘ ψc) ≫ Φ₂ ≫ cC)
    (h₁ : (Fc ◁ cQ) ≫ Φ₁ = Φ₁ ≫ cQ₁) (h₂ : (cQ ▷ Fc) ≫ Φ₂ = Φ₂ ≫ cQ₂) :
    ((π ▷ Ac) ≫ L ≫ (Ac ◁ π)) ≫ (ψc ⊗ₘ sq) ≫ Φ₁ = (sq ⊗ₘ ψc) ≫ Φ₂ ≫ cQ₂ ≫ cC ≫ cQ₁ := by
  have eR : (Ac ◁ π) ≫ (ψc ⊗ₘ sq) ≫ Φ₁ = (ψc ⊗ₘ sq) ≫ Φ₁ ≫ cQ₁ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, hsq, ← Category.comp_id ψc,
      ← tensorHom_comp_tensorHom_assoc, id_tensorHom, h₁, Category.comp_id]
  have eL : (π ▷ Ac) ≫ (sq ⊗ₘ ψc) ≫ Φ₂ = (sq ⊗ₘ ψc) ≫ Φ₂ ≫ cQ₂ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, hsq, ← Category.comp_id ψc,
      ← tensorHom_comp_tensorHom_assoc, tensorHom_id, h₂, Category.comp_id]
  simp only [Category.assoc]
  rw [eR, reassoc_of% hL, reassoc_of% eL]

section Dagger

open Chains

variable {d : MonoidalDagger C}

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom' {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
  exact (MonoidalCategory.tensorHom_def' _ _).symm

/-- **The corner read into the cut probe and carried by the cut map is the corner inclusion**:
`(j k^* e) k = j` when `k` has range `p`, `j` has range `e`, and `e ≤ p`. -/
theorem corner_cut_comp {D Z A : C} {e p : 𝟙_ C ⟶ 𝟙_ C} (k : D ⟶ Z) (jZ : A ⟶ Z)
    (hkr : d.adjoint k ≫ k = unitLeft p Z) (hpe : p ≫ e = e)
    (hjZ : d.adjoint jZ ≫ jZ = unitLeft e Z) (hjiso : jZ ≫ d.adjoint jZ = 𝟙 A) :
    (jZ ≫ d.adjoint k ≫ unitLeft e D) ≫ k = jZ := by
  have hjz : jZ ≫ unitLeft e Z = jZ := by rw [← hjZ, ← Category.assoc, hjiso, Category.id_comp]
  rw [Category.assoc, Category.assoc, unitLeft_natural, ← Category.assoc (d.adjoint k), hkr, unitLeft_comp, hpe,
    hjz]

/-- **The corner of a descended map of two letters through the seed gauge** (the construction of the lift in
Lemma 15.16: the part at `p` of the induced projection is `P_B` in the seed gauge): on `a u ⊗ (a u ⊗ 𝟙)` the
descent of `g`, read on
`P (P 𝟙)`, compresses to `g` compressed by `a ⊗ a`. -/
theorem corner_pairPower {A : Chains.EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
    (G : X.SeedData) (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g)
    {E : C} (a : E ⟶ X.DF.obj) :
    ((a ≫ G.gauge) ⊗ₘ ((a ≫ G.gauge) ⊗ₘ 𝟙 (𝟙_ C))) ≫
        ((X.P ◁ (ρ_ X.P).hom) ≫ X.descend₂ (X.letters₂ g) ≫ (X.P ◁ (ρ_ X.P).inv)) ≫
        d.adjoint ((a ≫ G.gauge) ⊗ₘ ((a ≫ G.gauge) ⊗ₘ 𝟙 (𝟙_ C))) =
      (E ◁ (ρ_ E).hom) ≫ (a ⊗ₘ a) ≫ g ≫ (d.adjoint a ⊗ₘ d.adjoint a) ≫ (E ◁ (ρ_ E).inv) := by
  have hu := G.gauge_isometry
  have h2 : g ≫ (G.gauge ⊗ₘ G.gauge) = (G.gauge ⊗ₘ G.gauge) ≫ X.descend₂ (X.letters₂ g) := by
    have e := G.gauge₂_descend₂ he hg
    rwa [Chains.EndAlgebra.FrobeniusProbe.SeedData.gauge₂, ← MonoidalCategory.tensorHom_def'] at e
  have hl' : ((a ≫ G.gauge) ⊗ₘ ((a ≫ G.gauge) ⊗ₘ 𝟙 (𝟙_ C))) ≫ (X.P ◁ (ρ_ X.P).hom) =
      (E ◁ (ρ_ E).hom) ≫ (a ⊗ₘ a) ≫ (G.gauge ⊗ₘ G.gauge) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, MonoidalCategory.tensorHom_id,
      MonoidalCategory.rightUnitor_naturality, Category.assoc]
  have hr' : (X.P ◁ (ρ_ X.P).inv) ≫ d.adjoint ((a ≫ G.gauge) ⊗ₘ ((a ≫ G.gauge) ⊗ₘ 𝟙 (𝟙_ C))) =
      (d.adjoint G.gauge ⊗ₘ d.adjoint G.gauge) ≫ (d.adjoint a ⊗ₘ d.adjoint a) ≫ (E ◁ (ρ_ E).inv) := by
    have e := congrArg d.adjoint hl'
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerLeft,
      d.adjoint_rightUnitor, d.adjoint_rightUnitor, adjoint_tensorHom' G.gauge G.gauge, adjoint_tensorHom' a a] at e
    simpa only [Category.assoc] using e
  simp only [Category.assoc]
  rw [reassoc_of% hl', ← reassoc_of% h2, hr', tensorHom_comp_tensorHom_assoc, hu, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- **The corner value of a passage**: compressing a passage through the corner maps and the gauges, when the
passage carries the composite inclusions to `K`, gives `K`. -/
theorem corner_value {A' Ac Dx Dc Px Pc : C} (lp : A' ⟶ Dx) (pg : Dx ⟶ Px) (a : Ac ⟶ Dc) (u : Dc ⟶ Pc)
    (L : Px ⊗ Pc ⟶ Pc ⊗ Px) (K : A' ⊗ Ac ⟶ Ac ⊗ A')
    (hK : ((lp ≫ pg) ⊗ₘ (a ≫ u)) ≫ L = K ≫ ((a ≫ u) ⊗ₘ (lp ≫ pg)))
    (h₁ : (a ≫ u) ≫ d.adjoint (a ≫ u) = 𝟙 _) (h₂ : (lp ≫ pg) ≫ d.adjoint (lp ≫ pg) = 𝟙 _) :
    (lp ⊗ₘ a) ≫ ((pg ⊗ₘ u) ≫ L ≫ (d.adjoint u ⊗ₘ d.adjoint pg)) ≫ (d.adjoint a ⊗ₘ d.adjoint lp) = K := by
  rw [d.adjoint_comp] at h₁ h₂
  simp only [Category.assoc] at h₁ h₂ ⊢
  rw [tensorHom_comp_tensorHom_assoc, reassoc_of% hK, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
  simp only [Category.assoc, h₁, h₂, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
    Category.comp_id]

/-- `corner_pairPower` for an inclusion `i = a u` and a map `Pr` given as the descended map. -/
theorem corner_pairPower_of {A : Chains.EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
    (G : X.SeedData) (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g)
    {E : C} (a : E ⟶ X.DF.obj) (i : E ⟶ X.P) (hi : i = a ≫ G.gauge) (Pr : X.P ⊗ (X.P ⊗ 𝟙_ C) ⟶ X.P ⊗ (X.P ⊗ 𝟙_ C))
    (hPr : Pr = (X.P ◁ (ρ_ X.P).hom) ≫ X.descend₂ (X.letters₂ g) ≫ (X.P ◁ (ρ_ X.P).inv)) :
    (i ⊗ₘ (i ⊗ₘ 𝟙 (𝟙_ C))) ≫ Pr ≫ d.adjoint (i ⊗ₘ (i ⊗ₘ 𝟙 (𝟙_ C))) =
      (E ◁ (ρ_ E).hom) ≫ (a ⊗ₘ a) ≫ g ≫ (d.adjoint a ⊗ₘ d.adjoint a) ≫ (E ◁ (ρ_ E).inv) := by
  subst hi hPr
  exact corner_pairPower G he hg a

/-- `corner_value` with the composite inclusions named. -/
theorem corner_value_of {A' Ac Dx Dc Px Pc : C} (lp : A' ⟶ Dx) (pg : Dx ⟶ Px) (a : Ac ⟶ Dc) (u : Dc ⟶ Pc)
    (L : Px ⊗ Pc ⟶ Pc ⊗ Px) (K : A' ⊗ Ac ⟶ Ac ⊗ A') (i : A' ⟶ Px) (j : Ac ⟶ Pc) (hi : lp ≫ pg = i)
    (hj : a ≫ u = j) (hK : (i ⊗ₘ j) ≫ L = K ≫ (j ⊗ₘ i)) (h₁ : j ≫ d.adjoint j = 𝟙 _)
    (h₂ : i ≫ d.adjoint i = 𝟙 _) :
    (lp ⊗ₘ a) ≫ ((pg ⊗ₘ u) ≫ L ≫ (d.adjoint u ⊗ₘ d.adjoint pg)) ≫ (d.adjoint a ⊗ₘ d.adjoint lp) = K := by
  subst hi hj
  exact corner_value lp pg a u L K hK h₁ h₂

/-- **The corner of a descended endomorphism of one letter through the seed gauge** (the construction of the lift in
Lemma 15.16, one-letter lifts): on `a u ⊗ 𝟙` the descent of `g`, whiskered by the unit, compresses to `g`
compressed by `a`. -/
theorem corner_descend_one {A : Chains.EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
    (G : X.SeedData) (he : A.EvNorm) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) {E : C} (a : E ⟶ X.DF.obj)
    (i : E ⟶ X.P) (hi : i = a ≫ G.gauge) (Pr : X.P ⊗ 𝟙_ C ⟶ X.P ⊗ 𝟙_ C)
    (hPr : Pr = (𝟙 _ ≫ X.descend g ≫ 𝟙 _) ▷ 𝟙_ C) :
    (i ⊗ₘ 𝟙 (𝟙_ C)) ≫ Pr ≫ d.adjoint (i ⊗ₘ 𝟙 (𝟙_ C)) = (a ≫ g ≫ d.adjoint a) ▷ 𝟙_ C := by
  subst hi hPr
  have hu := G.gauge_isometry
  have hd := Chains.EndAlgebra.FrobeniusProbe.gauge_descend G he hg
  rw [adjoint_tensorHom', d.adjoint_id, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
    ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, d.adjoint_comp]
  congr 1
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  rw [← reassoc_of% hd, reassoc_of% hu]

end Dagger

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The cable of a passage over a pair, cut by a carrier map of the pair on both sides**: `(1 ⊗ Q) c_g (Q ⊗ 1)`. -/
def cornerPairMat (g : Matrix (Y × X) (X × Y) ℂ) (Q : Matrix (X × X) (X × X) ℂ) :
    Matrix (Y × (X × X)) ((X × X) × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ Q) * pairCableMat g * (Q ⊗ₖ (1 : Matrix Y Y ℂ))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r₀ : ℕ} {V : Matrix (Fin k) (Fin r₀) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- The matrix `(1 ⊗ Q) c_g (Q ⊗ 1)` is natural for the codes. -/
theorem cornerPairMat_hom {P : F.Carrier X} {Pc : F.Carrier Y} {g : Matrix (Y × X) (X × Y) ℂ}
    (hg : Carrier.Hom (P.tensor Pc) (Pc.tensor P) g) {Q : Matrix (X × X) (X × X) ℂ}
    (hQ : Carrier.Hom (P.tensor P) (P.tensor P) Q) :
    Carrier.Hom ((P.tensor P).tensor Pc) (Pc.tensor (P.tensor P)) (cornerPairMat g Q) := by
  have h := ((hQ.kron (Carrier.Hom.id Pc)).comp ((((((Carrier.Hom.assoc P P Pc).adjoint.comp
    ((Carrier.Hom.id P).kron hg)).comp (Carrier.Hom.assoc P Pc P)).comp (hg.kron (Carrier.Hom.id P))).comp
    (Carrier.Hom.assoc Pc P P).adjoint))).comp ((Carrier.Hom.id Pc).kron hQ)
  rw [cornerPairMat, pairCableMat]
  simpa only [Matrix.mul_assoc] using h

variable {P : F.Carrier X} (pP : CPass R V P) (pPP : CPass R V (P.tensor P))

/-- **The cut of a carrier map of the pair is intertwined by the cut maps with its opening.** -/
theorem pairCut_comp_tensor {A : BimCat (cornerRefFrobenius hV)} (ψ : A ⟶ FO R hV hp P pP)
    {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
    (iso : ψ ≫ BimCat.adj ψ = 𝟙 A) (range : BimCat.adj ψ ≫ ψ = unitLeft z (FO R hV hp P pP))
    (hz : UnitCommutes z (FO R hV hp P pP)) {Q : Matrix (X × X) (X × X) ℂ}
    (hQ : Carrier.Hom (P.tensor P) (P.tensor P) Q) :
    pairCut R hV hp P pP pPP ψ hQ ≫ (ψ ⊗ₘ ψ) = (ψ ⊗ₘ ψ) ≫ pairMap R hV hp P pP pPP hQ := by
  unfold pairCut
  simp only [Category.assoc]
  exact pairMap_cut R hV hp P pP pPP ψ iso range hz hQ

/-- **The cut of a carrier map of the pair through a composite map**: compressing the cut through `k` by `a ⊗ a`. -/
theorem pairCut_corner {D A : BimCat (cornerRefFrobenius hV)} (k : D ⟶ FO R hV hp P pP) (a : A ⟶ D)
    {Q : Matrix (X × X) (X × X) ℂ} (hQ : Carrier.Hom (P.tensor P) (P.tensor P) Q) {Z : BimCat (cornerRefFrobenius hV)}
    (h : A ⊗ A ⟶ Z) :
    (a ⊗ₘ a) ≫ pairCut R hV hp P pP pPP k hQ ≫ (BimCat.adj a ⊗ₘ BimCat.adj a) ≫ h =
      pairCut R hV hp P pP pPP (a ≫ k) hQ ≫ h := by
  unfold pairCut
  rw [BimCat.adj_comp_bim']
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]

variable {Pc : F.Carrier Y} (pPc : CPass R V Pc) (pPPc : CPass R V (P.tensor Pc))
  (pPcP : CPass R V (Pc.tensor P)) (pPP_c : CPass R V ((P.tensor P).tensor Pc))
  (pc_PP : CPass R V (Pc.tensor (P.tensor P))) (pP_Pc : CPass R V (P.tensor (P.tensor Pc)))
  (pP_cP : CPass R V (P.tensor (Pc.tensor P))) (pPc_P : CPass R V ((P.tensor Pc).tensor P))
  (pcP_P : CPass R V ((Pc.tensor P).tensor P))

include pP_Pc pP_cP pPc_P pcP_P in
/-- **The passage of a square, factor after factor, cut by the corner of a carrier map of the pair, is carried to
the opening of `(1 ⊗ Q) c_g (Q ⊗ 1)`** (Lemma 15.16, on matching corners): if a passage `ν` of the corner `A`
through
`Ac` is carried by `ψ ⊗ ψc` to the opening `Φ F(g) Φ⁻¹` of `g`, then the passage of `A (A 𝟙)` factor after factor,
cut on both sides by `Π = ρ (ψ ⊗ ψ)^* Φ F(Q) Φ⁻¹ (ψ ⊗ ψ) ρ⁻¹`, is carried by the cut map of the square and `ψc` to the
opening of `cornerPairMat g Q`. -/
theorem cornerPow_carrier {A Ac : BimCat (cornerRefFrobenius hV)} (ψ : A ⟶ FO R hV hp P pP)
    (ψc : Ac ⟶ FO R hV hp Pc pPc)
    {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
    (iso : ψ ≫ BimCat.adj ψ = 𝟙 A) (range : BimCat.adj ψ ≫ ψ = unitLeft z (FO R hV hp P pP))
    (hz : UnitCommutes z (FO R hV hp P pP)) {Q : Matrix (X × X) (X × X) ℂ}
    (hQ : Carrier.Hom (P.tensor P) (P.tensor P) Q) {g : Matrix (Y × X) (X × Y) ℂ}
    (hg : Carrier.Hom (P.tensor Pc) (Pc.tensor P) g) (ν : A ⊗ Ac ⟶ Ac ⊗ A)
    (hν : (ψ ⊗ₘ ψc) ≫ tensorOpened R hV hp hg pP pPc pPPc pPc pP pPcP = ν ≫ (ψc ⊗ₘ ψ)) :
    ((((A ◁ (ρ_ A).hom) ≫ pairCut R hV hp P pP pPP ψ hQ ≫ (A ◁ (ρ_ A).inv)) ▷ Ac) ≫
        Detectors.tensorLeftMap ν (Detectors.tensorLeftMap ν ((λ_ Ac).hom ≫ (ρ_ Ac).inv)) ≫
        (Ac ◁ ((A ◁ (ρ_ A).hom) ≫ pairCut R hV hp P pP pPP ψ hQ ≫ (A ◁ (ρ_ A).inv)))) ≫
        (ψc ⊗ₘ ((ψ ⊗ₘ ((ρ_ A).hom ≫ ψ)) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom)) ≫
        (carrierTensorIso R Pc (P.tensor P) hV hp pPc pPP pc_PP).hom =
      (((ψ ⊗ₘ ((ρ_ A).hom ≫ ψ)) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom) ⊗ₘ ψc) ≫
        (carrierTensorIso R (P.tensor P) Pc hV hp pPP pPc pPP_c).hom ≫
        carrierHom R hV hp (cornerPairMat_hom hg hQ) pPP_c pc_PP := by
  have e1 : (A ◁ (ρ_ A).inv) ≫ (ψ ⊗ₘ ((ρ_ A).hom ≫ ψ)) = ψ ⊗ₘ ψ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id_assoc]
  have e2 : (A ◁ (ρ_ A).hom) ≫ (ψ ⊗ₘ ψ) = ψ ⊗ₘ ((ρ_ A).hom ≫ ψ) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  -- the corner of `Q` is carried to the opening of `Q`
  have hsq : ((A ◁ (ρ_ A).hom) ≫ pairCut R hV hp P pP pPP ψ hQ ≫ (A ◁ (ρ_ A).inv)) ≫
      ((ψ ⊗ₘ ((ρ_ A).hom ≫ ψ)) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom) =
      ((ψ ⊗ₘ ((ρ_ A).hom ≫ ψ)) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
        carrierHom R hV hp hQ pPP pPP := by
    simp only [Category.assoc]
    rw [reassoc_of% e1, reassoc_of% (pairCut_comp_tensor R hV hp pP pPP ψ iso range hz hQ), ← e2]
    simp only [pairMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- the cable of `g` over the pair
  have hcab := passCable_tensorOpened R hV hp pP pPc pPP pPP_c pc_PP pPPc pPcP pP_Pc pP_cP pPc_P pcP_P hg
  unfold tripleL tripleR at hcab
  simp only [Category.assoc] at hcab
  have hnat : passCable ν ν ≫ (ψc ⊗ₘ (ψ ⊗ₘ ψ)) =
      ((ψ ⊗ₘ ψ) ⊗ₘ ψc) ≫ passCable (tensorOpened R hV hp hg pP pPc pPPc pPc pP pPcP)
        (tensorOpened R hV hp hg pP pPc pPPc pPc pP pPcP) :=
    (Detectors.Alpha.tensorLeftMap_corner hν hν).symm
  have hL : Detectors.tensorLeftMap ν (Detectors.tensorLeftMap ν ((λ_ Ac).hom ≫ (ρ_ Ac).inv)) ≫
      (ψc ⊗ₘ ((ψ ⊗ₘ ((ρ_ A).hom ≫ ψ)) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom)) ≫
      (carrierTensorIso R Pc (P.tensor P) hV hp pPc pPP pc_PP).hom =
      (((ψ ⊗ₘ ((ρ_ A).hom ≫ ψ)) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom) ⊗ₘ ψc) ≫
        (carrierTensorIso R (P.tensor P) Pc hV hp pPP pPc pPP_c).hom ≫
        carrierHom R hV hp ((((((Carrier.Hom.assoc P P Pc).adjoint.comp ((Carrier.Hom.id P).kron hg)).comp
          (Carrier.Hom.assoc P Pc P)).comp (hg.kron (Carrier.Hom.id P))).comp (Carrier.Hom.assoc Pc P P).adjoint))
          pPP_c pc_PP := by
    have s1 : (Ac ◁ (A ◁ (ρ_ A).inv)) ≫
        (ψc ⊗ₘ ((ψ ⊗ₘ ((ρ_ A).hom ≫ ψ)) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom)) =
        (ψc ⊗ₘ (ψ ⊗ₘ ψ)) ≫ (FO R hV hp Pc pPc ◁ (carrierTensorIso R P P hV hp pP pP pPP).hom) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, reassoc_of% e1, ← Category.comp_id ψc,
        ← tensorHom_comp_tensorHom, id_tensorHom, Category.comp_id]
    have s2 : ((A ◁ (ρ_ A).hom) ▷ Ac) ≫ ((ψ ⊗ₘ ψ) ⊗ₘ ψc) ≫
        ((carrierTensorIso R P P hV hp pP pP pPP).hom ▷ FO R hV hp Pc pPc) =
        ((ψ ⊗ₘ ((ρ_ A).hom ≫ ψ)) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom) ⊗ₘ ψc := by
      rw [← tensorHom_id (A ◁ (ρ_ A).hom) Ac, ← tensorHom_id (carrierTensorIso R P P hV hp pP pP pPP).hom
        (FO R hV hp Pc pPc), tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id, ← Category.assoc, e2]
    rw [Detectors.Alpha.tensorLeftMap_two]
    simp only [Category.assoc]
    rw [reassoc_of% s1, reassoc_of% hnat, hcab, reassoc_of% s2]
  have h₁ := carrierTensorIso_natural R hV hp (Carrier.Hom.id Pc) hQ pPc pPP pc_PP pPc pPP pc_PP
  have h₂ := carrierTensorIso_natural R hV hp hQ (Carrier.Hom.id Pc) pPP pPc pPP_c pPP pPc pPP_c
  rw [carrierHom_id] at h₁ h₂
  rw [Detectors.Alpha.cut_cable_assemble _ ψc _ _ _ _ _ _ _ _ hsq hL
    (by rw [← id_tensorHom]; exact h₁.symm) (by rw [← tensorHom_id]; exact h₂.symm)]
  simp only [carrierHom_comp]
  congr 2
  apply carrierHom_congr
  simp only [cornerPairMat, pairCableMat, Matrix.mul_assoc]

/-- The matrix `(1 ⊗ V) g (V ⊗ 1)` of a passage cut by a carrier map of the letter on both sides. -/
def cornerOneMat (g : Matrix (Y × X) (X × Y) ℂ) (W : Matrix X X ℂ) : Matrix (Y × X) (X × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ W) * g * (W ⊗ₖ (1 : Matrix Y Y ℂ))

/-- The matrix `(1 ⊗ V) g (V ⊗ 1)` is natural for the codes. -/
theorem cornerOneMat_hom {g : Matrix (Y × X) (X × Y) ℂ} (hg : Carrier.Hom (P.tensor Pc) (Pc.tensor P) g)
    {W : Matrix X X ℂ} (hW : Carrier.Hom P P W) :
    Carrier.Hom (P.tensor Pc) (Pc.tensor P) (cornerOneMat g W) := by
  have h := ((hW.kron (Carrier.Hom.id Pc)).comp hg).comp ((Carrier.Hom.id Pc).kron hW)
  rw [cornerOneMat]
  simpa only [Matrix.mul_assoc] using h

/-- **The passage of a letter cut by the corner of a carrier map of the letter is carried to the opening of
`(1 ⊗ V) g (V ⊗ 1)`** (Lemma 15.16, on matching corners, one-letter lifts): if `ν` is carried by `ψ ⊗ ψc` to
the
opening of `g`, then the passage of `A 𝟙`, cut on both sides by `(ψ^* F(V) ψ) ▷ 𝟙`, is carried by `ρ ψ` and `ψc` to the
opening of `cornerOneMat g V`. -/
theorem cornerOne_carrier {A Ac : BimCat (cornerRefFrobenius hV)} (ψ : A ⟶ FO R hV hp P pP)
    (ψc : Ac ⟶ FO R hV hp Pc pPc)
    {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
    (iso : ψ ≫ BimCat.adj ψ = 𝟙 A) (range : BimCat.adj ψ ≫ ψ = unitLeft z (FO R hV hp P pP))
    {W : Matrix X X ℂ} (hW : Carrier.Hom P P W) {g : Matrix (Y × X) (X × Y) ℂ}
    (hg : Carrier.Hom (P.tensor Pc) (Pc.tensor P) g) (ν : A ⊗ Ac ⟶ Ac ⊗ A)
    (hν : (ψ ⊗ₘ ψc) ≫ tensorOpened R hV hp hg pP pPc pPPc pPc pP pPcP = ν ≫ (ψc ⊗ₘ ψ)) :
    ((((ψ ≫ carrierHom R hV hp hW pP pP ≫ BimCat.adj ψ) ▷ 𝟙_ _) ▷ Ac) ≫
        Detectors.tensorLeftMap ν ((λ_ Ac).hom ≫ (ρ_ Ac).inv) ≫
        (Ac ◁ ((ψ ≫ carrierHom R hV hp hW pP pP ≫ BimCat.adj ψ) ▷ 𝟙_ _))) ≫
        (ψc ⊗ₘ ((ρ_ A).hom ≫ ψ)) ≫ (carrierTensorIso R Pc P hV hp pPc pP pPcP).hom =
      (((ρ_ A).hom ≫ ψ) ⊗ₘ ψc) ≫ (carrierTensorIso R P Pc hV hp pP pPc pPPc).hom ≫
        carrierHom R hV hp (cornerOneMat_hom hg hW) pPPc pPcP := by
  have hψz : ψ ≫ unitLeft z (FO R hV hp P pP) = ψ := by rw [← range, ← Category.assoc, iso, Category.id_comp]
  have hsq : ((ψ ≫ carrierHom R hV hp hW pP pP ≫ BimCat.adj ψ) ▷ 𝟙_ _) ≫ ((ρ_ A).hom ≫ ψ) =
      ((ρ_ A).hom ≫ ψ) ≫ carrierHom R hV hp hW pP pP := by
    rw [← Category.assoc, MonoidalCategory.rightUnitor_naturality]
    simp only [Category.assoc]
    rw [range, ← unitLeft_natural, reassoc_of% hψz]
  have hL : Detectors.tensorLeftMap ν ((λ_ Ac).hom ≫ (ρ_ Ac).inv) ≫ (ψc ⊗ₘ ((ρ_ A).hom ≫ ψ)) ≫
      (carrierTensorIso R Pc P hV hp pPc pP pPcP).hom =
      (((ρ_ A).hom ≫ ψ) ⊗ₘ ψc) ≫ (carrierTensorIso R P Pc hV hp pP pPc pPPc).hom ≫
        carrierHom R hV hp hg pPPc pPcP := by
    have s1 : (Ac ◁ (ρ_ A).inv) ≫ (ψc ⊗ₘ ((ρ_ A).hom ≫ ψ)) = ψc ⊗ₘ ψ := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id_assoc]
    have s2 : ((ρ_ A).hom ▷ Ac) ≫ (ψ ⊗ₘ ψc) = ((ρ_ A).hom ≫ ψ) ⊗ₘ ψc := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [Detectors.Alpha.tensorLeftMap_one]
    simp only [Category.assoc]
    rw [reassoc_of% s1, ← reassoc_of% hν, ← reassoc_of% s2]
    simp only [tensorOpened, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₁ := carrierTensorIso_natural R hV hp (Carrier.Hom.id Pc) hW pPc pP pPcP pPc pP pPcP
  have h₂ := carrierTensorIso_natural R hV hp hW (Carrier.Hom.id Pc) pP pPc pPPc pP pPc pPPc
  rw [carrierHom_id] at h₁ h₂
  rw [Detectors.Alpha.cut_cable_assemble _ ψc _ _ _ _ _ _ _ _ hsq hL
    (by rw [← id_tensorHom]; exact h₁.symm) (by rw [← tensorHom_id]; exact h₂.symm)]
  simp only [carrierHom_comp]
  congr 2
