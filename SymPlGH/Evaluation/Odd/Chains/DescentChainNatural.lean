module

public import SymPlGH.Evaluation.Odd.Chains.ChainAssembly
public import SymPlGH.Evaluation.Odd.Chains.ProbeDescent

/-!
# The descended maps of the probe are natural for the chain (Lemma 15.16)

See Lemma 15.16 and its proof (`P_B` passes the S-host and the seed cables, so in the representative of the
descended probe it induces a projection by acting on the probe in the middle, and the curry square and the left
action extension carry it through `b` and `χ`; the Morita factor `χ`, the seed gauge `u`, the right-action passage
`b` and the chain `R : P W → W P` through `W = Np ⊗_A M`).

For an endomorphism `g` of the probe `D` commuting with the host passage, its descent `descend g` to the descended
probe `P` (`FrobeniusProbe.descend`, with `(g ⊗ 1_M) χ = χ (1_M ⊗ descend g)`) is carried through every piece of the
chain:

* the seed gauge intertwines `g` and `descend g` (`gauge_descend`, `descend_adjGauge`);
* the corner passage `u^* χ` of `P` through `M` is natural for `descend g` (`cornerPass_descend`);
* the right-action passage `b` is natural for `descend g`, by the uniqueness of `b` (`b_descend`);
* so the passage `b`, then the corner passage, through `N ⊗ M`, and its restriction to the splitting `W ≅ Np ⊗_A M`,
  the chain, are natural for `descend g` (`chainPass_descend`, `chainMap_descend`);
* at one shore of a support pair, the chain `R` and its genuine mate `Rᵛ` are natural for `descend g`
  (`ShoreData.chain_descend`, `ShoreData.mate_descend`). For the cut of the opened vacuum this is the naturality of the
  vacuum of the descended probe for the chain and its mate (Section 15).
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

section Generic

variable {P : C}

/-- **The passage through `X ⊗ Z`, letter after letter, is natural for a map natural through both letters.** -/
theorem pass2_natural_left {X Z : C} (f : P ⟶ P) {βX : P ⊗ X ⟶ X ⊗ P} {βZ : P ⊗ Z ⟶ Z ⊗ P}
    (hX : (f ▷ X) ≫ βX = βX ≫ (X ◁ f)) (hZ : (f ▷ Z) ≫ βZ = βZ ≫ (Z ◁ f)) :
    (f ▷ (X ⊗ Z)) ≫ pass2 βX βZ = pass2 βX βZ ≫ ((X ⊗ Z) ◁ f) := by
  unfold pass2
  calc (f ▷ (X ⊗ Z)) ≫ (α_ P X Z).inv ≫ (βX ▷ Z) ≫ (α_ X P Z).hom ≫ (X ◁ βZ) ≫ (α_ X Z P).inv
      = (α_ P X Z).inv ≫ (((f ▷ X) ≫ βX) ▷ Z) ≫ (α_ X P Z).hom ≫ (X ◁ βZ) ≫ (α_ X Z P).inv := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [← associator_inv_naturality_left_assoc]
    _ = (α_ P X Z).inv ≫ (βX ▷ Z) ≫ (α_ X P Z).hom ≫ (X ◁ ((f ▷ Z) ≫ βZ)) ≫ (α_ X Z P).inv := by
        rw [hX]
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_naturality_middle_assoc]
    _ = _ := by
        rw [hZ]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_right]

/-- **The restriction of a passage to a splitting is natural for a map natural for the passage.** -/
theorem restrictSplit_natural_left {W Z : C} (ι : W ⟶ Z) (f : P ⟶ P) {β : P ⊗ Z ⟶ Z ⊗ P}
    (h : (f ▷ Z) ≫ β = β ≫ (Z ◁ f)) :
    (f ▷ W) ≫ restrictSplit d ι β = restrictSplit d ι β ≫ (W ◁ f) := by
  unfold restrictSplit
  rw [← whisker_exchange_assoc, reassoc_of% h, whisker_exchange]
  simp only [Category.assoc]

end Generic

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (G : X.SeedData)
  (Rd : X.RightActionData) (he : A.EvNorm)

include he in
/-- **The seed gauge intertwines an endomorphism of the probe with its descent**: `g u = u (descend g)`. -/
theorem gauge_descend {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) : g ≫ G.gauge = G.gauge ≫ X.descend g := by
  have hc := X.chi_descend he hg
  unfold SeedData.gauge
  calc g ≫ (ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v) ≫ X.chiL ≫ (d.adjoint G.v ▷ X.P) ≫ (λ_ X.P).hom
      = (ρ_ X.DF.obj).inv ≫ ((g ▷ 𝟙_ C) ≫ (X.DF.obj ◁ G.v)) ≫ X.chiL ≫ (d.adjoint G.v ▷ X.P) ≫
          (λ_ X.P).hom := by
        rw [rightUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = (ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v) ≫ ((g ▷ A.M) ≫ X.chiL) ≫ (d.adjoint G.v ▷ X.P) ≫
          (λ_ X.P).hom := by
        rw [← whisker_exchange]
        simp only [Category.assoc]
    _ = (ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v) ≫ X.chiL ≫ ((A.M ◁ X.descend g) ≫ (d.adjoint G.v ▷ X.P)) ≫
          (λ_ X.P).hom := by
        rw [hc]
        simp only [Category.assoc]
    _ = (ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v) ≫ X.chiL ≫ (d.adjoint G.v ▷ X.P) ≫
          ((𝟙_ C ◁ X.descend g) ≫ (λ_ X.P).hom) := by
        rw [whisker_exchange]
        simp only [Category.assoc]
    _ = _ := by
        rw [leftUnitor_naturality]
        simp only [Category.assoc]

include he in
/-- **The adjoint of the seed gauge intertwines the descent with the endomorphism**: `(descend g) u^* = u^* g`. -/
theorem descend_adjGauge {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    X.descend g ≫ d.adjoint G.gauge = d.adjoint G.gauge ≫ g := by
  have h := gauge_descend G he (X.hostComm_adjoint hg)
  rw [X.descend_adjoint he hg] at h
  have e := congrArg d.adjoint h
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_adjoint] at e
  exact e.symm

include he in
/-- **The corner passage `u^* χ` of the descended probe through `M` is natural for the descent.** -/
theorem cornerPass_descend {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    (X.descend g ▷ A.M) ≫ G.cornerPass = G.cornerPass ≫ (A.M ◁ X.descend g) := by
  unfold SeedData.cornerPass
  rw [← MonoidalCategory.comp_whiskerRight_assoc, descend_adjGauge G he hg, MonoidalCategory.comp_whiskerRight_assoc,
    X.chi_descend he hg]
  simp only [Category.assoc]

include he in
/-- **The right-action passage `b` is natural for the descent** (Lemma 15.16: `b` is the unique twist of `χ` with the
right action; the descent is carried by `χ`). -/
theorem b_descend {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    (X.descend g ▷ Rd.N.obj) ≫ Rd.b = Rd.b ≫ (Rd.N.obj ◁ X.descend g) :=
  RightMorita.RAct.transfer (R := Rd.morita) X.chiL_dictUnitary (X.chi_descend he hg) Rd.rAct Rd.rAct

include he in
/-- **The passage of the probe through `N ⊗ M` is natural for the descent.** -/
theorem chainPass_descend {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    (X.descend g ▷ (Rd.N.obj ⊗ A.M)) ≫ chainPass G Rd = chainPass G Rd ≫ ((Rd.N.obj ⊗ A.M) ◁ X.descend g) :=
  pass2_natural_left (X.descend g) (b_descend Rd he hg) (cornerPass_descend G he hg)

include he in
/-- **The chain through a splitting `W ≅ Np ⊗_A M` is natural for the descent** (Lemma 15.16). -/
theorem chainMap_descend {W : C} (ι : W ⟶ Rd.N.obj ⊗ A.M) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    (X.descend g ▷ W) ≫ chainMap G Rd ι = chainMap G Rd ι ≫ (W ◁ X.descend g) :=
  restrictSplit_natural_left ι (X.descend g) (chainPass_descend G Rd he hg)

end FrobeniusProbe

end EndAlgebra

namespace ShoreData

variable {act : ActualClass d} {Wi : EndAlgebra.FrobeniusProbe.WireData d} {dim : DimData d} {ho hp : ℕ}
  {own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)} (S : ShoreData act Wi dim own opp)

/-- **The chain of a shore is natural for the descent of an endomorphism of the probe commuting with the host
passage** (Lemma 15.16). -/
theorem chain_descend {g : S.X.DF.obj ⟶ S.X.DF.obj} (hg : S.X.HostComm g) :
    (S.X.descend g ▷ Wi.W) ≫ S.chainPassage.map = S.chainPassage.map ≫ (Wi.W ◁ S.X.descend g) :=
  EndAlgebra.FrobeniusProbe.chainMap_descend S.G S.Rd S.he S.CS.ι hg

/-- **The genuine mate of the chain is natural for the descent** (Lemma 15.16). -/
theorem mate_descend {g : S.X.DF.obj ⟶ S.X.DF.obj} (hg : S.X.HostComm g) :
    (S.X.descend g ▷ Wi.Wd) ≫ S.matePassage.map = S.matePassage.map ≫ (Wi.Wd ◁ S.X.descend g) := by
  have hu := S.CS.chain_unitary S.p_commutes S.M_supp S.b_unitary
  have h : (S.X.descend g ▷ Wi.W) ≫ S.CS.chain = S.CS.chain ≫ (Wi.W ◁ S.X.descend g) := S.chain_descend hg
  have h' : (Wi.W ◁ S.X.descend g) ≫ d.adjoint S.CS.chain = d.adjoint S.CS.chain ≫ (S.X.descend g ▷ Wi.W) := by
    calc (Wi.W ◁ S.X.descend g) ≫ d.adjoint S.CS.chain
        = (d.adjoint S.CS.chain ≫ S.CS.chain) ≫ (Wi.W ◁ S.X.descend g) ≫ d.adjoint S.CS.chain := by
          rw [hu.2, Category.id_comp]
      _ = d.adjoint S.CS.chain ≫ ((S.X.descend g ▷ Wi.W) ≫ S.CS.chain) ≫ d.adjoint S.CS.chain := by
          rw [h]; simp only [Category.assoc]
      _ = d.adjoint S.CS.chain ≫ (S.X.descend g ▷ Wi.W) := by
          rw [Category.assoc, hu.1, Category.comp_id]
  exact wireMate_natural Wi.cup Wi.cap (S.X.descend g) S.CS.chain S.CS.chain h'

end ShoreData

end SymPlGH.Evaluation.Odd.Chains
