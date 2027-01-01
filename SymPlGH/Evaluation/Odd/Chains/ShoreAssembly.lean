module

public import SymPlGH.Evaluation.Odd.Chains.PositionCommute
public import SymPlGH.Evaluation.Odd.Chains.ChainAssembly
public import SymPlGH.Evaluation.Odd.Chains.RightActionBuild
public import SymPlGH.Evaluation.Odd.Chains.EndLaws

/-!
# One shore of the support pair from its position data (Section 15)

Section 15. One shore
of the support pair (`ShoreData`) is assembled from:

* the cut endomorphism algebra `E = M Mᵛ` with its two snakes and `d d^* = 1` (Section 15);
* the host data at the right position `p` (`ShoreHost`): the host `Z = F(Z_R)` and `calA` with `p`
  central in both, the isometry of `E` onto `pZ`, multiplicative and unital, the passage `F(c^S)`
  with its product and unit squares for both algebras, and the splitting of `p calA`
  (Section 15); the S-host corner is `HostCorner.ofPositions`;
* the splitting of the balancing projection of `Mᵛ ⊗_E (D M)` (Section 15);
* the splitting `ι` of `M = pW` from the wire, with the seed of the wire; the S-host fixing the
  rank-one state of the cut seed (Proof Step 4);
* a dagger right action of `N = F(A_L)` on `M` with its Gram constant and the host's naturality for
  the projection onto `A` (Section 15);
* the chain squares (Section 15), the remaining position facts and the
  actuality of the inputs.

`ShoreData.ofPositions` derives every other field: the laws of `E`, the probe with the S-host, the
seed data, the right-action data and its dagger, `M_supp` (`position_M_supp`), `D_supp`
(`positionSplit_unitRight`) and `own_D` (`positionSplit_unitCommutes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open EndAlgebra EndAlgebra.FrobeniusProbe

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The host data at a right position** (Section 15): the host `Z = F(Z_R)` and the
probe algebra `calA = F(D_L)`, both commuting with `p`; the isometry `s` of `E = M Mᵛ` onto `pZ`,
multiplicative and unital; the passage `c = F(c^S)` of `Z` through `calA` with its product and unit
squares for both algebras; an isometry `k` onto `p calA`. -/
structure ShoreHost (A : EndAlgebra d) where
  Z : FrobeniusAlgebra d
  cA : FrobeniusAlgebra d
  p : 𝟙_ C ⟶ 𝟙_ C
  hpZ : UnitCommutes p Z.obj
  hpA : UnitCommutes p cA.obj
  s : A.M ⊗ A.Md ⟶ Z.obj
  sr : s ≫ d.adjoint s = 𝟙 _
  srange : d.adjoint s ≫ s = unitLeft p Z.obj
  smul : (s ▷ (A.M ⊗ A.Md)) ≫ (Z.obj ◁ s) ≫ Z.mul = A.mul ≫ s
  sunit : Z.unit ≫ d.adjoint s = A.unit
  c : Passage d Z.obj cA.obj
  c_mul : c.MulNatural Z
  c_unit : c.UnitFlip Z
  c_Dmul : (Z.obj ◁ cA.mul) ≫ c.map = (α_ Z.obj cA.obj cA.obj).inv ≫ (c.map ▷ cA.obj) ≫
    (α_ cA.obj Z.obj cA.obj).hom ≫ (cA.obj ◁ c.map) ≫ (α_ cA.obj cA.obj Z.obj).inv ≫
      (cA.mul ▷ Z.obj)
  c_Dunit : (ρ_ Z.obj).inv ≫ (Z.obj ◁ cA.unit) ≫ c.map = (λ_ Z.obj).inv ≫ (cA.unit ▷ Z.obj)
  E : C
  k : E ⟶ cA.obj
  kiso : k ≫ d.adjoint k = 𝟙 E
  krange : d.adjoint k ≫ k = unitLeft p cA.obj

namespace ShoreHost

variable {A : EndAlgebra d} (H : ShoreHost A)

/-- **The S-host corner** of the host data. -/
def corner : HostCorner A :=
  HostCorner.ofPositions A H.Z H.cA H.p H.hpZ H.hpA H.s H.sr H.srange H.smul H.sunit H.c H.c_mul
    H.c_unit H.c_Dmul H.c_Dunit H.k H.kiso H.krange

/-- **The descended probe** at the S-host, with the splitting of `Mᵛ ⊗_E (D M)`. -/
abbrev probe (hl : A.Laws) (hs : A.Snake) (P : C) (ι : P ⟶ A.Md ⊗ (H.corner.DF.obj ⊗ A.M))
    (iso : ι ≫ d.adjoint ι = 𝟙 P)
    (range : d.adjoint ι ≫ ι = EndAlgebra.balancing ((A.wireModule hl hs).transport H.corner.host
      (H.corner.host_mul hl) (H.corner.host_unit hl) (H.corner.host_comul hl))) :
    A.FrobeniusProbe hl hs :=
  H.corner.toProbe hl hs P ι iso range

/-- The object of the descended probe is supported on the shore projection. -/
theorem probe_DF_supp (hl : A.Laws) (hs : A.Snake) (P : C) (ι) (iso) (range) :
    unitRight H.p (H.probe hl hs P ι iso range).DF.obj = 𝟙 _ :=
  positionSplit_unitRight H.cA H.p H.hpA H.k H.kiso H.krange

/-- Positions commuting with the host algebra commute with the probe. -/
theorem probe_own (hl : A.Laws) (hs : A.Snake) (P : C) (ι) (iso) (range) {l : 𝟙_ C ⟶ 𝟙_ C}
    (hlA : UnitCommutes l H.cA.obj) : UnitCommutes l (H.probe hl hs P ι iso range).DF.obj :=
  positionSplit_unitCommutes H.cA H.p H.hpA H.k H.kiso H.krange hlA

end ShoreHost

/-- **One shore of the support pair from its position data** (Section 15). -/
def ShoreData.ofPositions {act : ActualClass d} {Wi : WireData d} {dim : DimData d} {ho hp : ℕ}
    {own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}
    (A : EndAlgebra d) (hs : A.Snake) (hsd : A.SnakeDual) (he : A.EvNorm) (H : ShoreHost A)
    (P : C) (ι : P ⟶ A.Md ⊗ (H.corner.DF.obj ⊗ A.M)) (iso : ι ≫ d.adjoint ι = 𝟙 P)
    (range : d.adjoint ι ≫ ι = EndAlgebra.balancing
      ((A.wireModule (A.laws_of_snakes hs hsd he) hs).transport H.corner.host
        (H.corner.host_mul _) (H.corner.host_unit _) (H.corner.host_comul _)))
    (ιM : A.M ⟶ Wi.W) (ιM_iso : ιM ≫ d.adjoint ιM = 𝟙 A.M)
    (ιM_range : d.adjoint ιM ≫ ιM = unitLeft H.p Wi.W)
    (fixed : FixesState (H.probe _ hs P ι iso range).c (A.seedState (Wi.seed ≫ d.adjoint ιM)))
    (N : FrobeniusAlgebra d) (r : A.M ⊗ N.obj ⟶ A.M)
    (ra : (A.M ◁ N.mul) ≫ r = (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) ≫ r)
    (ru : (ρ_ A.M).inv ≫ (A.M ◁ N.unit) ≫ r = 𝟙 A.M) (rd : A.RDagger r) (cR : ℂ)
    (hcoiso : d.adjoint (phiOf A r cR) ≫ phiOf A r cR = 𝟙 N.obj)
    (hcpi : (piOf A r (phiOf A r cR) ▷ (H.probe _ hs P ι iso range).DF.obj) ≫
      (H.probe _ hs P ι iso range).c.map =
      (H.probe _ hs P ι iso range).c.map ≫
        ((H.probe _ hs P ι iso range).DF.obj ◁ piOf A r (phiOf A r cR)))
    (free : dim.dim ((H.probe _ hs P ι iso range).P ⊗ N.obj) =
      dim.dim (N.obj ⊗ (H.probe _ hs P ι iso range).P))
    (CS : ChainSquares
      (SeedData.ofPositions (H.probe _ hs P ι iso range) H.p ιM ιM_iso ιM_range Wi.seed
        Wi.seed_iso fixed (H.probe_DF_supp _ hs P ι iso range))
      ((H.probe _ hs P ι iso range).rightOfDagger N r ra ru rd cR hcoiso hcpi) Wi)
    (p_fixed : ∃ s, FixesState (H.probe _ hs P ι iso range).c s ∧
      A.stateAct s = unitRight H.p A.M)
    (opp_fixed : ∀ j, ∃ s, FixesState (H.probe _ hs P ι iso range).c s ∧
      A.stateAct s = unitRight (opp j) A.M)
    (own_N : ∀ i, UnitCommutes (own i) N.obj) (own_A : ∀ i, UnitCommutes (own i) H.cA.obj)
    (h' : ℂ)
    (full : h' • (d.adjoint N.mul ≫ (unitRight H.p N.obj ▷ N.obj) ≫ N.mul) = 𝟙 N.obj)
    (e : N.obj ⟶ 𝟙_ C) (split : N.unit ≫ e = 𝟙 (𝟙_ C))
    (c_actual : (H.probe _ hs P ι iso range).c.map ∈ act.actual)
    (ev_actual : A.ev ∈ act.actual) (ι_actual : ι ∈ act.actual)
    (Dmul_actual : (H.probe _ hs P ι iso range).DF.mul ∈ act.actual)
    (Dunit_actual : (H.probe _ hs P ι iso range).DF.unit ∈ act.actual)
    (v_actual : Wi.seed ≫ d.adjoint ιM ∈ act.actual) (r_actual : r ∈ act.actual)
    (φ_actual : phiOf A r cR ∈ act.actual) (Nunit_actual : N.unit ∈ act.actual)
    (W_actual : CS.ι ∈ act.actual) :
    ShoreData act Wi dim own opp where
  A := A
  hl := A.laws_of_snakes hs hsd he
  hs := hs
  he := he
  X := H.probe _ hs P ι iso range
  G := SeedData.ofPositions (H.probe _ hs P ι iso range) H.p ιM ιM_iso ιM_range Wi.seed
    Wi.seed_iso fixed (H.probe_DF_supp _ hs P ι iso range)
  Rd := (H.probe _ hs P ι iso range).rightOfDagger N r ra ru rd cR hcoiso hcpi
  Dg := (H.probe _ hs P ι iso range).rightOfDagger_dagger N r ra ru rd cR hcoiso hcpi
  free := free
  CS := CS
  M_supp := position_M_supp H.p ιM ιM_iso ιM_range
  p_fixed := p_fixed
  opp_fixed := opp_fixed
  own_N := own_N
  own_D i := H.probe_own _ hs P ι iso range (own_A i)
  h' := h'
  full := full
  e := e
  split := split
  c_actual := c_actual
  ev_actual := ev_actual
  ι_actual := ι_actual
  Dmul_actual := Dmul_actual
  Dunit_actual := Dunit_actual
  v_actual := v_actual
  r_actual := r_actual
  φ_actual := φ_actual
  Nunit_actual := Nunit_actual
  W_actual := W_actual

end SymPlGH.Evaluation.Odd.Chains
