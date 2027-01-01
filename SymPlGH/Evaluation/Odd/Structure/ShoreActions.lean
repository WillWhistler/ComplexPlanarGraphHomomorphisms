module

public import SymPlGH.Evaluation.Odd.Structure.ShoreFixed
public import SymPlGH.Evaluation.Odd.Structure.OuterWireTrace
public import SymPlGH.Evaluation.Odd.Structure.OuterPositionFull
public import SymPlGH.Evaluation.Odd.Fine.LetterFree
public import SymPlGH.Evaluation.Odd.Chains.ShorePackages

/-!
# The actions of `N = F(A_L)` on the wire and the traces at a support pair (Lemma 15.16)

`W` is an invertible `N`-bimodule and is free of rank `q` on each side over `K`; the right-action curry
`j : N → Mᵛ M`, multiplied by `h_R^(1/2)`, is an isometry; and the map `f : N → W`, `n ↦ n v`, is an `N`-bimodule
map with `n v = v n` (Lemma 15.16).

At the matrices `M : ShoreMatrices` of the left shore, on a joint old opening, at a component passing
`V`, `D_L`, `A_R`, `A_L` and the pointwise products, and at the right position `p` of a right slot:

* `ShoreMatrices.shoreN`: the opened neutral algebra `N = F(A_L)`;
* `shoreRW`, `shoreLamW`: the opened pointwise products, the right and the left action of `N` on
  `W = F(V)`, with their associativity, unit and dagger laws (`shoreRW_assoc`, …, `shoreLamW_dagger`);
* `shoreSeed`, `shoreSeed_iso`, `shoreSeed_central`: the seed of the wire, an isometry central for the
  two actions;
* `shoreCR`, `shore_htrN`: the right trace of the cut right action (Step 5(iii), with `c̄_R c_R = a h_R`);
* `shore_full`, `shoreCW`, `shoreCW_normSq`: the right position is full in `N` with `h' = h_R`;
* `shore_free`: `N` commutes with every bimodule in dimension;
* `ShoreMatrices.OppFixed`: the statement that the S-host fixes the curries of the right
  multiplications by the right positions on the cut wire (Lemma 15.16: `c_p` fixes `u_s`); the field
  `opp_fixed` at every right position, and `p_fixed` at `p` itself.

These are the left shore `M.leftSide` of the constructions over a side (`ShoreSide`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL)

/-- **The statement that the S-host fixes the curries of the right positions** (Lemma 15.16: for a
right position `k`, with `s := z^R_k` and `u_s` in `E_p` the curry of the right multiplication by `s` on `M`, `c_p`
fixes `u_s`): for every slot `k` some state of `E_p` acting on the cut wire as the right multiplication
by `z^R_k` is fixed by the S-host (at a slot of sort `false` the position `z^R_k` is zero). -/
def OppFixed (hi : O.sort i = true) : Prop :=
  ∀ k : Fin (O.n + 2), ∃ t, EndAlgebra.FixesState (M.shoreProbe O hV hp i pDL pAR pL1 pLv hi).c t ∧
    (M.shoreEnd O hV hp i pL1).stateAct t = unitRight (M.posUnit O hV k) (M.shoreEnd O hV hp i pL1).M

/-- **The opened neutral algebra** `N = F(A_L)` (Lemma 15.16). -/
abbrev shoreN : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  M.leftSide.shoreN O hV hp pAL

/-- **The right action of `N` on the wire**: the opened pointwise product `V ⊗ A_L → V`. -/
abbrev shoreRW : (carrierData O.res M.L1 hV hp pL1).letter ⊗ (M.shoreN O hV hp pAL).obj ⟶
    (carrierData O.res M.L1 hV hp pL1).letter :=
  M.leftSide.shoreRW O hV hp pL1 pAL

/-- **The left action of `N` on the wire**: the opened pointwise product `A_L ⊗ V → V`. -/
abbrev shoreLamW : (M.shoreN O hV hp pAL).obj ⊗ (carrierData O.res M.L1 hV hp pL1).letter ⟶
    (carrierData O.res M.L1 hV hp pL1).letter :=
  M.leftSide.shoreLamW O hV hp pL1 pAL

/-- The right action of the shore algebra on the wire is associative. -/
theorem shoreRW_assoc :
    ((carrierData O.res M.L1 hV hp pL1).letter ◁ (M.shoreN O hV hp pAL).mul) ≫ M.shoreRW O hV hp pL1 pAL =
      (α_ _ _ _).inv ≫ (M.shoreRW O hV hp pL1 pAL ▷ (M.shoreN O hV hp pAL).obj) ≫
        M.shoreRW O hV hp pL1 pAL :=
  M.leftSide.shoreRW_assoc O hV hp pL1 pAL

/-- The right action of the shore algebra on the wire is unital. -/
theorem shoreRW_unit :
    (ρ_ (carrierData O.res M.L1 hV hp pL1).letter).inv ≫
        ((carrierData O.res M.L1 hV hp pL1).letter ◁ (M.shoreN O hV hp pAL).unit) ≫
        M.shoreRW O hV hp pL1 pAL = 𝟙 _ :=
  M.leftSide.shoreRW_unit O hV hp pL1 pAL

/-- The right action of the shore algebra on the wire satisfies the dagger condition. -/
theorem shoreRW_dagger :
    ActDagger (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (N := M.shoreN O hV hp pAL)
      (carrierData O.res M.L1 hV hp pL1).letter (M.shoreRW O hV hp pL1 pAL) :=
  M.leftSide.shoreRW_dagger O hV hp pL1 pAL

/-- The left action of the shore algebra on the wire is associative. -/
theorem shoreLamW_assoc :
    ((M.shoreN O hV hp pAL).mul ▷ (carrierData O.res M.L1 hV hp pL1).letter) ≫
        M.shoreLamW O hV hp pL1 pAL =
      (α_ _ _ _).hom ≫ ((M.shoreN O hV hp pAL).obj ◁ M.shoreLamW O hV hp pL1 pAL) ≫
        M.shoreLamW O hV hp pL1 pAL :=
  M.leftSide.shoreLamW_assoc O hV hp pL1 pAL

/-- The left action of the shore algebra on the wire is unital. -/
theorem shoreLamW_unit :
    (λ_ (carrierData O.res M.L1 hV hp pL1).letter).inv ≫
        ((M.shoreN O hV hp pAL).unit ▷ (carrierData O.res M.L1 hV hp pL1).letter) ≫
        M.shoreLamW O hV hp pL1 pAL = 𝟙 _ :=
  M.leftSide.shoreLamW_unit O hV hp pL1 pAL

/-- The left action of the shore algebra on the wire satisfies the dagger condition. -/
theorem shoreLamW_dagger :
    MoritaWire.LeftDagger (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
      (M.shoreN O hV hp pAL) (W := (carrierData O.res M.L1 hV hp pL1).letter) (M.shoreLamW O hV hp pL1 pAL) :=
  M.leftSide.shoreLamW_dagger O hV hp pL1 pAL

/-- **The seed of the wire** `v : K → W` (Lemma 15.16). -/
abbrev shoreSeed : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData O.res M.L1 hV hp pL1).letter :=
  O.wireSeed M.L1 hV hp pL1 M.w_literal

/-- The seed of the shore wire is an isometry. -/
theorem shoreSeed_iso :
    M.shoreSeed O hV hp pL1 ≫ BimCat.adj (M.shoreSeed O hV hp pL1) = 𝟙 _ :=
  M.leftSide.shoreSeed_iso O hV hp pL1

/-- **The seed is central for the two actions of `N`** (Lemma 15.16). -/
theorem shoreSeed_central :
    (ρ_ (M.shoreN O hV hp pAL).obj).inv ≫ ((M.shoreN O hV hp pAL).obj ◁ M.shoreSeed O hV hp pL1) ≫
        M.shoreLamW O hV hp pL1 pAL =
      (λ_ (M.shoreN O hV hp pAL).obj).inv ≫ (M.shoreSeed O hV hp pL1 ▷ (M.shoreN O hV hp pAL).obj) ≫
        M.shoreRW O hV hp pL1 pAL :=
  M.leftSide.shoreSeed_central O hV hp pL1 pAL

/-- The number `h_R` of right outer classes. -/
abbrev classCountR : ℂ := (Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) : ℂ)

/-- The scale `c_R = a^(1/2) h_R^(1/2)` of the right trace. -/
abbrev shoreCR : ℂ :=
  chartUnitScale (Fin q) pair.rightSupport *
    ((Real.sqrt (Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card))) : ℝ) : ℂ)

/-- **The right trace of the cut right action** (Lemma 15.16): `c̄_R c_R t = N.unit^*`. -/
theorem shore_htrN (hi : O.sort i = true) :
    (star (shoreCR (pair := pair)) * shoreCR (pair := pair)) • EndAlgebra.rightTrace (M.shoreEnd O hV hp i pL1)
        (BimCat.cutWireAct (M.pos O hV i) (M.pos_central O hV i) (carrierData O.res M.L1 hV hp pL1).letter
          (M.pos_idem O hV i) (M.pos_star O hV i) (M.shoreRW O hV hp pL1 pAL)) =
      BimCat.adj (M.shoreN O hV hp pAL).unit :=
  M.leftSide.shore_htrN O hV hp i pL1 pAL hi

/-- **The right position is full in `N`** (Lemma 15.16): `h_R • m^* (r(p) ⊗ 1) m = 1`. -/
theorem shore_full (hi : O.sort i = true) :
    classCountR (pair := pair) • (BimCat.adj (M.shoreN O hV hp pAL).mul ≫
        (unitRight (M.posUnit O hV i) (M.shoreN O hV hp pAL).obj ▷ (M.shoreN O hV hp pAL).obj) ≫
        (M.shoreN O hV hp pAL).mul) = 𝟙 (M.shoreN O hV hp pAL).obj :=
  M.leftSide.shore_full O hV hp i pAL hi

/-- The square root `h_R^(1/2)` of the fullness constant. -/
abbrev shoreCW : ℂ := ((Real.sqrt (Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card))) : ℝ) : ℂ)

/-- The squared modulus of the wire scalar of the shore is the class count. -/
theorem shoreCW_normSq : star (shoreCW (pair := pair)) * shoreCW (pair := pair) = classCountR (pair := pair) :=
  star_sqrt_mul_self _

/-- **`N` commutes with every bimodule in dimension** (Lemma 15.16: `W` and `N` are free of rank `q` on
each side over `K`). -/
theorem shore_free (X : BimCat (cornerRefFrobenius hV)) :
    BimCat.bimDimData.dim (X ⊗ (M.shoreN O hV hp pAL).obj) =
      BimCat.bimDimData.dim ((M.shoreN O hV hp pAL).obj ⊗ X) :=
  M.leftSide.shore_free O hV hp pAL X

/-- The cut right action of `N` on `M = pW`. -/
abbrev shoreCutAct : (M.shoreEnd O hV hp i pL1).M ⊗ (M.shoreN O hV hp pAL).obj ⟶ (M.shoreEnd O hV hp i pL1).M :=
  M.leftSide.shoreCutAct O hV hp i pL1 pAL

/-- **The statement that the S-host commutes with `π = piOf (phiOf c_R)`**, `c_R` times the orthogonal
projection of `E_p` onto `A = M ⊗_N Mᵛ` (for Lemma 15.16: the host passage maps `D ⊗ A` onto `A ⊗ D` by the
opened `R_L`, `A` sitting in `E_p` as the left action of the opened fine algebra): the field `hcpi` of the shore
packages. -/
def HcPi (hi : O.sort i = true) : Prop :=
  (EndAlgebra.piOf (M.shoreEnd O hV hp i pL1) (M.shoreCutAct O hV hp i pL1 pAL)
      (EndAlgebra.phiOf (M.shoreEnd O hV hp i pL1) (M.shoreCutAct O hV hp i pL1 pAL) (shoreCR (pair := pair))) ▷
      (M.shoreProbe O hV hp i pDL pAR pL1 pLv hi).DF.obj) ≫ (M.shoreProbe O hV hp i pDL pAR pL1 pLv hi).c.map =
    (M.shoreProbe O hV hp i pDL pAR pL1 pLv hi).c.map ≫
      ((M.shoreProbe O hV hp i pDL pAR pL1 pLv hi).DF.obj ◁
        EndAlgebra.piOf (M.shoreEnd O hV hp i pL1) (M.shoreCutAct O hV hp i pL1 pAL)
          (EndAlgebra.phiOf (M.shoreEnd O hV hp i pL1) (M.shoreCutAct O hV hp i pL1 pAL) (shoreCR (pair := pair))))

/-- **The packages of the left shore at a support pair** (Lemma 15.16): the cut
endomorphism algebra at the right position with its rank fraction `a = |S|`, the S-host, the descended
probe, the fixed seed line, the two actions of `N = F(A_L)` on the wire with their laws and the central
seed, the right trace, the fullness of the right position in `N` and the dimension count, given the
commutation of the S-host with the projection onto `A` (`HcPi`). -/
def shorePackages (hi : O.sort i = true) (hcpi : M.HcPi O hV hp i pDL pAR pL1 pLv pAL hi) {ho hq : ℕ}
    (own : Fin ho → (𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))))
    (opp : Fin hq → (𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)))) :
    BimCat.ShorePackages (M.pos O hV i) (M.pos_central O hV i) (carrierData O.res M.L1 hV hp pL1).letter
      (M.pos_idem O hV i) (M.pos_star O hV i) (chartUnitScale (Fin q) pair.rightSupport)
      (M.shoreSeed O hV hp pL1) BimCat.bimDimData own opp :=
  M.leftSide.shorePackages O hV hp i pDL pAR pL1 pLv pAL hi hcpi own opp

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
