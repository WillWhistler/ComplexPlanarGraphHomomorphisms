module

public import SymPlGH.Evaluation.Odd.Structure.ShoreCornerAt
public import SymPlGH.Evaluation.Odd.Structure.ShorePairAt
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightCorner
public import SymPlGH.Evaluation.Odd.Structure.ChartIdentity
public import SymPlGH.Evaluation.Odd.Structure.ChartPreT
public import SymPlGH.Evaluation.Odd.Structure.ShorePairOuter

@[expose] public section

attribute [local simp] Function.swap

/-!
# The maps `Ψ` at a cell of the support pair (Section 44; Lemma 15.16)

Section 44 (`z_c Y Yᵛ z_c` is the image under the chart of the product of the two matching fine corners, which
are the matching corners `e P` and `e Q` of the full chains of the two shores), Lemma 15.16 (the host `Z_R` and its
chart; the matching corners of the two shores; `calD_c = z_c N' z_c` at the mirror shore).

At the two shores `P : ShorePair` of a support pair over a code family, on a joint opening, at a component passing the
carriers of both shores, and at a cell `c = (l, r)` of a left slot and a right slot, with the inputs of Lemma 15.16 at
the
right position of the slot `r` and the left position of the slot `l` (`ShorePair.pairPreAt`):

* `ShorePair.mirrorJ`: the opened fine incidence `F(J_R) : F(D_R) → N' = F(A_R)` of the mirror shore, an isometry
  (`mirrorJ_iso`) carrying the corner of `F(D_R)` at a left position `z^L_l` onto the two-sided cut of `N'` by `z^L_l`
  (`mirrorJ_corner`, Lemma 15.16 at the mirror shore) and the unit of `F(D_R)` to `h_L^(-1/2)` times the unit of `N'`
  (`mirrorJ_unit`);
* `ShorePair.hostZeta_unit_smul`: the tensor comparison `ζ` of the host carries the product of the unit of `calA`
  and a multiple of the unit of `N'` to that multiple of the unit of the S-host;
* `ShorePair.pairCornerChart`: **the corner chart at the cell `c`** (`BimCat.pairPreT_cornerChart`), from `ζ`,
  `F(J_R)`, the centrality of the right positions in `N'` (`rightPosS_NR`), and the host chart of the realization
  through `Wᵛ W` of the conjugate chart `G'_L`, natural for the codes (`ShoreSide.shoreConjChart`);
* `ShorePair.pairPsiData`: **the maps `Ψ` into the product of the probes at the cell `c`**, from the corner chart and
  the self-adjoint positions.

At the matrices `M : ShoreMatrices`, on a joint old opening, `ShoreMatrices.mirrorJ`, `leftPosS_sa`, `rightPosS_sa`,
`pairPreAt`, `pairCornerChart`, `pairPsiData` are these at the two shores `M.toPair`; with them,
`ShoreMatrices.pairChartPre` is the chart data at the cell in the opened category, and `pairCornerChart_chi` reads the
corner chart on `W Wᵛ` as the chart of the curried actions (Lemma 15.16: `G_L(x ⊗ y) = a^(1/2) P_x Q_y`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted
open scoped Kronecker

namespace Chains

/-- A scalar on the second factor of a tensor product of maps moves out. -/
theorem tensorHom_smul_comm {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {W X Y Z : C} (c : ℂ) (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    MonoidalCategory.tensorHom_def]

end Chains

namespace Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

end Chains.BimCat

/-! ### The corner chart at a cell of the two shores of a support pair over a code family -/

namespace ShorePair

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (P : ShorePair F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V P.L.D) (pDR : CPass O.res V P.R.D) (pAL : CPass O.res V P.L.N)
  (pAR : CPass O.res V P.L.A) (pL1 : CPass O.res V P.L.W) (pLv : CPass O.res V P.L.Wv)
  (pR1 : CPass O.res V P.R.W) (pRv : CPass O.res V P.R.Wv)

/-- **The opened fine incidence of the mirror shore** `F(J_R) : F(D_R) → N' = F(A_R)`. -/
abbrev mirrorJ : (carrierData O.res P.R.D hV hp pDR).letter ⟶ (carrierData O.res P.L.A hV hp pAR).letter :=
  openedIsometry O.res hV hp P.rightCorner.j_hom pDR pAR

/-- The mirror map `J` is an isometry. -/
theorem mirrorJ_iso :
    P.mirrorJ O hV hp pDR pAR ≫ Chains.BimCat.adj (P.mirrorJ O hV hp pDR pAR) = 𝟙 _ :=
  openedIsometry_iso O.res hV hp P.rightCorner.j_hom P.rightCorner.j_iso pDR pAR

/-- **The corner at the mirror shore** (Lemma 15.16): `F(J_R)^* F(J_R) l(z) = l(z) r(z)` on `N'` at the left position
`z = z^L_l` of a left slot. -/
theorem mirrorJ_corner (l : Fin (F.slotCount O.sort (e false))) :
    Chains.BimCat.adj (P.mirrorJ O hV hp pDR pAR) ≫ P.mirrorJ O hV hp pDR pAR ≫
        lact (P.leftPosS O hV l) (carrierData O.res P.L.A hV hp pAR).letter =
      lact (P.leftPosS O hV l) (carrierData O.res P.L.A hV hp pAR).letter ≫
        ract (P.leftPosS O hV l) (carrierData O.res P.L.A hV hp pAR).letter :=
  O.corner_projection_letter_at P.L.A hV hp pAR (pt false) (P.left.flips false) l _ rfl P.rightCorner.j_hom pDR
    P.rightCorner.j_block (O.cornerPos_central hV (P.left.flips false) _)

/-- **`F(J_R)` carries the unit of `F(D_R)` to `h_L^(-1/2)` times the unit of `N'`** (`J_R 1_T = h_L^(-1/2) 1_q`). -/
theorem mirrorJ_unit (i' : Fin (O.n + 2)) (hi' : O.sort i' = e false) :
    (P.R.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.unit ≫ P.mirrorJ O hV hp pDR pAR =
      P.R.classScale • P.L.unitAR O hV hp pAR := by
  have hA := letterUnit_eq O.res P.R.D coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic P.R.D P.R.D_magic) (hom_onesCol P.R.D P.R.D_rowUnit) pDR
    (passesCarrier_unitC O.res hV hp)
  have hJ1 : carrierHom O.res hV hp (hom_onesCol P.R.D P.R.D_rowUnit) (passesCarrier_unitC O.res hV hp) pDR ≫
      P.mirrorJ O hV hp pDR pAR =
      P.R.classScale •
        carrierHom O.res hV hp (hom_onesCol P.L.A P.L.A_rowUnit) (passesCarrier_unitC O.res hV hp) pAR := by
    unfold mirrorJ openedIsometry
    rw [carrierHom_comp, carrierHom_congr O.res hV hp _
      ((hom_onesCol P.L.A P.L.A_rowUnit).smul P.R.classScale) P.rightCorner.j_ones]
    exact carrierHom_smul O.res hV hp _ _ _ _ _
  refine (congrArg (· ≫ P.mirrorJ O hV hp pDR pAR) hA).trans ?_
  rw [Category.assoc, hJ1, Linear.comp_smul]

/-- **`ζ` carries the product of the unit of `calA` and `c` times the unit of `N'` to `c` times the unit of the
S-host.** -/
theorem hostZeta_unit_smul (i : Fin (O.n + 2)) (hi : O.sort i = e true) (c : ℂ) :
    (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫
        ((P.L.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.unit ⊗ₘ (c • P.L.unitAR O hV hp pAR)) ≫
        P.L.hostZeta O hV hp pDL pAR =
      c • (P.L.shoreHost O hV hp i pDL pAR pL1 pLv hi).Z.unit := by
  have h := P.L.hostZeta_unit O hV hp i pDL pAR pL1 pLv hi
  have ht : (P.L.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.unit ⊗ₘ (c • P.L.unitAR O hV hp pAR) =
      c • ((P.L.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.unit ⊗ₘ P.L.unitAR O hV hp pAR) :=
    Chains.tensorHom_smul_comm c _ _
  exact (congrArg (fun x => (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ x ≫ P.L.hostZeta O hV hp pDL pAR)
    ht).trans ((congrArg ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ·) (Linear.smul_comp _ _ _ c _ _)).trans
      ((Linear.comp_smul _ _ _ _ c _).trans (congrArg (c • ·) h)))

/-- The left positions are self-adjoint. -/
theorem leftPosS_sa (l : Fin (F.slotCount O.sort (e false))) :
    Chains.BimCat.adj (P.leftPosS O hV l) = P.leftPosS O hV l :=
  Chains.BimCat.adj_centralUnit _ _ (O.cornerPos_star hV (P.left.flips false) _)

/-- The right positions are self-adjoint. -/
theorem rightPosS_sa (j : Fin (F.slotCount O.sort (e true))) :
    Chains.BimCat.adj (P.rightPosS O hV j) = P.rightPosS O hV j :=
  Chains.BimCat.adj_centralUnit _ _ (O.cornerPos_star hV (P.left.flips true) _)

/-- **The inputs at the cell `c = (l, r)`** (Lemma 15.16): the left shore at the right position of the slot `r`, the
mirror shore at the left position of the slot `l`. -/
abbrev pairPreAt (c : Fin (F.slotCount O.sort (e false)) × Fin (F.slotCount O.sort (e true))) :
    ReadWords.SupportPairPre (Chains.BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) Chains.BimCat.allMaps :=
  P.pairPre O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (F.slotAt O.sort (e true) c.2) (F.slotAt O.sort (e false) c.1)
    (F.sort_slotAt (e true) c.2) (F.sort_slotAt (e false) c.1)

variable (hGc : Carrier.Hom (P.L.D.tensor P.L.A) (P.L.Wv.tensor P.L.W) P.gc)

/-- **The corner chart at the cell `c`** (Lemma 15.16): `χ = (j_P ⊗ j_Q) ζ G` with
`j_P` the matching corner of the left shore at the right position of the slot `r`, `j_Q` the matching corner of the
mirror shore at the left position of the slot `l` followed by `F(J_R)`, `ζ` the tensor comparison of the host, and
`G` the host chart on `W Wᵛ` and on `Wᵛ W` (the conjugate chart `G'_L`, natural for the codes by `hGc`). -/
def pairCornerChart (c : Fin (F.slotCount O.sort (e false)) × Fin (F.slotCount O.sort (e true))) :
    (P.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).CornerChart c :=
  Chains.BimCat.pairPreT_cornerChart
    (P.shorePkgsL O hV hp (F.slotAt O.sort (e true) c.2) pDL pAR pL1 pLv pAL (F.sort_slotAt (e true) c.2))
    (P.shoreSquaresL O hV hp (F.slotAt O.sort (e true) c.2) pDL pAR pL1 pLv pAL (F.sort_slotAt (e true) c.2))
    (P.shorePkgsR O hV hp (F.slotAt O.sort (e false) c.1) pDR pAL pR1 pRv pAR (F.sort_slotAt (e false) c.1))
    (P.shoreSquaresR O hV hp (F.slotAt O.sort (e false) c.1) pDR pAL pR1 pRv pAR (F.sort_slotAt (e false) c.1))
    (P.srcWire O hV hp pR1 pL1) (P.srcWire_iso O hV hp pR1 pL1) (P.srcWire_coiso O hV hp pR1 pL1)
    (P.shoreSeedR_srcWire O hV hp pR1 pL1) (P.leftPosS_comp O hV) (P.rightPosS_comp O hV) (P.sum_leftPosS O hV)
    (P.sum_rightPosS O hV) c rfl
    (P.L.hostZeta O hV hp pDL pAR) (P.L.hostZeta_iso O hV hp pDL pAR) (P.L.hostZeta_coiso O hV hp pDL pAR)
    (P.R.classScale • P.L.unitAR O hV hp pAR) P.R.classScale (hadamardClassScale_ne_zero' _)
    (P.hostZeta_unit_smul O hV hp pDL pAR pL1 pLv (F.slotAt O.sort (e true) c.2) (F.sort_slotAt (e true) c.2) _)
    ((P.shorePkgsR O hV hp (F.slotAt O.sort (e false) c.1) pDR pAL pR1 pRv pAR (F.sort_slotAt (e false) c.1)).cornerMap ≫
      P.mirrorJ O hV hp pDR pAR)
    ((P.shorePkgsR O hV hp (F.slotAt O.sort (e false) c.1) pDR pAL pR1 pRv pAR
      (F.sort_slotAt (e false) c.1)).cornerMap_comp_iso _ (P.mirrorJ_iso O hV hp pDR pAR))
    ((congrArg (lact (P.rightPosS O hV c.2) (carrierData O.res P.L.A hV hp pAR).letter ≫ ·)
      ((P.shorePkgsR O hV hp (F.slotAt O.sort (e false) c.1) pDR pAL pR1 pRv pAR
        (F.sort_slotAt (e false) c.1)).cornerMap_comp_range _ (P.mirrorJ_corner O hV hp pDR pAR c.1))).trans
      (lact_cut2_of_central (P.rightPosS_NR O hV hp pAR c.2) (P.rightPosS_idem O hV c.2)))
    ((P.shorePkgsR O hV hp (F.slotAt O.sort (e false) c.1) pDR pAL pR1 pRv pAR
      (F.sort_slotAt (e false) c.1)).cornerMap_comp_unit _
      (P.mirrorJ_unit O hV hp pDR pAL pAR pR1 pRv (F.slotAt O.sort (e false) c.1) (F.sort_slotAt (e false) c.1)))
    (P.L.shoreConjChart O hV hp (F.slotAt O.sort (e true) c.2) pDL pAR pL1 pLv hGc)
    (P.L.shoreConjChart_iso O hV hp (F.slotAt O.sort (e true) c.2) pDL pAR pL1 pLv hGc P.gc_iso)
    (P.L.shoreConjChart_range O hV hp (F.slotAt O.sort (e true) c.2) pDL pAR pL1 pLv hGc P.gc_iso P.trace_Ev
      (F.sort_slotAt (e true) c.2))
    (chartUnitScale (Fin q) P.left.S) P.L.scale_ne
    ((congrArg (· ≫ P.L.shoreConjChart O hV hp (F.slotAt O.sort (e true) c.2) pDL pAR pL1 pLv hGc)
      (P.L.shoreHost_Z_unit O hV hp (F.slotAt O.sort (e true) c.2) pDL pAR pL1 pLv
        (F.sort_slotAt (e true) c.2))).trans
      (P.L.shoreConjChart_unit O hV hp (F.slotAt O.sort (e true) c.2) pDL pAR pL1 pLv hGc P.gc_unit))

/-- **The maps `Ψ` at the cell `c`** (Section 44, Lemma 15.16): the cut at `c`
followed by the adjoint of the corner chart at `c` (`pairCornerChart`), for the self-adjoint positions. -/
def pairPsiData (c : Fin (F.slotCount O.sort (e false)) × Fin (F.slotCount O.sort (e true))) :
    (P.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).PsiData c :=
  (P.pairCornerChart O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c).psiData
    (fun c' => Chains.BimCat.pos_adj_of (P.leftPosS_sa O hV) (P.rightPosS_sa O hV) c')

end ShorePair

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pAR : CPass O.res V M.AR)
  (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)

/-! ### The matching corner of the mirror shore inside `N'` -/

/-- **The opened fine incidence of the mirror shore** `F(J_R) : F(D_R) → N' = F(A_R)`. -/
abbrev mirrorJ : (carrierData O.res M.DR hV hp pDR).letter ⟶ (carrierData O.res M.AR hV hp pAR).letter :=
  M.toPair.mirrorJ O hV hp pDR pAR

/-- The left positions are self-adjoint. -/
theorem leftPosS_sa (l : Fin (M.outerFamily.slotCount O.sort false)) :
    Chains.BimCat.adj (M.leftPosS O hV l) = M.leftPosS O hV l :=
  M.toPair.leftPosS_sa O hV l

/-- The right positions are self-adjoint. -/
theorem rightPosS_sa (j : Fin (M.outerFamily.slotCount O.sort true)) :
    Chains.BimCat.adj (M.rightPosS O hV j) = M.rightPosS O hV j :=
  M.toPair.rightPosS_sa O hV j

/-! ### The maps `Ψ` at a cell -/

/-- **The inputs at the cell `c = (l, r)`** (Lemma 15.16): the left shore at the right position of the slot `r`, the
mirror shore at the left position of the slot `l`. -/
abbrev pairPreAt (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true)) :
    ReadWords.SupportPairPre (Chains.BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) Chains.BimCat.allMaps :=
  M.toPair.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c

variable (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
  (outerChartL ((core D.presentation).map star) (fineIncidence charts.right)))

/-- **The corner chart at the cell `c`** (Lemma 15.16): `χ = (j_P ⊗ j_Q) ζ G` with
`j_P` the matching corner of the left shore at the right position of the slot `r`, `j_Q` the matching corner of the
mirror shore at the left position of the slot `l` followed by `F(J_R)`, `ζ` the tensor comparison of the host, and
`G` the host chart on `W Wᵛ` and on `Wᵛ W` (the conjugate chart `G'_L`). -/
def pairCornerChart (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true)) :
    (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).CornerChart c :=
  M.toPair.pairCornerChart O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c

/-- **The maps `Ψ` at the cell `c`** (Section 44, Lemma 15.16): the cut at `c`
followed by the adjoint of the corner chart at `c` (`pairCornerChart`), for the self-adjoint positions. -/
def pairPsiData (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true)) :
    (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).PsiData c :=
  M.toPair.pairPsiData O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c

/-- **The chart data at the cell `c` in the opened category** (Section 44): the algebra `N = F(A_L)`,
the algebra `N' = F(A_R)` from the charts `(U ⊗ Ū) Δ`, `(Ū ⊗ U) Δ` of the sources of the mirror shore, the fullness
of the left positions and the centrality of the right positions in `N'` (Lemma 15.16), and the maps `Ψ` at `c`. -/
def pairChartPre (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true)) :
    (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).ChartPre c :=
  M.chartPreT O hV hp pAL pL1 pLv pAR (M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom)
    (M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom)
    (M.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv pAL
      (M.outerFamily.sort_slotAt true c.2))
    (M.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv pAL
      (M.outerFamily.sort_slotAt true c.2))
    (M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt false c.1))
    (M.shoreSquaresR O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt false c.1))
    (M.srcWire O hV hp pR1 pL1) (M.srcWire_iso O hV hp pR1 pL1) (M.srcWire_coiso O hV hp pR1 pL1)
    (M.shoreSeedR_srcWire O hV hp pR1 pL1) (M.leftPosS_comp O hV) (M.rightPosS_comp O hV) (M.sum_leftPosS O hV)
    (M.sum_rightPosS O hV) (M.shore_fullR O hV hp pAR) (M.rightPosS_NR O hV hp pAR) c
    (M.pairPsiData O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c)

/-! ### The corner chart as the chart of the curried actions (Lemma 15.16: `G_L(x ⊗ y) = a^(1/2) P_x Q_y`) -/

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
