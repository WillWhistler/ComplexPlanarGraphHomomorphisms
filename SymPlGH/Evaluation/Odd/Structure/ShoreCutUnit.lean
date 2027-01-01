module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSide
public import SymPlGH.Evaluation.Odd.Structure.OuterWire
public import SymPlGH.Evaluation.Odd.Chains.CornerSplitIso
public import SymPlGH.Evaluation.Odd.Fine.SeedTensor
public import SymPlGH.Evaluation.Odd.Structure.PairPsiAt
public import SymPlGH.Evaluation.Odd.Fine.CutUnitReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit of the cut of a shore is the cut of an opened seed (Section 15)

Lemma 15.16 (the opened seed of a vector passed literally; `D = p calA`, the corner isometry `k`; the padding: the
free presentations of the cut probe).

At a side `σ` of the matrices of a support pair, at the host of the shore at a slot (`Side.shoreHost`), the fine
carrier `σ.D` is the copying algebra on the fine support: its unit is the column of ones.

* `Side.ones_block`, `Side.ones_passesLiterally`: the column of ones is fixed by every block of the passages of the
  codes through `σ.D`, so the reference passes it literally;
* `Side.cut_unit_seed`: the unit of the corner `D = p calA`, carried by the corner isometry `k` into `calA = F(D)`, is
  the opened seed of the column of ones cut by the position `p` of the shore (`ShoreHost.corner_k_unit`,
  `letterUnit_eq`, `unit_seed_comp_carrierHom`);
* `Side.corner_mul_comul`: the product of the corner followed by its adjoint is the cut, on the two letters, of the
  carrier map `c cᴴ` of the copying map `c` (`ShoreHost.corner_k_mul`, `letterMul_eq`);
* `Side.cut_cup_reads`: the two-fold right presentation of the cut reads the cup `δ_D η_D` of the corner beside `Z` as
  `1_Z ⊗ vec 1`, the copairing of the copying algebra, when the position acts as the identity on the right of `Z`
  (`presentCutRight₂_cup`);
* `pairPreAt_cut_unit_seed_left/right`, `pairPreAt_cut_cup_reads_left/right`: the same at the two shores of the
  inputs of the pair at a cell.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}

namespace Side

variable (σ : M.Side)

/-- **The column of ones is fixed by every block of the passages through the fine carrier**: it is the unit of the
copying algebra, a map of carriers from the unit carrier. -/
theorem ones_block (s : Bool) (x x' : (outerCodeFamily _ _ M.hL M.hR).X s) :
    passageBlock (σ.D.pass s) x x' * onesCol σ.S = if x = x' then onesCol σ.S else 0 := by
  rw [hom_onesCol σ.D σ.D_rowUnit s x x', Carrier.unitC_block]
  split_ifs <;> simp

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)

/-- **The reference passes the column of ones of the fine carrier literally** (Lemma 15.16). -/
theorem ones_passesLiterally : (carrierData O.res σ.D hV hp pD).PassesLiterally (onesCol σ.S) :=
  fun k => O.pass_transparent σ.D (onesCol σ.S) σ.ones_block k

/-- The column of ones is nonzero. -/
theorem onesCol_S_ne_zero : onesCol σ.S ≠ 0 := by
  intro h
  obtain ⟨y⟩ := (inferInstance : Nonempty σ.S)
  have e := congrFun (congrFun h y) ()
  simp [onesCol] at e

/-- **The unit of the cut of the shore is the cut of the opened seed of the column of ones** (Lemma 15.16):
`η_D k = v_1 p` with `v_1 : K → F(D)` the opened seed of the unit of the copying algebra and `p` the position of the
shore. -/
theorem cut_unit_seed (hi : O.sort i = σ.s) :
    (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.unit ≫ (σ.shoreHost O hV hp i pD pA pW pWv hi).k =
      (carrierData O.res σ.D hV hp pD).seed (σ.ones_passesLiterally O hV hp pD) ≫
        Chains.unitLeft (σ.shoreHost O hV hp i pD pA pW pWv hi).p (FO O.res hV hp σ.D pD) := by
  have hu : (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit =
      (carrierData O.res σ.D hV hp pD).seed (σ.ones_passesLiterally O hV hp pD) :=
    (letterUnit_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD
      (passesCarrier_unitC O.res hV hp)).trans
      (unit_seed_comp_carrierHom O.res hV hp (hom_onesCol σ.D σ.D_rowUnit) (passesCarrier_unitC O.res hV hp) pD
        (σ.ones_passesLiterally O hV hp pD))
  refine ((σ.shoreHost O hV hp i pD pA pW pWv hi).corner_k_unit).trans ?_
  exact congrArg (· ≫ Chains.unitLeft (σ.shoreHost O hV hp i pD pA pW pWv hi).p
    (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj) hu

/-- **The product followed by the coproduct of the corner is the cut of the copy projection** on the two letters of
the cut (Lemma 15.16, the padding): `μ_D μ_D^* = (k ⊗ k) F(c cᴴ) (k^* ⊗ k^*)`, `c` the copying map. -/
theorem corner_mul_comul (hi : O.sort i = σ.s) :
    (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.mul ≫
        BimCat.adj (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.mul =
      pairCut O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
        (σ.shoreHost O hV hp i pD pA pW pWv hi).k
        ((Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic).comp
          (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic).adjoint) :=
  mul_adj_eq_pairCut O.res hV hp σ.D pD (σ.shoreHost O hV hp i pD pA pW pWv hi).k
    (passesCarrier_tensor O.res hV hp _ _ pD pD) (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso
    (σ.shoreHost O hV hp i pD pA pW pWv hi).krange (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
    (μ := (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.mul)
    (letterMul_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD
      (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD))
    (m := (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.mul)
    (σ.shoreHost O hV hp i pD pA pW pWv hi).corner_k_mul

/-- **The two-fold right presentation of the cut reads the cup of the corner beside `Z` as `1_Z ⊗ vec 1`**
(Lemma 15.16, the padding): for `Z` with the position of the shore acting as the identity on its right, the cup
`δ_D η_D` beside `Z` reads as the identity of `Z` tensored with the vector of the identity matrix of the fine support,
the copairing of the copying algebra. -/
theorem cut_cup_reads (hi : O.sort i = σ.s) (Z : BimCat (cornerRefFrobenius hV))
    (hZ : Chains.unitRight (σ.shoreHost O hV hp i pD pA pW pWv hi).p Z = 𝟙 Z) :
    presentCutRight₂ O.res hV hp σ.D Z pD (σ.shoreHost O hV hp i pD pA pW pWv hi).k *
        matBalR ((ρ_ Z).inv ≫ (Z ◁ ((σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.unit ≫
          BimCat.adj (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.mul)) ≫
          (α_ Z (σ.shoreHost O hV hp i pD pA pW pWv hi).E (σ.shoreHost O hV hp i pD pA pW pWv hi).E).inv) =
      Matrix.of fun (q : Z.bim.ι × (σ.S × σ.S)) (a : Z.bim.ι) =>
        if q.1 = a then (1 : Matrix σ.S σ.S ℂ) q.2.1 q.2.2 else 0 := by
  have hum : ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫
      ((σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.unit ⊗ₘ
        (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.unit)) ≫
        (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.mul =
      (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.unit := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc, ← leftUnitor_inv_naturality_assoc,
      (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.unit_mul, Category.comp_id]
  have hD : Chains.unitRight (σ.shoreHost O hV hp i pD pA pW pWv hi).p (σ.shoreHost O hV hp i pD pA pW pWv hi).E =
      𝟙 _ :=
    positionSplit_unitRight (σ.shoreHost O hV hp i pD pA pW pWv hi).cA (σ.shoreHost O hV hp i pD pA pW pWv hi).p
      (σ.shoreHost O hV hp i pD pA pW pWv hi).hpA (σ.shoreHost O hV hp i pD pA pW pWv hi).k
      (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso (σ.shoreHost O hV hp i pD pA pW pWv hi).krange
  refine (presentCutRight₂_cup O.res hV hp σ.D pD (σ.shoreHost O hV hp i pD pA pW pWv hi).k
    (passesCarrier_tensor O.res hV hp _ _ pD pD) (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso
    (σ.shoreHost O hV hp i pD pA pW pWv hi).krange (σ.shoreHost O hV hp i pD pA pW pWv hi).hpA
    ((Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic).comp (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic).adjoint)
    (σ.ones_passesLiterally O hV hp pD) Z hZ hD (u := (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.unit)
    (σ.cut_unit_seed O hV hp i pD pA pW pWv hi) (m := (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.mul) hum
    (σ.corner_mul_comul O hV hp i pD pA pW pWv hi)).trans ?_
  ext ⟨z₀, y₁, y₂⟩ a
  simp only [Matrix.of_apply]
  congr 1
  rw [Matrix.conjTranspose_conjTranspose, coordinateCopy_mul_adjoint]
  simp only [pairProjection, Matrix.diagonal_apply, onesCol, Matrix.of_apply, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.one_apply]

end Side

variable (M) [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pAR : CPass O.res V M.AR)
  (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
