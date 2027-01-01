module

public import SymPlGH.Evaluation.Odd.Structure.ShoreCornerAt
public import SymPlGH.Evaluation.Odd.Structure.ShoreChartHost
public import SymPlGH.Evaluation.Odd.Chains.HostMixedCorner
public import SymPlGH.Evaluation.Odd.Fine.OpenedConj
public import SymPlGH.Evaluation.Odd.Chains.ShoreCorner
public import SymPlGH.Evaluation.Odd.Chains.ShoreRealize
public import SymPlGH.Evaluation.Odd.Structure.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# A chart of one shore read in the S-host of another (Section 15)

Lemma 15.16 (the host map `s : E_p = M Mᵛ →
F(Z_R)` of the chart `G_L`), Lemma 15.16 (the source identification `H : V_(R,-1) → V`, its
conjugate on the duals), Lemma 15.16 (for the mixed pair the
realised passage is used).

For two shores `σ`, `τ` over the same opening, at slots `i`, `i'`, with their host maps `s_σ`, `s_τ` and the cuts
`ι_σ`, `ι_τ` of their wires, and a unitary natural map `f : W_τ → W_σ` with conjugate `f' = f̄ : Wᵛ_τ → Wᵛ_σ`:

* `copyCap_conj`: the COPY cap carries `f̄ ⊗ 1` to `1 ⊗ f^*`;
* `ShoreSide.mixed_factor`: on maps `x` into `F(D_τ ⊗ A_τ)` fixed by both positions on both sides, the chart
  `x s_τ^* (ι_τ F(f) ⊗ conj (ι_τ F(f)))` lies in the cut `ι_σ ⊗ conj ι_σ` of the other wire;
* `ShoreSide.mixed_hostMap`: **read in the host of `σ`, that chart is the opening of
  `Θ = G_σ^* (f ⊗ f̄) G_τ`**;
* `ShoreSide.mixed_unit`: on the unit slice `D_τ ⊗ u` of the host of `τ`, `F(Θ)` is the slice `u ⊗ A_σ` of the host
  of `σ` after the opening of `θ`, for `Θ (1 ⊗ u) = (u ⊗ 1) θ`;
* `ShoreSide.mixed_chart_host`, `ShoreSide.mixed_chart_factor`: **on a corner `j` cut by a central `e` below both
  positions, the chart of `τ` in the host of `σ` is the slice `u ⊗ A_σ` after the opening of `θ`**, and it lies in
  the cut of the wire of `σ`;
* `tensorOpened_slide`: a passage keeping the range of a natural map opens to one keeping the range of its opening;
* `ShoreSide.incD_actChart`: the host chart of a shore on a corner of its probe.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

/-- **The COPY cap carries `f̄ ⊗ 1` to `1 ⊗ f^*`**: the transpose of `f` for the coordinate cap. -/
theorem copyCap_conj {I : Type} [Fintype I] [DecidableEq I] (f : Matrix I I ℂ) :
    (Carrier.onesRow I * (coordinateCopy (C := I))ᴴ) * (f.map star ⊗ₖ (1 : Matrix I I ℂ)) =
      (Carrier.onesRow I * (coordinateCopy (C := I))ᴴ) * ((1 : Matrix I I ℂ) ⊗ₖ fᴴ) := by
  have hc : ∀ u (c d : I), (Carrier.onesRow I * (coordinateCopy (C := I))ᴴ) u (c, d) = if c = d then 1 else 0 := by
    intro u c d
    rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · by_cases h : c = d
      · subst h; simp [Carrier.onesRow, coordinateCopy]
      · simp [Carrier.onesRow, coordinateCopy, h, Ne.symm h]
    · intro w _ hw; simp [coordinateCopy, Ne.symm hw]
    · simp
  ext u ⟨a, b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hc, kroneckerMap_apply, Matrix.one_apply, map_apply, conjTranspose_apply, ite_mul, one_mul, zero_mul]
  simp

section Slide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {n : ℕ} {sort : Fin (n + 2) → σ'}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **A passage keeping the range of a natural map opens to a passage keeping the range of its opening**: from
`s (1 ⊗ θ) = (θ ⊗ 1) g`, `(1 ⊗ F(θ)) F(s) = F(g) (F(θ) ⊗ 1)`. -/
theorem tensorOpened_slide {P : F.Carrier X} {Q : F.Carrier Y} {B : F.Carrier Z} {s : Matrix (Y × X) (X × Y) ℂ}
    (hs : Carrier.Hom (P.tensor Q) (Q.tensor P) s) {θ : Matrix Y Z ℂ} (hθ : Carrier.Hom B Q θ)
    {g : Matrix (Z × X) (X × Z) ℂ} (hg : Carrier.Hom (P.tensor B) (B.tensor P) g)
    (slide : s * ((1 : Matrix X X ℂ) ⊗ₖ θ) = (θ ⊗ₖ (1 : Matrix X X ℂ)) * g)
    (pP : CPass R V P) (pQ : CPass R V Q) (pB : CPass R V B) (pPQ : CPass R V (P.tensor Q))
    (pQP : CPass R V (Q.tensor P)) (pPB : CPass R V (P.tensor B)) (pBP : CPass R V (B.tensor P)) :
    (FO R hV hp P pP ◁ carrierHom R hV hp hθ pB pQ) ≫ tensorOpened R hV hp hs pP pQ pPQ pQ pP pQP =
      tensorOpened R hV hp hg pP pB pPB pB pP pBP ≫ (carrierHom R hV hp hθ pB pQ ▷ FO R hV hp P pP) := by
  apply (cancel_mono (carrierTensorIso R Q P hV hp pQ pP pQP).hom).mp
  unfold tensorOpened
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% (nat_right P hθ pP pB pQ pPB pPQ), nat_left P hθ pB pQ pP pBP pQP, Iso.inv_hom_id_assoc,
    carrierHom_comp, carrierHom_comp]
  congr 1
  apply carrierHom_congr
  exact slide

end Slide

/-- A map fixed by a position on both sides stays fixed after any map. -/
theorem comp_unitLeft_unitRight {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (z : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) {A X Y : BimCat F} (x : A ⟶ X) (M : X ⟶ Y)
    (hxL : x ≫ unitLeft z X = x) (hxR : x ≫ unitRight z X = x) :
    (x ≫ M) ≫ (unitLeft z Y ≫ unitRight z Y) = x ≫ M := by
  have h1 : M ≫ unitLeft z Y = unitLeft z X ≫ M := (unitLeft_natural z M).symm
  have h2 : M ≫ unitRight z Y = unitRight z X ≫ M := (unitRight_natural z M).symm
  calc (x ≫ M) ≫ (unitLeft z Y ≫ unitRight z Y) = (x ≫ (M ≫ unitLeft z Y)) ≫ unitRight z Y := by
        simp only [Category.assoc]
    _ = x ≫ M := by rw [h1, ← Category.assoc, hxL, Category.assoc, h2, ← Category.assoc, hxR]

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ τ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i i' : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)
  (pD' : CPass O.res V τ.D) (pA' : CPass O.res V τ.A) (pW' : CPass O.res V τ.W) (pWv' : CPass O.res V τ.Wv)
  {f : Matrix (Fin q) (Fin q) ℂ} (hf : Carrier.Hom τ.W σ.W f) (hf' : Carrier.Hom τ.Wv σ.Wv (f.map star))
  {B : BimCat (cornerRefFrobenius hV)}
  (x : B ⟶ (carrierData O.res (τ.D.tensor τ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD' pA')).letter)

open scoped Notation.ισ_ιτ_etc

include hf' in
/-- **The chart of `τ`, carried to the wire of `σ`, lies in the cut of that wire** (Lemma 15.16): for `x` fixed by
the position of `σ` on both sides. -/
theorem mixed_factor (hxL : x ≫ unitLeft (σ.posUnit O hV i) _ = x) (hxR : x ≫ unitRight (σ.posUnit O hV i) _ = x) :
    (jT) ≫ ((BimCat.adj (ισ) ≫ (ισ)) ⊗ₘ (BimCat.adj (BimCat.conjHom (ισ)) ≫ BimCat.conjHom (ισ))) = jT := by
  have hP : (BimCat.adj (ισ) ≫ (ισ)) ⊗ₘ (BimCat.adj (BimCat.conjHom (ισ)) ≫ BimCat.conjHom (ισ)) =
      unitLeft (σ.posUnit O hV i) _ ≫ unitRight (σ.posUnit O hV i) _ := by
    rw [BimCat.cutι_range, BimCat.conjHom_cutι_range, MonoidalCategory.tensorHom_def, unitLeft_whiskerRight,
      ← BimCat.unitRight_tensor_bim]
  rw [hP]
  exact comp_unitLeft_unitRight _ x _ hxL hxR

open scoped Notation.pUc

set_option hygiene false in
local notation "dCHσ" => dualCarrierHom O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv (pUc)
  (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
  (passesCarrier_tensor O.res hV hp _ _ (pUc) pW) (passesCarrier_tensor O.res hV hp _ _ pW (pUc))
  (passesCarrier_tensor O.res hV hp _ _ (pUc) pWv) (passesCarrier_tensor O.res hV hp _ _ pWv (pUc))
  (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
  (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
  (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
  (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
  copy_snake_left copy_snake_right

set_option hygiene false in
local notation "dCHτ" => dualCarrierHom O.res hV hp τ.W τ.Wv τ.cap_hom τ.cup_hom pW' pWv' (pUc)
  (passesCarrier_tensor O.res hV hp _ _ pW' pWv') (passesCarrier_tensor O.res hV hp _ _ pWv' pW')
  (passesCarrier_tensor O.res hV hp _ _ (pUc) pW') (passesCarrier_tensor O.res hV hp _ _ pW' (pUc))
  (passesCarrier_tensor O.res hV hp _ _ (pUc) pWv') (passesCarrier_tensor O.res hV hp _ _ pWv' (pUc))
  (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW' pWv') pW')
  (passesCarrier_tensor O.res hV hp _ _ pW' (passesCarrier_tensor O.res hV hp _ _ pWv' pW'))
  (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv' pW') pWv')
  (passesCarrier_tensor O.res hV hp _ _ pWv' (passesCarrier_tensor O.res hV hp _ _ pW' pWv'))
  copy_snake_left copy_snake_right

set_option hygiene false in
local notation "Φσ" => carrierTensorIso O.res σ.W σ.Wv hV hp pW pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv)

set_option hygiene false in
local notation "Φτ" => carrierTensorIso O.res τ.W τ.Wv hV hp pW' pWv' (passesCarrier_tensor O.res hV hp _ _ pW' pWv')

set_option hygiene false in
local notation "Gσ" => carrierHom O.res hV hp σ.chart_hom (passesCarrier_tensor O.res hV hp _ _ pD pA)
  (passesCarrier_tensor O.res hV hp _ _ pW pWv)

set_option hygiene false in
local notation "Gτ" => carrierHom O.res hV hp τ.chart_hom (passesCarrier_tensor O.res hV hp _ _ pD' pA')
  (passesCarrier_tensor O.res hV hp _ _ pW' pWv')

/-- The S-host map of a shore is the tensor product of the chart inclusions (the second one
    conjugated and followed by `dCH`), followed by the comparison `Φ` and then the adjoint of `G`. -/
theorem shoreHostMap_eq : σ.shoreHostMap O hV hp i pD pA pW pWv =
    ((ισ) ⊗ₘ (BimCat.conjHom (ισ) ≫ dCHσ)) ≫ (Φσ).hom ≫ BimCat.adj (Gσ) := by
  change (((ισ) ⊗ₘ (BimCat.conjHom (ισ) ≫ dCHσ)) ≫ (Φσ).hom) ≫ BimCat.adj (Gσ) = _
  rw [Category.assoc]

/-- The adjoint of the S-host map of a shore is `G`, followed by the inverse of the comparison `Φ`,
    followed by the tensor product of the adjoints of the chart inclusions. -/
theorem adj_shoreHostMap_eq : BimCat.adj (τ.shoreHostMap O hV hp i' pD' pA' pW' pWv') =
    (Gτ) ≫ (Φτ).inv ≫ (BimCat.adj (ιτ) ⊗ₘ (BimCat.adj (dCHτ) ≫ BimCat.adj (BimCat.conjHom (ιτ)))) := by
  rw [shoreHostMap_eq τ O hV hp i' pD' pA' pW' pWv', BimCat.adj_comp_bim', BimCat.adj_comp_bim',
    BimCat.adj_adj_host, BimCat.adj_tensorHom_bim, BimCat.adj_comp_bim', Category.assoc]
  rfl

include hf' in
/-- **The chart of `τ` carried to the wire of `σ` and read in the host of `σ` is the opening of
`Θ = G_σ^* (f ⊗ f̄) G_τ`** (Lemma 15.16), on maps fixed by both positions on both sides. -/
theorem mixed_hostMap (hfu : fᴴ * f = 1) (hfc : f * fᴴ = 1)
    (hxL : x ≫ unitLeft (σ.posUnit O hV i) _ = x) (hxR : x ≫ unitRight (σ.posUnit O hV i) _ = x)
    (hxL' : x ≫ unitLeft (τ.posUnit O hV i') _ = x) (hxR' : x ≫ unitRight (τ.posUnit O hV i') _ = x) :
    ((jT) ≫ (BimCat.adj (ισ) ⊗ₘ BimCat.adj (BimCat.conjHom (ισ)))) ≫ σ.shoreHostMap O hV hp i pD pA pW pWv =
      x ≫ carrierHom O.res hV hp ((τ.chart_hom.comp (hf.kron hf')).comp σ.chart_hom.adjoint)
        (passesCarrier_tensor O.res hV hp _ _ pD' pA') (passesCarrier_tensor O.res hV hp _ _ pD pA) := by
  have e1 : (BimCat.adj (ισ) ⊗ₘ BimCat.adj (BimCat.conjHom (ισ))) ≫ σ.shoreHostMap O hV hp i pD pA pW pWv =
      ((BimCat.adj (ισ) ≫ (ισ)) ⊗ₘ (BimCat.adj (BimCat.conjHom (ισ)) ≫ BimCat.conjHom (ισ))) ≫
        (_ ◁ dCHσ) ≫ (Φσ).hom ≫ BimCat.adj (Gσ) := by
    rw [shoreHostMap_eq σ O hV hp i pD pA pW pWv, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.assoc]
  have hfac := mixed_factor σ τ O hV hp i i' pW pD' pA' pW' pWv' hf hf' x hxL hxR
  have hconj := dualCarrierHom_conj O.res hV hp τ.W τ.Wv σ.W σ.Wv τ.cap_hom τ.cup_hom σ.cap_hom σ.cup_hom pW' pWv'
    (pUc) (passesCarrier_tensor O.res hV hp _ _ pW' pWv') (passesCarrier_tensor O.res hV hp _ _ pWv' pW')
      (passesCarrier_tensor O.res hV hp _ _ (pUc) pW') (passesCarrier_tensor O.res hV hp _ _ pW' (pUc))
      (passesCarrier_tensor O.res hV hp _ _ (pUc) pWv') (passesCarrier_tensor O.res hV hp _ _ pWv' (pUc))
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW' pWv') pW') (passesCarrier_tensor
      O.res hV hp _ _ pW' (passesCarrier_tensor O.res hV hp _ _ pWv' pW')) (passesCarrier_tensor O.res hV hp _ _
      (passesCarrier_tensor O.res hV hp _ _ pWv' pW') pWv') (passesCarrier_tensor O.res hV hp _ _ pWv'
      (passesCarrier_tensor O.res hV hp _ _ pW' pWv'))
    copy_snake_left copy_snake_right pW pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res
      hV hp _ _ pWv pW) (passesCarrier_tensor O.res hV hp _ _ (pUc) pW) (passesCarrier_tensor O.res hV hp _ _ pW
      (pUc)) (passesCarrier_tensor O.res hV hp _ _ (pUc) pWv) (passesCarrier_tensor O.res hV hp _ _ pWv (pUc))
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW) (passesCarrier_tensor
      O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW)) (passesCarrier_tensor O.res hV hp _ _
      (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv) (passesCarrier_tensor O.res hV hp _ _ pWv
      (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right hf hf' (passesCarrier_tensor O.res hV hp _ _ pWv' pW) hfu hfc
    (map_star_conjTranspose_mul f hfu) (map_star_mul_conjTranspose f hfc) (copyCap_conj f)
  have hUτ : unitLeft (τ.posUnit O hV i') (carrierData O.res τ.W hV hp pW').letter ⊗ₘ
      unitRight (τ.posUnit O hV i') (carrierData O.res τ.Wv hV hp pWv').letter =
      unitLeft (τ.posUnit O hV i') _ ≫ unitRight (τ.posUnit O hV i') _ := by
    rw [MonoidalCategory.tensorHom_def, unitLeft_whiskerRight, ← BimCat.unitRight_tensor_bim]
  have c1 : BimCat.adj (ιτ) ≫ ((ιτ) ≫ (sw)) ≫ 𝟙 _ = unitLeft (τ.posUnit O hV i') _ ≫ (sw) := by
    rw [Category.comp_id, ← Category.assoc, BimCat.cutι_range]
  have c2 : (BimCat.adj (dCHτ) ≫ BimCat.adj (BimCat.conjHom (ιτ))) ≫ BimCat.conjHom ((ιτ) ≫ (sw)) ≫ dCHσ =
      unitRight (τ.posUnit O hV i') _ ≫ carrierHom O.res hV hp hf' pWv' pWv := by
    rw [BimCat.conjHom_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (BimCat.adj (BimCat.conjHom (ιτ))) (BimCat.conjHom (ιτ)), BimCat.conjHom_cutι_range,
      ← Category.assoc (BimCat.adj (dCHτ)), ← unitRight_natural, Category.assoc, hconj]
  have hmid : (BimCat.adj (ιτ) ⊗ₘ (BimCat.adj (dCHτ) ≫ BimCat.adj (BimCat.conjHom (ιτ)))) ≫
      (((ιτ) ≫ (sw)) ⊗ₘ BimCat.conjHom ((ιτ) ≫ (sw))) ≫ (_ ◁ dCHσ) =
      (unitLeft (τ.posUnit O hV i') _ ≫ unitRight (τ.posUnit O hV i') _) ≫
        ((sw) ⊗ₘ carrierHom O.res hV hp hf' pWv' pWv) := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, c1, c2, ← MonoidalCategory.tensorHom_comp_tensorHom, hUτ]
  have hnat := carrierTensorIso_natural O.res hV hp hf hf' pW' pWv' (passesCarrier_tensor O.res hV hp _ _ pW' pWv')
    pW pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv)
  have hadj : BimCat.adj (Gσ) = carrierHom O.res hV hp σ.chart_hom.adjoint (passesCarrier_tensor O.res hV hp _ _ pW pWv)
      (passesCarrier_tensor O.res hV hp _ _ pD pA) :=
    adj_carrierHom O.res hV hp σ.chart_hom _ _
  calc ((jT) ≫ (BimCat.adj (ισ) ⊗ₘ BimCat.adj (BimCat.conjHom (ισ)))) ≫ σ.shoreHostMap O hV hp i pD pA pW pWv
      = (jT) ≫ (((BimCat.adj (ισ) ≫ (ισ)) ⊗ₘ (BimCat.adj (BimCat.conjHom (ισ)) ≫ BimCat.conjHom (ισ))) ≫
          (_ ◁ dCHσ) ≫ (Φσ).hom ≫ BimCat.adj (Gσ)) := by rw [Category.assoc, e1]
    _ = (jT) ≫ (_ ◁ dCHσ) ≫ (Φσ).hom ≫ BimCat.adj (Gσ) := by
        rw [← Category.assoc (jT), hfac]
    _ = x ≫ ((Gτ) ≫ (Φτ).inv) ≫ ((unitLeft (τ.posUnit O hV i') _ ≫ unitRight (τ.posUnit O hV i') _) ≫
          ((sw) ⊗ₘ carrierHom O.res hV hp hf' pWv' pWv)) ≫ (Φσ).hom ≫ BimCat.adj (Gσ) := by
        rw [adj_shoreHostMap_eq τ O hV hp i' pD' pA' pW' pWv']
        simp only [Category.assoc]
        rw [reassoc_of% hmid]
        rfl
    _ = (x ≫ ((Gτ) ≫ (Φτ).inv) ≫ (unitLeft (τ.posUnit O hV i') _ ≫ unitRight (τ.posUnit O hV i') _)) ≫
          ((sw) ⊗ₘ carrierHom O.res hV hp hf' pWv' pWv) ≫ (Φσ).hom ≫ BimCat.adj (Gσ) := by
        simp only [Category.assoc]
    _ = x ≫ (Gτ) ≫ (Φτ).inv ≫ ((sw) ⊗ₘ carrierHom O.res hV hp hf' pWv' pWv) ≫ (Φσ).hom ≫ BimCat.adj (Gσ) := by
        rw [← Category.assoc x, comp_unitLeft_unitRight _ x _ hxL' hxR']
        simp only [Category.assoc]
    _ = _ := by
        rw [← reassoc_of% hnat, Iso.inv_hom_id_assoc, hadj, carrierHom_comp_assoc, carrierHom_comp]


include hf' in
/-- **On the unit slice of the host of `τ`, the opening of `Θ` is the unit slice of the host of `σ` after the opening
of `θ`**, for `Θ (1 ⊗ u) = (u ⊗ 1) θ`. -/
theorem mixed_unit {θ : Matrix (Fin q) τ.S ℂ} (hθ : Carrier.Hom τ.D σ.A θ)
    (hmat : (σ.gᴴ * ((f ⊗ₖ f.map star) * τ.g)) *
        (((1 : Matrix τ.S τ.S ℂ) ⊗ₖ onesCol (Fin q)) * (Carrier.rightUnitorMat τ.S)ᴴ) =
      ((onesCol σ.S ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (Carrier.leftUnitorMat (Fin q))ᴴ) * θ) :
    (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA' ≫
        carrierHom O.res hV hp ((τ.chart_hom.comp (hf.kron hf')).comp σ.chart_hom.adjoint)
          (passesCarrier_tensor O.res hV hp _ _ pD' pA') (passesCarrier_tensor O.res hV hp _ _ pD pA) =
      carrierHom O.res hV hp hθ pD' pA ≫ (λ_ _).inv ≫
        (openedUnitOf (pUc) σ.D (hom_onesCol σ.D σ.D_rowUnit) pD ▷ _) ≫ σ.hostZeta O hV hp pD pA := by
  have pDU : CPass O.res V (τ.D.tensor (Carrier.unitC F)) := passesCarrier_tensor O.res hV hp _ _ pD' (pUc)
  have pUA : CPass O.res V ((Carrier.unitC F).tensor σ.A) := passesCarrier_tensor O.res hV hp _ _ (pUc) pA
  have hL := nat_right (hV := hV) (hp := hp) τ.D (hom_onesCol τ.A τ.A_rowUnit) pD' (pUc) pA' pDU
    (passesCarrier_tensor O.res hV hp _ _ pD' pA')
  have hL' := carrierTensorIso_rightUnit' O.res hV hp τ.D (pUc) pD' pDU
  have hR := nat_left (hV := hV) (hp := hp) σ.A (hom_onesCol σ.D σ.D_rowUnit) (pUc) pD pA pUA
    (passesCarrier_tensor O.res hV hp _ _ pD pA)
  have hR' := carrierTensorIso_leftUnit' O.res hV hp σ.A (pUc) pA pUA
  unfold unitAR openedUnitOf hostZeta
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hL, reassoc_of% hL', hR, reassoc_of% hR', carrierHom_comp, carrierHom_comp,
    carrierHom_comp, carrierHom_comp]
  apply carrierHom_congr
  simp only [Matrix.mul_assoc] at hmat ⊢
  exact hmat


include hf' in
/-- **The chart of `τ` on a corner, carried to the wire of `σ` and read in the host of `σ`, is the slice `u ⊗ A_σ`
after the opening of `θ`** (Lemma 15.16): for a corner `j` cut by a central `e` below both positions,
and `Θ (1 ⊗ u) = (u ⊗ 1) θ`. -/
theorem mixed_chart_host {E : BimCat (cornerRefFrobenius hV)} {e : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _}
    (j : E ⟶ FO O.res hV hp τ.D pD') (hji : j ≫ BimCat.adj j = 𝟙 E)
    (hjr : BimCat.adj j ≫ j = unitLeft e (FO O.res hV hp τ.D pD')) (hjc : UnitCommutes e (FO O.res hV hp τ.D pD'))
    (hpσ : σ.posUnit O hV i ≫ e = e) (hpτ : τ.posUnit O hV i' ≫ e = e) (hfu : fᴴ * f = 1) (hfc : f * fᴴ = 1)
    {θ : Matrix (Fin q) τ.S ℂ} (hθ : Carrier.Hom τ.D σ.A θ)
    (hmat : (σ.gᴴ * ((f ⊗ₖ f.map star) * τ.g)) *
        (((1 : Matrix τ.S τ.S ℂ) ⊗ₖ onesCol (Fin q)) * (Carrier.rightUnitorMat τ.S)ᴴ) =
      ((onesCol σ.S ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (Carrier.leftUnitorMat (Fin q))ᴴ) * θ) (c : ℂ) :
    (((c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA')) ≫
        BimCat.adj (τ.shoreHostMap O hV hp i' pD' pA' pW' pWv') ≫
          (((ιτ) ≫ (sw)) ⊗ₘ BimCat.conjHom ((ιτ) ≫ (sw)))) ≫
        (BimCat.adj (ισ) ⊗ₘ BimCat.adj (BimCat.conjHom (ισ)))) ≫ σ.shoreHostMap O hV hp i pD pA pW pWv =
      (c • (j ≫ carrierHom O.res hV hp hθ pD' pA)) ≫ (λ_ _).inv ≫
        (openedUnitOf (pUc) σ.D (hom_onesCol σ.D σ.D_rowUnit) pD ▷ _) ≫ σ.hostZeta O hV hp pD pA := by
  have hE : ∀ p : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _, p ≫ e = e →
      unitLeft p E = 𝟙 E ∧ unitRight p E = 𝟙 E :=
    fun p hp => corner_units (d := BimCat.bimMonoidalDagger) hp j hji hjr hjc
  set x := c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA') with hxdef
  have hxL : x ≫ unitLeft (σ.posUnit O hV i) _ = x := by
    rw [← unitLeft_natural, (hE _ hpσ).1, Category.id_comp]
  have hxR : x ≫ unitRight (σ.posUnit O hV i) _ = x := by
    rw [← unitRight_natural, (hE _ hpσ).2, Category.id_comp]
  have hxL' : x ≫ unitLeft (τ.posUnit O hV i') _ = x := by
    rw [← unitLeft_natural, (hE _ hpτ).1, Category.id_comp]
  have hxR' : x ≫ unitRight (τ.posUnit O hV i') _ = x := by
    rw [← unitRight_natural, (hE _ hpτ).2, Category.id_comp]
  rw [mixed_hostMap σ τ O hV hp i i' pD pA pW pWv pD' pA' pW' pWv' hf hf' x hfu hfc hxL hxR hxL' hxR', hxdef,
    Linear.smul_comp, Linear.smul_comp, Category.assoc, Category.assoc, Category.assoc,
    mixed_unit σ τ O hV hp pD pA pD' pA' hf hf' hθ hmat]
  simp only [Category.assoc]

include hf' in
/-- **The chart of `τ` on a corner, carried to the wire of `σ`, lies in the cut of that wire.** -/
theorem mixed_chart_factor {E : BimCat (cornerRefFrobenius hV)} {e : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _}
    (j : E ⟶ FO O.res hV hp τ.D pD') (hji : j ≫ BimCat.adj j = 𝟙 E)
    (hjr : BimCat.adj j ≫ j = unitLeft e (FO O.res hV hp τ.D pD')) (hjc : UnitCommutes e (FO O.res hV hp τ.D pD'))
    (hpσ : σ.posUnit O hV i ≫ e = e) (c : ℂ) :
    (((c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA')) ≫
        BimCat.adj (τ.shoreHostMap O hV hp i' pD' pA' pW' pWv') ≫
          (((ιτ) ≫ (sw)) ⊗ₘ BimCat.conjHom ((ιτ) ≫ (sw)))) ≫
        (BimCat.adj (ισ) ⊗ₘ BimCat.adj (BimCat.conjHom (ισ)))) ≫ ((ισ) ⊗ₘ BimCat.conjHom (ισ)) =
      (c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA')) ≫
        BimCat.adj (τ.shoreHostMap O hV hp i' pD' pA' pW' pWv') ≫
          (((ιτ) ≫ (sw)) ⊗ₘ BimCat.conjHom ((ιτ) ≫ (sw))) := by
  have hE := corner_units (d := BimCat.bimMonoidalDagger) hpσ j hji hjr hjc
  have hxL : (c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA')) ≫
      unitLeft (σ.posUnit O hV i) _ =
        c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA') := by
    rw [← unitLeft_natural, hE.1, Category.id_comp]
  have hxR : (c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA')) ≫
      unitRight (σ.posUnit O hV i) _ =
        c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA') := by
    rw [← unitRight_natural, hE.2, Category.id_comp]
  rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  exact mixed_factor σ τ O hV hp i i' pW pD' pA' pW' pWv' hf hf' _ hxL hxR

section Chart

variable (pN : CPass O.res V σ.N) (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi)

set_option hygiene false in
local notation "Sp" => σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi

/-- **The host chart on a corner of the probe** (Section 15): read on `j k^* e`, the left action of the corner
probe in the S-host chart is `q^(-1/2) j ρ⁻¹ (1 ⊗ u) ζ s^*`, for a corner `j` cut by `e` below the position. -/
theorem incD_actChart {E : BimCat (cornerRefFrobenius hV)} {e : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _}
    (j : E ⟶ (Sp).H.cA.obj) (hji : j ≫ BimCat.adj j = 𝟙 E)
    (hjr : BimCat.adj j ≫ j = unitLeft e (Sp).H.cA.obj) (hpe : σ.posUnit O hV i ≫ e = e) :
    (j ≫ BimCat.adj (Sp).H.k ≫ unitLeft e (Sp).H.E) ≫
        (Sp).actChart (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA) =
      hadamardClassScale (Fin q) • (j ≫ (ρ_ (Sp).H.cA.obj).inv ≫ ((Sp).H.cA.obj ◁ σ.unitAR O hV hp pA) ≫
        σ.hostZeta O hV hp pD pA ≫ BimCat.adj (Sp).H.s) := by
  have hje : j ≫ unitLeft e _ = j := by rw [← hjr, ← Category.assoc, hji, Category.id_comp]
  have hkr : BimCat.adj (Sp).H.k ≫ (Sp).H.k = unitLeft (Sp).H.p (Sp).H.cA.obj := (Sp).H.krange
  have h1 : (j ≫ BimCat.adj (Sp).H.k ≫ unitLeft e (Sp).H.E) ≫ (Sp).H.k = j := by
    rw [Category.assoc, Category.assoc, unitLeft_natural, ← Category.assoc (BimCat.adj (Sp).H.k), hkr,
      unitLeft_comp]
    change j ≫ unitLeft (σ.posUnit O hV i ≫ e) _ = j
    rw [hpe, hje]
  have e2 : (Sp).actChart (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA) =
      hadamardClassScale (Fin q) • ((Sp).H.k ≫ (ρ_ (Sp).H.cA.obj).inv ≫
        ((Sp).H.cA.obj ◁ σ.unitAR O hV hp pA) ≫ σ.hostZeta O hV hp pD pA ≫ BimCat.adj (Sp).H.s) := by
    unfold BimCat.ShorePackages.actChart BimCat.ShorePackages.kD
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    exact Linear.comp_smul _ _ _ _ _ _
  rw [e2, Linear.comp_smul, ← Category.assoc, h1]

end Chart

end ShoreSide

end SymPlGH.Evaluation.Odd
