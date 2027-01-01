module

public import SymPlGH.Decision.Spaces.Pair.ChartCupCentral
public import SymPlGH.Evaluation.Odd.Fine.HostTwist
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Odd.Chains.CornerSplitIso
public import SymPlGH.Core.CopyExchangeProjection

@[expose] public section

attribute [local simp] Function.swap

/-!
# Vacua invariant for the cups of twisted products, of opened COPY algebras and of descended corners
# (Lemmas 15.16 and 15.17)

Lemma 15.17 (the counit lives in grade zero: the copairing is invariant for the vacuum),
Lemma 15.16 (the fine host `D_R ⊗ D_L` with the product `(μ ⊗ μ)(I ⊗ τ ⊗ I)` and the unit
`η ⊗ η`), Section 15 (the vacuum `P_0` of each fine strand, and
`eP = Pe = e calA`).

* `Fine.cupInvariant_twist`: **the cup of a twisted product** `(c_R ⊗ c_L)(I ⊗ τ^* ⊗ I)` is invariant for `E_R ⊗ E_L`
  when `c_R`, `c_L` are invariant for `E_R`, `E_L` and `τ^*` passes `E_R` and `E_L` in their slots;
* `Fine.copy_cup_symm`: for a symmetric idempotent matrix `f`, the COPY cup `COPY 1` satisfies
  `(1 ⊗ f) COPY 1 = (f ⊗ f) COPY 1`;
* `Fine.carrierCup_cupInvariant`: **a matrix cup identity opens to the invariance of the opened cup**
  `F(u) F(μ)^*` for the opened map `F(f)`;
* `Chains.probeFineIncl_descend_cut`: **the descent of a map, read on the corner `e calA` of the descended probe, is
  the cut of the map it intertwines** through the corner isometry `k` (Section 15).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory Matrix SymPlGH.Decision.Spaces.Pair SymPlGH.CopyPartition
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Fine

section TwistCup

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The cup of a twisted product is invariant for the tensor of invariant projections passing the twist**:
for `c_R`, `c_L` invariant for `E_R`, `E_L` and `τ' : R ⊗ L → L ⊗ R` with `(E_R ⊗ 1) τ' = τ' (1 ⊗ E_R)` and
`(E_R ⊗ E_L) τ' = τ' (E_L ⊗ E_R)`, the cup `(c_R ⊗ c_L)(I ⊗ τ' ⊗ I)` is invariant for `E_R ⊗ E_L`. -/
theorem cupInvariant_twist {R L : C} {cR : 𝟙_ C ⟶ R ⊗ R} {cL : 𝟙_ C ⟶ L ⊗ L} {ER : R ⟶ R} {EL : L ⟶ L}
    (τ' : R ⊗ L ⟶ L ⊗ R) (hR : CupInvariant cR ER) (hL : CupInvariant cL EL)
    (h1 : (ER ⊗ₘ 𝟙 L) ≫ τ' = τ' ≫ (𝟙 L ⊗ₘ ER)) (h2 : (ER ⊗ₘ EL) ≫ τ' = τ' ≫ (EL ⊗ₘ ER)) :
    CupInvariant (((λ_ (𝟙_ C)).inv ≫ (cR ⊗ₘ cL)) ≫ twist R L τ') (ER ⊗ₘ EL) := by
  unfold CupInvariant at *
  have n1 := twist_natural τ' (𝟙 R) ER (𝟙 L) EL (𝟙 L) ER h1
  have n2 := twist_natural τ' ER ER EL EL EL ER h2
  have w : (R ⊗ L) ◁ (ER ⊗ₘ EL) = ((𝟙 R ⊗ₘ 𝟙 L) ⊗ₘ (ER ⊗ₘ EL)) := by
    rw [MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom]
  have wR : (𝟙 R ⊗ₘ ER) = R ◁ ER := MonoidalCategory.id_tensorHom _ _
  have wL : (𝟙 L ⊗ₘ EL) = L ◁ EL := MonoidalCategory.id_tensorHom _ _
  calc (((λ_ (𝟙_ C)).inv ≫ (cR ⊗ₘ cL)) ≫ twist R L τ') ≫ ((R ⊗ L) ◁ (ER ⊗ₘ EL))
      = (λ_ (𝟙_ C)).inv ≫ ((cR ≫ (R ◁ ER)) ⊗ₘ (cL ≫ (L ◁ EL))) ≫ twist R L τ' := by
        rw [w, Category.assoc, Category.assoc, ← n1, ← wR, ← wL, ← Category.assoc (cR ⊗ₘ cL),
          MonoidalCategory.tensorHom_comp_tensorHom]
    _ = (λ_ (𝟙_ C)).inv ≫ ((cR ≫ (ER ⊗ₘ ER)) ⊗ₘ (cL ≫ (EL ⊗ₘ EL))) ≫ twist R L τ' := by rw [hR, hL]
    _ = (((λ_ (𝟙_ C)).inv ≫ (cR ⊗ₘ cL)) ≫ twist R L τ') ≫ ((ER ⊗ₘ EL) ⊗ₘ (ER ⊗ₘ EL)) := by
        rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, n2]
        simp only [Category.assoc]

/-- **The cup of a twisted product through the adjoint of a passage passed by two self-adjoint projections in their
slots**: `(E_L ⊗ 1) τ = τ (1 ⊗ E_L)` and `(1 ⊗ E_R) τ = τ (E_R ⊗ 1)` for `τ : L ⊗ R → R ⊗ L` make the cup
`(c_R ⊗ c_L)(I ⊗ τ^* ⊗ I)` invariant for `E_R ⊗ E_L`. -/
theorem cupInvariant_twistedCup (d : MonoidalDagger C) {R L : C} {cR : 𝟙_ C ⟶ R ⊗ R} {cL : 𝟙_ C ⟶ L ⊗ L}
    {ER : R ⟶ R} {EL : L ⟶ L} (τ : L ⊗ R ⟶ R ⊗ L) (hR : CupInvariant cR ER) (hL : CupInvariant cL EL)
    (haR : d.adjoint ER = ER) (haL : d.adjoint EL = EL) (pL : (EL ▷ R) ≫ τ = τ ≫ (R ◁ EL))
    (pR : (L ◁ ER) ≫ τ = τ ≫ (ER ▷ L)) :
    CupInvariant (((λ_ (𝟙_ C)).inv ≫ (cR ⊗ₘ cL)) ≫ twist R L (d.adjoint τ)) (ER ⊗ₘ EL) := by
  have aR : (ER ▷ L) ≫ d.adjoint τ = d.adjoint τ ≫ (L ◁ ER) := by
    have h := congrArg d.adjoint pR
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, haR] at h
    exact h.symm
  have aL : (R ◁ EL) ≫ d.adjoint τ = d.adjoint τ ≫ (EL ▷ R) := by
    have h := congrArg d.adjoint pL
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, haL] at h
    exact h.symm
  refine cupInvariant_twist (d.adjoint τ) hR hL ?_ ?_
  · rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, aR]
  · rw [MonoidalCategory.tensorHom_def, Category.assoc, aL, ← Category.assoc, aR, Category.assoc,
      ← MonoidalCategory.tensorHom_def']

end TwistCup

section CopyCup

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The COPY cup `COPY 1` is the indicator of the diagonal. -/
theorem copy_mul_onesCol_apply (a b : X) :
    ((coordinateCopy (C := X)) * onesCol X) (a, b) () = if a = b then 1 else 0 := by
  simp only [Matrix.mul_apply, coordinateCopy, onesCol, Matrix.of_apply, mul_one, Prod.mk.injEq]
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
  · simp only [h, ite_false]
    exact Finset.sum_eq_zero fun c _ => by
      split_ifs with hc
      · exact absurd (hc.1.trans hc.2.symm) h
      · rfl

/-- **The COPY cup is invariant for a symmetric idempotent matrix**: `(1 ⊗ f) COPY 1 = (f ⊗ f) COPY 1`. -/
theorem copy_cup_symm (f : Matrix X X ℂ) (hT : fᵀ = f) (hi : f * f = f) :
    ((1 : Matrix X X ℂ) ⊗ₖ f) * ((coordinateCopy (C := X)) * onesCol X) =
      (f ⊗ₖ f) * ((coordinateCopy (C := X)) * onesCol X) := by
  ext ⟨i, j⟩ ⟨⟩
  have lhs : (((1 : Matrix X X ℂ) ⊗ₖ f) * ((coordinateCopy (C := X)) * onesCol X)) (i, j) () = f j i := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [copy_mul_onesCol_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, one_mul]
    rw [Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]) (by simp)]
    simp
  have rhs : ((f ⊗ₖ f) * ((coordinateCopy (C := X)) * onesCol X)) (i, j) () = (f * fᵀ) i j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
    simp only [copy_mul_onesCol_apply, kroneckerMap_apply, mul_ite, mul_one, mul_zero, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun a _ => by simp
  rw [lhs, rhs, hT, hi, ← Matrix.transpose_apply f i j, hT]

end CopyCup

section CarrierCup

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Frames.CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) {X : Type} [Fintype X] [DecidableEq X]

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Chains

/-- **A matrix cup identity opens to the invariance of the opened cup**: from `(1 ⊗ f) μ^* u = (f ⊗ f) μ^* u`, the
opened cup `F(u) (Φ F(μ))^*` is invariant for the opened map `F(f)`. -/
theorem carrierCup_cupInvariant {P : F.Carrier X} {μ : Matrix X (X × X) ℂ} (hμ : Carrier.Hom (P.tensor P) P μ)
    {u : Matrix X Unit ℂ} (hu : Carrier.Hom (Carrier.unitC F) P u) {f : Matrix X X ℂ} (hf : Carrier.Hom P P f)
    (pU : CPass R V (Carrier.unitC F)) (pP : CPass R V P) (pPP : CPass R V (P.tensor P))
    (h : ((1 : Matrix X X ℂ) ⊗ₖ f) * (μᴴ * u) = (f ⊗ₖ f) * (μᴴ * u)) :
    CupInvariant (((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hu pU pP) ≫
        (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
          ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP))
      (carrierHom R hV hp hf pP pP) := by
  have hiso : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      (carrierTensorIso R P P hV hp pP pP pPP).hom = (carrierTensorIso R P P hV hp pP pP pPP).inv := rfl
  have nr := nat_right (R := R) (hV := hV) (hp := hp) P hf pP pP pP pPP pPP
  have nt := carrierTensorIso_natural R hV hp hf hf pP pP pPP pP pP pPP
  have kr : (carrierTensorIso R P P hV hp pP pP pPP).inv ≫ (FO R hV hp P pP ◁ carrierHom R hV hp hf pP pP) =
      carrierHom R hV hp ((Carrier.Hom.id P).kron hf) pPP pPP ≫ (carrierTensorIso R P P hV hp pP pP pPP).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← nr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have kt : (carrierTensorIso R P P hV hp pP pP pPP).inv ≫
      (carrierHom R hV hp hf pP pP ⊗ₘ carrierHom R hV hp hf pP pP) =
      carrierHom R hV hp (hf.kron hf) pPP pPP ≫ (carrierTensorIso R P P hV hp pP pP pPP).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, nt, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold CupInvariant
  rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, adj_carrierHom, hiso]
  simp only [Category.assoc]
  rw [kr, kt, ← Category.assoc (carrierHom R hV hp hμ.adjoint pP pPP), carrierHom_comp,
    ← Category.assoc (carrierHom R hV hp hμ.adjoint pP pPP), carrierHom_comp,
    ← Category.assoc (carrierHom R hV hp hu pU pP), carrierHom_comp,
    ← Category.assoc (carrierHom R hV hp hu pU pP), carrierHom_comp]
  congr 2
  exact carrierHom_congr R hV hp _ _ (by simpa only [Matrix.mul_assoc] using h) pU pPP

end CarrierCup

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Chains

section ProbeFineCut

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

open EndAlgebra EndAlgebra.FrobeniusProbe SymPlGH.Evaluation.Odd.Structure

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} {he : A.EvNorm}
  {G : X.SeedData} {Z : FrobeniusAlgebra d} {k : X.DF.obj ⟶ Z.obj} {e : 𝟙_ C ⟶ 𝟙_ C}
  {SD : CentralSplit X.DF} {SP : CentralSplit (X.toFrobeniusP' he)} {SZ : CentralSplit Z}

/-- **The descent of a map read on the corner `e calA` of the descended probe is the cut of the map it intertwines**
(Section 15): for `g` commuting with the host and `g k = k h`, `ι (descend g) ι^* = j h j^*` with `ι` the inclusion
of `e Z` into the descended probe. -/
theorem probeFineIncl_descend_cut (hk : k ≫ d.adjoint k = 𝟙 X.DF.obj) (hkr : d.adjoint k ≫ k = unitLeft G.p Z.obj)
    (hpe : G.p ≫ e = e) (rD : d.adjoint SD.j ≫ SD.j = unitLeft e X.DF.obj)
    (rP : d.adjoint SP.j ≫ SP.j = unitLeft e X.P) (rZ : d.adjoint SZ.j ≫ SZ.j = unitLeft e Z.obj)
    {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) {h : Z.obj ⟶ Z.obj} (hgh : g ≫ k = k ≫ h) :
    probeFineIncl he G SD SP SZ (k := k) ≫ X.descend g ≫ d.adjoint (probeFineIncl he G SD SP SZ (k := k)) =
      SZ.cut h := by
  have hc := probeFineIso_cut hk hkr hpe rD rP rZ hg hgh
  have hco := probeFineIso_coiso hk hkr hpe rD rP rZ (he := he) (G := G) (SD := SD) (SP := SP) (SZ := SZ)
  have ha : d.adjoint (probeFineIncl he G SD SP SZ (k := k)) =
      d.adjoint SP.j ≫ probeFineIso he G SD SP SZ (k := k) := by
    unfold probeFineIncl; rw [d.adjoint_comp, d.adjoint_adjoint]
  erw [ha]
  have e := congrArg (fun t => d.adjoint (probeFineIso he G SD SP SZ (k := k)) ≫ t) hc
  simp only [CentralSplit.cut, Category.assoc] at e
  unfold probeFineIncl
  simp only [Category.assoc]
  exact (congrArg (fun t => d.adjoint (probeFineIso he G SD SP SZ (k := k)) ≫ SP.j ≫ t)
    (Category.assoc (X.descend g) (d.adjoint SP.j) (probeFineIso he G SD SP SZ (k := k))).symm).trans
    (e.trans (by rw [← Category.assoc, hco, Category.id_comp]; rfl))

end ProbeFineCut

section Assembly

open SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **The action of an idempotent endomorphism of the unit acting equally on both sides is invariant for every
cup.** -/
theorem cupInvariant_unitLeft {z : 𝟙_ C ⟶ 𝟙_ C} (hz : z ≫ z = z) {A : C} (hA : UnitCommutes z A)
    (c : 𝟙_ C ⟶ A ⊗ A) : CupInvariant c (unitLeft z A) := by
  have hA' : unitLeft z A = unitRight z A := hA
  have e : unitLeft z A = lact z A ≫ ract z A := by
    have h1 : unitLeft z A = lact z A := rfl
    have h2 : unitRight z A = ract z A := rfl
    rw [← h1, ← h2, ← hA', unitLeft_idem' hz]
  rw [e]
  exact cupInvariant_lact_ract hz c

/-- **The range of a chart through an isometric layer and a coisometric layer is invariant for the cup**: for
`ψ = V K χ ι` with `ι` an isometry carrying the cups and with invariant range, `χ` carrying the cups with invariant
initial projection, and the conjugate `K^* (V^* V) K` invariant and commuting with `χ χ^*`, the range `ψ^* ψ` is
invariant for the cup of the target. -/
theorem cupInvariant_chartRange_layers {H Q F S A : C} (V : H ⟶ Q) (K : Q ⟶ F) (χ : F ⟶ S) (ι : S ⟶ A)
    {cA : 𝟙_ C ⟶ A ⊗ A} {cS : 𝟙_ C ⟶ S ⊗ S} {cF : 𝟙_ C ⟶ F ⊗ F} (hι : ι ≫ d.adjoint ι = 𝟙 S)
    (hιc : cA ≫ (d.adjoint ι ⊗ₘ d.adjoint ι) = cS) (hιR : CupInvariant cA (d.adjoint ι ≫ ι))
    (hχc : cF ≫ (χ ⊗ₘ χ) = cS) (hχE : CupInvariant cF (χ ≫ d.adjoint χ))
    (hP : CupInvariant cF (d.adjoint K ≫ (d.adjoint V ≫ V) ≫ K))
    (hPE : (d.adjoint K ≫ (d.adjoint V ≫ V) ≫ K) ≫ (χ ≫ d.adjoint χ) =
      (χ ≫ d.adjoint χ) ≫ (d.adjoint K ≫ (d.adjoint V ≫ V) ≫ K)) :
    CupInvariant cA (d.adjoint (V ≫ K ≫ χ ≫ ι) ≫ (V ≫ K ≫ χ ≫ ι)) := by
  have e : d.adjoint (V ≫ K ≫ χ ≫ ι) ≫ (V ≫ K ≫ χ ≫ ι) =
      d.adjoint ι ≫ (d.adjoint χ ≫ (d.adjoint K ≫ (d.adjoint V ≫ V) ≫ K) ≫ χ) ≫ ι := by
    simp only [d.adjoint_comp, Category.assoc]
  rw [e]
  exact cupInvariant_conj_iso d hι hιc hιR (cupInvariant_conj_coiso d hχc hχE hP hPE)

/-- The conjugate of a tensor of maps by the adjoint of a tensor followed by a tensor, factor by factor. -/
theorem conj_tensor_split {Q P B A' R L : C} (iB : B ⟶ Q) (iA : A' ⟶ P) (jR : B ⟶ R) (jL : A' ⟶ L) (ER : Q ⟶ Q)
    (EL : P ⟶ P) :
    d.adjoint (d.adjoint (iB ⊗ₘ iA) ≫ (jR ⊗ₘ jL)) ≫ (ER ⊗ₘ EL) ≫ (d.adjoint (iB ⊗ₘ iA) ≫ (jR ⊗ₘ jL)) =
      (d.adjoint jR ≫ iB ≫ ER ≫ d.adjoint iB ≫ jR) ⊗ₘ (d.adjoint jL ≫ iA ≫ EL ≫ d.adjoint iA ≫ jL) := by
  rw [d.adjoint_comp, d.adjoint_adjoint, Fine.adjoint_tensorHom' (D := d), Fine.adjoint_tensorHom' (D := d)]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

/-- **A projection read on a corner whose inclusion conjugates it to a cut is the cut map moved by the position**:
from `i E i^* = j V j^*` and `j^* j = e`, `j^* i E i^* j = V e`. -/
theorem corner_conj_cut {Q B R : C} (i : B ⟶ Q) (j : B ⟶ R) (E : Q ⟶ Q) (W : R ⟶ R) {e : 𝟙_ C ⟶ 𝟙_ C}
    (he : e ≫ e = e) (hr : d.adjoint j ≫ j = unitLeft e R) (hb : i ≫ E ≫ d.adjoint i = j ≫ W ≫ d.adjoint j) :
    d.adjoint j ≫ i ≫ E ≫ d.adjoint i ≫ j = W ≫ unitLeft e R := by
  calc d.adjoint j ≫ i ≫ E ≫ d.adjoint i ≫ j = d.adjoint j ≫ (i ≫ E ≫ d.adjoint i) ≫ j := by
        simp only [Category.assoc]
    _ = (d.adjoint j ≫ j) ≫ W ≫ (d.adjoint j ≫ j) := by rw [hb]; simp only [Category.assoc]
    _ = W ≫ unitLeft e R := by
        rw [hr, ← Category.assoc, unitLeft_natural, Category.assoc, unitLeft_idem' he]

/-- **The laws of an algebra whose product and unit are rescaled by inverse real scalars**: for a special dagger
Frobenius algebra with product `a m₀` and unit `b u₀`, `a b = 1`, `a` real, the unscaled product `m₀` keeps the
Frobenius law and has unit `u₀`. -/
theorem frobeniusAlgebra_unscaled (A : FrobeniusAlgebra d) {m₀ : A.obj ⊗ A.obj ⟶ A.obj} {u₀ : 𝟙_ C ⟶ A.obj}
    {a b : ℂ} (hm : A.mul = a • m₀) (hu : A.unit = b • u₀) (hab : a * b = 1) (ha : star a = a) :
    ((A.obj ◁ d.adjoint m₀) ≫ (α_ A.obj A.obj A.obj).inv ≫ (m₀ ▷ A.obj) = m₀ ≫ d.adjoint m₀) ∧
      ((ρ_ A.obj).inv ≫ (A.obj ◁ u₀) ≫ m₀ = 𝟙 A.obj) ∧ ((λ_ A.obj).inv ≫ (u₀ ▷ A.obj) ≫ m₀ = 𝟙 A.obj) := by
  have ha0 : a * a ≠ 0 := mul_ne_zero (left_ne_zero_of_mul_eq_one hab) (left_ne_zero_of_mul_eq_one hab)
  have hadj : d.adjoint (a • m₀) = a • d.adjoint m₀ := by
    rw [LinearMap.map_smulₛₗ, starRingEnd_apply, ha]
  refine ⟨?_, ?_, ?_⟩
  · have h := A.frobenius
    rw [hm, hadj] at h
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, smul_smul] at h
    exact smul_right_injective _ ha0 h
  · have h := A.mul_unit
    rw [hm, hu] at h
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, hab,
      one_smul] at h
    exact h
  · have h := A.unit_mul
    rw [hm, hu] at h
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul, hab,
      one_smul] at h
    exact h

end Assembly

end SymPlGH.Evaluation.Odd.Chains
