module

public import SymPlGH.Paper.Section15SecondWireHwm
public import SymPlGH.Paper.Section15SecondWireConjString
public import SymPlGH.Paper.Section15DualLegLiftedUnitV
public import SymPlGH.Paper.Section15DualLegCoarseWire
public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.FrobPlaceActionDaggerOfGram

/-!
# Lemma 15.17(a) for `J′ = J̄`: the action of a bundle with a product on `V Vᵛ` is a dagger action of its code

For a bundle with a product and a unit (`BundleWithProduct`; its product a nonzero multiple of a map of `𝔉₀` with the
conjugate passages, as for `J′ = J̄`), the action
`υ′ = σ Σ_x a(x) (T′_{l,x} ⊗ 1)` of its lift carried past `V` (`liftPairActV`), with an action `a` of the object at the
junction, is a dagger action of the code of the bundle (`liftPairActV_placeAction`), provided

* the reads pass the action of a pair and `a` carries the product `σ⁻¹ m` to the products of the actions (the
  product clause, `bundleActV_mul`);
* the unit `u` of the bundle is a multiple `c_u ι^* 𝟙` of the vector `ι^* 𝟙` of the object, and `ι^* 𝟙` acts by
  `t 1`, with `σ c_u t = 1` (the unit clause, from the lifted unit carried past `V`);
* `Σ_x a(x) a(x)^* = c 1` with `σ σ̄ c = 1` (the coisometry of the action, which with the product gives the dagger).

Read on the string of legs `V Vᵛ`, the action `bundleActConj B ι σ` of the bundle through the conjugate hats is then
a dagger action of the code (`bundleActConj_placeAction`).

Paper: Lemma 15.17(a); Lemmas 15.66, 15.67, 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice FrobCode)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Lifted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The lifted vectors are linear**: if `u` is the lift of `v`, then `c u` is the lift of `c v`. -/
theorem IsLiftedVector.smul_both {Y : PlaceLift (pc := pc) Xo cX} {v : Xo → ℂ}
    {u : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ} (hu : IsLiftedVector Y v u) (c : ℂ) :
    IsLiftedVector Y (c • v) (c • u) := by
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.smul_mul, (h1 η).1, Matrix.mul_smul]
  · rw [Matrix.smul_mul, (h1 η).2, Matrix.mul_smul]
  · have e : (Matrix.of fun (p : Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q [true]))
        (m : CodeFamily.Tup (shoreFamily M) sort × strType q [true]) =>
          (c • v) p.1 * if p.2 = m then (1 : ℂ) else 0) =
        c • Matrix.of fun (p : Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q [true]))
          (m : CodeFamily.Tup (shoreFamily M) sort × strType q [true]) =>
            v p.1 * if p.2 = m then (1 : ℂ) else 0 := by
      ext p m; simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [e, Matrix.mul_smul, h2, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  · have e : (Matrix.of fun (p : (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) × Xo)
        (h : CodeFamily.Tup (shoreFamily M) sort × strType q [false]) =>
          (if p.1 = h then (1 : ℂ) else 0) * (c • v) p.2) =
        c • Matrix.of fun (p : (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) × Xo)
          (h : CodeFamily.Tup (shoreFamily M) sort × strType q [false]) =>
            (if p.1 = h then (1 : ℂ) else 0) * v p.2 := by
      ext p m; simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e, Matrix.smul_mul, ← h3, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

end Lifted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  (Bp : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WB" => bundlePlaceW M xfer roots conj keep positive d hpc Bp.B

include lxfer in
/-- **The unit acts as the identity** (Lemma 15.68 for `J′`): if the unit of the bundle is `c_u ι^* 𝟙` and `ι^* 𝟙`
acts at the junction by `t 1`, with `σ c_u t = 1`, then `Σ_l u̲_l υ′_l = 1` for `υ′ = σ liftPairActV`. -/
theorem liftPairActV_unit (a : Bp.B.X.Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (σ cu t : ℂ)
    (hu : Bp.u *ᵥ ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) =
      cu • (Bp.B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)))
    (hcu : cu ≠ 0) (ha : ∑ x, (Bp.B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) x • a x = t • 1) (hσ : σ * cu * t = 1) :
    ∑ h, Bp.code.η h () • placeSlice (σ • liftPairActV Bp.B.base WB a) h = 1 := by
  have hU0 := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hv := liftedVector_of_lift Bp.hfl hU0
  rw [hu] at hv
  have hv' := hv.smul_both cu⁻¹
  rw [smul_smul, inv_mul_cancel₀ hcu, one_smul] at hv'
  have key := bundle_pairActV_liftedUnit M xfer roots conj keep positive d lxfer hpc Bp.B _ hv' a
  rw [ha] at key
  set X := Bp.fl * (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose with hX
  have e : ∀ h, Bp.code.η h () = cu * ((cu⁻¹ • X) *ᵥ fun _ => (1 : ℂ)) h := fun h => by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcu, one_mul]
    rfl
  calc ∑ h, Bp.code.η h () • placeSlice (σ • liftPairActV Bp.B.base WB a) h
      = (σ * cu) • ∑ h, ((cu⁻¹ • X) *ᵥ fun _ => (1 : ℂ)) h • placeSlice (liftPairActV Bp.B.base WB a) h := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [e, placeSlice_smul, smul_smul, smul_smul]
        congr 1
        ring
    _ = (σ * cu) • (t • (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) := congrArg _ key
    _ = 1 := by rw [smul_smul, hσ, one_smul]

include lxfer in
/-- **The action is a coisometry** (Lemma 15.68 for `J′`): `Σ_l υ′_l υ′_l^* = 1` when `Σ_x a(x) a(x)^* = c 1` and
`σ σ̄ c = 1`. -/
theorem liftPairActV_coisometry (a : Bp.B.X.Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (σ c : ℂ)
    (hG : ∑ x, a x * (a x)ᴴ = c • 1) (hσ : σ * star σ * c = 1) :
    ∑ l, placeSlice (σ • liftPairActV Bp.B.base WB a) l * (placeSlice (σ • liftPairActV Bp.B.base WB a) l)ᴴ = 1 := by
  obtain ⟨hW1, hW2, hW3, -⟩ := bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc Bp.B
  have h := pairActOf_coisometry letterVEquiv (liftPastV Bp.B.base WB)
    (liftPastV_mul_adj hpc hW1 hW2 hW3) (fun c h => sum_adjRight_place_coords hpc true c h) a c hG σ⁻¹
    (by rw [inv_inv]; exact hσ)
  rw [inv_inv] at h
  exact h

include lxfer in
/-- **Lemma 15.17(a) for `J′`, the dagger action**: the action `σ liftPairActV` of a bundle with a product on `V Vᵛ`
is a dagger action of the code of the bundle, given the product clause (`hP`, `hF`), the unit clause (`hu`, `ha`)
and the coisometry clause (`hG`). -/
theorem liftPairActV_placeAction {Wt Zt : Type} [Fintype Wt] [Fintype Zt]
    (a : Bp.B.X.Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (σ : ℂ) (hσ0 : σ ≠ 0)
    (coef : Bp.B.X.Xo → Bp.B.X.Xo → Bp.B.X.Xo → Zt → Wt → ℂ)
    (Wm : Zt → Wt → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (hP : ∀ h x x', (liftReadV Bp.B.base WB h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * a x' =
      ∑ k, ∑ z, ∑ w', coef x k x' z w' • (Wm z w' * (liftReadV Bp.B.base WB h k ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))))
    (hF : ∀ k x', ∑ x, (σ⁻¹ • Bp.m) x (k, x') • a x = ∑ x, ∑ z, ∑ w', coef x k x' z w' • (a x * Wm z w'))
    (cu t : ℂ)
    (hu : Bp.u *ᵥ ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) =
      cu • (Bp.B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)))
    (hcu : cu ≠ 0) (ha : ∑ x, (Bp.B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) x • a x = t • 1) (hσu : σ * cu * t = 1)
    (c : ℂ) (hG : ∑ x, a x * (a x)ᴴ = c • 1) (hσG : σ * star σ * c = 1) :
    Bp.code.PlaceAction (σ • liftPairActV Bp.B.base WB a) := by
  have hmul : ∀ h h', placeSlice (σ • liftPairActV Bp.B.base WB a) h *
      placeSlice (σ • liftPairActV Bp.B.base WB a) h' =
      ∑ g, Bp.code.m g (h, h') • placeSlice (σ • liftPairActV Bp.B.base WB a) g := by
    have k := bundleActV_mul M xfer roots conj keep positive d hpc lxfer Bp a σ⁻¹ (inv_ne_zero hσ0) coef Wm
      (bundleProduct_placeMap_adj M xfer roots conj keep positive d hpc lxfer Bp) hP hF
    rw [inv_inv] at k
    exact k
  exact ⟨hmul, liftPairActV_unit M xfer roots conj keep positive d hpc lxfer Bp a σ cu t hu hcu ha hσu,
    SymPlGH.Evaluation.Odd.Codes.FrobCode.placeSlice_dagger_of_coisometry _ _ hmul
      (liftPairActV_coisometry M xfer roots conj keep positive d hpc lxfer Bp a σ c hG hσG)⟩

include lxfer in
/-- **Lemma 15.17(a) for `J′`, on the string of legs `V Vᵛ`**: the action `bundleActConj B ι σ` of a bundle with a
product through the conjugate hats, read on `V Vᵛ`, is a dagger action of the
code of the bundle, given the product, unit and coisometry clauses for `a = conjHatAct ι`. -/
theorem bundleActConj_placeAction {Wt Zt : Type} [Fintype Wt] [Fintype Zt]
    (ι : Matrix (stringWire d (pairWord true)) Bp.B.X.Xo ℂ) (σ : ℂ) (hσ0 : σ ≠ 0)
    (coef : Bp.B.X.Xo → Bp.B.X.Xo → Bp.B.X.Xo → Zt → Wt → ℂ)
    (Wm : Zt → Wt → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (hP : ∀ h x x', (liftReadV Bp.B.base WB h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * conjHatAct d ι x' =
      ∑ k, ∑ z, ∑ w', coef x k x' z w' • (Wm z w' * (liftReadV Bp.B.base WB h k ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))))
    (hF : ∀ k x', ∑ x, (σ⁻¹ • Bp.m) x (k, x') • conjHatAct d ι x =
      ∑ x, ∑ z, ∑ w', coef x k x' z w' • (conjHatAct d ι x * Wm z w'))
    (cu t : ℂ)
    (hu : Bp.u *ᵥ ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) =
      cu • (Bp.B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)))
    (hcu : cu ≠ 0) (ha : ∑ x, (Bp.B.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) x • conjHatAct d ι x = t • 1)
    (hσu : σ * cu * t = 1)
    (c : ℂ) (hG : ∑ x, conjHatAct d ι x * (conjHatAct d ι x)ᴴ = c • 1) (hσG : σ * star σ * c = 1) :
    Bp.code.PlaceAction (bundleActConj M xfer roots conj keep positive d hpc Bp.B ι σ) :=
  placeAction_submatrix_equiv
    (liftPairActV_placeAction M xfer roots conj keep positive d hpc lxfer Bp (conjHatAct d ι) σ hσ0 coef Wm hP hF
      cu t hu hcu ha hσu c hG hσG) (doubledLegEquivTF q).symm

end SymPlGH.Paper.Section15Steps
