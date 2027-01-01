module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuum
public import SymPlGH.Evaluation.Odd.Chains.ShoreActChartMul
public import SymPlGH.Evaluation.Odd.Chains.SHostUnitSlice

/-!
# The left action of the corner probe of a shore is multiplicative (Lemma 15.16)

Lemma 15.16 (the product of the S-host `Z = F(D ⊗ A)`
reads through the tensor comparison `ζ` as `(μ_(calA) ⊗ μ_(F(A)))(I ⊗ F(u) ⊗ I)`, its unit as `η ⊗ η`).

At a side of a shore (`ShoreSide`), at the position of a slot:

* `hostZeta_slice_mul`: for a multiple `u_B = c η` of the unit of `F(A)`, `a ↦ ζ(a ⊗ u_B)` carries the product of
  `calA` to `c` times the product of the S-host: the twist `F(u)` passes the unit of `F(A)` by the unit laws of the
  host, of `calA` and of `F(A)`;
* `actChart_mul_unitB`: **the left action of the corner probe in the S-host chart, with the normalized unit of
  `F(A)`, carries the product of the corner probe to `|q|^(-1/2)` times the product of `E = M Mᵛ`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.ShoreSide

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)

set_option maxHeartbeats 4000000 in
/-- **The slice of a multiple of the unit of `F(A)` through `ζ` is multiplicative up to the multiple**
(Lemma 15.16): `ζ(a ⊗ c η) ζ(a' ⊗ c η) = c ζ(a a' ⊗ c η)` in the S-host. -/
theorem hostZeta_slice_mul (hi : O.sort i = e σ.s) (c : ℂ) :
    (((ρ_ (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj).inv ≫
          ((σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj ◁ (c • σ.unitAR O hV hp pA)) ≫
          σ.hostZeta O hV hp pD pA) ⊗ₘ
        ((ρ_ (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj).inv ≫
          ((σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj ◁ (c • σ.unitAR O hV hp pA)) ≫
          σ.hostZeta O hV hp pD pA)) ≫ (σ.shoreHost O hV hp i pD pA pW pWv hi).Z.mul =
      c • ((σ.shoreHost O hV hp i pD pA pW pWv hi).cA.mul ≫
        (ρ_ (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj).inv ≫
          ((σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj ◁ (c • σ.unitAR O hV hp pA)) ≫
          σ.hostZeta O hV hp pD pA) := by
  have pDA : CPass O.res V (σ.D.tensor σ.A) := passesCarrier_tensor O.res hV hp _ _ pD pA
  have pAD : CPass O.res V (σ.A.tensor σ.D) := passesCarrier_tensor O.res hV hp _ _ pA pD
  have pDD : CPass O.res V (σ.D.tensor σ.D) := passesCarrier_tensor O.res hV hp _ _ pD pD
  have pAA : CPass O.res V (σ.A.tensor σ.A) := passesCarrier_tensor O.res hV hp _ _ pA pA
  have hZmul := letterMul_eq_hostProd (hV := hV) (hp := hp) (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
      (Carrier.hom_copy_of_carrierMagic σ.A σ.A_magic) σ.u_hom
      (σ.hostPasses O hV hp pD pA) σ.host_sdf σ.hostMul_hom (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit)
      (passesCarrier_tensor O.res hV hp _ _ pDD pAA)
      (passesCarrier_tensor O.res hV hp _ _ pD (passesCarrier_tensor O.res hV hp _ _ pD pAA))
      (passesCarrier_tensor O.res hV hp _ _ pD (passesCarrier_tensor O.res hV hp _ _ pA pDA))
      (passesCarrier_tensor O.res hV hp _ _ pDA pDA)
      (passesCarrier_tensor O.res hV hp _ _ pD (passesCarrier_tensor O.res hV hp _ _ pDA pA))
      (passesCarrier_tensor O.res hV hp _ _ pD (passesCarrier_tensor O.res hV hp _ _ pAD pA))
      (openedMul_copy_eq_chain _)
  have hZunit := letterUnit_eq_hostUnit (hV := hV) (hp := hp) (hom_onesCol σ.D σ.D_rowUnit)
    (hom_onesCol σ.A σ.A_rowUnit) (σ.hostPasses O hV hp pD pA) σ.host_sdf σ.hostMul_hom
    (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit) onesCol_prod_eq_chain
  have hZu := (σ.shoreHost O hV hp i pD pA pW pWv hi).Z.unit_mul
  have hDu := (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit_mul
  rw [σ.shoreHost_cA_mul O hV hp i pD pA pW pWv hi, σ.shoreHost_cA_unit O hV hp i pD pA pW pWv hi] at hDu
  have hAu := (letterAlg O.res σ.A coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.A σ.A_magic) (hom_onesCol σ.A σ.A_rowUnit) pA).mul_unit
  rw [letterMul_eq O.res σ.A coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic σ.A σ.A_magic) (hom_onesCol σ.A σ.A_rowUnit) pA pAA,
    letterUnit_eq O.res σ.A coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic σ.A σ.A_magic) (hom_onesCol σ.A σ.A_rowUnit) pA
      (passesCarrier_unitC O.res hV hp)] at hAu
  have g := unitSlice_conj_mul _ _ _ _ _ _ _ _ hZmul hZunit hZu hDu hAu c (c • σ.unitAR O hV hp pA) rfl
  rw [σ.shoreHost_cA_mul O hV hp i pD pA pW pWv hi]
  exact g

variable (pN : CPass O.res V σ.N) (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi)

local notation "Sp" => σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi

set_option maxHeartbeats 4000000 in
/-- **The left action of the corner probe of the side is multiplicative** (Lemma 15.16): with the
normalized unit `u_B = |q|^(-1/2) η` of `F(A)`, it carries the product of the corner probe to `|q|^(-1/2)` times the
product of `E = M Mᵛ`. -/
theorem actChart_mul_unitB :
    ((Sp).actChart (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA) ⊗ₘ
        (Sp).actChart (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA)) ≫ (Sp).A.mul =
      hadamardClassScale (Fin q) •
        ((Sp).probe.DF.mul ≫ (Sp).actChart (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA)) :=
  (Sp).actChart_mul _ _ (σ.hostZeta_slice_mul O hV hp i pD pA pW pWv hi (hadamardClassScale (Fin q)))

end SymPlGH.Evaluation.Odd.ShoreSide
