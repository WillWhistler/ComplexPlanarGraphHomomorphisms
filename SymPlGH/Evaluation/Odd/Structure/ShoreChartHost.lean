module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits
public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly
public import SymPlGH.Evaluation.Odd.Chains.HostRL
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso
public import SymPlGH.Evaluation.Odd.Chains.HostCable
public import SymPlGH.Evaluation.Odd.Structure.ShoreSideCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host square of the left action of the corner probe in the S-host chart (Section 15)

See Section 15.

* `ShoreSide.actChart_host`: **the left action of the corner probe in the S-host chart carries the host passage of
  the shore to the corner of the adjoint of its opened self-exchange `F(r)` along `k`**.
-/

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
  (pN : CPass O.res V σ.N) (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi)

local notation "Sp" => σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi

/-- **The host square of the left action of the corner probe in the S-host chart** (Lemma 15.16):
the chart `D → calA → calA ⊗ F(A) → Z → M Mᵛ`, with the normalized unit of `F(A)`, carries the host passage of the
shore to the corner along `k` of the adjoint of the opened self-exchange `F(r)`. -/
theorem actChart_host :
    (((Sp).actChart (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA)) ▷ (Sp).probe.DF.obj) ≫ (Sp).probe.c.map =
      (Sp).H.cornerR (BimCat.adj (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).map) ≫
        ((Sp).probe.DF.obj ◁ (Sp).actChart (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA)) := by
  have h0 : (((Sp).H.k ≫ (ρ_ (Sp).H.cA.obj).inv ≫ ((Sp).H.cA.obj ◁ σ.unitAR O hV hp pA) ≫
      σ.hostZeta O hV hp pD pA ≫ BimCat.adj (Sp).H.s) ▷ (Sp).probe.DF.obj) ≫ (Sp).probe.c.map =
      (Sp).H.cornerR (BimCat.adj (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).map) ≫
        ((Sp).probe.DF.obj ◁ ((Sp).H.k ≫ (ρ_ (Sp).H.cA.obj).inv ≫ ((Sp).H.cA.obj ◁ σ.unitAR O hV hp pA) ≫
          σ.hostZeta O hV hp pD pA ≫ BimCat.adj (Sp).H.s)) :=
    ShoreHost.host_RL (Sp).H (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA))
      (shostS σ.s_hom σ.laws (σ.hostPasses O hV hp pD pA))
      (carrierTensorIso O.res σ.D σ.A hV hp (σ.hostPasses O hV hp pD pA).pP (σ.hostPasses O hV hp pD pA).pQ
        (σ.hostPasses O hV hp pD pA).pPQ) rfl rfl (σ.unitAR O hV hp pA)
      (tensorOpened_throughUnit (R := O.res) (hV := hV) (hp := hp) (σ.hostPasses O hV hp pD pA).pU
        (hom_onesCol σ.A σ.A_rowUnit) σ.s_hom (σ.hostPasses O hV hp pD pA).pP (σ.hostPasses O hV hp pD pA).pQ
        (σ.hostPasses O hV hp pD pA).pPQ (σ.hostPasses O hV hp pD pA).pQP (σ.hostPasses O hV hp pD pA).pUP
        (σ.hostPasses O hV hp pD pA).pPU σ.laws.s_unitThrough)
      _ ((Sp).H.chart_s (σ.unitAR O hV hp pA) (σ.hostZeta O hV hp pD pA))
  have e : (Sp).actChart (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA) =
      hadamardClassScale (Fin q) • ((Sp).H.k ≫ (ρ_ (Sp).H.cA.obj).inv ≫
        ((Sp).H.cA.obj ◁ σ.unitAR O hV hp pA) ≫ σ.hostZeta O hV hp pD pA ≫ BimCat.adj (Sp).H.s) := by
    unfold BimCat.ShorePackages.actChart BimCat.ShorePackages.kD
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    exact Linear.comp_smul _ _ _ _ _ _
  rw [e]
  exact SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe.hostSquare_smul _ _ _ _ h0

end SymPlGH.Evaluation.Odd.ShoreSide
