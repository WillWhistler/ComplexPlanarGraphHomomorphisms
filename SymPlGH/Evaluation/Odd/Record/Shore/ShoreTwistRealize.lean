module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits
public import SymPlGH.Evaluation.Odd.Structure.ShoreTwistChain
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossTwist

/-!
# The realization of the descended probe of a shore under the slot action (Lemmas 13.27 and 15.16)

Lemma 13.27 (at each type `α_g`, moving factor `i` to `g_s(i)`, is a unitary algebra automorphism,
`α_gγ_i=γ_{g_s(i)}`, and the cables intertwine it), Lemma 15.16 (`D_b` embeds isometrically into
`M_b M_b^v` by the left action in the S-host chart, which realises `Q` inside an independent word on `W` and
`W^v` by an actual isometric inclusion): every ingredient of the realization of the descended probe of a shore (the
representative of the probe, the S-host chart, the tensor comparison of the host, the normalized unit of `F(A)` and
the cut wire) is carried by the slot action to the same ingredient at the image slot, so the realizations at a slot
and at its image are intertwined.

For a slot permutation `g`, a slot `i` of a shore and its image `i' = g(i)`, on a full corner (`V Vᴴ = 1`), and a map
`u : W → X` of twisted correspondences from the wire of the shore:

* `ShoreSide.twistUnitB`: the normalized unit of `B = F(A)` as a map of twisted correspondences;
* `ShoreSide.twistActChart`: the left action of the corner probe in the S-host chart at `i` and `i'`;
* `ShoreSide.twistRealize`, `ShoreSide.sideRealize_twist`: **the realizations of the descended probes at `i` and
  `i'` in the words `(Xᵛ X)(Xᵛ X)`, along the components of `u`, are intertwined** by the twisted unitaries of the
  probes and of the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

variable (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (h_vv : V * Vᴴ = 1) (g : SlotPerm (F.slotCount O.sort)) (i i' : Fin (O.n + 2))
  (hgi : slotPerm O.sort g i = i')
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)

/-- **The normalized unit of `B = F(A)`** as a map of twisted correspondences: the opened unit, fixed by the slot
action. -/
abbrev twistUnitB : 𝟙_ (Twisted (cornerRefFrobenius hV) (cornerSlotAut O.res hV h_vv g)) ⟶
    twistCarrier O.res hV hp h_vv g σ.A pA :=
  hadamardClassScale (Fin q) • ((twistUnitIso O.res hV hp h_vv g (passesCarrier_unitC O.res hV hp)).hom ≫
    twistCarrierHom O.res hV hp h_vv g (hom_onesCol σ.A σ.A_rowUnit) (passesCarrier_unitC O.res hV hp) pA)

variable (hi : O.sort i = e σ.s)

/-- **The left action of the corner probe in the S-host chart at `i` and `i'`** (Lemma 15.16): the corner
of the twisted S-host, the normalized unit of `F(A)`, the tensor comparison of the host and the adjoint of the twisted
host map. -/
abbrev twistActChart :
    (σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).E ⟶
      (σ.twistEnd O hV hp h_vv g i i' hgi pW).M ⊗ (σ.twistEnd O hV hp h_vv g i i' hgi pW).Md :=
  (σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).k ≫
    (ρ_ (σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).cA.obj).inv ≫
    ((σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).cA.obj ◁ σ.twistUnitB O hV hp h_vv g pA) ≫
    (twistCarrierTensorIso O.res hV hp h_vv g σ.D σ.A pD pA (passesCarrier_tensor O.res hV hp _ _ pD pA)).hom ≫
    Twisted.Hom.adj (σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).s

variable {X : Twisted (cornerRefFrobenius hV) (cornerSlotAut O.res hV h_vv g)}
  (u : twistCarrier O.res hV hp h_vv g σ.W pW ⟶ X)

/-- **The realization of the descended probe at `i` and `i'`** (Section 15) as a map of twisted correspondences: the
representative of the twisted probe, the twisted S-host chart, and the twisted cut wire carried into `X` along `u`. -/
abbrev twistRealize :
    (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P ⟶ (Twisted.dual X ⊗ X) ⊗ (Twisted.dual X ⊗ X) :=
  (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).ι ≫
    ((σ.twistEnd O hV hp h_vv g i i' hgi pW).Md ◁
      (σ.twistActChart O hV hp h_vv g i i' hgi pD pA pW pWv hi ▷ (σ.twistEnd O hV hp h_vv g i i' hgi pW).M)) ≫
    ((σ.twistEnd O hV hp h_vv g i i' hgi pW).Md ◁ (α_ (σ.twistEnd O hV hp h_vv g i i' hgi pW).M
      (σ.twistEnd O hV hp h_vv g i i' hgi pW).Md (σ.twistEnd O hV hp h_vv g i i' hgi pW).M).hom) ≫
    (α_ (σ.twistEnd O hV hp h_vv g i i' hgi pW).Md (σ.twistEnd O hV hp h_vv g i i' hgi pW).M
      ((σ.twistEnd O hV hp h_vv g i i' hgi pW).Md ⊗ (σ.twistEnd O hV hp h_vv g i i' hgi pW).M)).inv ≫
    ((Twisted.conjHom (σ.twistCutι O hV hp h_vv g i i' hgi pW ≫ u) ⊗ₘ (σ.twistCutι O hV hp h_vv g i i' hgi pW ≫ u)) ⊗ₘ
      (Twisted.conjHom (σ.twistCutι O hV hp h_vv g i i' hgi pW ≫ u) ⊗ₘ (σ.twistCutι O hV hp h_vv g i i' hgi pW ≫ u)))

variable (pN : CPass O.res V σ.N) (hcpi₁ : σ.HcPi O hV hp i pD pA pW pWv pN hi)
  (hcpi₂ : σ.HcPi O hV hp i' pD pA pW pWv pN (σ.twist_sort O g i i' hgi hi))

/-- **The realizations of the descended probes at `i` and `i'` are intertwined** (Lemmas 15.16 and 13.27) by the
twisted unitaries of the probes and of the words `(Xᵛ X)(Xᵛ X)`, along the components of `u`. -/
theorem sideRealize_twist :
    TwistIso.Intertwines (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P.u
      (((Twisted.dual X).u.tensor X.u).tensor ((Twisted.dual X).u.tensor X.u))
      (σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi₁ u.fst)
      (σ.sideRealize O hV hp i' pD pA pW pWv pN (σ.twist_sort O g i i' hgi hi) hcpi₂ u.snd) :=
  (σ.twistRealize O hV hp h_vv g i i' hgi pD pA pW pWv hi u).comm

end ShoreSide

end SymPlGH.Evaluation.Odd
