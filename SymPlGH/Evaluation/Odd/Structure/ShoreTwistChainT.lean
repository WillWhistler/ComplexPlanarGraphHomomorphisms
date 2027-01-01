module

public import SymPlGH.Evaluation.Odd.Structure.ShoreTwistChain
public import SymPlGH.Evaluation.Odd.Chains.ShoreTransport

/-!
# The chain of a shore read on another wire under the slot action (Lemmas 13.27 and 15.17)

Lemma 13.27, Lemma 15.17 (the source
identification: the mirror shore read on the wire of the left shore along a unitary map of the wires).

For a slot permutation `g`, a slot `i` of a shore and its image `i' = g(i)`, on a full corner (`V Vᴴ = 1`), and a map
`u : W → X` of twisted correspondences from the wire of the shore:

* `ShoreSide.twistChainT`: **the chain of the shore at `i` and `i'` read on `X` along `u`**, the chain of the split
  `u^* ι` of the wire, a map of twisted correspondences; `twistChainT_fst`, `twistChainT_snd`: its components;
* `ShoreSide.twistMateT`: its genuine mate across the cup and the cap of the genuine dual of `X`;
  `twistMateT_fst`, `twistMateT_snd`: its components;
* `ShoreSide.twistChainTHom`, `ShoreSide.twistMateTHom`: the same maps of twisted correspondences with the chains and
  the mates of the splits `u^* ι` at the packages of the shore at `i` and `i'` as components;
* `ShoreSide.twistCutDHost`, `ShoreSide.twistChiPkgs`, `ShoreSide.twistChiMatePkgs`: the corner isometries of the
  S-hosts, the Morita factors `χ` and their genuine mates at `i` and `i'` as maps of twisted correspondences, with the
  components of the packages of the shore;
* `BimCat.shoreDataT_chain`, `BimCat.shoreDataT_mate`: the chain and the mate of a mirror shore read on `W` along a
  unitary `u` (`BimCat.shoreDataT`) are those of the split `u^* ι`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat EndAlgebra EndAlgebra.FrobeniusProbe

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

variable (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (h_vv : V * Vᴴ = 1) (g : SlotPerm (F.slotCount O.sort)) (i i' : Fin (O.n + 2))
  (hgi : slotPerm O.sort g i = i')
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)
  (pN : CPass O.res V σ.N) (hi : O.sort i = e σ.s) (hcpi₁ : σ.HcPi O hV hp i pD pA pW pWv pN hi)
  (hcpi₂ : σ.HcPi O hV hp i' pD pA pW pWv pN (σ.twist_sort O g i i' hgi hi))
  {X : Twisted (cornerRefFrobenius hV) (cornerSlotAut O.res hV h_vv g)}
  (u : twistCarrier O.res hV hp h_vv g σ.W pW ⟶ X)

/-- **The chain of the shore at `i` and `i'` read on `X` along `u`** (Lemma 15.17): the chain of the split
`u^* ι` of the wire. -/
abbrev twistChainT :
    (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P ⊗ X ⟶
      X ⊗ (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P :=
  chainMap (σ.twistSeedData O hV hp h_vv g i i' hgi pD pA pW pWv hi)
    (σ.twistRightData O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂)
    (Twisted.monoidalDagger.adjoint u ≫ σ.twistWireSplit O hV hp h_vv g i i' hgi pW pN)

/-- **The genuine mate of the chain read on `X`** (Lemma 15.17), across the cup and cap of the genuine dual of `X`. -/
abbrev twistMateT :
    (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P ⊗ Twisted.dual X ⟶
      Twisted.dual X ⊗ (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P :=
  wireMate (d := Twisted.monoidalDagger) (Twisted.monoidalDagger.adjoint (Twisted.dualEv X))
    (Twisted.monoidalDagger.adjoint (Twisted.dualCoev X))
    (σ.twistChainT O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂ u)

/-- **The chain read on `X` along `u` at `i` and `i'`** as a map of twisted correspondences whose components are the
chains of the splits `u^* ι` at the packages of the shore at `i` and `i'`. -/
def twistChainTHom :
    (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P ⊗ X ⟶
      X ⊗ (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P :=
  ⟨chainMap (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).seedData
      (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).rightData
      (BimCat.bimMonoidalDagger.adjoint u.fst ≫ (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).wireSplit),
    chainMap (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).seedData
      (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).rightData
      (BimCat.bimMonoidalDagger.adjoint u.snd ≫ (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).wireSplit),
    (σ.twistChainT O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂ u).comm⟩

/-- **The genuine mate of the chain read on `X` along `u` at `i` and `i'`** as a map of twisted correspondences,
across the cup and the cap of the genuine dual of `X`. -/
def twistMateTHom :
    (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P ⊗ Twisted.dual X ⟶
      Twisted.dual X ⊗ (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P :=
  ⟨wireMate (d := BimCat.bimMonoidalDagger) (BimCat.bimMonoidalDagger.adjoint X.fst.dualEv)
      (BimCat.bimMonoidalDagger.adjoint X.fst.dualCoev)
      (chainMap (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).seedData
        (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).rightData
        (BimCat.bimMonoidalDagger.adjoint u.fst ≫ (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).wireSplit)),
    wireMate (d := BimCat.bimMonoidalDagger) (BimCat.bimMonoidalDagger.adjoint X.snd.dualEv)
      (BimCat.bimMonoidalDagger.adjoint X.snd.dualCoev)
      (chainMap (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).seedData
        (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).rightData
        (BimCat.bimMonoidalDagger.adjoint u.snd ≫ (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).wireSplit)),
    (σ.twistMateT O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂ u).comm⟩

/-- **The corner isometries of the S-hosts of the shore at `i` and `i'`** as a map of twisted correspondences, from
the cut of the fine carrier to the opened fine carrier. -/
def twistCutDHost : σ.twistCutD O hV hp h_vv g i i' hgi pD ⟶ twistCarrier O.res hV hp h_vv g σ.D pD :=
  ⟨(σ.shoreHost O hV hp i pD pA pW pWv hi).k,
    (σ.shoreHost O hV hp i' pD pA pW pWv (σ.twist_sort O g i i' hgi hi)).k,
    (σ.twistCutDι O hV hp h_vv g i i' hgi pD).comm⟩

variable (Q₁ : ShoreSquares (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁))
  (Q₂ : ShoreSquares (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂))

/-- **The Morita factors `χ` of the shore at `i` and `i'`** as a map of twisted correspondences whose components are
those of the packages of the shore at `i` and `i'`. -/
def twistChiPkgs :
    σ.twistCutD O hV hp h_vv g i i' hgi pD ⊗ σ.twistCutW O hV hp h_vv g i i' hgi pW ⟶
      σ.twistCutW O hV hp h_vv g i i' hgi pW ⊗ (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P :=
  ⟨((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).toShoreData Q₁).X.chiL,
    ((σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).toShoreData Q₂).X.chiL,
    (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).chiL.comm⟩

/-- **The genuine mates of the Morita factors of the shore at `i` and `i'`** as a map of twisted correspondences whose
components are those of the packages of the shore at `i` and `i'`. -/
def twistChiMatePkgs :
    Twisted.dual (σ.twistCutW O hV hp h_vv g i i' hgi pW) ⊗ σ.twistCutD O hV hp h_vv g i i' hgi pD ⟶
      (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P ⊗ Twisted.dual (σ.twistCutW O hV hp h_vv g i i' hgi pW) :=
  ⟨evMate ((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).toShoreData Q₁).X.chiL,
    evMate ((σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).toShoreData Q₂).X.chiL,
    (evMate (A := σ.twistEnd O hV hp h_vv g i i' hgi pW)
      (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).chiL).comm⟩

end ShoreSide

namespace Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {W W' : BimCat F} {seed : 𝟙_ (BimCat F) ⟶ W} {seed' : 𝟙_ (BimCat F) ⟶ W'}
  {dim : DimData (bimMonoidalDagger (F := F))} {hL hR : ℕ}
  {zL : Fin hL → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {zR : Fin hR → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  {xL : K} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}
  (SR : ShorePackages xL hxL W' iL sL cR seed' dim zR zL) (QR : ShoreSquares SR)
  (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) (hseed : seed' ≫ u = seed)
  (hs : seed ≫ bimMonoidalDagger.adjoint seed = 𝟙 (𝟙_ (BimCat F)))

/-- **The chain of the mirror shore read on `W` along `u`** is the chain of the split `u^* ι` of its wire. -/
theorem shoreDataT_chain :
    (shoreDataT SR QR u hu hu' hseed hs).chainPassage.map =
      chainMap SR.seedData SR.rightData (bimMonoidalDagger.adjoint u ≫ SR.wireSplit) :=
  rfl

/-- **The genuine mate of the chain of the mirror shore read on `W` along `u`**, across the cup and the cap of the
genuine dual of `W`. -/
theorem shoreDataT_mate :
    (shoreDataT SR QR u hu hu' hseed hs).matePassage.map =
      wireMate (d := bimMonoidalDagger) (bimMonoidalDagger.adjoint W.dualEv) (bimMonoidalDagger.adjoint W.dualCoev)
        (chainMap SR.seedData SR.rightData (bimMonoidalDagger.adjoint u ≫ SR.wireSplit)) :=
  rfl

end Chains.BimCat

end SymPlGH.Evaluation.Odd
