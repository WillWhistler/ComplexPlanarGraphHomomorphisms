module

public import SymPlGH.Evaluation.Odd.Fine.TwistHost
public import SymPlGH.Evaluation.Odd.Structure.ShoreSide

/-!
# The S-host and the descended probe of a shore under the slot action Lemmas 13.27 and 15.17

Lemmas 13.27 and 15.17.

For a slot permutation `g`, a slot `i` of a shore and its image `i' = g(i)`, on a full corner (`V Vᴴ = 1`):

* `ShoreSide.twistPos_eq`, `twist_sort`: the slot action carries the position of the shore at `i` to that at `i'`,
  and `i'` has the sort of `i`;
* `ShoreSide.twistCutW`, `twistEnd`: the cut wire and the cut end algebra `E = M Mᵛ` of the shore at the positions of
  the slots `i` and `i'`, as twisted correspondences (`twistEnd_fst`, `twistEnd_snd`: their components are the end
  algebras at `i` and `i'`);
* `ShoreSide.twistShoreHost`: **the S-host of the shore at `i` and `i'` as S-host data of twisted
  correspondences**: the hosts and corners are the opened letters with the slot action, the passage is the twisted
  S-host passage, the host map is the twisted host map of the cut, the positions are the twisted positions;
* `ShoreSide.twistProbe`: **the descended probe of the shore at `i` and `i'` as a probe of twisted
  correspondences**, the range of the twisted balancing projection; its components are the descended probes at `i`
  and `i'` (`twistProbe_P_fst`, `twistProbe_P_snd`, `twistProbe_chiL_fst`, `twistProbe_chiL_snd`).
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

include hgi in
/-- **The slot action carries the position of the shore at `i` to that at `i' = g(i)`.** -/
theorem twistPos_eq : cornerSlotAut O.res hV h_vv g (σ.pos O hV i) = σ.pos O hV i' :=
  hgi ▸ O.cornerSlotAut_cornerPos hV h_vv g (pt σ.s) i

include hgi in
/-- The twisted slot has the sort of the shore. -/
theorem twist_sort (hi : O.sort i = e σ.s) : O.sort i' = e σ.s :=
  hgi ▸ (sort_slotPerm O.sort g i).trans hi

/-- **The position of the shore at `i` and `i'`** as an endomorphism of the twisted unit. -/
abbrev twistPosUnit :
    𝟙_ (Twisted (cornerRefFrobenius hV) (cornerSlotAut O.res hV h_vv g)) ⟶
      𝟙_ (Twisted (cornerRefFrobenius hV) (cornerSlotAut O.res hV h_vv g)) :=
  Twisted.central (σ.pos O hV i) (σ.pos O hV i') (σ.pos_central O hV i) (σ.pos_central O hV i')
    (σ.twistPos_eq O hV h_vv g i i' hgi)

/-- **The cut wire of the shore at the slots `i` and `i'`**, a twisted correspondence. -/
abbrev twistCutW : Twisted (cornerRefFrobenius hV) (cornerSlotAut O.res hV h_vv g) :=
  Twisted.cut (twistCarrier O.res hV hp h_vv g σ.W pW) (σ.pos O hV i) (σ.pos O hV i')
    (σ.pos_central O hV i) (σ.pos_central O hV i') (σ.twistPos_eq O hV h_vv g i i' hgi) (σ.pos_idem O hV i)
    (σ.pos_idem O hV i') (σ.pos_star O hV i) (σ.pos_star O hV i')

/-- **The cut end algebra `E = M Mᵛ` of the shore at the slots `i` and `i'`.** -/
abbrev twistEnd :
    EndAlgebra (Twisted.monoidalDagger (F := cornerRefFrobenius hV) (a := cornerSlotAut O.res hV h_vv g)) :=
  Twisted.dualEnd (σ.twistCutW O hV hp h_vv g i i' hgi pW) (chartUnitScale (Fin q) σ.S)

/-- **The cut of the fine carrier at `i` and `i'`.** -/
abbrev twistCutD : Twisted (cornerRefFrobenius hV) (cornerSlotAut O.res hV h_vv g) :=
  Twisted.cut (twistCarrier O.res hV hp h_vv g σ.D pD) (σ.pos O hV i) (σ.pos O hV i')
    (σ.pos_central O hV i) (σ.pos_central O hV i') (σ.twistPos_eq O hV h_vv g i i' hgi) (σ.pos_idem O hV i)
    (σ.pos_idem O hV i') (σ.pos_star O hV i) (σ.pos_star O hV i')

/-- The inclusion of the cut of the fine carrier at `i` and `i'`. -/
abbrev twistCutDι : σ.twistCutD O hV hp h_vv g i i' hgi pD ⟶ twistCarrier O.res hV hp h_vv g σ.D pD :=
  Twisted.cutι (twistCarrier O.res hV hp h_vv g σ.D pD) (σ.pos O hV i) (σ.pos O hV i')
    (σ.pos_central O hV i) (σ.pos_central O hV i') (σ.twistPos_eq O hV h_vv g i i' hgi) (σ.pos_idem O hV i)
    (σ.pos_idem O hV i') (σ.pos_star O hV i) (σ.pos_star O hV i')

/-- **The S-host of the shore at the slots `i` and `i'`** (Lemma 15.17) as S-host data of twisted correspondences. -/
def twistShoreHost (hi : O.sort i = e σ.s) : ShoreHost (σ.twistEnd O hV hp h_vv g i i' hgi pW) :=
  have pU : CPass O.res V (CodeFamily.Carrier.unitC F) := passesCarrier_unitC O.res hV hp
  have pDA : CPass O.res V (σ.D.tensor σ.A) := passesCarrier_tensor O.res hV hp _ _ pD pA
  have pE : CPass O.res V (σ.W.tensor σ.Wv) := passesCarrier_tensor O.res hV hp _ _ pW pWv
  have pVL : CPass O.res V (σ.Wv.tensor σ.W) := passesCarrier_tensor O.res hV hp _ _ pWv pW
  Twisted.shoreHostOf (σ.twistEnd O hV hp h_vv g i i' hgi pW) (σ.shoreHost O hV hp i pD pA pW pWv hi)
    (σ.shoreHost O hV hp i' pD pA pW pWv (σ.twist_sort O g i i' hgi hi))
    (carrierTwist O.res hV hp h_vv g (σ.D.tensor σ.A) pDA) (carrierTwist O.res hV hp h_vv g σ.D pD)
    (σ.twistCutD O hV hp h_vv g i i' hgi pD).u
    (twistLetterAlg O.res hV hp h_vv g (σ.D.tensor σ.A) σ.host_sdf σ.hostMul_hom
      (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit) pDA (passesCarrier_tensor O.res hV hp _ _ pDA pDA) pU).mul.comm
    (twistLetterAlg O.res hV hp h_vv g (σ.D.tensor σ.A) σ.host_sdf σ.hostMul_hom
      (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit) pDA (passesCarrier_tensor O.res hV hp _ _ pDA pDA) pU).unit.comm
    (twistLetterAlg O.res hV hp h_vv g σ.D coordinateCopy_specialDaggerFrobenius
      (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD
      (passesCarrier_tensor O.res hV hp _ _ pD pD) pU).mul.comm
    (twistLetterAlg O.res hV hp h_vv g σ.D coordinateCopy_specialDaggerFrobenius
      (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD
      (passesCarrier_tensor O.res hV hp _ _ pD pD) pU).unit.comm
    (σ.twistPosUnit O hV h_vv g i i' hgi).comm
    (twistHostMap O.res hV hp h_vv g σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv pU pE pVL
      (passesCarrier_tensor O.res hV hp _ _ pU pW) (passesCarrier_tensor O.res hV hp _ _ pW pU)
      (passesCarrier_tensor O.res hV hp _ _ pU pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pU)
      (passesCarrier_tensor O.res hV hp _ _ pE pW) (passesCarrier_tensor O.res hV hp _ _ pW pVL)
      (passesCarrier_tensor O.res hV hp _ _ pVL pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pE)
      copy_snake_left copy_snake_right (σ.pos O hV i) (σ.pos O hV i')
      (σ.pos_central O hV i) (σ.pos_central O hV i') (σ.twistPos_eq O hV h_vv g i i' hgi) (σ.pos_idem O hV i)
      (σ.pos_idem O hV i') (σ.pos_star O hV i) (σ.pos_star O hV i')
      (σ.D.tensor σ.A) σ.chart_hom pDA).comm
    (Twisted.Hom.adj (twistShostPass O.res hV hp h_vv g σ.r_hom σ.s_hom (σ.hostPasses O hV hp pD pA))).comm
    (σ.twistCutDι O hV hp h_vv g i i' hgi pD).comm

/-! ### The descended probe -/

/-- The laws of the twisted cut end algebra: those of the end algebras at `i` and `i'`. -/
theorem twistEnd_laws (hi : O.sort i = e σ.s) : (σ.twistEnd O hV hp h_vv g i i' hgi pW).Laws where
  mul_assoc := Twisted.Hom.ext (σ.shoreEnd_laws O hV hp i pW hi).mul_assoc
    (σ.shoreEnd_laws O hV hp i' pW (σ.twist_sort O g i i' hgi hi)).mul_assoc
  unit_mul := Twisted.Hom.ext (σ.shoreEnd_laws O hV hp i pW hi).unit_mul
    (σ.shoreEnd_laws O hV hp i' pW (σ.twist_sort O g i i' hgi hi)).unit_mul
  mul_unit := Twisted.Hom.ext (σ.shoreEnd_laws O hV hp i pW hi).mul_unit
    (σ.shoreEnd_laws O hV hp i' pW (σ.twist_sort O g i i' hgi hi)).mul_unit
  special := Twisted.Hom.ext (σ.shoreEnd_laws O hV hp i pW hi).special
    (σ.shoreEnd_laws O hV hp i' pW (σ.twist_sort O g i i' hgi hi)).special
  frobenius := Twisted.Hom.ext (σ.shoreEnd_laws O hV hp i pW hi).frobenius
    (σ.shoreEnd_laws O hV hp i' pW (σ.twist_sort O g i i' hgi hi)).frobenius

/-- The twisted endomorphism algebra satisfies the snake identity. -/
theorem twistEnd_snake : (σ.twistEnd O hV hp h_vv g i i' hgi pW).Snake :=
  Twisted.Hom.ext (σ.shoreEnd_snake O hV hp i pW) (σ.shoreEnd_snake O hV hp i' pW)

/-- The evaluation of the twisted endomorphism algebra is normalized. -/
theorem twistEnd_evNorm (hi : O.sort i = e σ.s) : (σ.twistEnd O hV hp h_vv g i i' hgi pW).EvNorm :=
  Twisted.Hom.ext (σ.shoreEnd_evNorm O hV hp i pW hi)
    (σ.shoreEnd_evNorm O hV hp i' pW (σ.twist_sort O g i i' hgi hi))

/-- **The balancing projection of `Mᵛ ⊗_E (D M)` at `i` and `i'`**, through the twisted S-host. -/
abbrev twistBalancing (hi : O.sort i = e σ.s) :=
  EndAlgebra.balancing (((σ.twistEnd O hV hp h_vv g i i' hgi pW).wireModule
    (σ.twistEnd_laws O hV hp h_vv g i i' hgi pW hi) (σ.twistEnd_snake O hV hp h_vv g i i' hgi pW)).transport
    (σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).corner.host
    ((σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).corner.host_mul
      (σ.twistEnd_laws O hV hp h_vv g i i' hgi pW hi))
    ((σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).corner.host_unit
      (σ.twistEnd_laws O hV hp h_vv g i i' hgi pW hi))
    ((σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).corner.host_comul
      (σ.twistEnd_laws O hV hp h_vv g i i' hgi pW hi)))

/-- **The descended probe at `i` and `i'`**: the range of the twisted balancing projection. -/
abbrev twistProbeObj (hi : O.sort i = e σ.s) : Twisted (cornerRefFrobenius hV) (cornerSlotAut O.res hV h_vv g) :=
  Twisted.range _ (σ.twistBalancing O hV hp h_vv g i i' hgi pD pA pW pWv hi)
    (congrArg Twisted.Hom.fst (EndAlgebra.balancing_idem _ (σ.twistEnd_evNorm O hV hp h_vv g i i' hgi pW hi)))
    (congrArg Twisted.Hom.fst (EndAlgebra.balancing_adjoint _ (σ.twistEnd_evNorm O hV hp h_vv g i i' hgi pW hi)))
    (congrArg Twisted.Hom.snd (EndAlgebra.balancing_idem _ (σ.twistEnd_evNorm O hV hp h_vv g i i' hgi pW hi)))
    (congrArg Twisted.Hom.snd (EndAlgebra.balancing_adjoint _ (σ.twistEnd_evNorm O hV hp h_vv g i i' hgi pW hi)))

/-- The splitting of the twisted balancing projection. -/
abbrev twistProbeι (hi : O.sort i = e σ.s) :=
  Twisted.rangeι _ (σ.twistBalancing O hV hp h_vv g i i' hgi pD pA pW pWv hi)
    (congrArg Twisted.Hom.fst (EndAlgebra.balancing_idem _ (σ.twistEnd_evNorm O hV hp h_vv g i i' hgi pW hi)))
    (congrArg Twisted.Hom.fst (EndAlgebra.balancing_adjoint _ (σ.twistEnd_evNorm O hV hp h_vv g i i' hgi pW hi)))
    (congrArg Twisted.Hom.snd (EndAlgebra.balancing_idem _ (σ.twistEnd_evNorm O hV hp h_vv g i i' hgi pW hi)))
    (congrArg Twisted.Hom.snd (EndAlgebra.balancing_adjoint _ (σ.twistEnd_evNorm O hV hp h_vv g i i' hgi pW hi)))

/-- **The descended probe of the shore at `i` and `i'`** (Lemma 15.17) as a probe of twisted correspondences. -/
abbrev twistProbe (hi : O.sort i = e σ.s) :
    (σ.twistEnd O hV hp h_vv g i i' hgi pW).FrobeniusProbe (σ.twistEnd_laws O hV hp h_vv g i i' hgi pW hi)
      (σ.twistEnd_snake O hV hp h_vv g i i' hgi pW) :=
  (σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).probe (σ.twistEnd_laws O hV hp h_vv g i i' hgi pW hi)
    (σ.twistEnd_snake O hV hp h_vv g i i' hgi pW) (σ.twistProbeObj O hV hp h_vv g i i' hgi pD pA pW pWv hi)
    (σ.twistProbeι O hV hp h_vv g i i' hgi pD pA pW pWv hi)
    (Twisted.Hom.ext (BimCat.rangeι_iso _ _ _) (BimCat.rangeι_iso _ _ _))
    (Twisted.Hom.ext (BimCat.rangeι_range _ _ _) (BimCat.rangeι_range _ _ _))

end ShoreSide

end SymPlGH.Evaluation.Odd
