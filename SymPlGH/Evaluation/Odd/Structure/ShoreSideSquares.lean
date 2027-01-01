module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSide
public import SymPlGH.Evaluation.Odd.Structure.OuterTransit
public import SymPlGH.Evaluation.Odd.Structure.WireSupportAt
public import SymPlGH.Evaluation.Odd.Fine.LetterCounit
public import SymPlGH.Evaluation.Odd.Chains.CutGram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The squares of a shore at a support pair, over a side (Lemma 15.16)

Lemma 15.16 (for every right position `k`, `z^R_k P = P z^R_k`; `l := z^L_i` commutes with `N` and acts centrally
on `calA`).

At the matrices `M : ShoreMatrices`, the positions of the copied points at the slots of either sort (`posS`), and over
a side `σ` of a code family (namespace `ShoreSide`; `ShoreSide.posS` the positions of its copied points), with `p` the
position of the own code at a slot of the own sort:

* `otherPos`, `otherPos_calA`, `otherPos_N`, `otherPosS_calA`, `otherPosS_N`: the positions of the copied point of
  the other code act equally on both sides of `calA = F(D)` and of `N` (the other code passes its point through `D`
  and `N` literally, Theorem 15.11, Lemma 15.16);
* `shoreRetract`, `shoreRetract_split`: a retraction of the unit of `N`;
* `shorePkgs`: the packages of the shore with the positions of the other code as the own positions of the packages and
  those of the own code as the opposite ones;
* `shore_splitDual`: the split dual of the wire (Lemma 15.16, `W^v = M^v ⊗_A pN`), with the scalar `a^(1/2)`;
* `HΓ`: the statement of the left square of the compressed action of `N` with the twist `b` (Step 6), the field `hΓ`;
* `shoreSquares`: **the squares of the shore**, from `HΓ` and `OppFixed`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker Classical

namespace OddSupportPair.ShoreMatrices

/-- The squared norm of the all-ones column is its length. -/
theorem unitNormSq_onesCol {q : ℕ} : unitNormSq (onesCol (Fin q)) = (q : ℂ) := by
  simp [unitNormSq, onesCol, Matrix.mul_apply]

/-- The trace of the reference on its unit is its dimension. -/
theorem refTau_one {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K) :
    F.τ 1 = F.k := by
  rw [← F.sum_sq, map_sum]
  simp [F.orthonormal]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}

/-- **The positions of the copied point of the code `b` at the slots of sort `b`** (Lemma 15.16 and Theorem 15.11). -/
abbrev posS (M : pair.ShoreMatrices C finite charts) (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ}
    {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (b : Bool)
    (l : Fin ((outerCodeFamily _ _ M.hL M.hR).slotCount O.sort b)) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  O.unitPos hV (M.flips_pt b) ((outerCodeFamily _ _ M.hL M.hR).slotAt O.sort b l)

end OddSupportPair.ShoreMatrices

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

/-- **The positions of the copied point of the outer code `b` at the slots of its sort** (Lemma 15.16 and
Theorem 15.11). -/
abbrev posS (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
    (hV : CornerData O.res.refAlg V) (b : Bool) (l : Fin (F.slotCount O.sort (e b))) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  O.unitPos hV (σ.flips b) (F.slotAt O.sort (e b) l)

variable (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (i : Fin (O.n + 2)) (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W)
  (pWv : CPass O.res V σ.Wv) (pN : CPass O.res V σ.N)

/-- **The positions of the other code**: the positions of its copied point. -/
abbrev otherPos (l : Fin (O.n + 2)) : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  O.unitPos hV (σ.flips (!σ.s)) l

/-- **The positions of the other code act equally on both sides of `calA = F(D)`** (Lemma 15.16). -/
theorem otherPos_calA (l : Fin (O.n + 2)) :
    UnitCommutes (σ.otherPos O hV l) (carrierData O.res σ.D hV hp pD).letter := by
  unfold otherPos OuterOpening.unitPos
  rw [BimCat.unitCommutes_iff]
  exact (carrierData O.res σ.D hV hp pD).left_eq_right_of_passes
    (O.position (s := e (!σ.s)) (pt (!σ.s)) l)
    (O.position_passesCarrier σ.D (e (!σ.s)) (pt (!σ.s)) l
      σ.D_opp
      (O.position_central (σ.flips (!σ.s)) l))

/-- **The positions of the other code commute with `N`** (Lemma 15.16). -/
theorem otherPos_N (l : Fin (O.n + 2)) :
    UnitCommutes (σ.otherPos O hV l) (σ.shoreN O hV hp pN).obj := by
  unfold otherPos OuterOpening.unitPos
  rw [BimCat.unitCommutes_iff]
  exact (carrierData O.res σ.N hV hp pN).left_eq_right_of_passes
    (O.position (s := e (!σ.s)) (pt (!σ.s)) l)
    (O.position_passesCarrier σ.N (e (!σ.s)) (pt (!σ.s)) l
      σ.N_opp
      (O.position_central (σ.flips (!σ.s)) l))

/-- The position projections of the other side commute, as unit cuts, with the letter of the
    carrier data. -/
theorem otherPosS_calA (l : Fin (F.slotCount O.sort (e (!σ.s)))) :
    UnitCommutes (σ.posS O hV (!σ.s) l) (carrierData O.res σ.D hV hp pD).letter :=
  σ.otherPos_calA O hV hp pD _

/-- The positions of the other shore commute with the shore algebra. -/
theorem otherPosS_N (l : Fin (F.slotCount O.sort (e (!σ.s)))) :
    UnitCommutes (σ.posS O hV (!σ.s) l) (σ.shoreN O hV hp pN).obj :=
  σ.otherPos_N O hV hp pN _

/-- **A retraction of the unit of `N`**: `|η|⁻² η^*`. -/
abbrev shoreRetract : (σ.shoreN O hV hp pN).obj ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  letterRetract O.res σ.N coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.N σ.N_magic) (hom_onesCol σ.N σ.N_rowUnit) pN

include σ in
/-- The all-ones column is nonzero. -/
theorem onesCol_ne_zero : onesCol (Fin q) ≠ 0 := by
  intro h
  have := congrFun (congrFun h (Classical.arbitrary σ.S).1) ()
  simp [onesCol] at this

/-- The unit of the shore algebra followed by its retraction is the identity. -/
theorem shoreRetract_split :
    (σ.shoreN O hV hp pN).unit ≫ σ.shoreRetract O hV hp pN = 𝟙 _ :=
  letterRetract_split O.res σ.N coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.N σ.N_magic) (hom_onesCol σ.N σ.N_rowUnit) pN
    (passesCarrier_unitC O.res hV hp) σ.onesCol_ne_zero

/-- The class count of the shore is nonzero. -/
theorem classCount_ne : σ.classCount ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- **The packages of the shore** with the positions of the other code at its slots as the own positions of the
packages and those of the own code as the opposite ones. -/
abbrev shorePkgs (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi) :=
  σ.shorePackages O hV hp i pD pA pW pWv pN hi hcpi (σ.posS O hV (!σ.s)) (σ.posS O hV σ.s)

/-- Scalar identity for the split dual of the shore. -/
theorem splitDual_scalar :
    (chartUnitScale (Fin q) σ.S)⁻¹ * star (chartUnitScale (Fin q) σ.S)⁻¹ *
        (chartUnitScale (Fin q) σ.S * star (chartUnitScale (Fin q) σ.S) * q * σ.classCount⁻¹ * q) =
      star (chartUnitScale (Fin q) σ.S) * chartUnitScale (Fin q) σ.S * q := by
  have hh := σ.classCount_ne
  have hcc : σ.classCount = ((Fintype.card (Fin q) / σ.S.card : ℕ) : ℂ) := by
    simp only [classCount, Fintype.card_fin]
  have hc2 : (q : ℂ) * σ.classCount⁻¹ = (σ.S.card : ℂ) := by
    rw [hcc] at hh ⊢
    rw [← σ.card_mul, mul_assoc, mul_inv_cancel₀ hh, mul_one]
  have ht0 : chartUnitScale (Fin q) σ.S ≠ 0 := σ.scale_ne
  have hst0 : star (chartUnitScale (Fin q) σ.S) ≠ 0 := star_ne_zero.mpr ht0
  calc (chartUnitScale (Fin q) σ.S)⁻¹ * star (chartUnitScale (Fin q) σ.S)⁻¹ *
        (chartUnitScale (Fin q) σ.S * star (chartUnitScale (Fin q) σ.S) * q * σ.classCount⁻¹ * q)
      = (q * σ.classCount⁻¹) * q * ((chartUnitScale (Fin q) σ.S)⁻¹ * chartUnitScale (Fin q) σ.S) *
          (star (chartUnitScale (Fin q) σ.S)⁻¹ * star (chartUnitScale (Fin q) σ.S)) := by
        ring
    _ = _ := by
        rw [hc2, inv_mul_cancel₀ ht0, star_inv₀, inv_mul_cancel₀ hst0, σ.scale_normSq]
        ring

/-- The dimension count for the split dual of the shore. -/
theorem splitDual_dim (hi : O.sort i = e σ.s) :
    (q : ℂ) * ((carrierData O.res σ.W hV hp pW).letter.bim.left (σ.pos O hV i)).trace =
      star (chartUnitScale (Fin q) σ.S) * chartUnitScale (Fin q) σ.S * q * (cornerRefFrobenius hV).k := by
  have htr1 := σ.shore_trace O hV hp i pW hi 1
  rw [op_one, map_one, Matrix.mul_one, OddSupportPair.ShoreMatrices.refTau_one] at htr1
  rw [htr1, σ.scale_normSq]
  ring

/-- **The split dual of the wire** (Lemma 15.16, `W^v = M^v ⊗_A pN`), with the scalar `a^(1/2)` (the fields `ιd`,
`ιd_iso`, `hc₁`, `hc₂` of the shore squares). -/
theorem shore_splitDual (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi) :
    ∃ ιd : BimCat.dualObj (carrierData O.res σ.W hV hp pW).letter ⟶
        (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).A.Md ⊗
          (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).N.obj, ιd ≫ BimCat.adj ιd = 𝟙 _ ∧
      (BimCat.wireDataOf (carrierData O.res σ.W hV hp pW).letter (σ.shoreSeed O hV hp pW)
          (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).hseed).cup ≫
          (ιd ▷ (carrierData O.res σ.W hV hp pW).letter) =
        (star (chartUnitScale (Fin q) σ.S) •
          splitCup ((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).N.unit ≫
            BimCat.adj (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).N.mul)
            (BimCat.adj (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).A.ev)) ≫
          (((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).A.Md ⊗
            (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).N.obj) ◁
            BimCat.adj (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).wireSplit) ∧
      (star (chartUnitScale (Fin q) σ.S) •
          splitCup ((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).N.unit ≫
            BimCat.adj (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).N.mul)
            (BimCat.adj (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).A.ev)) ≫
          (BimCat.adj ιd ▷ ((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).N.obj ⊗
            (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).A.M)) =
        (BimCat.wireDataOf (carrierData O.res σ.W hV hp pW).letter (σ.shoreSeed O hV hp pW)
          (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).hseed).cup ≫
          (BimCat.dualObj (carrierData O.res σ.W hV hp pW).letter ◁
            (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).wireSplit) := by
  have hη := letterUnit_norm O.res σ.N coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.N σ.N_magic) (hom_onesCol σ.N σ.N_rowUnit) pN
    (passesCarrier_unitC O.res hV hp)
  rw [OddSupportPair.ShoreMatrices.unitNormSq_onesCol] at hη
  exact (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).exists_splitDual_shore
    (q := (q : ℂ)) (qN := (q : ℂ)) (q' := (q : ℂ))
    (cv := star (chartUnitScale (Fin q) σ.S) * chartUnitScale (Fin q) σ.S * q)
    (t := chartUnitScale (Fin q) σ.S)
    (fun x => ((carrierData O.res σ.W hV hp pW).trace_letter_left x).trans
      (congrArg (· * _) (congrArg Nat.cast (Fintype.card_fin q))))
    (fun x => ((carrierData O.res σ.N hV hp pN).trace_letter_right x).trans
      (congrArg (· * _) (congrArg Nat.cast (Fintype.card_fin q))))
    hη σ.classCount_ne σ.scale_ne rfl σ.splitDual_scalar (σ.splitDual_dim O hV hp i pW hi)

/-- **The statement of the left square of the compressed action** (Lemma 15.16, the field `hΓ` of the
shore squares): the corner passage satisfies the left square of the compressed left action
`Γ(n ⊗ m) = p n m` of `N` on `M = pW` with the twist `b` of the right-action passage. -/
def HΓ (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi) : Prop :=
  let S := σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi
  let Γ := MoritaWire.gam S.N S.lamW (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
    (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i))
  (S.probe.P ◁ Γ) ≫ S.seedData.cornerPass =
    (α_ S.probe.P S.N.obj S.A.M).inv ≫ (S.rightData.b ▷ S.A.M) ≫ (α_ S.N.obj S.probe.P S.A.M).hom ≫
      (S.N.obj ◁ S.seedData.cornerPass) ≫ (α_ S.N.obj S.A.M S.probe.P).inv ≫ (Γ ▷ S.probe.P)

/-- **The squares of the shore** (Lemma 15.16) at the position `p` of the own code at a slot
of its sort, from the left square `HΓ` and the fixed curries `OppFixed` of the positions of the own code. -/
def shoreSquares (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi)
    (hΓ : σ.HΓ O hV hp i pD pA pW pWv pN hi hcpi) (hopp : σ.OppFixed O hV hp i pD pA pW pWv hi) :
    BimCat.ShoreSquares (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi) where
  hΓ := hΓ
  ιd := (σ.shore_splitDual O hV hp i pD pA pW pWv pN hi hcpi).choose
  ιd_iso := (σ.shore_splitDual O hV hp i pD pA pW pWv pN hi hcpi).choose_spec.1
  s := star (chartUnitScale (Fin q) σ.S)
  hs0 := star_ne_zero.mpr σ.scale_ne
  hc₁ := (σ.shore_splitDual O hV hp i pD pA pW pWv pN hi hcpi).choose_spec.2.1
  hc₂ := (σ.shore_splitDual O hV hp i pD pA pW pWv pN hi hcpi).choose_spec.2.2
  p_fixed := hopp i
  opp_fixed := fun j => hopp (F.slotAt O.sort (e σ.s) j)
  own_N := σ.otherPosS_N O hV hp pN
  own_A := σ.otherPosS_calA O hV hp pD
  e := σ.shoreRetract O hV hp pN
  split := σ.shoreRetract_split O hV hp pN

end ShoreSide

end SymPlGH.Evaluation.Odd
