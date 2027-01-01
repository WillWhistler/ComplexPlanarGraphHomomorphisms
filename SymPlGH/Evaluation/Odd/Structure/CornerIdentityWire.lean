module

public import SymPlGH.Evaluation.Odd.Structure.CornerCarrier
public import SymPlGH.Evaluation.Odd.Structure.OuterFineLetter
public import SymPlGH.Evaluation.Odd.Fine.OpenedPositionCorner
public import SymPlGH.Evaluation.Odd.Fine.OpenedHom
public import SymPlGH.Evaluation.Frames.SlotPassageBlocks
public import SymPlGH.Evaluation.Odd.Structure.PositionLaws
public import SymPlGH.Evaluation.Odd.Chains.CutWire
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner `p F(V) p = pK ⊗ U Y` of the wire (Lemma 15.16)

Lemma 15.16 (in the opening, right multiplication by `p` on `F(V) = K ⊗ V` passes the point of the factor `j`
through the vector by the sum over `J` of `(M^R_(J J_0) x) ⊗ γ_j(e_J)`, and `z^R_j` central and
`γ_j(e_(J_0)) γ_j(e_J) = [J = J_0] γ_j(e_(J_0))` give `p F(V) p = pK ⊗ U Y`).

At a support pair, on the opened left carrier `W = F(V_(L,1))` at a passing component, let `p` be the
position of the copied point `J₀` of `O_R` at a right slot. Then:

* `OddSupportPair.corner_hom`: the range projection `Z₀ = U_m U_m^*` of the masked source is natural for
  the codes on `V_(L,1)`;
* `OddSupportPair.wire_cornerCut`: `l(p) r(p) = p ⊗ Z₀` on `W`, in the coordinates of the component:
  the cut of the wire by `p` on both sides is `pK ⊗ U Y`;
* `OddSupportPair.cornerCarrier_pass`: the component passes the corner carrier `Y_S`;
* `OddSupportPair.cornerIncl`: the opening `F(Y_S) → W` of the inclusion of the corner, an isometric map
  of bimodules with matrix `1 ⊗ U_m`.
* `OuterOpening.wire_cornerCut_of`, `restrict_pass_of`, `restrictIncl`, `restrictIncl_iso`, `wire_corner_range_of`:
  the same for a carrier `W` and an isometry `U` with `U U^*` natural for the codes, read by the own code at its
  point as `U U^*` and killed by its other blocks there (`OddSupportPair.L1_pointBlock`, `L1_pointBlock_off` at
  `V_(L,1)`); the statements at the support pair are their instances.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory Matrix MulOpposite SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Classical Matrix Kronecker

/-- The left action of `a` applied to `x` is the multiplication of `a ⊗ x`. -/
alias frobeniusLeftAction_mul_eq_columnTensor := SymPlGH.Evaluation.Odd.Codes.FrameChain.leftAction_mul

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {X Y : Type} [Fintype X]
  [DecidableEq X] [Fintype Y]
  [DecidableEq Y]

/-- **The cut of a wire by a position on both sides** (Lemma 15.16, `p F(V) p = pK ⊗ U Y`): when the code
`s` reads its point `x` on the carrier `W` as the range projection `Z = U U^*` of an isometry `U` with `Z` natural
for the codes, and every other block of `s` at `x` kills `Z`, the position `p` of `x` at a slot satisfies
`l(p) r(p) = p ⊗ Z`. -/
theorem wire_cornerCut_of (W : F.Carrier X) (Um : Matrix X Y ℂ) (iso : Umᴴ * Um = 1)
    (hZ : Carrier.Hom W W (Um * Umᴴ)) {s : σ} (x : F.X s) (flips : F.PointFlips s x)
    (hpt : passageBlock (W.pass s) x x = Um * Umᴴ)
    (hoff : ∀ b, b ≠ x → passageBlock (W.pass s) b x * (Um * Umᴴ) = 0)
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass W O.sort O.res.ι) (V * Vᴴ))
    (i : Fin (O.n + 2)) :
    (carrierData O.res W hV hp pass).letter.bim.left
        (⟨cornerHom hV (O.position x i), _, rfl⟩ : cornerAlg hV) *
      (carrierData O.res W hV hp pass).letter.bim.right
        (op (⟨cornerHom hV (O.position x i), _, rfl⟩ : cornerAlg hV)) =
      (cornerHom hV (O.position x i) : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (Um * Umᴴ) := by
  have hcZ := passNatural_of_hom O.res hV hp hZ pass pass
  have central := O.position_central flips i
  have hRt : frobRight O.mul (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) *
      O.res.unitCol) = frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) :=
    (eq_frobRight_of_comm O.laws (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i)) fun a' =>
      central _ (frobeniusLeftAction_intertwines O.mul a' O.laws.assoc)).symm
  have hZZ : Um * Umᴴ * (Um * Umᴴ) = Um * Umᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ, iso, Matrix.one_mul]
  have eJ : frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) *
      frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) =
      frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) := by
    rw [← leftAction_leftAction O.laws, frobeniusLeftAction_mul_eq_columnTensor,
      O.res.compSlotImage_mul_slot]
    simp
  have eN : ∀ b : F.X s, b ≠ x →
      frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, b⟩ i) *
        frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) = 0 := by
    intro b hb
    have h' : ¬ ((⟨s, b⟩ : F.Pt) = ⟨s, x⟩) := fun e => hb (eq_of_heq (Sigma.mk.inj e).2)
    rw [← leftAction_leftAction O.laws, frobeniusLeftAction_mul_eq_columnTensor,
      O.res.compSlotImage_mul_slot]
    simp only [h', ↓reduceIte]
    ext i' j'
    simp [frobeniusLeftAction_apply]
  have hBZ : ∑ b, (passageBlock (W.pass s) b x * (Um * Umᴴ)) ⊗ₖ
      frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, b⟩ i) =
      (Um * Umᴴ) ⊗ₖ frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) := by
    refine (Fintype.sum_eq_single x (fun b hb => ?_)).trans ?_
    · rw [hoff b hb, zero_kronecker]
    · rw [hpt, hZZ]
  have hprod : ∑ b, passageBlock (W.pass s) b x ⊗ₖ
      (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, b⟩ i) *
        frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i)) =
      (Um * Umᴴ) ⊗ₖ frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) := by
    refine (Fintype.sum_eq_single x (fun b hb => ?_)).trans ?_
    · rw [eN b hb, kronecker_zero]
    · rw [eJ, hpt]
  exact (carrierData O.res W hV hp pass).left_right_position
    (fun e => SlotResolution.compPass_compSlotImage_code F W O.res s x i e)
    (Um * Umᴴ) hcZ hRt hBZ hprod
    (frobeniusLeftAction_intertwines O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) O.laws.assoc) _ rfl

/-- **A component passes the restriction of a carrier** to a subspace kept by the codes, as it passes the carrier:
the right action of the component projection on the opening of the restriction is the restriction of that on the
carrier. -/
theorem restrict_pass_of (W : F.Carrier X) (Um : Matrix X Y ℂ) (iso : Umᴴ * Um = 1)
    (keep : ∀ s a b, passageBlock (W.pass s) a b * Um = Um * (Umᴴ * passageBlock (W.pass s) a b * Um))
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (_hV : CornerData O.res.refAlg V) (_hp : V * Vᴴ ∈ O.res.refAlg)
    (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass W O.sort O.res.ι) (V * Vᴴ)) :
    PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass (W.restrict Um iso keep) O.sort O.res.ι)
      (V * Vᴴ) := by
  set c₁ := F.compPass (W.restrict Um iso keep) O.sort O.res.ι
  set c₂ := F.compPass W O.sort O.res.ι
  have nat : c₂ * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Um) = (Um ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ)) * c₁ :=
    (matrixCarrierNaturality_iff_block _ _ _).mpr fun a b =>
      CodeFamily.Carrier.Hom.compPass O.res (Carrier.Hom.restrict W Um iso keep) a b
  have u₁ : c₁ᴴ * c₁ = 1 ∧ c₁ * c₁ᴴ = 1 := O.res.compPass_unitary' _
  have u₂ : c₂ᴴ * c₂ = 1 ∧ c₂ * c₂ᴴ = 1 := O.res.compPass_unitary' _
  have adjn : c₂ᴴ * (Um ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ)) =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Um) * c₁ᴴ := by
    calc c₂ᴴ * (Um ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ))
        = c₂ᴴ * ((Um ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ)) * c₁) * c₁ᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, u₁.2, Matrix.mul_one]
      _ = c₂ᴴ * c₂ * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Um) * c₁ᴴ := by
          rw [← nat, Matrix.mul_assoc c₂ᴴ c₂]
      _ = _ := by rw [u₂.1, Matrix.one_mul]
  have key : openedRight O.mul O.res.unitCol c₂ (V * Vᴴ) * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Um) =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Um) * openedRight O.mul O.res.unitCol c₁ (V * Vᴴ) := by
    unfold openedRight
    have sw : ((1 : Matrix X X ℂ) ⊗ₖ frobRight O.mul (V * Vᴴ * O.res.unitCol)) *
        (Um ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ)) =
        (Um ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight O.mul (V * Vᴴ * O.res.unitCol)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    rw [Matrix.mul_assoc, nat, ← Matrix.mul_assoc, Matrix.mul_assoc c₂ᴴ, sw, ← Matrix.mul_assoc, adjn]
    simp only [Matrix.mul_assoc]
  have hpass : openedRight O.mul O.res.unitCol c₂ (V * Vᴴ) = (V * Vᴴ) ⊗ₖ (1 : Matrix X X ℂ) := pass
  rw [hpass] at key
  have isoK : ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Um)ᴴ * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Um) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, iso, one_kronecker_one]
  have e := congrArg (fun T => ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Um)ᴴ * T) key
  simp only at e
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, isoK, Matrix.one_mul] at e
  change openedRight O.mul O.res.unitCol c₁ (V * Vᴴ) = (V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)
  rw [← e, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, iso, Matrix.one_mul]

/-- **The opening of the inclusion of a restricted carrier** (Lemma 13.19), with matrix `1 ⊗ U`. -/
def restrictIncl (W : F.Carrier X) (Um : Matrix X Y ℂ) (iso : Umᴴ * Um = 1)
    (keep : ∀ s a b, passageBlock (W.pass s) a b * Um = Um * (Umᴴ * passageBlock (W.pass s) a b * Um))
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass W O.sort O.res.ι) (V * Vᴴ)) :
    (carrierData O.res (W.restrict Um iso keep) hV hp (O.restrict_pass_of W Um iso keep hV hp pass)).letter ⟶
      (carrierData O.res W hV hp pass).letter :=
  carrierHom O.res hV hp (Carrier.Hom.restrict W Um iso keep) _ pass

/-- The inclusion of the restricted carrier is an isometry. -/
theorem restrictIncl_iso (W : F.Carrier X) (Um : Matrix X Y ℂ) (iso : Umᴴ * Um = 1)
    (keep : ∀ s a b, passageBlock (W.pass s) a b * Um = Um * (Umᴴ * passageBlock (W.pass s) a b * Um))
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass W O.sort O.res.ι) (V * Vᴴ)) :
    O.restrictIncl W Um iso keep hV hp pass ≫ BimCat.adj (O.restrictIncl W Um iso keep hV hp pass) = 𝟙 _ := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_id]
  change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Um)ᴴ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Um) = 1
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, iso, one_kronecker_one]

/-- **The corner of a wire** (Lemma 15.16, `p F(V) p = pK ⊗ U Y`): under the hypotheses of `wire_cornerCut_of`,
the range of `p F(Y) → F(Y) → W` for the restriction `Y = U^* W U` is the cut of `W` by `p` on both sides:
`ι^* ι = l(p) r(p)` with `ι = cutι ≫ restrictIncl`. -/
theorem wire_corner_range_of (W : F.Carrier X) (Um : Matrix X Y ℂ) (iso : Umᴴ * Um = 1)
    (keep : ∀ s a b, passageBlock (W.pass s) a b * Um = Um * (Umᴴ * passageBlock (W.pass s) a b * Um))
    {s : σ} (x : F.X s) (flips : F.PointFlips s x)
    (hpt : passageBlock (W.pass s) x x = Um * Umᴴ)
    (hoff : ∀ b, b ≠ x → passageBlock (W.pass s) b x * (Um * Umᴴ) = 0)
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass W O.sort O.res.ι) (V * Vᴴ))
    (i : Fin (O.n + 2)) (p : cornerAlg hV) (hpx : p = O.cornerPos hV x i)
    (hz : ∀ a, p * a = a * p) (hidem : p * p = p) (hstar : star p = p) :
    BimCat.adj (BimCat.cutι p hz
        (carrierData O.res (W.restrict Um iso keep) hV hp (O.restrict_pass_of W Um iso keep hV hp pass)).letter
          hidem hstar ≫ O.restrictIncl W Um iso keep hV hp pass) ≫
      (BimCat.cutι p hz
        (carrierData O.res (W.restrict Um iso keep) hV hp (O.restrict_pass_of W Um iso keep hV hp pass)).letter
          hidem hstar ≫ O.restrictIncl W Um iso keep hV hp pass) =
      unitLeft (BimCat.centralUnit p hz) (carrierData O.res W hV hp pass).letter ≫
        unitRight (BimCat.centralUnit p hz) (carrierData O.res W hV hp pass).letter := by
  have cut : (carrierData O.res W hV hp pass).letter.bim.left (O.cornerPos hV x i) *
      (carrierData O.res W hV hp pass).letter.bim.right (op (O.cornerPos hV x i)) =
      ((O.cornerPos hV x i : cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (Um * Umᴴ) :=
    O.wire_cornerCut_of W Um iso ((Carrier.Hom.restrict W Um iso keep).adjoint.comp
      (Carrier.Hom.restrict W Um iso keep)) x flips hpt hoff hV hp pass i
  have hc := congrArg BimCat.mat (BimCat.cutι_range p hz
    (carrierData O.res (W.restrict Um iso keep) hV hp (O.restrict_pass_of W Um iso keep hV hp pass)).letter
      hidem hstar)
  rw [BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_unitLeft] at hc
  apply BimCat.mat_injective
  simp only [BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_unitLeft, BimCat.mat_unitRight,
    conjTranspose_mul]
  rw [← (carrierData O.res W hV hp pass).letter.bim.commute]
  subst hpx
  rw [cut]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (BimCat.mat (BimCat.cutι _ hz _ hidem hstar)), hc,
    OpenedCarrierData.letter_left_val]
  simp only [restrictIncl, mat_carrierHom]
  have key : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Um) *
      ((((O.cornerPos hV x i : cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Um)ᴴ) =
      ((O.cornerPos hV x i : cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (Um * Umᴴ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  exact key

end OuterOpening

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The corner projection is natural for the codes** on the left carrier at grade one. -/
theorem OddSupportPair.corner_hom
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    {hL : SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion
      charts.left.classInclusion charts.left.neutralPassage)}
    {hR : SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion
      charts.right.classInclusion charts.right.neutralPassage)}
    (L1 : (outerCodeFamily _ _ hL hR).Carrier (Fin q))
    (h1 : L1.pass true = carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) 1)
    (h2 : L1.pass false = carrierPowerPassage charts.left.chargedPassage ((period - 1) * 1)) :
    Carrier.Hom L1 (pair.cornerCarrier C finite charts L1 h1 h2) charts.right.maskedSourceᴴ ∧
      Carrier.Hom (pair.cornerCarrier C finite charts L1 h1 h2) L1 charts.right.maskedSource ∧
      Carrier.Hom L1 L1 (charts.right.maskedSource * charts.right.maskedSourceᴴ) := by
  have hi : Carrier.Hom (pair.cornerCarrier C finite charts L1 h1 h2) L1 charts.right.maskedSource :=
    Carrier.Hom.restrict L1 _ _ _
  exact ⟨hi.adjoint, hi, hi.adjoint.comp hi⟩

/-- **The right code reads its copied point on `V_(L,1)` as the corner projection** (Lemma 15.16):
`B_(J₀ J₀) = U_m U_m^*`. -/
theorem OddSupportPair.L1_pointBlock
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    {hL : SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion
      charts.left.classInclusion charts.left.neutralPassage)}
    {hR : SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion
      charts.right.classInclusion charts.right.neutralPassage)}
    (L1 : (outerCodeFamily _ _ hL hR).Carrier (Fin q))
    (h1 : L1.pass true = carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) 1) :
    passageBlock (L1.pass true) charts.right.referenceClass charts.right.referenceClass =
      charts.right.maskedSource * charts.right.maskedSourceᴴ := by
  obtain ⟨-, -, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨point, -, -, -, -, -⟩ := pair.corner_of_cyclic C charts
  have hZ := charts.right.maskedSource_mul_conjTranspose
  have hBlock : passageBlock (L1.pass true) charts.right.referenceClass charts.right.referenceClass =
      passageBlock (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))
        charts.right.chargedPassage) charts.right.referenceClass charts.right.referenceClass := by
    rw [h1, lawsPL.power_one]
    rfl
  rw [hZ]
  exact hBlock.trans point

/-- **The other blocks of the right code at its copied point kill the corner projection** (Lemma 15.16):
`B_(J J₀) U_m U_m^* = 0` for `J ≠ J₀`. -/
theorem OddSupportPair.L1_pointBlock_off
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    {hL : SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion
      charts.left.classInclusion charts.left.neutralPassage)}
    {hR : SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion
      charts.right.classInclusion charts.right.neutralPassage)}
    (L1 : (outerCodeFamily _ _ hL hR).Carrier (Fin q))
    (h1 : L1.pass true = carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) 1)
    (b : (outerCodeFamily _ _ hL hR).X true) (hb : b ≠ charts.right.referenceClass) :
    passageBlock (L1.pass true) b charts.right.referenceClass *
      (charts.right.maskedSource * charts.right.maskedSourceᴴ) = 0 := by
  obtain ⟨-, -, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨-, -, -, -, blocks, -⟩ := pair.corner_of_cyclic C charts
  have hZ := charts.right.maskedSource_mul_conjTranspose
  have hBlock : passageBlock (L1.pass true) b charts.right.referenceClass =
      passageBlock (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))
        charts.right.chargedPassage) b charts.right.referenceClass := by
    rw [h1, lawsPL.power_one]
    rfl
  have hb2 : (b : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ≠ charts.right.referenceClass := hb
  rw [hZ]
  refine (congrArg (· * _) hBlock).trans ((blocks b charts.right.referenceClass).trans ?_)
  split_ifs with hh
  · exact absurd hh hb2
  · rfl

/-- **The component passes the corner carrier** `Y_S`, as it passes the wire: the right action of the
component projection on the opening of `Y_S` is the restriction of that on the wire. -/
theorem OddSupportPair.cornerCarrier_pass
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    {hL : SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion
      charts.left.classInclusion charts.left.neutralPassage)}
    {hR : SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion
      charts.right.classInclusion charts.right.neutralPassage)}
    (O : OuterOpening (outerCodeFamily _ _ hL hR)) (L1 : (outerCodeFamily _ _ hL hR).Carrier (Fin q))
    (h1 : L1.pass true = carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) 1)
    (h2 : L1.pass false = carrierPowerPassage charts.left.chargedPassage ((period - 1) * 1))
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (_hV : CornerData O.res.refAlg V)
    (_hp : V * Vᴴ ∈ O.res.refAlg)
    (pass : PassesCarrier ((outerCodeFamily _ _ hL hR).compMulOf O.sort O.res.ι) O.res.unitCol
      ((outerCodeFamily _ _ hL hR).compPass L1 O.sort O.res.ι) (V * Vᴴ)) :
    PassesCarrier ((outerCodeFamily _ _ hL hR).compMulOf O.sort O.res.ι) O.res.unitCol
      ((outerCodeFamily _ _ hL hR).compPass (pair.cornerCarrier C finite charts L1 h1 h2) O.sort O.res.ι)
      (V * Vᴴ) :=
  O.restrict_pass_of L1 charts.right.maskedSource
    (charts.right.maskedSource_isometry (core_isHadamard_of_cyclic C (pair.right.rightSupport_nonempty.choose.pos)))
    (pair.cornerCarrier_keep C finite charts _ _ L1 h1 h2) _hV _hp pass

/-- **The opening of the inclusion of the corner** `F(Y_S) → W` (Lemma 13.19), with matrix `1 ⊗ U_m`. -/
def OddSupportPair.cornerIncl
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    {hL : SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion
      charts.left.classInclusion charts.left.neutralPassage)}
    {hR : SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion
      charts.right.classInclusion charts.right.neutralPassage)}
    (O : OuterOpening (outerCodeFamily _ _ hL hR)) (L1 : (outerCodeFamily _ _ hL hR).Carrier (Fin q))
    (h1 : L1.pass true = carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) 1)
    (h2 : L1.pass false = carrierPowerPassage charts.left.chargedPassage ((period - 1) * 1))
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
    (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass : PassesCarrier ((outerCodeFamily _ _ hL hR).compMulOf O.sort O.res.ι) O.res.unitCol
      ((outerCodeFamily _ _ hL hR).compPass L1 O.sort O.res.ι) (V * Vᴴ)) :
    (carrierData O.res (pair.cornerCarrier C finite charts L1 h1 h2) hV hp
        (pair.cornerCarrier_pass C finite charts O L1 h1 h2 hV hp pass)).letter ⟶
      (carrierData O.res L1 hV hp pass).letter :=
  O.restrictIncl L1 charts.right.maskedSource
    (charts.right.maskedSource_isometry (core_isHadamard_of_cyclic C (pair.right.rightSupport_nonempty.choose.pos)))
    (pair.cornerCarrier_keep C finite charts _ _ L1 h1 h2) hV hp pass

end SymPlGH.Evaluation.Odd
