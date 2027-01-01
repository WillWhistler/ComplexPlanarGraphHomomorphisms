module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActPairRight
public import SymPlGH.Evaluation.Odd.Record.CompJSourcePair
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRankedReaders
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The head blocks of the old codes commute with the middle actions of the legs at the cell (Section 15)

See Section 15.

The passage of the two outer codes through a carrier has the joint blocks `B_((a, b), (c, d)) = B^L_(a c) B^R_(b d)`;
summing a row of one code gives the block of the other (`pairPassage_rowSum_false`, `pairPassage_rowSum_true`). So a
matrix commuting with the joint blocks of a row beside the identity commutes with the single blocks of that row
(`outerRow_comm_of_joint`). Commutation with a block beside the identity persists under conjugation of the block by a
unitary on the first factor and of the matrix by that unitary beside a second one (`conj_kron_comm`).

At the cell, the junction cut at the copied point pair commutes with the action with the pin moved of the legs of a
chart (`cellPinAct_legR_cut`), so the block of each old code at its copied point through `Wᵛ` does
(`cellHeadBlock_comm_pinAct`). The head letter of the first fused letter passes the old codes as `Wᵛ`, that of the
second as `Wᵛ` read along the source, where the action of the legs is read along the same unitaries. Hence the head
blocks of the old codes at their copied points commute with the middle actions of the legs at both fused letters
(`cellLegs_headQ`): the premise `hQ` of `ResolvedChargedData.ExtendedReaders.HeadCuts.ofCopied`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

private theorem sum_kron_one' {ι A B : Type} [Fintype ι] [Fintype B] [DecidableEq B] (M : ι → Matrix A A ℂ) :
    (∑ i, M i) ⊗ₖ (1 : Matrix B B ℂ) = ∑ i, M i ⊗ₖ (1 : Matrix B B ℂ) := by
  ext ⟨x, z⟩ ⟨y, w⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- A row sum of the pair passage at the first slot. -/
theorem pairPassage_rowSum_false (Pc : S.outer.Carrier Y) (a : S.outer.X false) (b : S.outer.X true)
    (c : S.outer.X false) :
    ∑ d : S.outer.X true, passageBlock (pairPassage Pc) (a, b) (c, d) = passageBlock (Pc.pass false) a c := by
  simp only [pairPassage, passageBlock_successiveCablePassage, ← Finset.mul_sum, (Pc.magic true).rowSum,
    Matrix.mul_one]

/-- A row sum of the pair passage at the second slot. -/
theorem pairPassage_rowSum_true (Pc : S.outer.Carrier Y) (a : S.outer.X false) (b : S.outer.X true)
    (d : S.outer.X true) :
    ∑ c : S.outer.X false, passageBlock (pairPassage Pc) (a, b) (c, d) = passageBlock (Pc.pass true) b d := by
  simp only [pairPassage, passageBlock_successiveCablePassage, ← Finset.sum_mul, (Pc.magic false).rowSum,
    Matrix.one_mul]

/-- **Commutation with the joint blocks of a row gives commutation with the single blocks of the row.** -/
theorem outerRow_comm_of_joint (Pc : S.outer.Carrier Y) (r : ∀ s, S.outer.X s) (A : Matrix (Y × Z) (Y × Z) ℂ)
    (hj : ∀ c : oneSlotPt S, (passageBlock (pairPassage Pc) (r false, r true) c ⊗ₖ (1 : Matrix Z Z ℂ)) * A =
      A * (passageBlock (pairPassage Pc) (r false, r true) c ⊗ₖ (1 : Matrix Z Z ℂ)))
    (o : Bool) (c : S.outer.X o) :
    (passageBlock (Pc.pass o) (r o) c ⊗ₖ (1 : Matrix Z Z ℂ)) * A = A * (passageBlock (Pc.pass o) (r o) c ⊗ₖ 1) := by
  cases o
  · rw [← pairPassage_rowSum_false Pc (r false) (r true) c, sum_kron_one', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => hj (c, d)
  · rw [← pairPassage_rowSum_true Pc (r false) (r true) c, sum_kron_one', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => hj (d, c)

end Generic

section Conj

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **Commutation with a block beside the identity persists under conjugation** by unitaries `U_h` on the first factor
and `U_h ⊗ U_r` on the pair. -/
theorem conj_kron_comm (Uh : Matrix Y Y ℂ) (Ur : Matrix Z Z ℂ) (hUh : Uh * Uhᴴ = 1) (hUr : Ur * Urᴴ = 1)
    (B : Matrix Y Y ℂ) (A : Matrix (Y × Z) (Y × Z) ℂ)
    (h : (B ⊗ₖ (1 : Matrix Z Z ℂ)) * A = A * (B ⊗ₖ (1 : Matrix Z Z ℂ))) :
    ((Uhᴴ * B * Uh) ⊗ₖ (1 : Matrix Z Z ℂ)) * ((Uh ⊗ₖ Ur)ᴴ * A * (Uh ⊗ₖ Ur)) =
      ((Uh ⊗ₖ Ur)ᴴ * A * (Uh ⊗ₖ Ur)) * ((Uhᴴ * B * Uh) ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  have hUr' : Urᴴ * Ur = 1 := mul_eq_one_comm.mp hUr
  have hV : (Uh ⊗ₖ Ur) * (Uh ⊗ₖ Ur)ᴴ = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUh, hUr, one_kronecker_one]
  have hB : (Uhᴴ * B * Uh) ⊗ₖ (1 : Matrix Z Z ℂ) = (Uh ⊗ₖ Ur)ᴴ * (B ⊗ₖ (1 : Matrix Z Z ℂ)) * (Uh ⊗ₖ Ur) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hUr']
  rw [hB]
  calc (Uh ⊗ₖ Ur)ᴴ * (B ⊗ₖ 1) * (Uh ⊗ₖ Ur) * ((Uh ⊗ₖ Ur)ᴴ * A * (Uh ⊗ₖ Ur))
      = (Uh ⊗ₖ Ur)ᴴ * ((B ⊗ₖ 1) * A) * (Uh ⊗ₖ Ur) := by
        rw [Matrix.mul_assoc ((Uh ⊗ₖ Ur)ᴴ * (B ⊗ₖ 1)), ← Matrix.mul_assoc (Uh ⊗ₖ Ur), ← Matrix.mul_assoc (Uh ⊗ₖ Ur),
          hV, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = (Uh ⊗ₖ Ur)ᴴ * (A * (B ⊗ₖ 1)) * (Uh ⊗ₖ Ur) := by rw [h]
    _ = (Uh ⊗ₖ Ur)ᴴ * A * (Uh ⊗ₖ Ur) * ((Uh ⊗ₖ Ur)ᴴ * (B ⊗ₖ 1) * (Uh ⊗ₖ Ur)) := by
        rw [Matrix.mul_assoc ((Uh ⊗ₖ Ur)ᴴ * A), ← Matrix.mul_assoc (Uh ⊗ₖ Ur), ← Matrix.mul_assoc (Uh ⊗ₖ Ur),
          hV, Matrix.one_mul]
        simp only [Matrix.mul_assoc]

end Conj

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY

/-- The blocks of the passage of the pins through `Wᵛ` on `Fin q` are those of the passage through the letter. -/
private theorem cellWvPinBlock_eq' (t s : oneSlotPt S) :
    cellWvPinBlock Y t s =
      passageBlock (pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne))) t s := by
  ext i j
  have h := congrFun (congrFun (cellPairPassMat_letter Y true) ((cellWireLetterEquiv Y true).symm i, t))
    (s, (cellWireLetterEquiv Y true).symm j)
  simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply] at h
  exact h

variable {Y}

/-- **The block of an old code at its copied point through `Wᵛ` commutes with the action with the pin moved of the
legs of a chart** (for Lemma 15.17): it is a sum of junction cuts at the copied point pair. -/
theorem cellHeadBlock_comm_pinAct {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (hzχ : (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom)
    (h₁ : cellWireWords Y H) (hl : (cellLegL Y χ).hom ∈ (EActY).actual)
    (hz : (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom)
    (hr : (cellLegR Y χ).hom ∈ (EActY).actual) (o : Bool) (c : S.outer.X o)
    (x : openedIdx S (keptWord Y (H ⊗ H))) :
    (passageBlock ((chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)).pass o)
        (copiedPt S o) c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        cellPinAct Y (cellLegR Y χ) (cellLegL Y χ) x =
      cellPinAct Y (cellLegR Y χ) (cellLegL Y χ) x *
        (passageBlock ((chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)).pass o)
          (copiedPt S o) c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) :=
  outerRow_comm_of_joint (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne))
    (copiedPt S) (cellPinAct Y (cellLegR Y χ) (cellLegL Y χ) x) (fun c' => by
      have e := cellPinAct_legR_cut Y hχ hzχ h₁ h₁ hl hz hr c' x
      rw [cellWvPinBlock_eq'] at e
      exact e) o c

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The head letter `l(L, −1)` passes an old code as the carrier of `Wᵛ`. -/
theorem headSel_pass_inl {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) (o : Bool) :
    (chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
        (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass (Sum.inl o) =
      (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)).pass o :=
  ((openedNewCodes Dt L).chargedSel_pass_inl _ (Charged.isKeptD_negOne period false) o).trans
    (chargedSel_toFrob_pass period S.V S.W _ o)

/-- **The head blocks of the old codes at their copied points commute with the middle actions of the legs of a
chart** at both fused letters (Lemma 15.17): the premise `hQ` of
`ResolvedChargedData.ExtendedReaders.HeadCuts.ofCopied` for the action of the comparison codes by the legs. -/
theorem cellLegs_headQ {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {H : Detectors.Alpha.AWords (LObjY)}
    {χ : H ⟶ cellW Y ⊗ cellWv Y} (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H))
    (hχ : χ.hom ∈ (EActY).actual) (hzχ : (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom)
    (h₁ : cellWireWords Y H) (hl : (cellLegL Y χ).hom ∈ (EActY).actual)
    (hz : (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom)
    (hr : (cellLegR Y χ).hom ∈ (EActY).actual)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (j : Fin 2) (o : Bool) (c : S.outer.X o)
    (l : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H) :
    (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
        (copiedPt S o) c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb (Y.cellLegsAct Dt χ hw j) l =
      middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb (Y.cellLegsAct Dt χ hw j) l *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
          (Sum.inl o)) (copiedPt S o) c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
  have hA : ∀ w, (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
      (Sum.inl o)) (copiedPt S o) c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * Y.cellLegsAct Dt χ hw j w =
      Y.cellLegsAct Dt χ hw j w * (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V'
        (openedNewCodes Dt L).W' j).pass (Sum.inl o)) (copiedPt S o) c ⊗ₖ
          (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
    intro w
    have h0 := fun x => cellHeadBlock_comm_pinAct hχ hzχ h₁ hl hz hr o c x
    match j with
    | 0 =>
      rw [cellLegsAct, ite_eq_left rfl, jPairFirst_pass_inl L o]
      exact h0 _
    | 1 =>
      rw [cellLegsAct, ite_eq_right (by decide), pairOneFirst_block L Y.M hV (Sum.inl o) (copiedPt S o) c,
        headSel_pass_inl L o]
      have hU := fun (m : Charged.KeptGrade period) => srcMat_unitary Y.M m
      exact conj_kron_comm _ (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period
          (Charged.dletter period true Degree.negOne)) (Charged.isKeptD_negOne period true)) ⊗ₖ
          (1 : Matrix Unit Unit ℂ)) (hU _)
        (by rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, conjTranspose_one, Matrix.mul_one,
          one_kronecker_one]) _ _ (h0 _)
  unfold middleAction
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hA w]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
