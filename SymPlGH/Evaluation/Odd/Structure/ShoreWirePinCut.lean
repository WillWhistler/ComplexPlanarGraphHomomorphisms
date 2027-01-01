module

public import SymPlGH.Evaluation.Odd.Structure.ShoreWirePin
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresent
public import SymPlGH.Evaluation.Odd.Fine.MidCutPins

/-!
# The pin of the coevaluation cut by the reference pair is the wire pin (Lemma 15.17)

Lemma 15.17 (`End(V) = V ⊗ Vᵛ`), Lemma 15.17 (the pins of the points of positive
rank in a word of `V` and `Vᵛ`), Lemma 15.17 (every `z_c` has the same rank).

* `pinBlockVec_slotPairsPass_one`: the blocks `B_(π ← g)` of the passage of one pair through a carrier, read as
  vectors of `Y ⊗ Y`, are the raw pin `pinCurryRaw` at the points of `π`;
* `ShoreMatrices.wirePinRaw_eq_smul`: **the raw wire pin is `√(|S| |T| / q)` times the normalized wire pin**
  (every `z_c` has the squared norm `|S| |T| / q`);
* `ShoreMatrices.blockPin_wirePin`: **the pin of the blocks of `V` out of the reference pair at a multiple `a` of the
  coevaluation of `V Vᵛ` is `a √(|S| |T| / q)` times the wire pin**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted

/-- **The blocks of the passage of one pair out of `π`, read as vectors, are the raw pin at the points of `π`.** -/
theorem pinBlockVec_slotPairsPass_one {F : CodeFamily Bool} {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (π : Fin 1 → F.X false × F.X true) :
    Fine.pinBlockVec (fun g => passageBlock (Codes.slotPairsPass P 1) π g) =
      (pinCurryRaw P false true (π 0).1 (π 0).2).submatrix id (fun g => g 0) := by
  have e0 : ∀ g : Fin 1 → F.X false × F.X true,
      passageBlock (Codes.slotPairsPass P 0) (fun j => π j.succ) (fun j => g j.succ) = 1 := by
    intro g
    ext y y'
    simp [passageBlock, Codes.slotPairsPass, Matrix.one_apply]
  have e : ∀ g : Fin 1 → F.X false × F.X true, passageBlock (Codes.slotPairsPass P 1) π g =
      passageBlock (Codes.slotPairPass P) (π 0) (g 0) *
        passageBlock (Codes.slotPairsPass P 0) (fun j => π j.succ) (fun j => g j.succ) := by
    intro g
    ext y y'
    rfl
  ext y g
  simp only [Fine.pinBlockVec, Matrix.of_apply, e, e0, Matrix.mul_one, Matrix.submatrix_apply, id]
  rfl

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

namespace OddSupportPair.ShoreMatrices

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

include M in
/-- The squared norm `|S| |T| / q` of the vectors of the pin points is positive. -/
theorem wirePin_normSq_pos :
    0 < (pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
  obtain ⟨y⟩ := (inferInstance : Nonempty pair.leftSupport)
  have hS : (0 : ℝ) < pair.rightSupport.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x.1, x.2⟩)
  have hT : (0 : ℝ) < pair.leftSupport.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y.1, y.2⟩)
  have hq : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Fin.pos x.1))
  positivity

/-- **The raw wire pin is `√(|S| |T| / q)` times the normalized wire pin.** -/
theorem wirePinRaw_eq_smul :
    M.wirePinRaw =
      ((Real.sqrt ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ) : ℂ) • M.wirePin := by
  set x : ℝ := (pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ with hxdef
  have hx : ∀ c, pinNormSq M.L1 false true charts.left.referenceClass charts.right.referenceClass c = x := by
    intro c
    have e := M.wirePin_normSq c
    have e' : ((pinNormSq M.L1 false true charts.left.referenceClass charts.right.referenceClass c : ℝ) : ℂ) =
        ((x : ℝ) : ℂ) := by
      rw [e, hxdef]
      push_cast
      ring
    exact Complex.ofReal_injective e'
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr (M.wirePin_normSq_pos)).ne'
  have hd : Matrix.diagonal (pinScale M.L1 false true charts.left.referenceClass charts.right.referenceClass) =
      (((Real.sqrt x)⁻¹ : ℝ) : ℂ) •
        (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).X false × (outerCodeFamily _ _ M.hL M.hR).X true)
          ((outerCodeFamily _ _ M.hL M.hR).X false × (outerCodeFamily _ _ M.hL M.hR).X true) ℂ) := by
    ext c c'
    simp only [Matrix.diagonal_apply, pinScale, hx, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  have hk : ((Real.sqrt x : ℝ) : ℂ) * (((Real.sqrt x)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs, Complex.ofReal_one]
  change M.wirePinRaw = _ • (M.wirePinRaw * Matrix.diagonal
    (pinScale M.L1 false true charts.left.referenceClass charts.right.referenceClass))
  rw [hd, Matrix.mul_smul, Matrix.mul_one, smul_smul, hk, one_smul]

/-- **The pin of the blocks of `V` out of the reference pair at a multiple of the coevaluation is a multiple of the
wire pin**: `a √(|S| |T| / q)` times it (Section 15). -/
theorem blockPin_wirePin (a : ℂ) :
    Fine.blockPin (fun g => passageBlock (Codes.slotPairsPass M.L1 1)
        (fun _ => (charts.left.referenceClass, charts.right.referenceClass)) g) (a • Fine.coevDiag (Fin q)) =
      (a * ((Real.sqrt ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ) : ℂ)) •
        M.wirePin.submatrix id (fun g => g 0) := by
  rw [Fine.blockPin_coevDiag, pinBlockVec_slotPairsPass_one, ← smul_smul]
  refine congrArg (HSMul.hSMul _) ?_
  change M.wirePinRaw.submatrix id (fun g : Fin 1 → _ => g 0) = _
  rw [M.wirePinRaw_eq_smul]
  rfl

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
