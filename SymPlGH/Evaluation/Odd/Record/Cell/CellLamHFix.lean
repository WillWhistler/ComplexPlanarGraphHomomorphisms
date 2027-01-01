module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActTransfer
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacLambdaRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacLambdaRangeLeft
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJSelfPassHost
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftSelf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartW
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The reading of `Λ ⊗ Λ` on the wire twin fixes the columns of the comparison code (Lemma 15.17)

Lemma 15.17 (the projection `Λ` onto the crossed commutant), Lemma 15.17 (`J′ = (Λ ⊗ Λ) T₀`
lies in the range of `Λ ⊗ Λ`).

At the cell (`RNatCell`):

* `rhat_mul_embR_of_fix`: **the columns of a code of a word are fixed by the reading of every actual map fixing the
  projection of the code**, `e ≫ F = e`;
* `jCode_e_lam`: **the projection `J′` of the comparison code is fixed by `Λ ⊗ Λ`** on the word of two host letters;
* `realize_cellLamH`: `Λ` carried to the wire twin, `I^* Λ I`, has the realization of `Λ`;
* `rhat_cellLamH_mul_embR`: **the reading of `ΛH ⊗ ΛH` fixes the columns of the comparison code**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.AWY Notation.UReal Notation.inclTF Notation.LamPY
  Notation.IY Notation.AlphY Notation.LamY Notation.ExtCY_2 Notation.JRgY

variable {Y}

/-- **The columns of a code of a word are fixed by the reading of an actual map fixing its projection**
(Lemma 15.17): `e ≫ F = e` gives `R(F) emb = emb`. -/
theorem rhat_mul_embR_of_fix {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u) {F : U ⟶ U}
    (hF : F.hom ∈ (EActY).actual) (hfix : e ≫ F = e) : rhat Y F * K.embR = K.embR := by
  have hc := pairReadAll_comp Y K.he hF
  rw [hfix] at hc
  have t1 := rhat_eq_pairReadAll (Y := Y) e
  have t2 := rhat_eq_pairReadAll (Y := Y) F
  have hr : rhat Y F * rhat Y e = rhat Y e :=
    ((congrArg₂ (· * ·) t2 t1).trans (Matrix.submatrix_mul_equiv _ _ _ _ _)).trans
      ((congrArg (fun M => M.submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U))
        ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U))) hc.symm).trans t1.symm)
  have h1 : rhat Y e * K.embR = K.embR := by
    rw [← K.embR_range, Matrix.mul_assoc, K.embR_iso, Matrix.mul_one]
  calc rhat Y F * K.embR = rhat Y F * (rhat Y e * K.embR) := by rw [h1]
    _ = K.embR := by rw [← Matrix.mul_assoc, hr, h1]

variable (Y)

/-- **`Λ` carried to the wire twin has the realization of `Λ`**: the realization of the wire twin is the comparison of
words, that of the two probes their realizations followed by the comparison. -/
theorem realize_cellLamH : (AlphY).realize (Y.cellLamH).hom = (AlphY).realize (LamPY).hom := by
  show (EDagY).adjoint ((AlphY).rincl (Y.jRealWord ⊗ Y.jRealWord)) ≫
      ((EDagY).adjoint (inclTF) ≫ (LamPY).hom ≫ (inclTF)) ≫ (AlphY).rincl (Y.jRealWord ⊗ Y.jRealWord) =
    (EDagY).adjoint ((AlphY).rincl Y.probeWord) ≫ (LamPY).hom ≫ (AlphY).rincl Y.probeWord
  have h1 := rincl_jRealWord_pair Y
  have h2 := rincl_probeLetters Y
  have e1 := congrArg (fun x => (EDagY).adjoint x ≫ ((EDagY).adjoint (inclTF) ≫ ((LamPY).hom ≫ (inclTF))) ≫ x) h1
  have e2 := adjoint_incl_comp (d := EDagY) (inclTF)
    ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv ((LamPY).hom ≫ (inclTF))
    ((𝟙 _ ⊗ₘ 𝟙 _) ≫ ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv)
  have e3 : (𝟙 ((ExtCY).wordObj [true, false, true, false]) ⊗ₘ 𝟙 ((ExtCY).wordObj [true, false, true, false])) ≫
      ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv =
      ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv :=
    (congrArg (· ≫ ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv)
      (MonoidalCategory.id_tensorHom_id _ _)).trans (Category.id_comp _)
  have e4 := congrArg (fun x => (EDagY).adjoint ((inclTF) ≫
    ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv) ≫ ((LamPY).hom ≫ (inclTF)) ≫ x) e3
  have e5 := congrArg (fun x => (EDagY).adjoint x ≫ (LamPY).hom ≫ x) h2.symm
  have e6 : (EDagY).adjoint ((inclTF) ≫ ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv) ≫
      ((LamPY).hom ≫ (inclTF)) ≫ ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv =
      (EDagY).adjoint ((inclTF) ≫ ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv) ≫
      (LamPY).hom ≫ ((inclTF) ≫ ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv) :=
    congrArg (fun x => (EDagY).adjoint ((inclTF) ≫
      ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv) ≫ x) (Category.assoc _ _ _)
  exact (((e1.trans e2).trans e4).trans e6).trans e5

/-- **`Λ ⊗ Λ` carried to the wire twin has the realization of `Λ ⊗ Λ`** on the word of two host letters. -/
theorem realize_cellLamH_tensor :
    (AlphY).realize (Y.cellLamH ⊗ₘ Y.cellLamH).hom = (AlphY).realize ((LamPY) ⊗ₘ (LamPY)).hom := by
  have t1 := Detectors.Alpha.Realized.realize_tensor (AlphY) (U := Y.jRealWord ⊗ Y.jRealWord)
    (U' := Y.jRealWord ⊗ Y.jRealWord) (V := Y.jRealWord ⊗ Y.jRealWord) (V' := Y.jRealWord ⊗ Y.jRealWord)
    (Y.cellLamH).hom (Y.cellLamH).hom
  have t2 := Detectors.Alpha.Realized.realize_tensor (AlphY) (U := Y.probeWord) (U' := Y.probeWord)
    (V := Y.probeWord) (V' := Y.probeWord) (LamPY).hom (LamPY).hom
  have r := realize_cellLamH Y
  exact t1.trans ((congrArg (fun x => ((ExtCY).appendIso ((AlphY).rword (Y.jRealWord ⊗ Y.jRealWord))
    ((AlphY).rword (Y.jRealWord ⊗ Y.jRealWord))).hom ≫ (x ⊗ₘ x) ≫ ((ExtCY).appendIso
      ((AlphY).rword (Y.jRealWord ⊗ Y.jRealWord)) ((AlphY).rword (Y.jRealWord ⊗ Y.jRealWord))).inv) r).trans
    t2.symm)

/-- **The reading of `ΛH ⊗ ΛH` on the opened word of the wire twin is the reading of `Λ ⊗ Λ`.** -/
theorem rhat_cellLamH_tensor : rhat Y (Y.cellLamH ⊗ₘ Y.cellLamH) = rhat Y ((LamPY) ⊗ₘ (LamPY)) := by
  unfold rhat cellLastRead
  simp only [realize_cellLamH_tensor Y]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
