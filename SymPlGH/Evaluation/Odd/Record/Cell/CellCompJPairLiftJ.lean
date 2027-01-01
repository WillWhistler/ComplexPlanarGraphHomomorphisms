module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJPairLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The double crossing of the lift words at the comparison code (Section 15)

See Section 15.

The realization `kJ` of the lift word in the word of the comparison code is that of the grade code followed by the
realization `W` of the inverse middle crossing (`jLiftData_K`), and `W Wᴴ` fixes the range of the grade code
(`gradeLiftData_Q_jW`, `jW_gradeLiftData_Q`). So the range and the passages of the lift word of the comparison code are those of the grade code carried
along `W`, and the double crossing of the lift words with the comparison code follows from that with the grade code:
`pairLiftCore_j_left`, `pairLiftCore_j_right`, `pairLiftCore_j_j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Realize

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] (dg : MonoidalDagger 𝒞)

/-- A realization through `m` read along the realizations `ι_g`, `ι_c`, with `ι_g ι_gᴴ = 1`. -/
theorem liftIncl_follow {A B B' X Z : 𝒞} (gl : A ⟶ B) (m : B ⟶ B') (ιg : B ⟶ X) (ιc : B' ⟶ Z)
    (hιg : ιg ≫ dg.adjoint ιg = 𝟙 B) : (gl ≫ m) ≫ ιc = (gl ≫ ιg) ≫ (dg.adjoint ιg ≫ m ≫ ιc) := by
  simp only [Category.assoc]
  rw [reassoc_of% hιg]

/-- The realization `gl ι_g` is fixed by `w wᴴ` for `w = ι_gᴴ m ι_c`, with `ι_c ι_cᴴ = 1` and `m mᴴ = 1`. -/
theorem liftIncl_back {A B B' X Z : 𝒞} (gl : A ⟶ B) (m : B ⟶ B') (ιg : B ⟶ X) (ιc : B' ⟶ Z)
    (hιg : ιg ≫ dg.adjoint ιg = 𝟙 B) (hιc : ιc ≫ dg.adjoint ιc = 𝟙 B') (hm : m ≫ dg.adjoint m = 𝟙 B) :
    (gl ≫ ιg) ≫ (dg.adjoint ιg ≫ m ≫ ιc) ≫ dg.adjoint (dg.adjoint ιg ≫ m ≫ ιc) = gl ≫ ιg := by
  rw [dg.adjoint_comp, dg.adjoint_comp, dg.adjoint_adjoint]
  simp only [Category.assoc]
  rw [reassoc_of% hιg, reassoc_of% hιc, reassoc_of% hm]

/-- The range `(K w)ᴴ (K w)` carried along `w`. -/
theorem liftRange_comp {A B C' : 𝒞} (K : A ⟶ B) (w : B ⟶ C') :
    dg.adjoint (K ≫ w) ≫ K ≫ w = dg.adjoint w ≫ (dg.adjoint K ≫ K) ≫ w := by
  rw [dg.adjoint_comp]
  simp only [Category.assoc]

/-- Passages compressed by `K w` are those compressed by `K`, carried along `w`. -/
theorem liftCompress_comp {A B C' T : 𝒞} (K : A ⟶ B) (w : B ⟶ C') (P : A ⊗ T ⟶ T ⊗ A) :
    (dg.adjoint (K ≫ w) ▷ T) ≫ P ≫ (T ◁ (K ≫ w)) =
      (dg.adjoint w ▷ T) ≫ ((dg.adjoint K ▷ T) ≫ P ≫ (T ◁ K)) ≫ (T ◁ w) := by
  rw [dg.adjoint_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

/-- The adjoint form of `K w wᴴ = K`. -/
theorem liftRange_back_adjoint {A B C' : 𝒞} (K : A ⟶ B) (w : B ⟶ C') (h : K ≫ w ≫ dg.adjoint w = K) :
    w ≫ dg.adjoint w ≫ dg.adjoint K ≫ K = dg.adjoint K ≫ K := by
  have e := congrArg dg.adjoint h
  simp only [dg.adjoint_comp, dg.adjoint_adjoint, Category.assoc] at e
  calc w ≫ dg.adjoint w ≫ dg.adjoint K ≫ K = (w ≫ dg.adjoint w ≫ dg.adjoint K) ≫ K := by
        simp only [Category.assoc]
    _ = dg.adjoint K ≫ K := by rw [e]

end Realize

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.RY Notation.WC

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)

/-- **The realization of the inverse middle crossing**, from the word of the grade code to that of the comparison
code. -/
abbrev jW : (WC (Y.gradeSortCode Hd)) ⟶ (WC (Y.jSortCodeOld c₀ n h hs)) := Y.realizeWire Y.jSquaresCrossAdj

/-- The inclusion of the grade lift data is the grade lift inclusion followed by the inclusion of
    the grade sort code. -/
theorem gradeLiftData_K_eq :
    (Y.gradeLiftData Hd).K = Y.gradeLiftInclW Hd ≫ (Y.sortIota (Y.gradeSortCode Hd)).hom := rfl

/-- The adjoint middle comparison is an isometry. -/
theorem jMidAdj_coiso' : Y.jMidAdj ≫ (EDagY).adjoint Y.jMidAdj = 𝟙 _ := by
  rw [show (EDagY).adjoint Y.jMidAdj = Y.jMidW from (EDagY).adjoint_adjoint _]
  exact Y.jMidW_coiso

end RNatCell

end SymPlGH.Evaluation.Odd.Record
