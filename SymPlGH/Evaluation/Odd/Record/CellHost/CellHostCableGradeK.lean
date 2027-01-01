module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableGrade
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTdwCopy
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host comparison of the grade code: the range of its lift word at a position pair (Lemmas 15.17 and 13.27)

See Lemmas 15.17 and 13.27.

* `cellTransport_twCarried_Q`: a map carried by the twisted unitaries from the range of the lift word has as cell
  transport the slot conjugate of the transport of the range;
* `stepOne_grade_Q`, `stepOne_grade_Q_at`: **the slot conjugate of the transported range of the lift word of the grade
  code is the transport, in the chart of all the shores, of the range of the realized word of the total-zero lifts of
  the joint family at the image slots**, read on the coordinates of the cell;
* `grade_cols_eq`, `grade_rows_eq`, `grade_wire_split`: the coordinates of the grade code beside the lift at a pair,
  read in the chart of all the shores;
* `grade_k_read`, `grade_ha_read`, `grade_td_read`, `grade_aq_read`, `grade_rz_read`: the strand passage, the host
  passage (`stepOne_grade_at`), the transported identity of the lift moved past the word (`tdw_copy`) and the range of
  the lift word at a pair, read in the chart of all the shores;
* `grade_strand_of_E`: **the strand form of the host comparison of the grade code** from the comparison of the pair
  passage with the adjoint strand passage on the range of the total-zero lifts beside the range of the lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.LObjY Notation.RY
  Notation.EWY Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.UC Notation.WC Notation.FmY Notation.c0Y
  Notation.ExtF Notation.hLY Notation.hWY Notation.TC Notation.uLY Notation.WTF Notation.ActF Notation.SidesF
  Notation.FRealF Notation.LiftF Notation.VacF Notation.BothF Notation.FB Notation.GC Notation.ZC Notation.WL
  Notation.TL Notation.CBaseY Notation.CTY Notation.TZR' Notation.TZL' Notation.TVR' Notation.TVL' Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY Notation.AWY
  Notation.HostY Notation.BWY Notation.WTY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc
  Notation.CCc Notation.BXc

variable {c c' : Y.CellSortCode}

open scoped Notation.WuC Notation.ALc Notation.ARc Notation.RHc Notation.FullCY Notation.HFc Notation.LtSc Notation.AXd
  Notation.GAc Notation.HAc Notation.AAc Notation.AQc Notation.CBc Notation.TDc Notation.KXc Notation.FExtY
  Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY
  Notation.FHutY Notation.FLawY Notation.FBWY Notation.FWAY Notation.UcY Notation.ULY Notation.BTY Notation.FFamY
  Notation.CFamY Notation.KX Notation.EF Notation.EC Notation.crWord Notation.crLetter Notation.LFX Notation.QFX
  Notation.LCX Notation.QCX Notation.PFL Notation.FEDagY Notation.uX Notation.TLX Notation.CWE Notation.RZg Notation.RPg
  Notation.REg Notation.XPg Notation.KTg Notation.PJXg

/-- Equal matrices have equal submatrices. -/
theorem sub_congr' {m n m' n' : Type} {A B : Matrix m n ℂ} (h : A = B) (r : m' → m) (c : n' → n) :
    A.submatrix r c = B.submatrix r c := by
  rw [h]

/-- Submatrices along equal reindexings are equal. -/
theorem sub_fun_eq {m n m' n' : Type} (A : Matrix m n ℂ) {r r' : m' → m} {c c' : n' → n} (hr : r = r')
    (hc : c = c') : A.submatrix r c = A.submatrix r' c' := by
  subst hr hc
  rfl

/-- A submatrix along composite bijections is the iterated submatrix along their factors. -/
theorem sub_trans_eq {m n m' n' m'' n'' : Type} (M : Matrix m n ℂ) {R : m' ≃ m} {C : n' ≃ n} {R1 : m' ≃ m''}
    {E1 : m'' ≃ m} {C1 : n' ≃ n''} {E2 : n'' ≃ n} (hr : R = R1.trans E1) (hc : C = C1.trans E2) :
    M.submatrix R C = (M.submatrix E1 E2).submatrix R1 C1 := by
  subst hr hc
  rfl

/-- If `A = L * R` and `L = 1`, then `A = R`. -/
theorem eq_of_one_mul' {m o : Type} [Fintype m] [DecidableEq m] {A R : Matrix m o ℂ} {L : Matrix m m ℂ}
    (h : A = L * R) (hL : L = 1) : A = R := by
  rw [h, hL, Matrix.one_mul]

/-- Conjugates by `a` of `𝟙 ⊗ E` and `Pi ⊗ 𝟙` compose to the conjugate of `Pi ⊗ E`. -/
theorem appendConj_tensor_comp {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {W P Q : 𝒞} (a : W ≅ P ⊗ Q)
    (Pi : P ⟶ P) (E : Q ⟶ Q) :
    (a.hom ≫ (𝟙 P ⊗ₘ E) ≫ a.inv) ≫ (a.hom ≫ (Pi ⊗ₘ 𝟙 Q) ≫ a.inv) = a.hom ≫ (Pi ⊗ₘ E) ≫ a.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id]

/-- The exchange of the cell at a position pair is the pair swap. -/
theorem cellExch_eq_pairSwap' (d : PositionPair S.outer Y.O) : cellExch Y d = pairSwap Y (cellPair₀ Y) d := by
  funext b
  cases b <;> rfl

section Coords

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (x : Bool) (d : PositionPair S.outer Y.O)

set_option maxHeartbeats 8000000 in
/-- The coordinates of the grade code beside the lift at a pair, through the copy of the code word, are the
coordinates of the code beside the lift read in the chart of all the shores. -/
theorem grade_cols_eq :
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (GC).U).symm.prodCongr (liftBaseEquiv Y x).symm)).trans
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d (GC).U) (copyLiftLetter Y x)).symm) =
    (RHc (GC) x).trans (CWE (TC (GC) ++ TLX x)) := by
  cases x <;> exact Equiv.ext fun _ => rfl

set_option maxHeartbeats 8000000 in
/-- The coordinates of the lift beside the grade code at a pair, read in the chart of all the shores. -/
theorem grade_rows_eq :
    copyRowsAt Y (copyLiftLetter Y x) (copyWordAt Y d (GC).U) (liftBaseEquiv Y x) (copyBaseEquiv Y d (GC).U) =
    (CCc (GC) x).trans (CWE (TLX x ++ TC (GC))) := by
  cases x <;> exact Equiv.ext fun _ => rfl

set_option maxHeartbeats 8000000 in
/-- **The strand passage of the grade code at a pair, read in the chart of all the shores.** -/
theorem grade_k_read : KXc (GC) x d = (KTg x d).submatrix (CCc (GC) x) (RHc (GC) x) :=
  (pairsRead_strand_adj Y x d (GC).U).trans
    (sub_trans_eq _ (Y.grade_rows_eq Hd x d) (Y.grade_cols_eq Hd x d))

set_option maxHeartbeats 8000000 in
/-- **The host passage of the grade code at a pair, read in the chart of all the shores** (`stepOne_grade_at`). -/
theorem grade_ha_read :
    HAc (AXd d) (Y.gradeLiftData Hd) (GC) x = (XPg x d).submatrix (CCc (GC) x) (RHc (GC) x) := by
  have st := Y.stepOne_grade_at d Hd (Y.gradeLiftData Hd) ((AlphY).rword (cellLiftLetter Y x))
    (Y.gradeLiftQ_both Hd) (Y.gradeLiftU_both_list Hd _)
  have hf := form_eq_submatrix ((CTY) ((Y.gradeLiftData Hd).U (TT x)).hom) (CCc (GC) x) (RRc (GC) x)
    (Equiv.prodAssoc _ _ _).symm
  have kc := kron_conj_submatrix (AXd d) ((CTY) ((Y.gradeLiftData Hd).U (TT x)).hom) _ _ (CCc (GC) x) (RHc (GC) x)
    (fun _ => rfl) (fun _ => rfl)
  have ex := congrArg (fun g => kronConj (Y.O.res.α g) ((CTY) ((Y.gradeLiftData Hd).U (TT x)).hom))
    (Y.cellExch_eq_pairSwap' d)
  exact (congrArg (fun M => (ALc (AXd d) (BXc x × WuC (GC))) * M * (ARc (AXd d) (WuC (GC) × BXc x))) hf).trans
    (kc.trans (congrArg (fun M => M.submatrix (CCc (GC) x) (RHc (GC) x)) (ex.trans st)))

/-- The opened right whiskering by `T` is the right tensor matrix with `T`. -/
theorem owr_eq_rtensorMat {X Z Yy : Type} (T : Type) [DecidableEq T] (f : Matrix (X × Z) (X × Yy) ℂ) :
    openWhiskerRight T f = rtensorMat f T := by
  ext p q
  simp [openWhiskerRight, rtensorMat, Matrix.one_apply]

set_option maxHeartbeats 8000000 in
/-- The coordinates of the words in the wire of the grade code and of the lift, as a composite of reindexings. -/
theorem grade_wire_comp :
    (Prod.map id ((FWAY) (TC (GC)) (TLX x)).symm) ∘
      (⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((Y.copyWireEquiv (TC (GC))).prodCongr (Y.copyWireEquiv (TLX x))))) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (GC)) (TLX x)))) = ⇑(CWE (TC (GC) ++ TLX x)) := by
  cases x <;> rfl

set_option maxHeartbeats 8000000 in
/-- **The transported identity of the lift moved past the grade word at a pair, read in the chart of all the
shores** (`tdw_copy`). -/
theorem grade_td_read : TDc (GC) x d = (REg x).submatrix (RHc (GC) x) (RHc (GC) x) := by
  have t := tdw_copy Y x d (GC).U
  have hc := congrArg DFunLike.coe (Y.grade_cols_eq Hd x d)
  have t2 := congrArg₂ (fun r c' => (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d (GC).U))
      ((FAlphY).word (LFX[x]))).hom ≫ (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d (GC).U))) ⊗ₘ
        (PJXg x)) ≫ ((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d (GC).U))
          ((FAlphY).word (LFX[x]))).inv)).submatrix r c') hc hc
  exact t.symm.trans (t2.trans (Matrix.submatrix_submatrix _ _ _ _ _).symm)

/-- Kronecker conjugation of a reindexed opened right whiskering. -/
theorem kronConj_reix_owr {K A B A' B' T : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T] [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] (α : Matrix K K ℂ) (M : Matrix (K × A) (K × B) ℂ) (eu : B' ≃ B × T) (ev : A' ≃ A × T) :
    kronConj α (reix eu ev (openWhiskerRight T M)) = reix eu ev (openWhiskerRight T (kronConj α M)) := by
  have h := Fine.kronConj_submatrix eu ev α (openWhiskerRight T M)
  have h2 : kronConj α (openWhiskerRight T M) = openWhiskerRight T (kronConj α M) := by
    rw [owr_eq_rtensorMat, owr_eq_rtensorMat, Fine.kronConj_rtensor]
  exact h.trans (congrArg (fun G : Matrix (K × (A × T)) (K × (B × T)) ℂ =>
    G.submatrix (Prod.map id ev) (Prod.map id eu)) h2)

set_option maxHeartbeats 8000000 in
/-- **The transported range of the lift word of the grade code beside the lift at a pair, read in the chart of all
the shores** (`stepOne_grade_Q_at`). -/
theorem grade_aq_read :
    AQc (AXd d) (Y.gradeLiftData Hd) (GC) x = (RPg x d).submatrix (RHc (GC) x) (RHc (GC) x) := by
  have k1 := kron_conj_submatrix (AXd d) ((CTY) ((Y.gradeLiftData Hd).Q.hom ▷ TxW x)) _ _ (RHc (GC) x) (RHc (GC) x)
    (fun _ => rfl) (fun _ => rfl)
  have k2 := cellTransport_whiskerRight_reix Y (Y.gradeLiftData Hd).Q.hom (TxW x)
    (cellTransport_id_wire Y ((RY).evalTree (TT x)).property)
  have k5 := (congrArg (fun g => kronConj (Y.O.res.α g) ((CTY) (Y.gradeLiftData Hd).Q.hom))
    (Y.cellExch_eq_pairSwap' d)).trans (Y.stepOne_grade_Q_at d x Hd)
  have k3 := congrArg (kronConj (AXd d)) k2
  have k4 := kronConj_reix_owr (AXd d) ((CTY) (Y.gradeLiftData Hd).Q.hom)
    ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (GC))).obj) ((AlphY).rword (TxW x)))
    ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (GC))).obj) ((AlphY).rword (TxW x)))
  have lhs := k1.trans (congrArg (fun M => M.submatrix (RHc (GC) x) (RHc (GC) x))
    (k3.trans (k4.trans (congrArg (fun M => reix
      ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (GC))).obj) ((AlphY).rword (TxW x)))
      ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (GC))).obj) ((AlphY).rword (TxW x)))
      (openWhiskerRight _ M)) k5))))
  refine lhs.trans ?_
  have k6 := copyTransportE_appendIso_tensorHom Y ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)))
    (𝟙 ((FExtY).wordObj (TLX x)))
  have k7 : copyTransportE Y (𝟙 ((FExtY).wordObj (TLX x))) = 1 :=
    copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _)
  have k9 := eq_of_one_mul' k6 ((congrArg (Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).wordObj (TC (GC))))) k7).trans
    (ltensor_one_cell Y _))
  have k10 := rtensor_sub_eq_owr ((FBWY) ((FExtY).wordObj (TLX x)))
    (copyTransportE Y ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)))) (Y.copyWireEquiv (TC (GC)))
    (Y.copyWireEquiv (TLX x))
  have hs := Y.grade_wire_comp Hd x
  have e1 := sub_fun_eq (copyTransportE Y (((FExtY).appendIso (TC (GC)) (TLX x)).hom ≫
      ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ 𝟙 ((FExtY).wordObj (TLX x))) ≫
      ((FExtY).appendIso (TC (GC)) (TLX x)).inv)) hs.symm hs.symm
  have e3 := sub_congr' (sub_congr' k9 (⇑((Equiv.refl (Fin Y.O.k)).prodCongr
    (((Y.copyWireEquiv (TC (GC))).prodCongr (Y.copyWireEquiv (TLX x))))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((Y.copyWireEquiv (TC (GC))).prodCongr (Y.copyWireEquiv (TLX x)))))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (GC)) (TLX x))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (GC)) (TLX x))))
  have e4 := sub_congr' k10 (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (GC)) (TLX x))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (GC)) (TLX x))))
  exact sub_congr' (e1.trans ((Matrix.submatrix_submatrix _ _ _ _ _).symm.trans
    ((Matrix.submatrix_submatrix _ _ _ _ _).symm.trans (e3.trans e4)))).symm (RHc (GC) x) (RHc (GC) x)

set_option maxHeartbeats 8000000 in
/-- **The range of the lift word of the grade code beside the lift, after the transported identity of the lift moved
past the word, at a pair, read in the chart of all the shores.** -/
theorem grade_rz_read :
    AQc (AXd d) (Y.gradeLiftData Hd) (GC) x * TDc (GC) x d = (RZg x d).submatrix (RHc (GC) x) (RHc (GC) x) := by
  have a := Y.grade_aq_read Hd x d
  have t := Y.grade_td_read Hd x d
  have e := appendConj_tensor_comp ((ExtF).appendIso (TC (GC)) (TLX x))
    ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2))) ((FEDagY).adjoint (uX x) ≫ uX x)
  have c := (copyTransportE_comp Y _ _).symm.trans (congrArg (copyTransportE Y) e)
  have m := (Matrix.submatrix_mul_equiv _ _ (CWE (TC (GC) ++ TLX x)) (CWE (TC (GC) ++ TLX x))
    (CWE (TC (GC) ++ TLX x))).trans (congrArg (fun M => M.submatrix (CWE (TC (GC) ++ TLX x))
      (CWE (TC (GC) ++ TLX x))) c)
  have m' := (Matrix.submatrix_mul_equiv _ _ (RHc (GC) x) (RHc (GC) x) (RHc (GC) x)).trans
    (congrArg (fun M => M.submatrix (RHc (GC) x) (RHc (GC) x)) m)
  exact (congrArg₂ (· * ·) a t).trans m'

set_option maxHeartbeats 8000000 in
/-- **The strand form of the host comparison of the grade code from the comparison in the chart of all the
shores** (Lemma 15.17): if, on the range of the total-zero lifts of `d` beside the range of the lift,
the transported pair passage at `d` is the transported adjoint strand passage through the grade word carried to `d`,
then `K (A_Q D) = H (A_Q D)`. -/
theorem grade_strand_of_E
    (hE : XPg x d * RZg x d = KTg x d * RZg x d) :
    KXc (GC) x d * (AQc (AXd d) (Y.gradeLiftData Hd) (GC) x * TDc (GC) x d) =
      HAc (AXd d) (Y.gradeLiftData Hd) (GC) x * (AQc (AXd d) (Y.gradeLiftData Hd) (GC) x * TDc (GC) x d) := by
  have r := Y.grade_rz_read Hd x d
  have k := Y.grade_k_read Hd x d
  have h := Y.grade_ha_read Hd x d
  calc KXc (GC) x d * (AQc (AXd d) (Y.gradeLiftData Hd) (GC) x * TDc (GC) x d) =
        (KTg x d).submatrix (CCc (GC) x) (RHc (GC) x) * (RZg x d).submatrix (RHc (GC) x) (RHc (GC) x) :=
          congrArg₂ (· * ·) k r
    _ = (KTg x d * RZg x d).submatrix (CCc (GC) x) (RHc (GC) x) := Matrix.submatrix_mul_equiv _ _ _ _ _
    _ = (XPg x d * RZg x d).submatrix (CCc (GC) x) (RHc (GC) x) := sub_congr' hE.symm _ _
    _ = (XPg x d).submatrix (CCc (GC) x) (RHc (GC) x) * (RZg x d).submatrix (RHc (GC) x) (RHc (GC) x) :=
          (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
    _ = _ := (congrArg₂ (· * ·) h r).symm

end Coords

set_option maxHeartbeats 8000000 in
/-- **The host comparison of the grade code with its lift data** (Lemma 15.17), from the comparison of
the transported pair passage at every pair with the transported adjoint strand passage through the grade word carried
to the pair, on the range of the total-zero lifts of the pair beside the range of the lift. -/
theorem gradeHostCable_of_E (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (hE : ∀ (x : Bool) (d : PositionPair S.outer Y.O), XPg x d * RZg x d = KTg x d * RZg x d) :
    Y.CellHostCable (GC) (Y.gradeLiftData Hd) :=
  Y.hostCable_of_strand (Y.gradeLiftData Hd) (Y.gradeLiftInclW Hd) rfl fun x d => Y.grade_strand_of_E Hd x d (hE x d)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
