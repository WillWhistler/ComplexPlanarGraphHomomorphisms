module

public import SymPlGH.Evaluation.Odd.Record.HostTurnFreeRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordLetterMoving
public import SymPlGH.Evaluation.Odd.Record.Centre.CentrePassBlockKill
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.PassRowBlocks
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copied row of the opened passage of a code on the host word (Lemma 15.17)

Lemma 15.17 (the half-passage at the opened word is the passage of the points of the pair
through the carrier of the letter, beside the opened word, after the reading of the passage of the word; it keeps the
range of the code and reads as the half-passage of the code on its range), Lemma 15.17.

For a code `K` on the host word whose passage through `Wᵛ` is the passage of the host (`hostPassH`), the opened
passage `𝒮` of `K` through `Wᵛ` has the blocks `𝒮_((o, b), (p, v)) = D_p H^p_(b v)` along the copied pin `o`
(`passAc_wv_codeBlock`): `D_p = B(o, p)` the block of the passage of the pins through `Wᵛ` and `H^p` the letter blocks
of the passage of the host (`hostPassRow`). The opened passage keeps the range of the code and compresses to the
half-passage `S_Z` of the code on its range, so `𝒮 (E ⊗ 1) = (1 ⊗ E) S_Z` for the isometry `E = embR`
(`pass_mul_emb_of_keep`); its row `(o, b)` is the copied-row square
`Σ_w E(w, z) D_(pin w) H^(pin w)_(b, w) = Σ_k E((o, b), k) S_Z(k, z)` (`hostRow_passWc`). At the code of the centre
with the passages of the host (`centre_hostRow`) this is the premise of `centreTurnAct_passed_factor`, which gives
the factorization of the turned action of the centre through its passage (`centreTurnAct_passWc`).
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
open ComplexRecordData (codeBlock)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.HostY Notation.YB Notation.CBaseY

section Letter

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}

/-- **The reading of the passage of the word of a code through a letter at the opened coordinates is pin diagonal**
(Lemma 13.19). -/
theorem rhatPass_pinDiag_of (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (b : Bool) (p p' : oneSlotPt S)
    (hp : p ≠ p') (y y' : Fin q) (w w' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)) :
    rhatPass Y Pw b (p, (y, w)) ((p', w'), y') = 0 :=
  (rhatPass_apply Y Pw b p p' y y' w w').trans <|
    pinDiag_of_frameLeft (cellLetterRead_frameLeft Y b (Pw.real_actual b))
      ((pairTupEquivAt (cell_last_two Y)).injective.ne hp) _ _

/-- **The opened passage of a code through `Wᵛ` is the passage of the pins after the reading of its word**: the
half-passage at the opened word through the left letter of charge `−1` is `(c ⊗ 1) r̂π` with `c` the passage of the
points through `l(L, −1)`. -/
theorem passAc_wv_eq (hper : 2 < period) (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) :
    passAc Y Pw (Charged.dletter period false Degree.negOne) (Charged.isKeptD_pairDeg period false) =
      Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)) * rhatPass Y Pw true := by
  have hlet : letterOf (Charged.keptGradeOf period (Charged.chargeOf period
      (Charged.dletter period false Degree.negOne)) (Charged.isKeptD_pairDeg period false)) = true :=
    letterOf_of_charge hper _ rfl
  unfold passAc
  rw [hlet]
  rfl

/-- The blocks of the passage of the points through `l(L, −1)` are the pin blocks of `Wᵛ`. -/
theorem codeBlock_wvCarrier (t s : oneSlotPt S) :
    codeBlock (pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne))) t s =
      cellWvPinBlock Y t s := by
  ext i j
  have h := congrFun (congrFun (cellPairPassMat_letter Y true) ((cellWireLetterEquiv Y true).symm i, t))
    (s, (cellWireLetterEquiv Y true).symm j)
  simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply] at h
  exact h.symm

end Letter

section Host

variable {e : (HostY).obj ⟶ (HostY).obj} {mu : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj}
  {Pi : Detectors.Alpha.aread (AlphY).obj (HostY).obj ⟶ Detectors.Alpha.aread (AlphY).obj (HostY).obj}

/-- **The letter blocks of the opened reading of a passage of the host word through `Wᵛ` are those of the passage of
the host** when the passage of the word is `hostPassH`. -/
theorem passRowBlock_rhatPass_host (Pw : LetterPasses (AlphY) (HostY).obj e.hom Pi mu.hom u.hom)
    (hP : wordPass Y Pw true = hostPassH Y) (p : oneSlotPt S)
    (b' v : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (HostY).obj)) :
    passRowBlock (rhatPass Y Pw true) p b' v =
      hostPassRow Y p (cellKeptEquiv Y (HostY).obj b') (cellKeptEquiv Y (HostY).obj v) := by
  have hm : movingRead Y (L := FreeMonoidalCategory.of (Sum.inl true)) (wordPass Y Pw true) p =
      movingRead Y (L := FreeMonoidalCategory.of (Sum.inl true)) (hostPassH Y) p :=
    congrArg (fun g : (HostY).obj ⊗ FreeMonoidalCategory.of (Sum.inl true) ⟶
      FreeMonoidalCategory.of (Sum.inl true) ⊗ (HostY).obj =>
        movingRead Y (L := FreeMonoidalCategory.of (Sum.inl true)) g p) hP
  ext j i
  refine (rhatPass_apply_movingRead Y Pw p j i b' v).trans ((congrFun (congrFun hm _) _).trans ?_)
  kernel_refl

/-- **The copied row of the opened passage of a code on the host word** (Lemma 15.17): when its
passage through `Wᵛ` is the passage of the host, `𝒮_((o, b), (p, v)) = D_p H^p_(b v)`. -/
theorem passAc_wv_codeBlock (hper : 2 < period) (Pw : LetterPasses (AlphY) (HostY).obj e.hom Pi mu.hom u.hom)
    (hP : wordPass Y Pw true = hostPassH Y)
    (b' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (HostY).obj)) (p : oneSlotPt S)
    (v : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (HostY).obj)) :
    codeBlock (passAc Y Pw (Charged.dletter period false Degree.negOne) (Charged.isKeptD_pairDeg period false))
        (cellPairPt S, b') (p, v) =
      cellWvPinBlock Y (cellPairPt S) p *
        hostPassRow Y p (cellKeptEquiv Y (HostY).obj b') (cellKeptEquiv Y (HostY).obj v) := by
  have e1 := congrArg (fun T => codeBlock T (cellPairPt S, b') (p, v)) (passAc_wv_eq Y hper Pw)
  have e2 := codeBlock_passInMat_mul
    (pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)))
    (rhatPass Y Pw true) (fun p p' y y' w w' hp => rhatPass_pinDiag_of Y Pw true p p' hp y y' w w') (cellPairPt S) p
    b' v
  have e3 := codeBlock_wvCarrier Y (cellPairPt S) p
  have e4 := passRowBlock_rhatPass_host Y Pw hP p b' v
  exact e1.trans (e2.trans (congrArg₂ HMul.hMul e3 e4))

/-- **The copied-row square of the opened passage of a code on the host word** (Lemma 15.17):
for a code `K` on the host word whose passage through `Wᵛ` is the passage of the host,
`Σ_w E(w, z) D_(pin w) H^(pin w)_(b, w) = Σ_k E((o, b), k) S_Z(k, z)` with `E = embR` and `S_Z` the half-passage of
the code on its range at the kept grade of `Wᵛ`. -/
theorem hostRow_passWc (hper : 2 < period) (K : CellWordCode Y (HostY).obj e mu u)
    (Pw : LetterPasses (AlphY) (HostY).obj e.hom Pi mu.hom u.hom) (hP : wordPass Y Pw true = hostPassH Y)
    (b : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) (z : K.codeR.H) :
    ∑ w : openedIdx S (keptWord Y (HostY).obj), K.embR w z •
        (cellWvPinBlock Y (cellPairPt S) w.1 * hostPassRow Y w.1 b (cellKeptEquiv Y (HostY).obj w.2)) =
      ∑ k, K.embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) k •
        codeBlock (passWc Y K Pw (Charged.keptGradeOf period (Charged.chargeOf period
          (Charged.dletter period false Degree.negOne)) (Charged.isKeptD_pairDeg period false))) k z := by
  have h0 : (Charged.letterEquiv period (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).1 =
      false := by
    rw [Charged.chargeOf_dletter, Charged.letterEquiv_letter]
  have hrow := codeBlock_row_of_keep _ K.embR _ K.embR_iso
    (pass_rangec Y K Pw (Charged.dletter period false Degree.negOne) (Charged.isKeptD_pairDeg period false) h0)
    (pass_eqc Y K Pw (Charged.dletter period false Degree.negOne) (Charged.isKeptD_pairDeg period false) h0)
    (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) z
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) hrow
  obtain ⟨p, v⟩ := w
  have e := passAc_wv_codeBlock Y hper Pw hP ((cellKeptEquiv Y (HostY).obj).symm b) p v
  have e' := e.trans (congrArg (fun x : Fine.wordTy (YB) ((CBaseY) (HostY).obj) =>
    cellWvPinBlock Y (cellPairPt S) p * hostPassRow Y p x (cellKeptEquiv Y (HostY).obj v))
      ((cellKeptEquiv Y (HostY).obj).apply_symm_apply b))
  exact congrArg (K.embR (p, v) z • ·) e'.symm

/-- **The passages of the host word for the code of the centre are the passage of the host through `Wᵛ`.** -/
theorem centre_wordPass_wv : wordPass Y (centreLetterPasses Y) true = hostPassH Y := rfl

/-- **The copied-row square of the opened passage of the code of the centre** (Lemma 15.17): the
premise `hrow` of `centreTurnAct_passed_factor` at the code of the centre, with `S_Z` its
half-passage on its range at the kept grade of `Wᵛ`. -/
theorem centre_hostRow (hper : 2 < period) (b : Fine.wordTy (YB) ((CBaseY) (HostY).obj))
    (z : (zWordCode Y).codeR.H) :
    ∑ w : openedIdx S (keptWord Y (HostY).obj), (zWordCode Y).embR w z •
        (cellWvPinBlock Y (cellPairPt S) w.1 * hostPassRow Y w.1 b (cellKeptEquiv Y (HostY).obj w.2)) =
      ∑ k, (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) k •
        codeBlock (passWc Y (zWordCode Y) (centreLetterPasses Y) (Charged.keptGradeOf period (Charged.chargeOf period
          (Charged.dletter period false Degree.negOne)) (Charged.isKeptD_pairDeg period false))) k z :=
  hostRow_passWc Y hper (zWordCode Y) (centreLetterPasses Y) (centre_wordPass_wv Y) b z

/-- **The turned action of the centre factors through its passage**: on the code of the centre,
`Σ_w E(w, z) A_w = Σ_k N_k S_Z(k, z)` with `N_k = κ Σ_b E((o, b), k) X_b` read at the copied row and `S_Z` the
half-passage of the code on its range at the kept grade of `Wᵛ`. -/
theorem centreTurnAct_passWc (hper : 2 < period) (κ : ℂ) (z : (zWordCode Y).codeR.H) :
    ∑ w, (zWordCode Y).embR w z • centreTurnAct Y κ (zWordCode Y).eOf w =
      ∑ k, (κ • ∑ b, (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) k •
          cellLegRChart Y (hostChartU Y) b) *
        codeBlock (passWc Y (zWordCode Y) (centreLetterPasses Y) (Charged.keptGradeOf period (Charged.chargeOf period
          (Charged.dletter period false Degree.negOne)) (Charged.isKeptD_pairDeg period false))) k z :=
  centreTurnAct_passed_factor (zWordCode Y) κ _ (fun b z => centre_hostRow Y hper b z) z

end Host

end RNatCell

end SymPlGH.Evaluation.Odd.Record
