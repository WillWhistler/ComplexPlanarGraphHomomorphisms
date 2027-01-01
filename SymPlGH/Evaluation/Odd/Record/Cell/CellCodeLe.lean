module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeProj
public import SymPlGH.Evaluation.Odd.Fine.CutAdapted
public import SymPlGH.Problem.SupportedFineUniformCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code projections lie under the total-zero pairs (Lemmas 15.16 and 15.17)

Lemma 15.17 (the bundle of a lifted maximal code lies in the total-zero range),
Lemma 15.16 (the total-zero projection `P_DD = Σₓ P_xᵀ ⊗ P_x` over the atoms `P_x` of the
maximal code).

At the fine strands of a `FineCodeData`:
* `FineCodeData.expectation_real`: the maximal anchored expectation is real (its transpose is again a supported
  anchored expectation, which it absorbs); `fixed_map_star`: its fixed matrices are closed under conjugation;
* `FineCodeData.codeProj_fixes_transpose_codeAtom`, `transpose_codeAtom_commute`: **the transpose of an atom lies in
  the code** and commutes with every atom; `transpose_codeAtom_eq`: **the transpose of an atom is an atom**, so the
  atoms of `P_DD`, transposed in its first factor, are atoms of the code;
* `FineCodeData.totalZeroPair_mulVec_entries`: `P_DD` acts on the entries of `Y` by `Y ↦ Σₓ P_xᵀ Y P_xᵀ`;
  `totalZeroPair_fixes_codeAtom`: it fixes every atom;
* `FineCodeData.totalZeroPair_mul_codeProj`, `codeProj_mul_totalZeroPair`: **`Q_K ≤ P_DD`**, and the conjugate forms
  `totalZeroPair_map_star_mul_codeProj`, `codeProj_mul_totalZeroPair_map_star` of the mirror shore.

At the cell of the last pair of slots: `cellCodeCut_pdd`, `cellCodeHm_pdd`, `cellCodeW_pdd`, and
`cellCodeProj_pdd`, `cellPDD_codeProj`, `cellCodeProj_le`: **the code projection of each probe on its square lies
under the projection of its total-zero lift**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### The code projection and the total-zero pair of a fine strand -/

namespace SymPlGH.Evaluation.Odd.Fine.FineCodeData

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.ChannelProjection (entries)

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)

/-- **The maximal anchored expectation of a fine strand is real**: its transpose is a supported anchored expectation
at the real chart of the strand, which the maximal one absorbs. -/
theorem expectation_real (i : Bool) : (d.E i).map (starRingEnd ℂ) = d.E i :=
  SupportedAnchoredExpectation.real_of_common (d.F.chart i) (d.real i) (d.native i)
    (fun A hA => (d.common i A hA).1)

/-- **The matrices fixed by the maximal expectation are closed under conjugation.** -/
theorem fixed_map_star (i : Bool) (Y : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)
    (hY : d.E i *ᵥ entries Y = entries Y) : d.E i *ᵥ entries (Y.map star) = entries (Y.map star) := by
  have hr : ∀ p p', star (d.E i p p') = d.E i p p' := fun p p' => by
    simpa only [Matrix.map_apply, starRingEnd_apply] using congrFun (congrFun (d.expectation_real i) p) p'
  funext p
  have h := congrArg star (congrFun hY p)
  simp only [Matrix.mulVec, dotProduct, entries, Matrix.map_apply, star_sum, star_mul', hr] at h ⊢
  exact h

/-- The transpose of an atom is its conjugate. -/
theorem transpose_codeAtom (i : Bool) (x : Fin (d.s i)) :
    ((d.D i).codeAtom x)ᵀ = ((d.D i).codeAtom x).map star := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.map_apply, ← Matrix.conjTranspose_apply, ((d.D i).codeAtom_hermitian x).eq]

/-- **The transpose of an atom lies in the code**: its conjugate commutes with every matrix fixed by the maximal
expectation, since the conjugates of those are fixed and commute with the atom. -/
theorem codeProj_fixes_transpose_codeAtom (i : Bool) (x : Fin (d.s i)) :
    (d.D i).commutantChannel *ᵥ entries ((d.D i).codeAtom x)ᵀ = entries ((d.D i).codeAtom x)ᵀ := by
  rw [d.transpose_codeAtom i x]
  apply (d.D i).commutantChannel_fixes_of_commutes
  intro Y hY
  have c := ((d.D i).codeAtom_commutes_of_expectationFixed (Y.map star) (d.fixed_map_star i Y hY) x).eq
  have e := congrArg (fun A => A.map star) c
  have hYY : (Y.map star).map star = Y := by
    ext a b
    simp only [Matrix.map_apply, star_star]
  simp only [starMap_mul, hYY] at e
  exact e

/-- **The transpose of an atom commutes with every atom** (both lie in the commutative code). -/
theorem transpose_codeAtom_commute (i : Bool) (x b : Fin (d.s i)) :
    Commute ((d.D i).codeAtom x)ᵀ ((d.D i).codeAtom b) := by
  obtain ⟨c, hc⟩ := (d.D i).coefficients_of_code_fixed (d.one i) _ (d.codeProj_fixes_transpose_codeAtom i x)
  rw [hc]
  refine Commute.sum_left _ _ _ fun a _ => Commute.smul_left ?_ _
  change (d.D i).codeAtom a * (d.D i).codeAtom b = (d.D i).codeAtom b * (d.D i).codeAtom a
  rw [(d.D i).codeAtom_mul, (d.D i).codeAtom_mul]
  by_cases h : a = b
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The coefficient of an atom in the transpose of an atom. -/
private theorem transpose_codeAtom_mul (i : Bool) (x b : Fin (d.s i)) (c : Fin (d.s i) → ℂ)
    (hc : ((d.D i).codeAtom x)ᵀ = ∑ a, c a • (d.D i).codeAtom a) :
    ((d.D i).codeAtom x)ᵀ * (d.D i).codeAtom b = c b • (d.D i).codeAtom b := by
  rw [hc, Finset.sum_mul, Finset.sum_eq_single b]
  · rw [Matrix.smul_mul, (d.D i).codeAtom_mul, ite_eq_left rfl]
  · intro a _ h
    rw [Matrix.smul_mul, (d.D i).codeAtom_mul, ite_eq_right h, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

private theorem codeAtom_ne_zero (i : Bool) (b : Fin (d.s i)) : (d.D i).codeAtom b ≠ 0 := by
  intro h
  have t := (d.D i).codeAtom_trace b
  rw [h, Matrix.trace_zero] at t
  have pos : 0 < (d.D i).size b * (d.D i).multiplicity b :=
    Nat.mul_pos ((d.D i).size_pos b) ((d.D i).multiplicity_pos b)
  exact (Nat.cast_ne_zero.mpr pos.ne') t.symm

/-- **The transpose of an atom is an atom**: an idempotent of the code of the trace of one atom. -/
theorem transpose_codeAtom_eq (i : Bool) (x : Fin (d.s i)) : ∃ y, ((d.D i).codeAtom x)ᵀ = (d.D i).codeAtom y := by
  obtain ⟨c, hc⟩ := (d.D i).coefficients_of_code_fixed (d.one i) _ (d.codeProj_fixes_transpose_codeAtom i x)
  have hmul := d.transpose_codeAtom_mul i x
  -- the coefficients are `0` or `1`
  have idem : ((d.D i).codeAtom x)ᵀ * ((d.D i).codeAtom x)ᵀ = ((d.D i).codeAtom x)ᵀ := by
    rw [← Matrix.transpose_mul, (d.D i).codeAtom_mul, ite_eq_left rfl]
  have sq : ∀ b, c b * c b = c b := by
    intro b
    have e : (c b * c b) • (d.D i).codeAtom b = c b • (d.D i).codeAtom b := by
      calc (c b * c b) • (d.D i).codeAtom b = ((d.D i).codeAtom x)ᵀ * (c b • (d.D i).codeAtom b) := by
            rw [Matrix.mul_smul, hmul b c hc, smul_smul]
        _ = ((d.D i).codeAtom x)ᵀ * ((d.D i).codeAtom x)ᵀ * (d.D i).codeAtom b := by
            rw [Matrix.mul_assoc, hmul b c hc]
        _ = c b • (d.D i).codeAtom b := by rw [idem, hmul b c hc]
    have e' : (c b * c b - c b) • (d.D i).codeAtom b = 0 := by rw [sub_smul, e, sub_self]
    rcases smul_eq_zero.mp e' with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (d.codeAtom_ne_zero i b)
  -- the coefficients sum to `1`
  have size : ∀ a, (d.D i).size a = (d.D i).size (d.root i) := fun a => d.sizes i a (d.root i)
  have tr : ∀ a, ((d.D i).codeAtom a).trace = ((d.D i).size (d.root i) : ℂ) := by
    intro a
    rw [(d.D i).codeAtom_trace, d.one i, mul_one, size]
  have tpos : ((d.D i).size (d.root i) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((d.D i).size_pos _).ne'
  have sum1 : ∑ a, c a = 1 := by
    have t := congrArg Matrix.trace hc
    rw [Matrix.trace_transpose, tr, Matrix.trace_sum] at t
    simp only [Matrix.trace_smul, tr, smul_eq_mul, ← Finset.sum_mul] at t
    exact (mul_eq_right₀ tpos).mp t.symm
  -- exactly one coefficient is `1`
  have h01 : ∀ a, c a = 0 ∨ c a = 1 := by
    intro a
    have h := sq a
    have : c a * (c a - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hcount' : ((Finset.univ.filter fun a => c a = 1).card : ℂ) = ∑ a, c a := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases h01 b with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcount : (Finset.univ.filter fun a => c a = 1).card = 1 := by
    exact_mod_cast hcount'.trans sum1
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcount
  have cy : c y = 1 := by
    have hm : y ∈ Finset.univ.filter fun a => c a = 1 := by
      rw [hy]
      exact Finset.mem_singleton_self y
    exact (Finset.mem_filter.mp hm).2
  have rest : ∀ a, a ≠ y → c a = 0 := by
    intro a ha
    rcases h01 a with h | h
    · exact h
    · exfalso
      have hm : a ∈ Finset.univ.filter fun a => c a = 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩
      rw [hy, Finset.mem_singleton] at hm
      exact ha hm
  refine ⟨y, ?_⟩
  rw [hc, Finset.sum_eq_single y]
  · rw [cy, one_smul]
  · intro a _ ha
    rw [rest a ha, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- **`P_DD` acts on the entries of a matrix `Y` by `Y ↦ Σₓ P_xᵀ Y P_xᵀ`.** -/
theorem totalZeroPair_mulVec_entries (i : Bool) (Y : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) :
    d.totalZeroPair i *ᵥ entries Y = entries (∑ x, ((d.D i).codeAtom x)ᵀ * Y * ((d.D i).codeAtom x)ᵀ) := by
  unfold totalZeroPair
  rw [Matrix.sum_mulVec]
  funext p
  simp only [Finset.sum_apply, entries, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrFun (kronecker_mulVec_vecR ((d.D i).codeAtom x)ᵀ ((d.D i).codeAtom x) Y) p

/-- **`P_DD` fixes every atom of the code**: `Σₓ P_xᵀ P_b P_xᵀ = Σₓ P_xᵀ P_b = P_b`, the transposes being commuting
idempotents summing to `1`. -/
theorem totalZeroPair_fixes_codeAtom (i : Bool) (b : Fin (d.s i)) :
    d.totalZeroPair i *ᵥ entries ((d.D i).codeAtom b) = entries ((d.D i).codeAtom b) := by
  rw [d.totalZeroPair_mulVec_entries i]
  congr 1
  calc ∑ x, ((d.D i).codeAtom x)ᵀ * (d.D i).codeAtom b * ((d.D i).codeAtom x)ᵀ
        = ∑ x, ((d.D i).codeAtom x)ᵀ * (d.D i).codeAtom b := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.mul_assoc, ← (d.transpose_codeAtom_commute i x b).eq, ← Matrix.mul_assoc,
            ← Matrix.transpose_mul, (d.D i).codeAtom_mul, ite_eq_left rfl]
      _ = (∑ x, (d.D i).codeAtom x)ᵀ * (d.D i).codeAtom b := by
          rw [Matrix.transpose_sum, Finset.sum_mul]
      _ = (d.D i).codeAtom b := by
          rw [(d.D i).codeAtom_sum, Matrix.transpose_one, Matrix.one_mul]

/-- **`Q_K ≤ P_DD`** (Lemma 15.17): the total-zero pair fixes the range of the code projection, spanned by the atoms. -/
theorem totalZeroPair_mul_codeProj (i : Bool) :
    d.totalZeroPair i * (d.D i).commutantChannel = (d.D i).commutantChannel := by
  have hA : d.totalZeroPair i * (d.D i).atomColumnMatrix = (d.D i).atomColumnMatrix := by
    ext p a
    have h := congrFun (d.totalZeroPair_fixes_codeAtom i a) p
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, entries, SplitExpectationModel.atomColumnMatrix,
      Matrix.of_apply] using h
  have hB : d.totalZeroPair i * d.B i = d.B i := by
    change d.totalZeroPair i * ((d.D i).atomColumnLength (d.root i))⁻¹ • (d.D i).atomColumnMatrix =
      ((d.D i).atomColumnLength (d.root i))⁻¹ • (d.D i).atomColumnMatrix
    rw [Matrix.mul_smul, hA]
  rw [← d.B_projection i, ← Matrix.mul_assoc, hB]

/-- **`Q_K ≤ P_DD`**, on the other side. -/
theorem codeProj_mul_totalZeroPair (i : Bool) :
    (d.D i).commutantChannel * d.totalZeroPair i = (d.D i).commutantChannel := by
  have h := congrArg Matrix.conjTranspose (d.totalZeroPair_mul_codeProj i)
  rwa [Matrix.conjTranspose_mul, (d.D i).commutantChannel_hermitian.eq, (d.totalZeroPair_hermitian i).eq] at h

/-- **`Q_K ≤ P_DD` for the conjugates** (the mirror shore). -/
theorem totalZeroPair_map_star_mul_codeProj (i : Bool) :
    (d.totalZeroPair i).map star * (d.D i).commutantChannel.map star = (d.D i).commutantChannel.map star := by
  rw [← starMap_mul, d.totalZeroPair_mul_codeProj i]

end SymPlGH.Evaluation.Odd.Fine.FineCodeData

/-! ### At the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-- In a dagger category, a self-adjoint map under which a self-adjoint map lies lies on both sides. -/
private theorem comp_eq_of_adjoints {Cw : Type*} [Category Cw] [MonoidalCategory Cw] [Preadditive Cw]
    [Linear ℂ Cw] [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {Xw : Cw}
    {f g : Xw ⟶ Xw} (hf : dw.adjoint f = f) (hg : dw.adjoint g = g) (h : f ≫ g = f) : g ≫ f = f := by
  have e := congrArg (fun k => dw.adjoint k) h
  rwa [dw.adjoint_comp, hf, hg] at e

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.Pre Notation.PRC RNatCell.Notation.EDagC RNatCell.Notation.Sw RNatCell.Notation.hostc
  RNatCell.Notation.hostR RNatCell.Notation.QC RNatCell.Notation.QH RNatCell.Notation.CW RNatCell.Notation.CE

set_option hygiene false in
local notation "K0" => cellShorePairCode M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

open scoped RNatCell.Notation.NtP_Kw_etc RNatCell.Notation.PE Notation.PLift

attribute [local simp] InducedCategory.comp_hom InducedCategory.id_hom

/-- The cut of the total-zero pair of each shore of the cell on the two letters of its probe, at the position of the
cell's slot. -/
abbrev cellPDDCut : ∀ b : Bool,
    ((Pre).toShores.sh b).S.X.DF.obj ⊗ ((Pre).toShores.sh b).S.X.DF.obj ⟶
      ((Pre).toShores.sh b).S.X.DF.obj ⊗ ((Pre).toShores.sh b).S.X.DF.obj
  | false => M.leftSide.cutPair O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true r₀) (M.leftPDD d).hom
  | true => M.rightSide.cutPair O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false l₀) (M.rightPDD d).hom

/-- **The cut of the code projection lies under the cut of the total-zero pair** at the cell's slot of each shore. -/
theorem cellCodeCut_pddCut : ∀ b, (QC) b ≫ cellPDDCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b = (QC) b
  | false => (pairCut_comp O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _ (hostc).kiso
      (hostc).krange (hostc).hpA (M.codeProj_outerHom d) (M.leftPDD d).hom).trans
      (pairCut_matrix_congr O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _
        (d.totalZeroPair_mul_codeProj false) _ _)
  | true => (pairCut_comp O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _ (hostR).kiso
      (hostR).krange (hostR).hpA (M.rightCodeProj_hom d) (M.rightPDD d).hom).trans
      (pairCut_matrix_congr O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _
        (d.totalZeroPair_map_star_mul_codeProj true) _ _)

/-- The map of the total-zero pair in the coordinates of the two letters of each probe is its cut. -/
theorem cellShorePairCode_map_pdd : ∀ b, (K0 b).map (cellPDDMat M d b) ((NtP) b) =
    cellPDDCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b
  | false => rfl
  | true => rfl

/-- The code cut of the cell absorbs the compressed projection. -/
theorem cellCodeCut_pdd (b : Bool) : (QC) b ≫ (K0 b).map (cellPDDMat M d b) ((NtP) b) = (QC) b :=
  (congrArg (fun g => (QC) b ≫ g) (cellShorePairCode_map_pdd M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b)).trans
    (cellCodeCut_pddCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b)

/-- The same in the words of the cell. -/
theorem cellCodeHm_pdd (b : Bool) : (QH) b ≫ ((Kw) b).map (cellPDDMat M d b) ((NtP) b) = (QH) b := by
  ext
  exact cellCodeCut_pdd M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b

/-- **The code projection on the square of the probe lies under the total-zero pair** (the descents compose). -/
theorem cellCodeW_pdd (b : Bool) : (CW) b ≫ (PW) b = (CW) b :=
  (FrobeniusPair.pairPower_comp ((Sw) b).X ((Sw) b).he
    (cellCodeHm_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b)
    (((Kw) b).host (cellPDDMat M d b) ((NtP) b))).symm.trans
    (congrArg (FrobeniusPair.pairPower ((Sw) b).X)
      (cellCodeHm_pdd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b))

/-- **The code projection of each probe at the cell lies under its total-zero pair** on the words with the projection
letters (Lemma 15.17). -/
theorem cellCodeProj_pdd (b : Bool) : (CE) b ≫ (PE) b = (CE) b := by
  have e := (ReadWords.inlHom_comp (B' := PRC) _ _).symm.trans (congrArg (ReadWords.inlHom (B' := PRC))
    (cellCodeW_pdd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b))
  cases b <;> exact e

/-- The same on the other side. -/
theorem cellPDD_codeProj (b : Bool) : (PE) b ≫ (CE) b = (CE) b :=
  comp_eq_of_adjoints (dw := EDagC)
    (cellCodeProj_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
    (cellPDDE_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
    (cellCodeProj_pdd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)

/-- **The code projection of each probe at the cell lies in the range of its total-zero lift** (Lemma 15.17: the
bundle of the lifted maximal code lies in the total-zero range). -/
theorem cellCodeProj_le (b : Bool) : (CE) b ≫ ((PLift) b).proj = (CE) b ∧ ((PLift) b).proj ≫ (CE) b = (CE) b :=
  ⟨(congrArg (fun p => (CE) b ≫ p)
      (cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        b)).trans
      (cellCodeProj_pdd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b),
    (congrArg (fun p => p ≫ (CE) b)
      (cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        b)).trans
      (cellPDD_codeProj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)⟩

end SymPlGH.Evaluation.Odd.Record
