module

public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeeps
public import SymPlGH.Paper.Section15GradeZeroStringBank

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, (15.keeps) at every wire that the fine classes pass

Let `W` be the passages of the fine classes of both sides through a string `T^c` returning to the place
(Lemma 15.39), for **any** string `T` of legs. The passage of a string of fine classes through `T^c`
commutes with every realisable orthogonal projection on the string that fixes `𝟙`; in particular with the
part of grade zero `P_X` (Lemma 15.29) and with the juxtaposition `P_A ⊗ P_B` of the parts of grade zero
of two strings:

* `listLegChart`, `finePassOf_mem`, `returning_mem_at`: the chart of `𝒩 ⊗ T`, the passages and the projection
  of `T^c` in the local palette;
* `returning_comm_block`, `stringPass_mul_returning`: the blocks of the passage of a string commute with
  the projection of `T^c`, and the passage of a nonempty string vanishes off `X ⊗ T^c`;
* `keeps_cut_of_fixed`, `keeps_of_fixed`: (15.keeps) for a realisable orthogonal projection fixing `𝟙`;
* `keeps_gradeZeroProj`, `keeps_juxtProj`: (15.keeps) for `P_X` and for `P_A ⊗ P_B`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Blocks

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)
  {Tw : Type} [Fintype Tw] [DecidableEq Tw] {Q : Matrix Tw Tw ℂ}
  (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (hc : ∀ b, PassageOnRange Q (c b))

theorem passageBlock_stringPass_nil (a a' : stringWire d []) : passageBlock (stringPass d c []) a a' = 1 := by
  ext t t'
  simp [stringPass, passageBlock, Matrix.one_apply]

include hc in
/-- The blocks of the passage of a string commute with the projection `Q` of the wire. -/
theorem returning_comm_block : ∀ (L : List FineLetter) (s s' : stringWire d L),
    Q * passageBlock (stringPass d c L) s s' = passageBlock (stringPass d c L) s s' * Q
  | [], s, s' => by rw [passageBlock_stringPass_nil, Matrix.mul_one, Matrix.one_mul]
  | l :: L, a, a' => by
      obtain ⟨⟨v, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a := ⟨stringSplit d l L a, by simp⟩
      obtain ⟨⟨v', s'⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a' := ⟨stringSplit d l L a', by simp⟩
      have e : passageBlock (stringPass d c (l :: L)) ((stringSplit d l L).symm (v, s))
          ((stringSplit d l L).symm (v', s')) =
          passageBlock (letterPass d c l) v v' * passageBlock (stringPass d c L) s s' :=
        passageBlock_successiveCablePassage (letterPass d c l) (stringPass d c L) v v' s s'
      rw [passageBlock_letterPass d c (fun b => (hc b).hostSupply_herm)] at e
      have h1 : Q * (passageBlock (c l.1) v v' * passageBlock (stringPass d c L) s s') =
          passageBlock (c l.1) v v' * passageBlock (stringPass d c L) s s' := by
        rw [← Matrix.mul_assoc, ((hc l.1).2.2.1 v v').2]
      have h2 : passageBlock (c l.1) v v' * passageBlock (stringPass d c L) s s' * Q =
          passageBlock (c l.1) v v' * passageBlock (stringPass d c L) s s' := by
        rw [Matrix.mul_assoc, ← returning_comm_block L s s', ← Matrix.mul_assoc, ((hc l.1).2.2.1 v v').1]
      rw [e, h1, h2]

include hc in
/-- **The passage of a nonempty string vanishes off `X ⊗ T^c`**: `c_X (1 ⊗ Q) = c_X`. -/
theorem stringPass_mul_returning {L : List FineLetter} (hL : L ≠ []) :
    stringPass d c L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q) = stringPass d c L := by
  refine compress_passage_ext fun a a' => ?_
  rw [passageBlock_mul_cut]
  cases L with
  | nil => exact absurd rfl hL
  | cons l L =>
      obtain ⟨⟨v, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a := ⟨stringSplit d l L a, by simp⟩
      obtain ⟨⟨v', s'⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a' := ⟨stringSplit d l L a', by simp⟩
      have e : passageBlock (stringPass d c (l :: L)) ((stringSplit d l L).symm (v, s))
          ((stringSplit d l L).symm (v', s')) =
          passageBlock (letterPass d c l) v v' * passageBlock (stringPass d c L) s s' :=
        passageBlock_successiveCablePassage (letterPass d c l) (stringPass d c L) v v' s s'
      rw [passageBlock_letterPass d c (fun b => (hc b).hostSupply_herm)] at e
      rw [e, Matrix.mul_assoc, ← returning_comm_block d c hc L s s', ← Matrix.mul_assoc,
        ((hc l.1).2.2.1 v v').1]

end Blocks

section Final

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LP" => FramedCyclicPresentation.localPalette D period

variable (M sort) in
/-- The chart of `𝒩 ⊗ T`: the string of legs with the list adjoined. -/
abbrev listLegChart (T : List Bool) :
    WordChart (FramedCyclicPresentation.localPalette D period) (G × strType q T) :=
  ((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString T)

/-- **The passages of the fine classes through `T^c` are realisable** in the local palette, from the fine
wire beside `𝒩 ⊗ T` to `𝒩 ⊗ T` beside the fine wire. -/
theorem finePassOf_mem (Ad : BankAdjointData (FramedCyclicPresentation.localPalette D period))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (b : Bool) :
    finePassOf W b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (listLegChart M sort T).side)
      (Fin.append (listLegChart M sort T).side (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 (listLegChart M sort T).current) (Fin.append (listLegChart M sort T).current 0)
      (orderedProductChart (d.F.chart b) (listLegChart M sort T).chart)
      (orderedProductChart (listLegChart M sort T).chart (d.F.chart b)) := by
  cases b
  · have h := Ad.adjoint_mem W.realL
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordL,
      WordChart.tensor_chart _ (shoreFineWires M d).wordL] at h
    exact h
  · have h := Ad.adjoint_mem W.realR
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordR,
      WordChart.tensor_chart _ (shoreFineWires M d).wordR] at h
    exact h

/-- **The projection of `T^c` is realisable** in the chart of `𝒩 ⊗ T`: close the last fine wire of
`c cᴴ = Q ⊗ 1` and rescale. -/
theorem returning_mem_at (Ad : BankAdjointData (FramedCyclicPresentation.localPalette D period))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    returning (shoreKindCharts M) sort pc T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (listLegChart M sort T).side (listLegChart M sort T).side (listLegChart M sort T).current
      (listLegChart M sort T).current (listLegChart M sort T).chart (listLegChart M sort T).chart := by
  have hc := finePassOf_onRange W false
  have hmem := finePassOf_mem Ad W false
  have hadj := Ad.adjoint_mem hmem
  have hser := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (d.F.isometry false) (listLegChart M sort T).iso) hadj hmem
  rw [hc.2.1] at hser
  have htr := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_traceLastCharged
    (d.F.isometry false) hser
  have e : (Matrix.of fun y x => ∑ k, (returning (shoreKindCharts M) sort pc T ⊗ₖ
      (1 : Matrix (fineWire d false) (fineWire d false) ℂ)) (y, k) (x, k)) =
      ((Fintype.card (fineWire d false) : ℕ) : ℂ) • returning (shoreKindCharts M) sort pc T := by
    ext y x
    simp [kroneckerMap_apply, Matrix.one_apply, Finset.sum_const, Finset.card_univ, mul_comm]
  rw [e] at htr
  have : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  have hs := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_invNatSmul htr
    (Fintype.card_ne_zero (α := fineWire d false))
  rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := fineWire d false))), one_smul] at hs

/-- **(15.keeps) on the cut space, at every wire that the fine classes pass**: the passage of a string of
fine classes through `T^c`, cut to `T^c`, commutes with every realisable orthogonal projection on the
string that fixes `𝟙`. -/
theorem keeps_cut_of_fixed (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (L : List FineLetter) {Pm : Matrix (stringWire d L) (stringWire d L) ℂ} (hPh : Pmᴴ = Pm) (hPi : Pm * Pm = Pm)
    (hPr : StringRealisable M d L L Pm) (hP1 : Pm *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Pm) *
        (stringPass d (finePassOf W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          returning (shoreKindCharts M) sort pc T)) =
      (stringPass d (finePassOf W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          returning (shoreKindCharts M) sort pc T)) *
        (Pm ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  obtain ⟨Mi⟩ := SymPlGH.Evaluation.Odd.Typed.exists_localComplexMirror C
  let Ad : BankAdjointData LP := ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
  have hc : ∀ b, PassageOnRange (returning (shoreKindCharts M) sort pc T) (finePassOf W b) :=
    finePassOf_onRange W
  have hQ : (returning (shoreKindCharts M) sort pc T)ᴴ = returning (shoreKindCharts M) sort pc T ∧
      returning (shoreKindCharts M) sort pc T * returning (shoreKindCharts M) sort pc T =
        returning (shoreKindCharts M) sort pc T := by
    have : Nonempty (fineWire d false) := FineCodeData.nonempty d false
    exact (hc false).proj
  have hJ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ.1 hQ.2
  set J := SymPlGH.Decision.Spaces.Pair.isoMat (returning (shoreKindCharts M) sort pc T) with hJdef
  refine keeps_cut_of_compressed d hJ (finePassOf W) hc L ?_
  set u : ∀ b : Bool, Matrix (_ × fineWire d b) (fineWire d b × _) ℂ := fun b => rangeCompressPass J (finePassOf W b)
    with hu
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a' :=
    fun b => compressPass_herm hJ (hc b)
  set Wc := listLegChart M sort T with hWc
  have isoH : (Wc.chart * J)ᴴ * (Wc.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wc.chartᴴ, Wc.iso, Matrix.one_mul, hJ.1]
  have wire : (1 : Matrix _ _ ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank Wc.side Wc.side
      Wc.current Wc.current (Wc.chart * J) (Wc.chart * J) :=
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire
      (by rw [hJ.2]; exact returning_mem_at Ad W)
  have hfine : ∀ b : Bool, (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => d.F.shore b)
        (fun _ : Fin 1 => d.F.shore b) 0 0 (d.F.chart b) (d.F.chart b) :=
    fun b => SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (d.F.wire b)
  have hempty := SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (emptyWire_mem d)
  have hletter : ∀ b : Bool, u b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) Wc.side)
      (Fin.append Wc.side (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 Wc.current) (Fin.append Wc.current 0)
      (orderedProductChart (d.F.chart b) (Wc.chart * J)) (orderedProductChart (Wc.chart * J) (d.F.chart b)) := by
    intro b
    refine bank_of_table LP (finePassOf_mem Ad W b) ?_
    have core : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * u b *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) = finePassOf W b := by
      rw [hu]
      unfold rangeCompressPass
      have e1 : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          (Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
          returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      have e2 : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J) *
          ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) =
          (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      calc (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
            ((Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * finePassOf W b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J)) *
            ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ)
          = (returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
              finePassOf W b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) := by
            rw [← e1, ← e2]; simp only [Matrix.mul_assoc]
        _ = finePassOf W b := by
            refine compress_passage_ext fun a a' => ?_
            rw [passageBlock_mul_cut, passageBlock_cut_mul, ((hc b).2.2.1 a a').2, ((hc b).2.2.1 a a').1]
    rw [orderedProductChart_mul_right, orderedProductChart_mul_left, conjTranspose_mul, conjTranspose_kronecker,
      conjTranspose_one, ← core]
    simp only [Matrix.mul_assoc]
    rfl
  have hseed : ∀ b, Transparent (u b) (Jᴴ *ᵥ W.seed) := fun b =>
    compressPass_transparent hJ (hc b) W.seed_mem (finePassOf_seed W b)
  have ht0 : Jᴴ *ᵥ W.seed ≠ 0 := by
    intro h0
    apply W.seed_ne
    rw [← W.seed_mem, ← hJ.2, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  exact keeps_of_transparent_bank d LP Wc.side Wc.current (Wc.chart * J) Ad isoH wire L
    (C.finite_markedRays_of_rawType finite _) (stringPass d u L)
    (stringPass_unitary_of d u hh (fun b => compressPass_unitary hJ (hc b)) L)
    (stringPass_rowSum_of d u hh (fun b a => compressPass_rowSum hJ (hc b) a) L) ht0
    (stringPass_transparent_of d u hh hseed L)
    (stringPass_mem_bank d LP Wc.side Wc.current (Wc.chart * J) u hh isoH wire hfine hempty hletter L)
    hPh hPi hPr hP1

/-- **(15.keeps) at every wire that the fine classes pass**: the passage of a string of fine classes
through `T^c` commutes with every realisable orthogonal projection on the string that fixes `𝟙`. -/
theorem keeps_of_fixed (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (L : List FineLetter) {Pm : Matrix (stringWire d L) (stringWire d L) ℂ} (hPh : Pmᴴ = Pm) (hPi : Pm * Pm = Pm)
    (hPr : StringRealisable M d L L Pm) (hP1 : Pm *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Pm) * stringPass d (finePassOf W) L =
      stringPass d (finePassOf W) L * (Pm ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  by_cases hL : L = []
  · subst hL
    have hP : Pm = 1 := by
      ext i j
      rw [Subsingleton.elim j i, Matrix.one_apply_eq]
      have h1 := congrFun hP1 i
      simp only [Matrix.mulVec, dotProduct, mul_one, Fintype.sum_unique] at h1
      rwa [Subsingleton.elim default i] at h1
    rw [hP, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  · have h := keeps_cut_of_fixed xfer conj keep W L hPh hPi hPr hP1
    rwa [stringPass_mul_returning d (finePassOf W) (finePassOf_onRange W) hL] at h

/-- **(15.keeps) for the part of grade zero, at every wire that the fine classes pass**:
`(1 ⊗ P_X) c_X = c_X (P_X ⊗ 1)` for the passage `c_X` of a string through `T^c`, for every `T`. -/
theorem keeps_gradeZeroProj (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (L : List FineLetter) :
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ gradeZeroProj d L) * stringPass d (finePassOf W) L =
      stringPass d (finePassOf W) L * (gradeZeroProj d L ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) :=
  keeps_of_fixed xfer conj keep W L (gradeZeroProj_herm d L) (gradeZeroProj_idem d L)
    (stringRealisable_gradeZeroProj xfer L) (gradeZeroProj_ones d L)

/-- **(15.keeps) for the juxtaposition `P_A ⊗ P_B`, at every wire that the fine classes pass**: the passage
of the string `A B` through `T^c` commutes with `P_A ⊗ P_B`, for every `T`. -/
theorem keeps_juxtProj (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (A B : List FineLetter) :
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ juxtProj d A B) * stringPass d (finePassOf W) (A ++ B) =
      stringPass d (finePassOf W) (A ++ B) *
        (juxtProj d A B ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) :=
  keeps_of_fixed xfer conj keep W (A ++ B) (juxtProj_herm d A B) (juxtProj_idem d A B)
    (stringRealisable_juxtProj xfer A B) (juxtProj_ones d A B)

end Final

end SymPlGH.Paper.Section15Steps
