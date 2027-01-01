module

public import SymPlGH.Evaluation.Odd.Typed.Cyclic
public import SymPlGH.Paper.Section15StepsLiftsHostSupply
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeepsBank
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, (15.keeps) at the padded strings: the passages keep the part of grade zero

Let `W` be the passages of the fine classes through a padded string `T⁺`, on the range of the projection
`Q` of `T⁺`. Restrict the carrier once by an isometry `J` onto the range of `Q` (`J Jᴴ = Q`, `Jᴴ J = 1`) and
compress the passages of both sides by it: `u_b = (Jᴴ ⊗ 1) c_b (1 ⊗ J)`. These are unitary, carry `𝟙`
across, pass the compressed seed, and are realisable in the local palette in the chart `H J`, by the same
gadgets as `c_b`. So (15.keeps) holds for their strings (`keeps_of_transparent_bank`), and carried back
by `J`, for the strings of the passages `c_b` cut to `T⁺`:

* `rangeCompressPass`, `passageBlock_rangeCompressPass`, `compressPass_unitary`, `compressPass_rowSum`,
  `compressPass_transparent`: the compressed passages;
* `stringPass_cut_eq`: `stringPass c L (1 ⊗ Q) = (J ⊗ 1) (stringPass u L) (1 ⊗ Jᴴ)`;
* `keeps_paddedGradeZero`: **(15.keeps)** at the padded strings, for the part of grade zero;
* `GradeZeroRange.keepsAll`: the passages of every object of grade zero keep the object.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Compress

variable {Tw U D : Type} [Fintype Tw] [DecidableEq Tw] [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]

/-- **The passage compressed to the range of an isometry** `J : U → 𝒯`: `(Jᴴ ⊗ 1) c (1 ⊗ J)`. -/
def rangeCompressPass (J : Matrix Tw U ℂ) (c : Matrix (Tw × D) (D × Tw) ℂ) : Matrix (U × D) (D × U) ℂ :=
  (Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ J)

theorem passageBlock_rangeCompressPass (J : Matrix Tw U ℂ) (c : Matrix (Tw × D) (D × Tw) ℂ) (a a' : D) :
    passageBlock (rangeCompressPass J c) a a' = Jᴴ * passageBlock c a a' * J := by
  ext t t'
  simp only [rangeCompressPass, passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  simp

theorem passageBlock_conjPass {S : Type} [Fintype S] [DecidableEq S] (J : Matrix Tw U ℂ)
    (Cu : Matrix (U × S) (S × U) ℂ) (a a' : S) :
    passageBlock ((J ⊗ₖ (1 : Matrix S S ℂ)) * Cu * ((1 : Matrix S S ℂ) ⊗ₖ Jᴴ)) a a' = J * passageBlock Cu a a' * Jᴴ := by
  ext t t'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  simp

theorem compress_passage_ext {S : Type} [Fintype S] [DecidableEq S] {A B : Matrix (Tw × S) (S × Tw) ℂ}
    (h : ∀ a a', passageBlock A a a' = passageBlock B a a') : A = B := by
  ext ⟨t, a⟩ ⟨a', t'⟩
  exact congrFun (congrFun (h a a') t) t'

variable {J : Matrix Tw U ℂ} {Q : Matrix Tw Tw ℂ} (hJ : Jᴴ * J = 1 ∧ J * Jᴴ = Q)
  {c : Matrix (Tw × D) (D × Tw) ℂ} (hc : PassageOnRange Q c)

include hJ hc in
theorem compressPass_herm (a a' : D) :
    (passageBlock (rangeCompressPass J c) a a')ᴴ = passageBlock (rangeCompressPass J c) a a' := by
  rw [passageBlock_rangeCompressPass, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hc.hostSupply_herm, Matrix.mul_assoc]

include hJ hc in
theorem compressPass_unitary : (rangeCompressPass J c)ᴴ * rangeCompressPass J c = 1 ∧ rangeCompressPass J c * (rangeCompressPass J c)ᴴ = 1 := by
  have hJQ : Jᴴ * Q = Jᴴ := by rw [← hJ.2, ← Matrix.mul_assoc, hJ.1, Matrix.one_mul]
  have h1 := (hostSupply_adj_mul_iff c Q).1 hc.1
  have h2 := (hostSupply_mul_adj_iff c Q).1 hc.2.1
  have sw : ∀ X Y : Matrix Tw Tw ℂ, X * Q = X → Jᴴ * (X * (J * (Jᴴ * (Y * J)))) = Jᴴ * (X * Y) * J := by
    intro X Y hX
    rw [← Matrix.mul_assoc J, hJ.2, ← Matrix.mul_assoc X, hX]
    simp only [Matrix.mul_assoc]
  have hadjQ : ∀ e e', (passageBlock c e e')ᴴ * Q = (passageBlock c e e')ᴴ := fun e e' => by
    rw [hc.hostSupply_herm]; exact (hc.2.2.1 e e').1
  constructor
  · rw [← Matrix.one_kronecker_one, hostSupply_adj_mul_iff]
    intro a a'
    simp only [passageBlock_rangeCompressPass, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun e _ => sw _ _ (hadjQ e a), ← Matrix.sum_mul, ← Matrix.mul_sum, h1 a a']
    split_ifs
    · rw [hJQ, hJ.1]
    · simp
  · rw [← Matrix.one_kronecker_one, hostSupply_mul_adj_iff]
    intro a a'
    simp only [passageBlock_rangeCompressPass, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun e _ => sw _ _ ((hc.2.2.1 a e).1), ← Matrix.sum_mul, ← Matrix.mul_sum, h2 a a']
    split_ifs
    · rw [hJQ, hJ.1]
    · simp

include hJ hc in
theorem compressPass_rowSum (a : D) : ∑ a', passageBlock (rangeCompressPass J c) a a' = 1 := by
  simp only [passageBlock_rangeCompressPass]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hc.2.2.2.2.1 a, ← hJ.2, ← Matrix.mul_assoc, hJ.1, Matrix.one_mul, hJ.1]

include hJ hc in
theorem compressPass_transparent {v : Tw → ℂ} (hv : Q *ᵥ v = v) (ht : Transparent c v) :
    Transparent (rangeCompressPass J c) (Jᴴ *ᵥ v) := by
  intro a a'
  rw [passageBlock_rangeCompressPass, mulVec_mulVec, Matrix.mul_assoc (Jᴴ * passageBlock c a a'), hJ.2,
    ← mulVec_mulVec, hv, ← mulVec_mulVec, ht a a']
  split_ifs <;> simp

end Compress

section StringsConj

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)
  {Tw U : Type} [Fintype Tw] [DecidableEq Tw] [Fintype U] [DecidableEq U]
  {J : Matrix Tw U ℂ} {Q : Matrix Tw Tw ℂ} (hJ : Jᴴ * J = 1 ∧ J * Jᴴ = Q)
  (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (hc : ∀ b, PassageOnRange Q (c b))

include hJ hc in
theorem cutBlock_eq_conj : ∀ (L : List FineLetter) (a a' : stringWire d L),
    cutBlock d c Q L a a' = J * passageBlock (stringPass d (fun b => rangeCompressPass J (c b)) L) a a' * Jᴴ
  | [], a, a' => by
      rw [cutBlock_nil]
      have e : passageBlock (stringPass d (fun b => rangeCompressPass J (c b)) []) a a' = 1 := by
        ext t t'; simp [passageBlock, stringPass, Matrix.one_apply]
      rw [e, Matrix.mul_one, hJ.2]
  | l :: L, a, a' => by
      obtain ⟨⟨v, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a := ⟨stringSplit d l L a, by simp⟩
      obtain ⟨⟨v', s'⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a' := ⟨stringSplit d l L a', by simp⟩
      rw [cutBlock_cons d c Q (fun b => (hc b).hostSupply_herm), cutBlock_eq_conj L s s']
      have e := passageBlock_successiveCablePassage (letterPass d (fun b => rangeCompressPass J (c b)) l)
        (stringPass d (fun b => rangeCompressPass J (c b)) L) v v' s s'
      rw [passageBlock_letterPass d _ (fun b => compressPass_herm hJ (hc b))] at e
      change _ = J * passageBlock (stringPass d (fun b => rangeCompressPass J (c b)) (l :: L))
        ((stringSplit d l L).symm (v, s)) ((stringSplit d l L).symm (v', s')) * Jᴴ
      rw [show passageBlock (stringPass d (fun b => rangeCompressPass J (c b)) (l :: L))
          ((stringSplit d l L).symm (v, s)) ((stringSplit d l L).symm (v', s')) =
          passageBlock (rangeCompressPass J (c l.1)) v v' * passageBlock (stringPass d (fun b => rangeCompressPass J (c b)) L) s s'
          from e, passageBlock_rangeCompressPass]
      simp only [← Matrix.mul_assoc]
      rw [hJ.2, ((hc l.1).2.2.1 v v').2]

include hJ hc in
/-- **The string of the passages, cut to the range, is the string of the compressed passages carried back**:
`stringPass c L (1 ⊗ Q) = (J ⊗ 1) (stringPass u L) (1 ⊗ Jᴴ)`. -/
theorem stringPass_cut_eq (L : List FineLetter) :
    stringPass d c L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q) =
      (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringPass d (fun b => rangeCompressPass J (c b)) L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) :=
  compress_passage_ext fun a a' => by
    rw [passageBlock_mul_cut, passageBlock_conjPass]
    exact cutBlock_eq_conj d hJ c hc L a a'

include hJ hc in
/-- (15.keeps) for the compressed passages gives it for the passages cut to the range. -/
theorem keeps_cut_of_compressed (L : List FineLetter) {Pm : Matrix (stringWire d L) (stringWire d L) ℂ}
    (hk : KeepsPart Pm (stringPass d (fun b => rangeCompressPass J (c b)) L)) :
    ((1 : Matrix Tw Tw ℂ) ⊗ₖ Pm) * (stringPass d c L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q)) =
      (stringPass d c L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q)) * (Pm ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
  rw [stringPass_cut_eq d hJ c hc L]
  set Cu := stringPass d (fun b => rangeCompressPass J (c b)) L
  have e1 : ((1 : Matrix Tw Tw ℂ) ⊗ₖ Pm) * (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) =
      (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * ((1 : Matrix U U ℂ) ⊗ₖ Pm) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have e2 : (Pm ⊗ₖ (1 : Matrix U U ℂ)) * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) =
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) * (Pm ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  calc ((1 : Matrix Tw Tw ℂ) ⊗ₖ Pm) * ((J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * Cu *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ))
      = (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * (((1 : Matrix U U ℂ) ⊗ₖ Pm) * Cu) *
          ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1]; simp only [Matrix.mul_assoc]
    _ = (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * (Cu * (Pm ⊗ₖ (1 : Matrix U U ℂ))) *
          ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) := by rw [hk]
    _ = _ := by simp only [Matrix.mul_assoc]; rw [e2]

end StringsConj

section Charts

variable {n m : ℕ} {Y Z U : Type} [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq Y] [DecidableEq Z] [DecidableEq U]

theorem orderedProductChart_mul_right {l r : ℕ} (A : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ) (B : Matrix (Fin m → Fin l ⊕ Fin r) Z ℂ)
    (J : Matrix Z U ℂ) :
    orderedProductChart A (B * J) = orderedProductChart A B * ((1 : Matrix Y Y ℂ) ⊗ₖ J) := by
  unfold orderedProductChart
  rw [show A ⊗ₖ (B * J) = (A ⊗ₖ B) * ((1 : Matrix Y Y ℂ) ⊗ₖ J) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
  rfl

theorem orderedProductChart_mul_left {l r : ℕ} (A : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ) (B : Matrix (Fin m → Fin l ⊕ Fin r) Z ℂ)
    (J : Matrix Y U ℂ) :
    orderedProductChart (A * J) B = orderedProductChart A B * (J ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  unfold orderedProductChart
  rw [show (A * J) ⊗ₖ B = (A ⊗ₖ B) * (J ⊗ₖ (1 : Matrix Z Z ℂ)) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
  rfl

end Charts

theorem passageBlock_cut_mul {Tw S : Type} [Fintype Tw] [DecidableEq Tw] [Fintype S] [DecidableEq S]
    (Cm : Matrix (Tw × S) (S × Tw) ℂ) (Q : Matrix Tw Tw ℂ) (a a' : S) :
    passageBlock ((Q ⊗ₖ (1 : Matrix S S ℂ)) * Cm) a a' = Q * passageBlock Cm a a' := by
  ext t t'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  simp

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LP" => FramedCyclicPresentation.localPalette D period

variable (M sort) in
/-- The chart of the padded string with the list adjoined. -/
abbrev paddedChart (T : List Bool) :
    WordChart (FramedCyclicPresentation.localPalette D period) (G × strType q (padded T)) :=
  ((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded T))

theorem finePassOf_onRange {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (b : Bool) :
    PassageOnRange (returning (shoreKindCharts M) sort pc T) (finePassOf W b) := by
  cases b
  · exact W.onRangeL
  · exact W.onRangeR

theorem paddedFinePass_mem (Ad : BankAdjointData (FramedCyclicPresentation.localPalette D period))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)) (b : Bool) :
    finePassOf W b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (paddedChart M sort T).side)
      (Fin.append (paddedChart M sort T).side (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 (paddedChart M sort T).current) (Fin.append (paddedChart M sort T).current 0)
      (orderedProductChart (d.F.chart b) (paddedChart M sort T).chart)
      (orderedProductChart (paddedChart M sort T).chart (d.F.chart b)) := by
  cases b
  · have h := Ad.adjoint_mem W.realL
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordL,
      WordChart.tensor_chart _ (shoreFineWires M d).wordL] at h
    exact h
  · have h := Ad.adjoint_mem W.realR
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordR,
      WordChart.tensor_chart _ (shoreFineWires M d).wordR] at h
    exact h

/-- **The projection of a padded string is realisable** in the chart of the string: close the last fine wire
of `c cᴴ = Q ⊗ 1` and rescale. -/
theorem returning_mem (Ad : BankAdjointData (FramedCyclicPresentation.localPalette D period))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)) :
    returning (shoreKindCharts M) sort pc (padded T) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (paddedChart M sort T).side (paddedChart M sort T).side (paddedChart M sort T).current
      (paddedChart M sort T).current (paddedChart M sort T).chart (paddedChart M sort T).chart := by
  have hc := finePassOf_onRange W false
  have hmem := paddedFinePass_mem Ad W false
  have hadj := Ad.adjoint_mem hmem
  have hser := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (d.F.isometry false) (paddedChart M sort T).iso) hadj hmem
  rw [hc.2.1] at hser
  have htr := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_traceLastCharged
    (d.F.isometry false) hser
  have e : (Matrix.of fun y x => ∑ k, (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ
      (1 : Matrix (fineWire d false) (fineWire d false) ℂ)) (y, k) (x, k)) =
      ((Fintype.card (fineWire d false) : ℕ) : ℂ) • returning (shoreKindCharts M) sort pc (padded T) := by
    ext y x
    simp [kroneckerMap_apply, Matrix.one_apply, Finset.sum_const, Finset.card_univ, mul_comm]
  rw [e] at htr
  haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  have hs := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_invNatSmul htr
    (Fintype.card_ne_zero (α := fineWire d false))
  rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := fineWire d false))), one_smul] at hs

end Shore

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

theorem finePassOf_seed {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (b : Bool) : Transparent (finePassOf W b) W.seed := by
  cases b
  · exact W.seed_transparentL
  · exact W.seed_transparentR

/-- **(15.keeps) at a padded string**: the passage of a string of fine classes through `T⁺`, cut to `T⁺`,
commutes with the part of grade zero of the string. -/
theorem keeps_paddedGradeZero (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ Pz.P) *
        (stringPass d (finePassOf W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          returning (shoreKindCharts M) sort pc (padded T))) =
      (stringPass d (finePassOf W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          returning (shoreKindCharts M) sort pc (padded T))) *
        (Pz.P ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
  obtain ⟨Mi⟩ := SymPlGH.Evaluation.Odd.Typed.exists_localComplexMirror C
  let Ad : BankAdjointData LP := ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
  have hc : ∀ b, PassageOnRange (returning (shoreKindCharts M) sort pc (padded T)) (finePassOf W b) :=
    finePassOf_onRange W
  have hQ : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T) ∧
      returning (shoreKindCharts M) sort pc (padded T) * returning (shoreKindCharts M) sort pc (padded T) =
        returning (shoreKindCharts M) sort pc (padded T) := by
    haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
    exact (hc false).proj
  have hJ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ.1 hQ.2
  set J := SymPlGH.Decision.Spaces.Pair.isoMat (returning (shoreKindCharts M) sort pc (padded T)) with hJdef
  refine keeps_cut_of_compressed d hJ (finePassOf W) hc L ?_
  set u : ∀ b : Bool, Matrix (_ × fineWire d b) (fineWire d b × _) ℂ := fun b => rangeCompressPass J (finePassOf W b)
    with hu
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a' :=
    fun b => compressPass_herm hJ (hc b)
  set Wc := paddedChart M sort T with hWc
  have isoH : (Wc.chart * J)ᴴ * (Wc.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wc.chartᴴ, Wc.iso, Matrix.one_mul, hJ.1]
  have wire : (1 : Matrix _ _ ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank Wc.side Wc.side Wc.current Wc.current
      (Wc.chart * J) (Wc.chart * J) :=
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire (by rw [hJ.2]; exact returning_mem Ad W)
  have hfine : ∀ b : Bool, (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => d.F.shore b) (fun _ : Fin 1 => d.F.shore b) 0 0 (d.F.chart b) (d.F.chart b) :=
    fun b => SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (d.F.wire b)
  have hempty := SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (emptyWire_mem d)
  have hletter : ∀ b : Bool, u b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) Wc.side)
      (Fin.append Wc.side (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 Wc.current) (Fin.append Wc.current 0)
      (orderedProductChart (d.F.chart b) (Wc.chart * J)) (orderedProductChart (Wc.chart * J) (d.F.chart b)) := by
    intro b
    refine bank_of_table LP (paddedFinePass_mem Ad W b) ?_
    have core : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * u b *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) = finePassOf W b := by
      rw [hu]
      unfold rangeCompressPass
      have e1 : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
          returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      have e2 : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J) * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) =
          (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      calc (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
            ((Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * finePassOf W b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J)) *
            ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ)
          = (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
              finePassOf W b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T)) := by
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
  have hP1 : Pz.P *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by rw [Pz.eq]; exact gradeZeroProj_ones d L
  exact keeps_of_transparent_bank d LP Wc.side Wc.current (Wc.chart * J) Ad isoH wire L
    (C.finite_markedRays_of_rawType finite _) (stringPass d u L)
    (stringPass_unitary_of d u hh (fun b => compressPass_unitary hJ (hc b)) L)
    (stringPass_rowSum_of d u hh (fun b a => compressPass_rowSum hJ (hc b) a) L) ht0
    (stringPass_transparent_of d u hh hseed L)
    (stringPass_mem_bank d LP Wc.side Wc.current (Wc.chart * J) u hh isoH wire hfine hempty hletter L)
    Pz.herm Pz.idem (SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer Pz.actual) hP1

/-- **The passages of every object of grade zero keep the object**, at every padded string. -/
theorem GradeZeroRange.keepsAll (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRange M d sort pc FP) : X.KeepsAll := by
  rcases X.admitted with h | h
  · intro T
    rw [h]
    exact keeps_paddedGradeZero xfer conj keep (FP T) X.word X.part
  · exact GradeZeroRange.keepsAll_of_commutes X fun _ W => KeepsEveryWire.atList h.2.2 W

end Final

end SymPlGH.Paper.Section15Steps
