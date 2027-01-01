module

public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutPlace
public import SymPlGH.Paper.Section15StepsLiftsPaddingsRealisable
public import SymPlGH.Paper.Section15StepsLiftsLetterString
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRealisable

/-!
# Section 15.11, group D8: the lift of one fine letter, read through its readout (Lemma 15.46)

For the string `[l]` of one fine letter `l = (b, false)` at a place, with its readout `J = letterString l`:

* `fineWord_eq_fineWordAt`: the two readings of the fine wire agree;
* `letterString_realisable`: `J` is realisable from `H ⊗ [l] ⊗ M`;
* `stringPass_single`: the passage of the string `[l]` is that of its letter, read through `[l] = D ⊗ ∅`;
* `cutStringThrough_single_realisable`: the passages `c_{[l], T⁺}` of the letter through the padded strings are
  realisable;
* `letter_rangeProj_realisable`, `letter_passagesRealised`, `letter_paddingsRealised`: for a lift `P` of `[l]`
  and `ρ = J A`, the range projection `ν⁻¹ ρ ρ^*`, the passages read through `ρ` (`PassagesRealised`) and the
  paddings read through `ρ` (`PaddingsRealised`) are realisable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-- The two readings of the fine wire of a side agree. -/
theorem fineWord_eq_fineWordAt (b : Bool) : fineWord M d b = fineWordAt M d b := by
  cases b <;> rfl

include xfer roots conj keep in
/-- **The readout of the string of one fine letter is realisable** at a place, from `H ⊗ [l] ⊗ M`. -/
theorem letterString_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc) (b : Bool) :
    ((((LC).tensor (Ls [false])).tensor ((stringWC M (d := d) [(b, false)]).tensor ((LC).tensor (Ls [true]))))).Realisable
      ((LC).tensor (Ls (realPow 1))) (letterString M d sort pc (b, false)) := by
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hs := hH.tensor ((letter_split_realisable M xfer (d := d) b).tensor hM)
  have hJ := letterReadout_realisable_place M xfer roots conj keep d sort positive hpc (b, false)
  rw [fineWord_eq_fineWordAt] at hJ
  refine (hs.comp hJ).of_eq ?_
  unfold letterString letterReadoutAt
  ext z ⟨h, x, m⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, coordRelabel_apply,
    Fintype.sum_prod_type, Matrix.submatrix_apply, id, letterIdx, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, Equiv.symm_apply_eq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rfl

variable {d} in
/-- **The passage of the string of one letter is that of the letter**, read through `[l] = D ⊗ ∅`. -/
theorem stringPass_single {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (b : Bool) :
    stringPass d c [(b, false)] =
      ((1 : Matrix Tw Tw ℂ) ⊗ₖ coordRelabel (letterEquiv (d := d) b)) * c b *
        (coordRelabel (letterEquiv (d := d) b).symm ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
  ext ⟨t, φ, u⟩ ⟨⟨φ', u'⟩, t'⟩
  simp only [stringPass, successiveCablePassage, passageBlock, letterPass, Bool.false_eq_true, ite_false,
    Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, coordRelabel_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  have e1 : ∀ x₂ : fineWire d b, coordRelabel (letterEquiv (d := d) b) ((φ, u) : stringWire d [(b, false)]) x₂ =
      if φ = x₂ then 1 else 0 := fun x₂ => by
    change (1 : Matrix (fineWire d b) (fineWire d b) ℂ) φ x₂ = _
    rw [Matrix.one_apply]
  have e2 : ∀ x : fineWire d b, coordRelabel (letterEquiv (d := d) b).symm x ((φ', u') : stringWire d [(b, false)]) =
      if x = φ' then 1 else 0 := fun x => by
    change (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ((letterEquiv (d := d) b).symm x)
      ((φ', u') : stringWire d [(b, false)]) = _
    erw [Matrix.one_apply]
    congr 1
    exact propext ⟨fun e => (congrArg (letterEquiv (d := d) b) e).symm.trans rfl |>.symm.trans rfl,
      fun e => by subst e; rfl⟩
  simp only [e1, e2, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.sum_ite_irrel]

include conj keep in
/-- **The passages of the fine classes through a wire that they pass are realisable.** -/
theorem finePassOf_realisable {pc : G → ℂ} {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (b : Bool) :
    ((fineWordAt M d b).tensor ((LC).tensor (Ls T))).Realisable (((LC).tensor (Ls T)).tensor (fineWordAt M d b))
      (finePassOf W b) := by
  cases b
  · exact (W.realL.adjoint C conj keep).of_eq (Matrix.conjTranspose_conjTranspose _)
  · exact (W.realR.adjoint C conj keep).of_eq (Matrix.conjTranspose_conjTranspose _)

include xfer roots conj keep in
/-- **The passages of the string of one fine letter through the padded strings are realisable**, at a place:
`c_{[l], T⁺} = c_{l, T⁺} (1 ⊗ (T⁺)^c)`. -/
theorem cutStringThrough_single_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (b : Bool) (T : List Bool) :
    ((stringWC M (d := d) [(b, false)]).tensor ((LC).tensor (Ls (padded T)))).Realisable
      (((LC).tensor (Ls (padded T))).tensor (stringWC M (d := d) [(b, false)]))
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [(b, false)]) := by
  have hLCT := Realisable.one_tensor_one (listChart_wire (M := M) xfer positive sort)
    (legString_wire (M := M) C positive (padded T))
  have ret := (letter_wire M xfer (d := d) b).tensor
    (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded T))
  have split := (letter_split_realisable M xfer (d := d) b).tensor hLCT
  have hc := finePassOf_realisable M conj keep d sort (FP T) b
  have join := hLCT.tensor (letter_join_realisable M xfer (d := d) b)
  refine (((ret.comp split).comp hc).comp join).of_eq ?_
  show _ = stringPass d (paddedFinePass M d sort pc FP T) [(b, false)] *
    ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
      returning (shoreKindCharts M) sort pc (padded T))
  rw [stringPass_single]
  simp only [Matrix.mul_assoc]

include M in
/-- **The scalar `ν = k |S| |T| / q`** of the Gram of a realisation of a fine letter is nonzero and in the field. -/
theorem letterNu_field (k : ℕ) (hk : 0 < k) :
    (((k : ℝ) * ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ)) ≠ 0 ∧
    ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
      ((((k : ℝ) * ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ)) : ℂ) := by
  obtain ⟨⟨x, hx⟩⟩ := M.nonemptyS
  obtain ⟨⟨y, hy⟩⟩ := M.nonemptyT
  have hq : (0 : ℝ) < q := by exact_mod_cast Fin.pos x
  have h1 : (0 : ℝ) < pair.rightSupport.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have h2 : (0 : ℝ) < pair.leftSupport.card := by exact_mod_cast Finset.card_pos.mpr ⟨y, hy⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨by positivity, (k : D.presentation.field.K) * ((pair.rightSupport.card : D.presentation.field.K) *
    pair.leftSupport.card * (q : D.presentation.field.K)⁻¹), ?_⟩
  rw [map_mul, map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast, map_natCast]
  push_cast
  rfl

variable {M d sort} in
/-- The realisation of the lift of the string of one fine letter read out by its readout, `ρ = J A`. -/
abbrev letterRho {pc : G → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)]) :
    Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ :=
  letterString M d sort pc (b, false) * liftEncoding Pw

include xfer roots conj keep in
/-- **Lemma 15.46: the range projection of the realisation of the lift of one fine letter is realisable**,
`ν⁻¹ ρ ρ^*`, `ρ = J A`, at a place. -/
theorem letter_rangeProj_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)]) (k : ℕ) (hk : 0 < k) :
    (K).Realisable sort (realPow 1) (realPow 1) ((((k : ℝ) * ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ) : ℂ)⁻¹ •
      (letterRho b Pw * (letterRho b Pw)ᴴ)) := by
  obtain ⟨hP, hPh, hQ, lam, hlam, hgram, hlamK⟩ := place_leg_facts M sort hpc
  obtain ⟨hν, hνK⟩ := letterNu_field M k hk
  exact rangeProj_realisable M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive (letter_wire M xfer (d := d) b) Pw 1
    (letterString M d sort pc (b, false)) (letterString_realisable M xfer roots conj keep d sort positive hpc b)
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
    (cutStringThrough_single_realisable M xfer roots conj keep d sort positive hpc b [])
    lam hlam hgram hP hQ _ hν hνK hlamK

include xfer roots conj keep in
/-- **Lemma 15.46: the passages of the lift of one fine letter, read through `ρ = J A`, are realisable**
(`PassagesRealised`), at a place. -/
theorem letter_passagesRealised (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)]) (k : ℕ) (hk : 0 < k) :
    PassagesRealised Pw 1 (letterRho b Pw) (((k : ℝ) * ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ)) := by
  obtain ⟨hP, hPh, hQ, lam, hlam, hgram, hlamK⟩ := place_leg_facts M sort hpc
  obtain ⟨hν, hνK⟩ := letterNu_field M k hk
  exact passagesRealised_of_readout M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive (letter_wire M xfer (d := d) b) Pw 1
    (letterString M d sort pc (b, false)) (letterString_realisable M xfer roots conj keep d sort positive hpc b)
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
    (fun T => cutStringThrough_single_realisable M xfer roots conj keep d sort positive hpc b T)
    lam hlam hgram hP hQ _ hν hνK hlamK

include xfer roots conj keep in
/-- **Lemma 15.46: the paddings of the lift of one fine letter, read through `ρ = J A`, are realisable**
(`PaddingsRealised`), at a place. -/
theorem letter_paddingsRealised (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (k : ℕ) (hk : 0 < k) :
    PaddingsRealised M sort (d := d) Pw 1 (letterRho b Pw) (((k : ℝ) * ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ)) := by
  obtain ⟨hP, hPh, hQ, lam, hlam, hgram, hlamK⟩ := place_leg_facts M sort hpc
  obtain ⟨hν, hνK⟩ := letterNu_field M k hk
  have hJ := letterString_realisable M xfer roots conj keep d sort positive hpc b
  have hHs := legHs_realisable M xfer roots conj keep sort positive hpc
  have hMs := legMs_realisable M xfer roots conj keep sort positive hpc
  have h0 := cutStringThrough_single_realisable M xfer roots conj keep d sort positive hpc (FP := FP) b []
  exact ⟨paddingPsi_realisable M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
      (concatsRealisable_kinds M xfer roots conj keep sort positive) positive (letter_wire M xfer (d := d) b) Pw 1
      _ hJ hHs hMs hP h0,
    paddingPhi_realisable M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
      (concatsRealisable_kinds M xfer roots conj keep sort positive) positive (letter_wire M xfer (d := d) b) Pw 1
      _ hJ hHs hMs hP (liftEncodingR_eq_liftEncoding Pw hP hPh Pw.Λ.morita) h0 _ hν hνK⟩

end SymPlGH.Paper.Section15Steps
