module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePairActual
public import SymPlGH.Evaluation.Odd.Structure.PairPsiAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart data at the support pair are supported actual maps (Sections 44 and 15 and Lemma 15.16)

Theorem 44.3 (the charts), Section 44 (the inclusions of `N`, `N'` and the
change of realization are arrows of the natural category), Section 15, Lemma 15.16.

The chart algebras of the support pair (`ShoreMatrices.chartAlgebraL`, `chartAlgebraR`) are read on the wire `W` and
its genuine dual through the unitary comparisons `W Wᵛ ≅ F(V ⊗ Vᵛ)` and `Wᵛ W ≅ F(Vᵛ ⊗ V)`; their projections and
changes of realization are the openings of natural members: `Δ Δ^*` for the coordinate copy `Δ` of `A_L` into the two
orders of `V ⊗ Vᵛ`, and the same for the charts `(U ⊗ Ū) Δ`, `(Ū ⊗ U) Δ` of `A_R` through the sources. The members are
the coordinate copies of `A_L` and `A_R` into the two orders (`leftCopyOutSwap_mem`, `rightCopyOut_mem`,
`rightCopyOutSwap_mem`), the conjugate source `Ū : V_(R,1) → Vᵛ` (`mirrorSourceBar_mem`) and the charts of `A_R`
(`chartW_mem`, `chartD_mem`). The opened conjugate chart and the opened fine incidence of the mirror shore are actual
over every class with the base memberships (`JointBase.rangeActual_conjChartOpen`, `JointBase.rangeActual_mirrorJ`),
the joint class among them.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open OddSupportPair.ShoreMatrices (srcU srcU_kron_eq srcUbar_kron_eq)
open scoped Kronecker

section Transport

universe u v

variable {Cc : Type u} [Category.{v} Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc]
  [MonoidalPreadditive Cc] [MonoidalLinear ℂ Cc] {d : MonoidalDagger Cc} {L₀ : Type} {read₀ : L₀ → Cc}
  {act₀ : ActualClass (ReadWords.dagger read₀ d)}
  {Lx : Type} {B : Lx → Cc} {β : Lx → Word L₀} {j : ∀ a, B a ⟶ Words.real read₀ (β a)}
  {hj : ∀ a, j a ≫ d.adjoint (j a) = 𝟙 _}
  {hp : ∀ a, (InducedCategory.homMk (d.adjoint (j a) ≫ j a) : @Quiver.Hom (ReadWords.Words read₀) _ (β a) (β a)) ∈
    act₀.actual}

/-- **The transport of a supported actual map is actual**: the converse of `mem_rangeLetterAct_of_transport`. -/
theorem transport_mem_of_rangeLetterAct {u v : Word Lx} {f : @Quiver.Hom (ReadWords.Words B) _ u v}
    (h : f ∈ (ReadWords.rangeLetterAct act₀ B β j hj hp).actual) :
    baseHom (d.adjoint (ReadWords.liftJ B β j u) ≫ f.hom ≫ ReadWords.liftJ B β j v) ∈ act₀.actual := by
  obtain ⟨g, hg, ef⟩ := h
  have e : baseHom (d.adjoint (ReadWords.liftJ B β j u) ≫ f.hom ≫ ReadWords.liftJ B β j v) =
      InducedCategory.homMk (d.adjoint (ReadWords.liftJ B β j u) ≫ ReadWords.liftJ B β j u) ≫ g ≫
        InducedCategory.homMk (d.adjoint (ReadWords.liftJ B β j v) ≫ ReadWords.liftJ B β j v) := by
    ext
    change d.adjoint (ReadWords.liftJ B β j u) ≫ f.hom ≫ ReadWords.liftJ B β j v =
      (d.adjoint (ReadWords.liftJ B β j u) ≫ ReadWords.liftJ B β j u) ≫ g.hom ≫
        (d.adjoint (ReadWords.liftJ B β j v) ≫ ReadWords.liftJ B β j v)
    rw [ef]
    simp only [Category.assoc]
  rw [e]
  exact act₀.comp_mem (ReadWords.liftJ_proj act₀ hp u) (act₀.comp_mem hg (ReadWords.liftJ_proj act₀ hp v))

/-- **The seed gauge of a shore is a supported actual map** whenever the shore is actual in a word category of range
letters over a class (Lemma 15.16): the gauge is actual there (`EndAlgebra.FrobeniusProbe.gauge_actual`) and transports
to the ranges of its letters. -/
theorem rangeActual_gauge_of {act' : ActualClass d} {τ : Type} {Sh : ReadWords.Shores act' τ}
    (rl : ∀ a, ReadWords.RangeLetterData act₀ (Sh.read a)) (s : τ) (ha : Sh.ShoreActual s (Sh.rangeAct act₀ rl)) :
    RangeActual act₀ (rl (.D s)) (rl (.P s)) (Sh.sh s).S.G.gauge :=
  transport_mem_of_rangeLetterAct (EndAlgebra.FrobeniusProbe.gauge_actual (Sh.rangeAct act₀ rl) ha.c ha.ev ha.ι ha.v)

end Transport

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

section Members

variable (D period)

/-- The right base current of grade `period` is that of grade zero. -/
theorem baseCurrent_right_period : baseCurrent D period true period = baseCurrent D period true 0 := by
  have hdvd := localPalette_rightOrder_dvd D period
  simp only [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge, Nat.cast_zero, neg_zero]
  rw [(ZMod.natCast_eq_zero_iff period _).mpr hdvd, neg_zero]

/-- **The coordinate copy of `A_L` into `Vᵛ ⊗ V`** is a member at the pin charts (Theorem 15.11). -/
theorem leftCopyOutSwap_mem (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    coordinateCopy (C := Fin q) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (leftWord D period 0)) (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (currents (leftWord D period 0))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (wordPinChart (leftWord D period 0))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1))) := by
  have hpos : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  have h0 := local_adjoint C conj keep (leftCopy_mem D period C positive (period - 1) 1 period
    (Nat.sub_add_cancel hpos))
  rw [Matrix.conjTranspose_conjTranspose] at h0
  have h1 : coordinateCopy (C := Fin q) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (leftWord D period 0))
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (currents (leftWord D period period))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (wordPinChart (leftWord D period 0))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1))) :=
    h0
  refine currentCodeMapBank_retarget _ h1 (fun j => ?_) (fun j => ?_)
  · change ((baseCurrent D period false 0) - (baseCurrent D period false period)).1 = 0
    rw [baseCurrent_left_period, sub_self]
    rfl
  · rw [sub_self]
    generalize (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1))) j = b
    cases b <;> rfl

/-- **The coordinate copy of `A_R` into `V_(R,-1) ⊗ V_(R,1)`** is a member at the pin charts (Theorem 15.11). -/
theorem rightCopyOut_mem (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    coordinateCopy (C := Fin q) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightWord D period 0))
      (Fin.append (shores (rightWord D period 1)) (shores (rightWord D period (period - 1))))
      (currents (rightWord D period 0))
      (Fin.append (currents (rightWord D period 1)) (currents (rightWord D period (period - 1))))
      (wordPinChart (rightWord D period 0))
      (orderedProductChart (wordPinChart (rightWord D period 1)) (wordPinChart (rightWord D period (period - 1)))) := by
  have hpos : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  have h0 := local_adjoint C conj keep (rightCopy_mem D period C positive 1 (period - 1) period
    (Nat.add_sub_cancel' hpos))
  rw [Matrix.conjTranspose_conjTranspose] at h0
  have h1 : coordinateCopy (C := Fin q) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightWord D period 0))
      (Fin.append (shores (rightWord D period 1)) (shores (rightWord D period (period - 1))))
      (currents (rightWord D period period))
      (Fin.append (currents (rightWord D period 1)) (currents (rightWord D period (period - 1))))
      (wordPinChart (rightWord D period 0))
      (orderedProductChart (wordPinChart (rightWord D period 1)) (wordPinChart (rightWord D period (period - 1)))) :=
    h0
  refine currentCodeMapBank_retarget _ h1 (fun j => ?_) (fun j => ?_)
  · change ((baseCurrent D period true 0) - (baseCurrent D period true period)).2 = 0
    rw [baseCurrent_right_period, sub_self]
    rfl
  · rw [sub_self]
    generalize (Fin.append (shores (rightWord D period 1)) (shores (rightWord D period (period - 1)))) j = b
    cases b <;> rfl

/-- **The coordinate copy of `A_R` into `V_(R,1) ⊗ V_(R,-1)`** is a member at the pin charts (Theorem 15.11). -/
theorem rightCopyOutSwap_mem (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    coordinateCopy (C := Fin q) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightWord D period 0))
      (Fin.append (shores (rightWord D period (period - 1))) (shores (rightWord D period 1)))
      (currents (rightWord D period 0))
      (Fin.append (currents (rightWord D period (period - 1))) (currents (rightWord D period 1)))
      (wordPinChart (rightWord D period 0))
      (orderedProductChart (wordPinChart (rightWord D period (period - 1))) (wordPinChart (rightWord D period 1))) := by
  have hpos : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  have h0 := local_adjoint C conj keep (rightCopy_mem D period C positive (period - 1) 1 period
    (Nat.sub_add_cancel hpos))
  rw [Matrix.conjTranspose_conjTranspose] at h0
  have h1 : coordinateCopy (C := Fin q) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightWord D period 0))
      (Fin.append (shores (rightWord D period (period - 1))) (shores (rightWord D period 1)))
      (currents (rightWord D period period))
      (Fin.append (currents (rightWord D period (period - 1))) (currents (rightWord D period 1)))
      (wordPinChart (rightWord D period 0))
      (orderedProductChart (wordPinChart (rightWord D period (period - 1))) (wordPinChart (rightWord D period 1))) :=
    h0
  refine currentCodeMapBank_retarget _ h1 (fun j => ?_) (fun j => ?_)
  · change ((baseCurrent D period true 0) - (baseCurrent D period true period)).2 = 0
    rw [baseCurrent_right_period, sub_self]
    rfl
  · rw [sub_self]
    generalize (Fin.append (shores (rightWord D period (period - 1))) (shores (rightWord D period 1))) j = b
    cases b <;> rfl

/-- **The conjugate source `Ū : V_(R,1) → Vᵛ`** is a member at the pin charts: the conjugate of the source. -/
theorem mirrorSourceBar_mem (C : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    (core D.presentation).map (starRingEnd ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightWord D period (period - 1))) (shores (leftWord D period (period - 1)))
      (currents (rightWord D period (period - 1))) (currents (leftWord D period (period - 1)))
      (wordPinChart (rightWord D period (period - 1))) (wordPinChart (leftWord D period (period - 1))) := by
  have h := local_conjugate C conj keep (mirrorSource_mem D period)
  rw [wordPinChart_letter_real, wordPinChart_letter_real] at h
  have h1 : (core D.presentation).map (starRingEnd ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightWord D period (period - 1))) (shores (leftWord D period (period - 1)))
      (-(currents (rightWord D period 1))) (-(currents (leftWord D period 1)))
      (wordPinChart (rightWord D period (period - 1))) (wordPinChart (leftWord D period (period - 1))) := h
  refine currentCodeMapBank_retarget _ h1 (fun j => ?_) (fun j => ?_)
  · change ((baseCurrent D period true (period - 1)) - -(baseCurrent D period true 1)).2 = 0
    rw [baseCurrent_right_pred_neg, sub_self]
    rfl
  · change (-(baseCurrent D period false 1) - (baseCurrent D period false (period - 1))).1 = 0
    rw [baseCurrent_left_pred_neg, sub_self]
    rfl

end Members

section Charts

variable (D period) (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include positive in
/-- The complex image of `q⁻¹` is `q⁻¹`. -/
theorem qInv_read : D.presentation.field.complexEmbedding ((q : D.presentation.field.K)⁻¹) = ((q : ℂ))⁻¹ := by
  rw [map_inv₀, map_natCast]

include positive in
/-- The inverse of `q` in the field is nonzero. -/
theorem qInv_ne : ((q : D.presentation.field.K))⁻¹ ≠ 0 := inv_ne_zero (natCast_ne_zero_field positive)

include C positive conj keep in
/-- **The chart `(U ⊗ Ū) Δ : A_R → V ⊗ Vᵛ`** of `N' = F(A_R)` (Theorem 44.3) is a member at the pin charts. -/
theorem chartW_mem :
    (srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightWord D period 0)) (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (currents (rightWord D period 0))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (wordPinChart (rightWord D period 0))
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1)))) := by
  have hp := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel (mirrorSource_mem D period)
    (mirrorSourceBar_mem D period C conj keep)
  have iso := orderedProductChart_isometry (wordPinChart (rightWord D period 1))
    (wordPinChart (rightWord D period (period - 1))) (wordPinChart_iso _) (wordPinChart_iso _)
  have hs := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert iso)
    (rightCopyOut_mem D period C positive conj keep) hp
  have h3 := currentCodeMapBank_read_smul (qInv_ne D positive) hs
  rw [qInv_read D positive] at h3
  rw [srcU_kron_eq, Matrix.smul_mul]
  exact h3

include C positive conj keep in
/-- **The chart `(Ū ⊗ U) Δ : A_R → Vᵛ ⊗ V`** of `N' = F(A_R)` (Theorem 44.3) is a member at the pin charts. -/
theorem chartD_mem :
    ((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightWord D period 0)) (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (currents (rightWord D period 0))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (wordPinChart (rightWord D period 0))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1))) := by
  have hp := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel
    (mirrorSourceBar_mem D period C conj keep) (mirrorSource_mem D period)
  have iso := orderedProductChart_isometry (wordPinChart (rightWord D period (period - 1)))
    (wordPinChart (rightWord D period 1)) (wordPinChart_iso _) (wordPinChart_iso _)
  have hs := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert iso)
    (rightCopyOutSwap_mem D period C positive conj keep) hp
  have h3 := currentCodeMapBank_read_smul (qInv_ne D positive) hs
  rw [qInv_read D positive] at h3
  rw [srcUbar_kron_eq, Matrix.smul_mul]
  exact h3

include C positive conj keep in
/-- **The projection `Δ Δ^*` of `V ⊗ Vᵛ` onto the image of `A_L`** is a member at the pin charts. -/
theorem copyProjL_mem :
    coordinateCopy (C := Fin q) * (coordinateCopy (C := Fin q))ᴴ ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1))))
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1)))) :=
  (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert wordPinChart_iso (leftWord D period 0))
    (local_adjoint C conj keep (leftCopyOut_mem D period C positive conj keep))
    (leftCopyOut_mem D period C positive conj keep)

include C positive conj keep in
/-- **The projection `Δ Δ^*` of `Vᵛ ⊗ V` onto the image of `A_L`** is a member at the pin charts. -/
theorem copyProjR_mem :
    coordinateCopy (C := Fin q) * (coordinateCopy (C := Fin q))ᴴ ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1)))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1))) :=
  (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert wordPinChart_iso (leftWord D period 0))
    (local_adjoint C conj keep (leftCopyOutSwap_mem D period C positive conj keep))
    (leftCopyOutSwap_mem D period C positive conj keep)

include C positive conj keep in
/-- **The change `Δ Δ^*` of the image of `A_L` from `V ⊗ Vᵛ` to `Vᵛ ⊗ V`** is a member at the pin charts. -/
theorem copyChgL_mem :
    coordinateCopy (C := Fin q) * (coordinateCopy (C := Fin q))ᴴ ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1))))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1))) :=
  (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert wordPinChart_iso (leftWord D period 0))
    (local_adjoint C conj keep (leftCopyOut_mem D period C positive conj keep))
    (leftCopyOutSwap_mem D period C positive conj keep)

include C positive conj keep in
/-- **The projection of `V ⊗ Vᵛ` onto the image of `A_R`** through the chart `(U ⊗ Ū) Δ` is a member at the pin
charts. -/
theorem chartProjW_mem :
    ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)) *
        ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q))ᴴ ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1))))
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1)))) :=
  (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert wordPinChart_iso (rightWord D period 0))
    (local_adjoint C conj keep (chartW_mem D period C positive conj keep))
    (chartW_mem D period C positive conj keep)

include C positive conj keep in
/-- **The projection of `Vᵛ ⊗ V` onto the image of `A_R`** through the chart `(Ū ⊗ U) Δ` is a member at the pin
charts. -/
theorem chartProjD_mem :
    (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q)) *
        (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q))ᴴ ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1)))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1))) :=
  (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert wordPinChart_iso (rightWord D period 0))
    (local_adjoint C conj keep (chartD_mem D period C positive conj keep))
    (chartD_mem D period C positive conj keep)

include C positive conj keep in
/-- **The change of the image of `A_R` from `V ⊗ Vᵛ` to `Vᵛ ⊗ V`** is a member at the pin charts. -/
theorem chartChg_mem :
    (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q)) *
        ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q))ᴴ ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1))))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1))) :=
  (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert wordPinChart_iso (rightWord D period 0))
    (local_adjoint C conj keep (chartW_mem D period C positive conj keep))
    (chartD_mem D period C positive conj keep)

end Charts

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section OpenedTensor

variable (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
  {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
  {Pc : S.outer.Carrier Z} {Qc : S.outer.Carrier Z'} (pP : CPass O.res V Pc) (pQ : CPass O.res V Qc)

/-- The adjoint of the inverse carrier tensor isomorphism is the forward map. -/
theorem adj_carrierTensorIso_inv :
    BimCat.adj (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv =
      (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom := by
  rw [show (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv =
    BimCat.adj (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom from rfl,
    BimCat.adj_adj_bim]

/-- **The opening of a tensor carrier as a range**, through the unitary tensor comparison with the tensor of the
openings. -/
abbrev openedTensorRange (rP : ReadWords.RangeLetterData act₀ (carrierData O.res Pc hV hp pP).letter)
    (rQ : ReadWords.RangeLetterData act₀ (carrierData O.res Qc hV hp pQ).letter) :
    ReadWords.RangeLetterData act₀
      (carrierData O.res (Pc.tensor Qc) hV hp (passesCarrier_tensor O.res hV hp _ _ pP pQ)).letter :=
  rangeLetterOfUnitaryInto (rangeTensor act₀ rP rQ)
    (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv
    (by
      change _ ≫ BimCat.adj (carrierTensorIso O.res Pc Qc hV hp pP pQ
        (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv = _
      rw [adj_carrierTensorIso_inv]
      exact Iso.inv_hom_id _)
    (by
      change BimCat.adj (carrierTensorIso O.res Pc Qc hV hp pP pQ
        (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv ≫ _ = _
      rw [adj_carrierTensorIso_inv]
      exact Iso.hom_inv_id _)

variable {O hV hp pP pQ} (rP : ReadWords.RangeLetterData act₀ (carrierData O.res Pc hV hp pP).letter)
  (rQ : ReadWords.RangeLetterData act₀ (carrierData O.res Qc hV hp pQ).letter)

/-- The inverse opened tensor isomorphism is range actual. -/
theorem RangeActual.openedTensor_inv :
    RangeActual act₀ (openedTensorRange O hV hp pP pQ rP rQ) (rangeTensor act₀ rP rQ)
      (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv :=
  RangeActual.rangeι _ _ _ _

/-- The forward opened tensor isomorphism is range actual. -/
theorem RangeActual.openedTensor_hom :
    RangeActual act₀ (rangeTensor act₀ rP rQ) (openedTensorRange O hV hp pP pQ rP rQ)
      (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom := by
  have h := (RangeActual.openedTensor_inv rP rQ).adjoint
  change RangeActual act₀ _ _ (BimCat.adj (carrierTensorIso O.res Pc Qc hV hp pP pQ
    (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv) at h
  rwa [adj_carrierTensorIso_inv] at h

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  {Pc' : S.outer.Carrier Y} {Qc' : S.outer.Carrier Y'} {pP' : CPass O.res V Pc'} {pQ' : CPass O.res V Qc'}
  (rP' : ReadWords.RangeLetterData act₀ (carrierData O.res Pc' hV hp pP').letter)
  (rQ' : ReadWords.RangeLetterData act₀ (carrierData O.res Qc' hV hp pQ').letter)

/-- **A map of opened tensor carriers is range-actual** when its reading through the tensor comparisons is. -/
theorem RangeActual.of_opened_tensor
    {f : (carrierData O.res (Pc.tensor Qc) hV hp (passesCarrier_tensor O.res hV hp _ _ pP pQ)).letter ⟶
      (carrierData O.res (Pc'.tensor Qc') hV hp (passesCarrier_tensor O.res hV hp _ _ pP' pQ')).letter}
    (h : RangeActual act₀ (rangeTensor act₀ rP rQ) (rangeTensor act₀ rP' rQ')
      ((carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom ≫ f ≫
        (carrierTensorIso O.res Pc' Qc' hV hp pP' pQ' (passesCarrier_tensor O.res hV hp _ _ pP' pQ')).inv)) :
    RangeActual act₀ (openedTensorRange O hV hp pP pQ rP rQ) (openedTensorRange O hV hp pP' pQ' rP' rQ') f :=
  ((RangeActual.openedTensor_inv rP rQ).comp (h.comp (RangeActual.openedTensor_hom rP' rQ'))).congr (by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id])

end OpenedTensor

section ChartActual

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {O : OuterOpening S.outer} {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  {hV : CornerData O.res.refAlg V} {hp : V * Vᴴ ∈ O.res.refAlg}
  {pDL : CPass O.res V M.DL} {pAR : CPass O.res V M.AR} {pL1 : CPass O.res V M.L1}
  {pLv : CPass O.res V M.Lv} {pAL : CPass O.res V M.AL} {i : Fin (O.n + 2)} {hi : O.sort i = true}
  {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
  (G : ShoreSideInputs M.leftSide O hV hp i pDL pAR pL1 pLv pAL act₀ hi)

/-- **`W Wᵛ ≅ F(V ⊗ Vᵛ)` is range-actual** for the dual of the wire through `F(Vᵛ)`. -/
theorem rangeActual_endL :
    RangeActual act₀ (rangeTensor act₀ G.rW G.rangeWd) (openedTensorRange O hV hp pL1 pLv G.rW G.rWv)
      (M.endL O hV hp pL1 pLv) :=
  ((RangeActual.whiskerLeft G.rW G.j_wd).comp (RangeActual.openedTensor_hom G.rW G.rWv)).congr rfl

/-- **`Wᵛ W ≅ F(Vᵛ ⊗ V)` is range-actual.** -/
theorem rangeActual_endR :
    RangeActual act₀ (rangeTensor act₀ G.rangeWd G.rW) (openedTensorRange O hV hp pLv pL1 G.rWv G.rW)
      (M.endR O hV hp pL1 pLv) :=
  ((RangeActual.whiskerRight G.j_wd G.rW).comp (RangeActual.openedTensor_hom G.rWv G.rW)).congr rfl

/-- **A projection of `F(V ⊗ Vᵛ)` read on `W Wᵛ` is range-actual** when its reading through the tensor comparison
is. -/
theorem rangeActual_conjL {e : M.objLv O hV hp pL1 pLv ⟶ M.objLv O hV hp pL1 pLv}
    (h : RangeActual act₀ (rangeTensor act₀ G.rW G.rWv) (rangeTensor act₀ G.rW G.rWv)
      ((carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom ≫ e ≫
        (carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).inv)) :
    RangeActual act₀ (rangeTensor act₀ G.rW G.rangeWd) (rangeTensor act₀ G.rW G.rangeWd)
      (BimCat.conjBy (M.endL O hV hp pL1 pLv) e) :=
  (rangeActual_endL M G).comp ((RangeActual.of_opened_tensor G.rW G.rWv G.rW G.rWv h).comp
    (rangeActual_endL M G).adjoint)

/-- **A projection of `F(Vᵛ ⊗ V)` read on `Wᵛ W` is range-actual** when its reading through the tensor comparison
is. -/
theorem rangeActual_conjR {e : M.objvL O hV hp pL1 pLv ⟶ M.objvL O hV hp pL1 pLv}
    (h : RangeActual act₀ (rangeTensor act₀ G.rWv G.rW) (rangeTensor act₀ G.rWv G.rW)
      ((carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).hom ≫ e ≫
        (carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).inv)) :
    RangeActual act₀ (rangeTensor act₀ G.rangeWd G.rW) (rangeTensor act₀ G.rangeWd G.rW)
      (BimCat.conjBy (M.endR O hV hp pL1 pLv) e) :=
  (rangeActual_endR M G).comp ((RangeActual.of_opened_tensor G.rWv G.rW G.rWv G.rW h).comp
    (rangeActual_endR M G).adjoint)

/-- **A change of realization from `F(V ⊗ Vᵛ)` to `F(Vᵛ ⊗ V)` read from `W Wᵛ` to `Wᵛ W` is range-actual** when its
reading through the tensor comparisons is. -/
theorem rangeActual_changeLR {e : M.objLv O hV hp pL1 pLv ⟶ M.objvL O hV hp pL1 pLv}
    (h : RangeActual act₀ (rangeTensor act₀ G.rW G.rWv) (rangeTensor act₀ G.rWv G.rW)
      ((carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom ≫ e ≫
        (carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).inv)) :
    RangeActual act₀ (rangeTensor act₀ G.rW G.rangeWd) (rangeTensor act₀ G.rangeWd G.rW)
      (M.endL O hV hp pL1 pLv ≫ e ≫ BimCat.adj (M.endR O hV hp pL1 pLv)) :=
  (rangeActual_endL M G).comp ((RangeActual.of_opened_tensor G.rW G.rWv G.rWv G.rW h).comp
    (rangeActual_endR M G).adjoint)

end ChartActual

section SideCharts

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {M : pair.ShoreMatrices C finite S.charts} {σ : M.Side}
  {O : OuterOpening S.outer} {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  {hV : CornerData O.res.refAlg V} {hp : V * Vᴴ ∈ O.res.refAlg} {i : Fin (O.n + 2)}
  {pD : CPass O.res V σ.D} {pA : CPass O.res V σ.A} {pW : CPass O.res V σ.W}
  {pWv : CPass O.res V σ.Wv} {pN : CPass O.res V σ.N}
  {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
  {hi : O.sort i = σ.s} (G : ShoreSideInputs σ O hV hp i pD pA pW pWv pN act₀ hi)

/-- **The conjugate of the cut inclusion is range-actual**: `ῑ : Mᵛ → Wᵛ`, the dual of the cut wire into `F(Wᵛ)`
followed by the adjoint of the unitary comparison. -/
theorem ShoreSideInputs.conjCut :
    RangeActual act₀ G.rangeMd G.rangeWd (BimCat.conjHom (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i))) :=
  (G.j_md.comp G.j_wd.adjoint).congr (by
    change (BimCat.conjHom _ ≫ sideDualW σ O hV hp pW pWv) ≫ BimCat.adj (sideDualW σ O hV hp pW pWv) = _
    rw [Category.assoc, dualCarrierHom_iso, Category.comp_id])

/-- **The inclusion `M Mᵛ → W Wᵛ` is range-actual.** -/
theorem ShoreSideInputs.wireIncl :
    RangeActual act₀ (rangeTensor act₀ G.rangeM G.rangeMd) (rangeTensor act₀ G.rW G.rangeWd)
      (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
          (σ.pos_idem O hV i) (σ.pos_star O hV i) ⊗ₘ
        BimCat.conjHom (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
          (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i))) :=
  G.jM.tensor G.conjCut

/-- **The host chart on the corner of the wire is range-actual** (Lemma 15.16): the adjoint of the host map followed by
the inclusion of `M Mᵛ` into `W Wᵛ`. -/
theorem ShoreSideInputs.hostChart :
    RangeActual act₀ G.hostRange (rangeTensor act₀ G.rW G.rangeWd)
      (BimCat.adj (σ.shoreHostMap O hV hp i pD pA pW pWv) ≫
        (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
            (σ.pos_idem O hV i) (σ.pos_star O hV i) ⊗ₘ
          BimCat.conjHom (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
            (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i)))) :=
  G.hostMap.adjoint.comp G.wireIncl

/-- **The tensor comparison of the host is range-actual.** -/
theorem ShoreSideInputs.hostZeta :
    RangeActual act₀ (rangeTensor act₀ G.rD G.rA) G.hostRange (sideHostIso σ O hV hp pD pA).hom :=
  RangeActual.openedTensor_hom G.rD G.rA

end SideCharts

section PairCharts

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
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

/-- `V ⊗ Vᵛ` as a range of the pair. -/
abbrev pairRangeVVd := rangeTensor (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
  finite) (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd)))

/-- `Vᵛ ⊗ V` as a range of the pair. -/
abbrev pairRangeVdV := rangeTensor (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
  finite) (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd))) (rangeBase _ (.letter (Sum.inl ShoreCharged.V)))

/-- **The projection `Δ Δ^*` onto the image of `A_L` in `F(V ⊗ Vᵛ)` is actual**, read through the tensor
comparison. -/
theorem rangeActual_projL :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (pairRangeVVd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      (pairRangeVVd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      ((carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom ≫
        M.projL O hV hp pL1 pLv ≫
        (carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).inv) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := jointAct_wordHom M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots
    (u := .tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)))
    (v := .tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)))
    (M.AL_diagL.adjoint.comp M.AL_diagL) (copyProjL_mem D period C positive conj keep)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.V) (b := Sum.inl ShoreCharged.Vd)
    (c := Sum.inl ShoreCharged.V) (d := Sum.inl ShoreCharged.Vd) (M.AL_diagL.adjoint.comp M.AL_diagL)).symm h

/-- **The projection `Δ Δ^*` onto the image of `A_L` in `F(Vᵛ ⊗ V)` is actual.** -/
theorem rangeActual_projR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (pairRangeVdV M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      (pairRangeVdV M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      ((carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).hom ≫
        M.projR O hV hp pL1 pLv ≫
        (carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).inv) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := jointAct_wordHom M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots
    (u := .tensor (.letter (Sum.inl ShoreCharged.Vd)) (.letter (Sum.inl ShoreCharged.V)))
    (v := .tensor (.letter (Sum.inl ShoreCharged.Vd)) (.letter (Sum.inl ShoreCharged.V)))
    (M.AL_diagR.adjoint.comp M.AL_diagR) (copyProjR_mem D period C positive conj keep)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.Vd) (b := Sum.inl ShoreCharged.V)
    (c := Sum.inl ShoreCharged.Vd) (d := Sum.inl ShoreCharged.V) (M.AL_diagR.adjoint.comp M.AL_diagR)).symm h

/-- **The change of the image of `A_L` from `F(V ⊗ Vᵛ)` to `F(Vᵛ ⊗ V)` is actual.** -/
theorem rangeActual_chgL :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (pairRangeVVd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      (pairRangeVdV M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      ((carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom ≫
        M.chgL O hV hp pL1 pLv ≫
        (carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).inv) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := jointAct_wordHom M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots
    (u := .tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)))
    (v := .tensor (.letter (Sum.inl ShoreCharged.Vd)) (.letter (Sum.inl ShoreCharged.V)))
    (M.AL_diagL.adjoint.comp M.AL_diagR) (copyChgL_mem D period C positive conj keep)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.V) (b := Sum.inl ShoreCharged.Vd)
    (c := Sum.inl ShoreCharged.Vd) (d := Sum.inl ShoreCharged.V) (M.AL_diagL.adjoint.comp M.AL_diagR)).symm h

/-- **The projection onto the image of `A_R` in `F(V ⊗ Vᵛ)` is actual**: the opening of `(U ⊗ Ū) Δ Δ^* (U ⊗ Ū)^*`. -/
theorem rangeActual_projBW :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (pairRangeVVd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      (pairRangeVVd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      ((carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom ≫
        M.projBW O hV hp pL1 pLv (M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom) ≫
        (carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).inv) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := jointAct_wordHom M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots
    (u := .tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)))
    (v := .tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)))
    ((M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom).adjoint.comp
      (M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom)) (chartProjW_mem D period C positive conj keep)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.V) (b := Sum.inl ShoreCharged.Vd)
    (c := Sum.inl ShoreCharged.V) (d := Sum.inl ShoreCharged.Vd)
    ((M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom).adjoint.comp
      (M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom))).symm h

/-- **The projection onto the image of `A_R` in `F(Vᵛ ⊗ V)` is actual**: the opening of `(Ū ⊗ U) Δ Δ^* (Ū ⊗ U)^*`. -/
theorem rangeActual_projBD :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (pairRangeVdV M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      (pairRangeVdV M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      ((carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).hom ≫
        M.projBD O hV hp pL1 pLv (M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom) ≫
        (carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).inv) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := jointAct_wordHom M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots
    (u := .tensor (.letter (Sum.inl ShoreCharged.Vd)) (.letter (Sum.inl ShoreCharged.V)))
    (v := .tensor (.letter (Sum.inl ShoreCharged.Vd)) (.letter (Sum.inl ShoreCharged.V)))
    ((M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom).adjoint.comp
      (M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom)) (chartProjD_mem D period C positive conj keep)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.Vd) (b := Sum.inl ShoreCharged.V)
    (c := Sum.inl ShoreCharged.Vd) (d := Sum.inl ShoreCharged.V)
    ((M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom).adjoint.comp
      (M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom))).symm h

/-- **The change of the image of `A_R` from `F(V ⊗ Vᵛ)` to `F(Vᵛ ⊗ V)` is actual.** -/
theorem rangeActual_chgB :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (pairRangeVVd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      (pairRangeVdV M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
      ((carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom ≫
        M.chgB O hV hp pL1 pLv (M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom)
          (M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom) ≫
        (carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).inv) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := jointAct_wordHom M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots
    (u := .tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)))
    (v := .tensor (.letter (Sum.inl ShoreCharged.Vd)) (.letter (Sum.inl ShoreCharged.V)))
    ((M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom).adjoint.comp
      (M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom)) (chartChg_mem D period C positive conj keep)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.V) (b := Sum.inl ShoreCharged.Vd)
    (c := Sum.inl ShoreCharged.Vd) (d := Sum.inl ShoreCharged.V)
    ((M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom).adjoint.comp
      (M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom))).symm h

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (i : Fin (O.n + 2)) (hi : O.sort i = true)

/-- **The projection of `W Wᵛ` onto the image of `N = F(A_L)` is actual** (Section 44). -/
theorem rangeActual_algLπW :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd)
      (M.algLπW O hV hp pL1 pLv) :=
  rangeActual_conjL M (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi)
    (rangeActual_projL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)

/-- **The projection of `Wᵛ W` onto the image of `N = F(A_L)` is actual.** -/
theorem rangeActual_algLπD :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW)
      (M.algLπD O hV hp pL1 pLv) :=
  rangeActual_conjR M (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi)
    (rangeActual_projR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)

/-- **The change of realization of `N = F(A_L)` is actual** (Section 44). -/
theorem rangeActual_algLθ :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW)
      (M.algLθ O hV hp pL1 pLv) :=
  rangeActual_changeLR M (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi)
    (rangeActual_chgL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)

/-- **The projection of `W Wᵛ` onto the image of `N' = F(A_R)` is actual** (Section 44). -/
theorem rangeActual_algRπW :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd)
      (M.algRπW O hV hp pL1 pLv (M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom)) :=
  rangeActual_conjL M (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi)
    (rangeActual_projBW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)

/-- **The projection of `Wᵛ W` onto the image of `N' = F(A_R)` is actual.** -/
theorem rangeActual_algRπD :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW)
      (M.algRπD O hV hp pL1 pLv (M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom)) :=
  rangeActual_conjR M (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi)
    (rangeActual_projBD M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)

/-- **The change of realization of `N' = F(A_R)` is actual** (Section 44). -/
theorem rangeActual_algRθ :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd)
      (rangeTensor _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd
        (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW)
      (M.algRθ O hV hp pL1 pLv (M.chartW_hom_of M.srcR1_hom M.srcRv_hom M.copyR1Rv_hom)
        (M.chartD_hom_of M.srcR1_hom M.srcRv_hom M.copyRvR1_hom)) :=
  rangeActual_changeLR M (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi)
    (rangeActual_chgB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)

include xfer positive conj keep roots in
/-- **The conjugate chart `G'_L : D_L ⊗ A_R → Vᵛ ⊗ V`** (Lemma 15.16, the realization through `Wᵛ W`) is a member at the
pin charts: the conjugate of the chart `G_L`, whose currents of `V ⊗ Vᵛ` are those of `Vᵛ ⊗ V`. -/
theorem conjChart_mem :
    outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (rightWord0 D period)))
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (Fin.append (currents (leftHostAL M).word) (currents (rightWord0 D period)))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (rightWord0 D period)))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1))) := by
  have h := local_conjugate C conj keep (leftChart_mem M xfer positive roots)
  rw [orderedProductChart_map_star, orderedProductChart_map_star, wordPinChart_letter_real,
    wordPinChart_letter_real, wordPinChart_letter_real] at h
  have hs : (⇑(starRingEnd ℂ) : ℂ → ℂ) = star := funext fun _ => rfl
  have hpin : (wordPinChart (leftHostAL M).word).map star = wordPinChart (leftHostAL M).word :=
    wordPinChart_letter_real _
  rw [hs, starMap_mul, fineIncidence_real, hpin,
    outerChartL_map_star _ _ (fineIncidence_real S.charts.right)] at h
  have h1 : outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (rightWord0 D period)))
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (-Fin.append (currents (leftHostAL M).word) (currents (rightWord0 D period)))
      (fun j => -(Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))) j))
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (rightWord0 D period)))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1))) :=
    h
  have hin : Fin.append (currents (leftHostAL M).word) (currents (rightWord0 D period)) = 0 := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]
      exact congrFun (leftHostAL_currents (M := M)) j
    · rw [Fin.append_right]
      exact congrFun (rightWord0_currents (D := D) (period := period)) j
  refine currentCodeMapBank_retarget _ h1 (fun j => ?_) (fun j => ?_)
  · rw [hin, neg_zero, Pi.zero_apply, sub_zero]
    generalize (Fin.append (shores (leftHostAL M).word) (shores (rightWord0 D period))) j = b
    cases b <;> rfl
  · rcases j with ⟨_ | _ | n, hn⟩
    · change (-(baseCurrent D period false 1) - baseCurrent D period false (period - 1)).1 = 0
      rw [baseCurrent_left_pred_neg, sub_self]
      rfl
    · change (-(baseCurrent D period false (period - 1)) - baseCurrent D period false 1).1 = 0
      rw [baseCurrent_left_pred_neg, neg_neg, sub_self]
      rfl
    · exact absurd hn (by show ¬ (n + 2 < 1 + 1); omega)

section ChartBase

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR
    pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}

/-- **The opened conjugate chart is actual** over every class with the base memberships, read through the tensor
comparisons. -/
theorem JointBase.rangeActual_conjChartOpen
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act)
    (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
      (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))) :
    RangeActual act
      (openedTensorRange O hV hp pDL pAR (rangeBase _ (.letter (Sum.inr false)))
        (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))))
      (openedTensorRange O hV hp pLv pL1 (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd)))
        (rangeBase _ (.letter (Sum.inl ShoreCharged.V))))
      (M.conjChartOpen O hV hp pDL pAR pL1 pLv hGc) := by
  refine RangeActual.of_opened_tensor _ _ _ _ (RangeActual.ofBase_tensor₂ ?_)
  have h := hb.wordHom
    (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inl ShoreCharged.AR)))
    (v := .tensor (.letter (Sum.inl ShoreCharged.Vd)) (.letter (Sum.inl ShoreCharged.V)))
    hGc (conjChart_mem M xfer positive conj keep roots)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr false) (b := Sum.inl ShoreCharged.AR)
    (c := Sum.inl ShoreCharged.Vd) (d := Sum.inl ShoreCharged.V) hGc).symm h

/-- **The opened fine incidence of the mirror shore `F(J_R) : F(D_R) → F(A_R)` is actual** over every class with the
base memberships. -/
theorem JointBase.rangeActual_mirrorJ
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act) :
    RangeActual act (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR)))
      (M.mirrorJ O hV hp pDR pAR) := by
  have e : fineIncidence S.charts.left =
      classIndicator (fun x => (S.charts.left.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) := by
    unfold fineIncidence
    exact fine_eq_classIndicator _
  have h := hb.wordHom (u := .letter (Sum.inr true)) (v := .letter (Sum.inl ShoreCharged.AR)) M.fine_rc
    (by rw [← e]; exact rightFineIncidence_mem M xfer)
  refine RangeActual.ofBase (baseHom_mem_of_eq _ ?_ h)
  show carrierHom O.res hV hp M.fine_rc pDR pAR = 𝟙 _ ≫ carrierHom O.res hV hp M.fine_rc pDR pAR ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

end ChartBase

/-- **The opened conjugate chart is actual**, read through the tensor comparisons. -/
theorem rangeActual_conjChartOpen
    (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
      (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))) :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (openedTensorRange O hV hp pDL pAR (rangeBase _ (.letter (Sum.inr false)))
        (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))))
      (openedTensorRange O hV hp pLv pL1 (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd)))
        (rangeBase _ (.letter (Sum.inl ShoreCharged.V))))
      (M.conjChartOpen O hV hp pDL pAR pL1 pLv hGc) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots).rangeActual_conjChartOpen hGc

/-- **The opened fine incidence of the mirror shore `F(J_R) : F(D_R) → F(A_R)` is actual.** -/
theorem rangeActual_mirrorJ :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR)))
      (M.mirrorJ O hV hp pDR pAR) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots).rangeActual_mirrorJ

section CellOf

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}

section Reads

variable {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}

/-- **The position of a cell is actual** when the positions of its two slots are. -/
theorem cellPos_mem_of {l : Fin (M.outerFamily.slotCount O.sort false)} {j : Fin (M.outerFamily.slotCount O.sort true)}
    (hl : (InducedCategory.homMk (M.leftPosS O hV l) :
      @Quiver.Hom (ReadWords.Words read₀) _ .empty .empty) ∈ act₀.actual)
    (hr : (InducedCategory.homMk (M.rightPosS O hV j) :
      @Quiver.Hom (ReadWords.Words read₀) _ .empty .empty) ∈ act₀.actual) :
    (InducedCategory.homMk (M.leftPosS O hV l ≫ M.rightPosS O hV j) :
      @Quiver.Hom (ReadWords.Words read₀) _ .empty .empty) ∈ act₀.actual := by
  have h := act₀.comp_mem hl hr
  have e : (InducedCategory.homMk (M.leftPosS O hV l) :
      @Quiver.Hom (ReadWords.Words read₀) _ .empty .empty) ≫ (InducedCategory.homMk (M.rightPosS O hV j) :
      @Quiver.Hom (ReadWords.Words read₀) _ .empty .empty) =
      (InducedCategory.homMk (M.leftPosS O hV l ≫ M.rightPosS O hV j) :
      @Quiver.Hom (ReadWords.Words read₀) _ .empty .empty) := by
    ext
    rfl
  exact e ▸ h

/-- **The matching corner of the left shore is actual** (Lemma 15.16): the inverse seed gauge followed by the splitting
of `p calA`, over any inputs of the side whose seed gauge is actual. -/
theorem rangeActual_cornerMapL_of {i : Fin (O.n + 2)} {hi : O.sort i = true}
    (G : ShoreSideInputs M.leftSide O hV hp i pDL pAR pL1 pLv pAL act₀ hi)
    (hg : RangeActual act₀ G.rangeD G.rangeP (M.shorePkgsL O hV hp i pDL pAR pL1 pLv pAL hi).seedData.gauge) :
    RangeActual act₀ G.rangeP G.rD (M.shorePkgsL O hV hp i pDL pAR pL1 pLv pAL hi).cornerMap :=
  (hg.adjoint.comp G.j_d).congr rfl

/-- **The matching corner of the mirror shore is actual** (Lemma 15.16), over any inputs of the side whose seed gauge is
actual. -/
theorem rangeActual_cornerMapR_of {i : Fin (O.n + 2)} {hi : O.sort i = false}
    (G : ShoreSideInputs M.rightSide O hV hp i pDR pAL pR1 pRv pAR act₀ hi)
    (hg : RangeActual act₀ G.rangeD G.rangeP (M.shorePkgsR O hV hp i pDR pAL pR1 pRv pAR hi).seedData.gauge) :
    RangeActual act₀ G.rangeP G.rD (M.shorePkgsR O hV hp i pDR pAL pR1 pRv pAR hi).cornerMap :=
  (hg.adjoint.comp G.j_d).congr rfl

end Reads

/-- **The host chart of the realization through `Wᵛ W` is actual** over every class with the base memberships: the
conjugate chart cut by the position. -/
theorem rangeActual_shoreConjChart_of (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act)
    (i : Fin (O.n + 2)) (hi : O.sort i = true)
    (pos : (InducedCategory.homMk (M.leftSide.posUnit O hV i) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
      (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))) :
    RangeActual act (hb.leftSideInputs hw i hi pos).hostRange
      (rangeTensor _ (hb.leftSideInputs hw i hi pos).rangeWd (hb.leftSideInputs hw i hi pos).rW)
      (M.shoreConjChart O hV hp i pDL pAR pL1 pLv hGc) :=
  ((RangeActual.unitLeft (hb.leftSideInputs hw i hi pos).pos _).comp
    ((hb.rangeActual_conjChartOpen hGc).comp
      (rangeActual_endR M (hb.leftSideInputs hw i hi pos)).adjoint)).congr rfl

/-- **The corner chart at a cell is actual on the realization through `W Wᵛ`** (Lemma 15.16) over every class with
the base memberships, given the positions of the cell and the seed gauges of the two shores there. -/
theorem rangeActual_chiW_of (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act)
    (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
    (posL : (InducedCategory.homMk (M.leftSide.posUnit O hV (M.outerFamily.slotAt O.sort true c.2)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (posR : (InducedCategory.homMk (M.rightSide.posUnit O hV (M.outerFamily.slotAt O.sort false c.1)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (hgL : RangeActual act (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeD (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeP
      (M.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true c.2)).seedData.gauge)
    (hgR : RangeActual act (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeD (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeP
      (M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false c.1)).seedData.gauge)
    (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
      (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))) :
    RangeActual act (rangeTensor _ (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeP (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeP)
      (rangeTensor _ (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rW (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeWd)
      ((M.pairCornerChart O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c).χ false) :=
  (((rangeActual_cornerMapL_of _ hgL).tensor ((rangeActual_cornerMapR_of _ hgR).comp hb.rangeActual_mirrorJ)).comp
    ((hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).hostZeta.comp (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).hostChart)).congr rfl

/-- **The corner chart at a cell is actual on the realization through `Wᵛ W`** over every class with the base
memberships. -/
theorem rangeActual_chiD_of (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act)
    (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
    (posL : (InducedCategory.homMk (M.leftSide.posUnit O hV (M.outerFamily.slotAt O.sort true c.2)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (posR : (InducedCategory.homMk (M.rightSide.posUnit O hV (M.outerFamily.slotAt O.sort false c.1)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (hgL : RangeActual act (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeD (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeP
      (M.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true c.2)).seedData.gauge)
    (hgR : RangeActual act (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeD (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeP
      (M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false c.1)).seedData.gauge)
    (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
      (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))) :
    RangeActual act (rangeTensor _ (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeP (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeP)
      (rangeTensor _ (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeWd (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rW)
      ((M.pairCornerChart O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c).χ true) :=
  (((rangeActual_cornerMapL_of _ hgL).tensor ((rangeActual_cornerMapR_of _ hgR).comp hb.rangeActual_mirrorJ)).comp
    ((hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).hostZeta.comp
      (rangeActual_shoreConjChart_of hw hb (M.outerFamily.slotAt O.sort true c.2)
        (M.outerFamily.sort_slotAt true c.2) posL hGc))).congr rfl


/-- **The map `Ψ` into the product of the probes at a cell is actual on the realization through `W Wᵛ`** (Section 44)
over every class with the base memberships: the cut at the cell followed by the adjoint of the corner chart. -/
theorem rangeActual_psiW_of (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act)
    (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
    (posL : (InducedCategory.homMk (M.leftSide.posUnit O hV (M.outerFamily.slotAt O.sort true c.2)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (posR : (InducedCategory.homMk (M.rightSide.posUnit O hV (M.outerFamily.slotAt O.sort false c.1)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (hgL : RangeActual act (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeD (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeP
      (M.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true c.2)).seedData.gauge)
    (hgR : RangeActual act (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeD (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeP
      (M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false c.1)).seedData.gauge)
    (hpos : (InducedCategory.homMk (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
      (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))) :
    RangeActual act (rangeTensor _ (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rW (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeWd)
      (rangeTensor _ (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeP (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeP)
      ((M.pairPsiData O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c).Ψ false) :=
  ((RangeActual.unitLeft hpos _).comp
    ((RangeActual.unitRight hpos _).comp
      (rangeActual_chiW_of hw hb c posL posR hgL hgR hGc).adjoint)).congr (by rw [← Category.assoc]; rfl)

/-- **The map `Ψ` into the product of the probes at a cell is actual on the realization through `Wᵛ W`** over every
class with the base memberships. -/
theorem rangeActual_psiD_of (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act)
    (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
    (posL : (InducedCategory.homMk (M.leftSide.posUnit O hV (M.outerFamily.slotAt O.sort true c.2)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (posR : (InducedCategory.homMk (M.rightSide.posUnit O hV (M.outerFamily.slotAt O.sort false c.1)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (hgL : RangeActual act (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeD (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeP
      (M.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true c.2)).seedData.gauge)
    (hgR : RangeActual act (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeD (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeP
      (M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false c.1)).seedData.gauge)
    (hpos : (InducedCategory.homMk (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
      (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))) :
    RangeActual act (rangeTensor _ (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeWd (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rW)
      (rangeTensor _ (hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2) posL).rangeP (hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1) posR).rangeP)
      ((M.pairPsiData O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c).Ψ true) :=
  ((RangeActual.unitLeft hpos _).comp
    ((RangeActual.unitRight hpos _).comp
      (rangeActual_chiD_of hw hb c posL posR hgL hgR hGc).adjoint)).congr (by rw [← Category.assoc]; rfl)

end CellOf

section Cell

variable (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))

/-- The inputs of the left shore at the cell `c`: at the right position of its slot. -/
abbrev cellLeft :=
  leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
    (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.sort_slotAt true c.2)

/-- The inputs of the mirror shore at the cell `c`: at the left position of its slot. -/
abbrev cellRight :=
  rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
    (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt false c.1)

/-- The supported actual maps of the words at the cell `c`. -/
abbrev cellAct :=
  ReadWords.r195Act (pairPreM M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (M.outerFamily.slotAt O.sort true c.2)
      (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt true c.2)
      (M.outerFamily.sort_slotAt false c.1))
    (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
    (pairRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.slotAt O.sort false c.1)
      (M.outerFamily.sort_slotAt true c.2) (M.outerFamily.sort_slotAt false c.1))

/-- **The seed gauge of the left shore at the cell is actual** (Lemma 15.16), on the ranges of the descended probe and
the probe. -/
theorem rangeActual_gaugeL :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rangeD
      (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rangeP
      (M.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true c.2)).seedData.gauge :=
  rangeActual_gauge_of (pairRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.slotAt O.sort false c.1)
      (M.outerFamily.sort_slotAt true c.2) (M.outerFamily.sort_slotAt false c.1)) false
    (pairLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw _ _
      (M.outerFamily.sort_slotAt true c.2) (M.outerFamily.sort_slotAt false c.1))

/-- **The seed gauge of the mirror shore at the cell is actual.** -/
theorem rangeActual_gaugeR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (cellRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rangeD
      (cellRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rangeP
      (M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false c.1)).seedData.gauge :=
  rangeActual_gauge_of (pairRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.slotAt O.sort false c.1)
      (M.outerFamily.sort_slotAt true c.2) (M.outerFamily.sort_slotAt false c.1)) true
    (pairRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw _ _
      (M.outerFamily.sort_slotAt true c.2) (M.outerFamily.sort_slotAt false c.1))

variable (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
  (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right)))

/-- The cell position is actual. -/
theorem pairAct_cellPos :
    (InducedCategory.homMk (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual :=
  cellPos_mem_of
    (jointAct_leftPosS M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots c.1)
    (jointAct_rightPosS M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots c.2)

/-- **The map `Ψ` into the product of the probes at the cell is actual on the realization through `W Wᵛ`**
(Section 44): the cut at the cell followed by the adjoint of the corner chart. -/
theorem rangeActual_psiW :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rW
        (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rangeWd)
      (rangeTensor _ (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rangeP
        (cellRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rangeP)
      ((M.pairPsiData O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c).Ψ false) :=
  rangeActual_psiW_of hw (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots) c (jointAct_posUnit M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots _ (M.outerFamily.sort_slotAt true c.2)) (pairAct_posUnitL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots _ (M.outerFamily.sort_slotAt false c.1))
    (rangeActual_gaugeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c) (rangeActual_gaugeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c)
    (pairAct_cellPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots c) hGc

/-- **The map `Ψ` into the product of the probes at the cell is actual on the realization through `Wᵛ W`.** -/
theorem rangeActual_psiD :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rangeWd
        (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rW)
      (rangeTensor _ (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rangeP
        (cellRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c).rangeP)
      ((M.pairPsiData O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c).Ψ true) :=
  rangeActual_psiD_of hw (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots) c (jointAct_posUnit M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots _ (M.outerFamily.sort_slotAt true c.2)) (pairAct_posUnitL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots _ (M.outerFamily.sort_slotAt false c.1))
    (rangeActual_gaugeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c) (rangeActual_gaugeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c)
    (pairAct_cellPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots c) hGc

end Cell

end PairCharts

end SymPlGH.Evaluation.Odd.Record
