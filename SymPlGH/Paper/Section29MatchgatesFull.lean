module

public import SymPlGH.Paper.PrintedFirstPFD2d
public import SymPlGH.Paper.Section28AveragedPumpFirstPower
public import SymPlGH.Paper.Section28AveragedPumpAt
public import SymPlGH.Paper.Section29ThreadedShift

/-!
# Lemma 29.5 and Corollary 29.8, as printed

Lemma 29.5 and Corollary 29.8 with the hypothesis of the print: the problem of the twinned
Hadamard matrix is not `#P`-hard, and `S̄ = I_p ⊗ W_κ ⊗ J_a` is the averaged pump of a pump. The
averaged pump is that of Theorem 28.6 (`averagedPump_isingProduct_firstPower`); the hypothesis on
the quotients for it is derived from its form (Section 28.4, the hypothesis on the quotients); and
the function `T` of Lemma 29.5 is every function with the properties of Theorem 29.2: not zero,
with algebraic values, it and its conjugate mirror image read at the summand from plane gadgets
with four left terminals over the list of the core, its conjugate, `E_col` and `E_bl`, and one of
the two identities of Theorem 29.2.

* `pump_shape_of_notHard`: a pump of a matrix whose problem is not `#P`-hard has an averaged pump:
  its nonzero diagonal entries are equal, and so are the sums of its rows with them.
* `ratioDiagonal_of_averagedPump`: the hypothesis on the quotients for the averaged pump.
* `product_of_drawn`: Lemma 29.5 at one drawn function `T`.
* `averagedPump_threadData`: the hypothesis on the quotients and the paid pump for `S̄`.
* `lemma_29_5_printed_full`: **Lemma 29.5**.
* `corollary_29_8_printed_full`: **Corollary 29.8**.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.PrintedFirstPFD2

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.PumpOne
open SymPlGH.Hardness.Sorted.Cycles SymPlGH.Hardness.Sorted.ThreadClauseProof
open SymPlGH.Hardness.Sorted.ThreadPumpAtom
open PlanarHom PlanarHom.PrescribedDomains PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Paper.ShiftRule (kpow TakenOnce takenOnce_zero takenOnce_ones)
open SymPlGH.Paper.ThreadedShift (CrossShift ParShift)
open Thread (bxor logWeight)
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical Matrix ComplexConjugate

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

variable {l r : ℕ}

/-- **A pump has an averaged pump** when the problem is not `#P`-hard (Section 28.3, with
Theorem 26.1): its nonzero diagonal entries are equal, and its rows with a nonzero diagonal entry
have equal sums. -/
theorem pump_shape_of_notHard (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (notHard : ¬ IsTuringHard (EdgeProblem.sorted F B).member.2)
    {t : Matrix (Fin l) (Fin l) F.K} (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    {N : Matrix (Fin l) (Fin l) ℝ} {c : ℂ} (hc : c ≠ 0) (hN : IsPump N)
    (hread : t.map F.complexEmbedding = c • N.map Complex.ofReal) :
    (∀ x x', 0 < N x x → 0 < N x' x' → N x x = N x' x') ∧
      (∀ x x', 0 < N x x → 0 < N x' x' → ∑ y, N x y = ∑ y, N x' y) := by
  classical
  have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
  let ι := F.complexEmbedding
  obtain ⟨D, κ, hper, hcoup, hleft, hright, -, -, hκ, scaled, gauge⟩ :=
    SymPlGH.Structure.Primary.exists_twinPhaseData P P.period P.period_pos dvd_rfl
  obtain ⟨reduced, zeroFree, had, tors⟩ := liftCore_laws P D hleft hright gauge
  have nonhard := not_hard_original D hκ scaled notHard
  have readAt (a b : Fin l) : ι (t a b) = c * N a b := by
    have := congrFun (congrFun hread a) b
    simpa [Matrix.map_apply, Matrix.smul_apply] using this
  obtain ⟨x0, hx0⟩ := IsPump.exists_diag_pos hN
  have t0 : t x0 x0 ≠ 0 := by
    intro h0
    have := readAt x0 x0
    rw [h0, map_zero] at this
    exact mul_ne_zero hc (by exact_mod_cast hx0.ne') this.symm
  obtain ⟨p, e, G, privateTag, plane, edges, hval⟩ := sortedExact_interaction ht ⟨x0, x0, t0⟩
  let A : Matrix (Fin (l + r)) (Fin (l + r)) F.K := D.nativeBinaryValue G privateTag
  have blockScaled : ∀ i j : Fin (l + r), symmetricBlock B i j = κ * D.nativeTable i j := by
    intro i j
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨u', rfl⟩ := finSumFinEquiv.surjective j
    rw [SymPlGH.Structure.Rectangular.symmetricBlock_finSumFinEquiv]
    exact D.doubleTable_eq_nativeTable κ scaled u u'
  have tA (a b : Fin l) : t a b = κ ^ e * A (Fin.castAdd r a) (Fin.castAdd r b) := by
    rw [hval]
    exact coloredDomainInteraction_scale G privateTag _ _ κ blockScaled _ _ _
  have hκe : κ ^ e ≠ 0 := pow_ne_zero e hκ
  have hικ : ι (κ ^ e) ≠ 0 := (map_ne_zero ι).mpr hκe
  let u : F.K := A (Fin.castAdd r x0) (Fin.castAdd r x0)
  have hu : u ≠ 0 := fun h0 => t0 (by rw [tA, show A _ _ = u from rfl, h0, mul_zero])
  let Ahat : Matrix (Fin (l + r)) (Fin (l + r)) F.K := fun i j => A i j / u
  have readHat (i j : Fin l) :
      ι (Ahat (Fin.castAdd r i) (Fin.castAdd r j)) = ((N i j / N x0 x0 : ℝ) : ℂ) := by
    simp only [Ahat, map_div₀]
    have e1 : ι (A (Fin.castAdd r i) (Fin.castAdd r j)) = ι (t i j) / ι (κ ^ e) := by
      rw [tA, map_mul, mul_div_cancel_left₀ _ hικ]
    have e2 : ι u = ι (t x0 x0) / ι (κ ^ e) := by
      rw [tA, map_mul, mul_div_cancel_left₀ _ hικ]
    rw [e1, e2, readAt, readAt]
    push_cast
    field_simp
  obtain ⟨paidA⟩ :=
    (NativeSchurBinary.actual (D := D) G privateTag (s := 0) (t := 0) plane edges).has_payment
  have paidHat : D.PaidNativeSchurBinary 0 0 Ahat := paidA.divPayment u
  have rowOnto : Function.Surjective P.rowClass := fun a => by
    have : 0 < Fintype.card {x // P.rowClass x = a} := P.row_card a ▸ P.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  let rep : Fin P.order → Fin l := Function.surjInv rowOnto
  have hrep : ∀ a, P.rowClass (rep a) = a := Function.surjInv_eq rowOnto
  have twinN : ∀ x x' y y', P.rowClass x = P.rowClass x' → P.rowClass y = P.rowClass y' →
      N x y = N x' y' := by
    intro x x' y y' hx hy
    have h := sorted_exact_twinConstant P ht x x' y y' hx hy
    simp only [Matrix.of_apply] at h
    change ι (t x y) = ι (t x' y') at h
    rw [readAt, readAt] at h
    exact_mod_cast mul_left_cancel₀ hc h
  let S : Matrix (Fin P.order) (Fin P.order) ℝ := fun a b => N (rep a) (rep b) / N x0 x0
  have readS : ∀ i j, N i j / N x0 x0 = S (P.rowClass i) (P.rowClass j) := fun i j => by
    simp only [S]
    rw [twinN i (rep (P.rowClass i)) j (rep (P.rowClass j)) (hrep _).symm (hrep _).symm]
  have Snn : ∀ a b, 0 ≤ S a b := fun a b => div_nonneg (hN.1 _ _) hx0.le
  clear_value S
  have hNij : ∀ i j, N i j = N x0 x0 * S (P.rowClass i) (P.rowClass j) := fun i j => by
    rw [← readS]; field_simp
  have : Nonempty (crossDomains l r 0) := ⟨leftDomainEquiv l r x0⟩
  have : Nonempty (crossDomains l r 1) :=
    ⟨(D.quotientClass_surjective reduced 1 ⟨0, P.order_pos⟩).choose⟩
  have domRow : ∀ x : crossDomains l r 0, ∃ i : Fin l, x.val = Fin.castAdd r i := fun x =>
    SymPlGH.Structure.Rectangular.exists_row_of_mem_crossDomains x.property
  have projRow : ∀ i : Fin l, D.quotientClass (Fin.castAdd r i) = P.rowClass i := fun i => by
    rw [quotientClass_castAdd, hleft]
  have fib0 : ∀ a, Nat.card {i : crossDomains l r 0 // D.quotientClass i.val = a} = P.rowSize :=
    fun a => ThreadClauseProof.widths_of_lift P D hleft hright 0 a
  obtain ⟨rowsC, diagC, -⟩ := D.paidNeutralClassReturn_positive_readouts_constant reduced zeroFree
    nonhard paidHat (fun x : crossDomains l r 0 => D.quotientClass x.val)
    (D.quotientClass_surjective reduced 0)
    (fun x y h => (D.nativeTwins_iff_quotientClass 0 x y).mp h) P.rowSize P.rowSize_pos fib0 S
    (fun x y => by
      obtain ⟨i, hi⟩ := domRow x
      obtain ⟨j, hj⟩ := domRow y
      rw [hi, hj, readHat, readS, projRow, projRow])
    Snn
  have Spos : ∀ x, 0 < N x x → 0 < S (P.rowClass x) (P.rowClass x) := fun x hx => by
    rw [hNij] at hx
    by_contra h
    push Not at h
    nlinarith [Snn (P.rowClass x) (P.rowClass x)]
  have rowN : ∀ x, ∑ y, N x y = N x0 x0 * P.rowSize * ∑ b, S (P.rowClass x) b := fun x => by
    have e1 : ∑ y, N x y = ∑ y, N x0 x0 * S (P.rowClass x) (P.rowClass y) :=
      Finset.sum_congr rfl fun y _ => by rw [hNij]
    rw [e1, P.sum_rowClass (fun b => N x0 x0 * S (P.rowClass x) b), nsmul_eq_mul, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have rowPos : ∀ a, 0 < S a a → 0 < ∑ j, S a j := fun a h =>
    h.trans_le (Finset.single_le_sum (fun j _ => Snn a j) (Finset.mem_univ a))
  refine ⟨fun x x' hx hx' => ?_, fun x x' hx hx' => ?_⟩
  · rw [hNij x x, hNij x' x', diagC _ _ (Spos x hx) (Spos x' hx')]
  · rw [rowN, rowN, rowsC _ _ (rowPos _ (Spos x hx)) (rowPos _ (Spos x' hx'))]

/-- **The hypothesis on the quotients for the averaged pump** (Section 28.4): if the averaged pump
`(m / tr Y) Φ^∞(Y)` is `cubeR lab ρ`, then `cubeR lab ρ` is diagonal in every ratio basis. -/
theorem ratioDiagonal_of_averagedPump {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : Matrix ι ι ℂ} (hK : K.IsHadamard) (Y : Matrix ι ι ℝ) {k e a : ℕ}
    (lab : ι ≃ Lab k e × Fin a) (ρ : Fin e → ℝ)
    (hform : ((Fintype.card ι : ℂ) / (Y.trace : ℂ)) • piMat hK (Y.map ((↑) : ℝ → ℂ)) =
      cubeR lab ρ) :
    RatioDiagonal (cubeR lab ρ) K := by
  have fixed := ratioDiagonal_of_phi_fixed hK (phi_piMat hK (Y.map ((↑) : ℝ → ℂ)))
  intro c d
  obtain ⟨μ, hμ⟩ := fixed c d
  refine ⟨((Fintype.card ι : ℂ) / (Y.trace : ℂ)) * μ, ?_⟩
  rw [← hform, Matrix.smul_mulVec, hμ, smul_smul]

/-- The diagonal of the weighted cube is one. -/
theorem cubeR_diag {ι : Type} [Fintype ι] [DecidableEq ι] {k e a : ℕ} (lab : ι ≃ Lab k e × Fin a)
    (ρ : Fin e → ℝ) (i : ι) : cubeR lab ρ i i = 1 := by
  simp [cubeR, cubeT, frameTable]

/-- `κ^z = exp(-∑_{z_t = 1} w_t)` with the weights `w_t = -log κ_t`. -/
theorem kpow_eq_exp_weight {e : ℕ} {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    (z : Fin e → Bool) : kpow ρ z = Real.exp (-(weight (logWeight ρ) z)) := by
  simp only [weight, kpow]
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : z i <;> simp [h, logWeight, Real.exp_log (hρ i).1]

/-- Unequal weights give unequal numbers `κ^z`. -/
theorem kpow_ne_of_weight_ne {e : ℕ} {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    {z z' : Fin e → Bool} (h : weight (logWeight ρ) z ≠ weight (logWeight ρ) z') :
    kpow ρ z ≠ kpow ρ z' := by
  intro hk
  rw [kpow_eq_exp_weight hρ, kpow_eq_exp_weight hρ] at hk
  exact h (by linarith [Real.exp_injective hk])

/-- **The identities of Theorem 29.2, interleaved order**, as printed: `T = 0` unless
`κ^δ = κ^δ'` (`δ = t + x`, `δ' = b + x`), and `T = c₀ F_j(x, y)` if `δ = δ'` and `κ^δ` is taken
once. They give the extreme sectors `δ = 0` and `δ = 1`. -/
theorem bxor_false {e : ℕ} (x : Fin e → Bool) : bxor x (fun _ => false) = x := by
  funext i; simp [Thread.bxor]

theorem bxor_true {e : ℕ} (x : Fin e → Bool) : bxor x (fun _ => true) = fun i => !x i := by
  funext i; simp [Thread.bxor]

theorem crossIdentity_of_printed {e : ℕ} {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    {T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → ℂ} {C : ℂ}
    {G : (Fin e → Bool) → (Fin e → Bool) → ℂ}
    (hz : ∀ x t y b, kpow ρ (bxor t x) ≠ kpow ρ (bxor b x) → T x t y b = 0)
    (hs : CrossShift ρ T C G) : Thread.CrossIdentity (logWeight ρ) T C G := by
  refine ⟨fun x t y b hw => hz x t y b (kpow_ne_of_weight_ne hρ hw), fun x y => ?_, fun x y => ?_⟩
  · have := hs _ (takenOnce_zero hρ) x y
    simp only [bxor_false] at this; exact this
  · have := hs _ (takenOnce_ones hρ) x y
    simp only [bxor_true] at this; exact this

/-- **The identities of Theorem 29.2, nested order**, as printed. -/
theorem parIdentity_of_printed {e : ℕ} {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    {T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → ℂ} {C : ℂ}
    {G : (Fin e → Bool) → (Fin e → Bool) → ℂ}
    (hz : ∀ x t t' y, kpow ρ (bxor t x) ≠ kpow ρ (bxor t' y) → T x t t' y = 0)
    (hs : ParShift ρ T C G) : Thread.ParIdentity (logWeight ρ) T C G := by
  refine ⟨fun x t t' y hw => hz x t t' y (kpow_ne_of_weight_ne hρ hw), fun x y => ?_, fun x y => ?_⟩
  · have := hs _ (takenOnce_zero hρ) x y
    simp only [bxor_false] at this; exact this
  · have := hs _ (takenOnce_ones hρ) x y
    simp only [bxor_true] at this; exact this

/-- **Lemma 29.5 at one drawn function**: at the dephased data of a lift of a sorted sheet whose
problem is not `#P`-hard, with the hypothesis on the quotients for `cubeR lab ρ` and a paid
quotient pump reading a positive multiple of it, every nonzero function `T` of four bit vectors
with algebraic values that is, with its conjugate mirror image, read at the block from plane
gadgets over the standard tables, is a product of transformed matchgates over the bits. -/
theorem product_of_drawn (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K) (hκ : κ ≠ 0)
    (hper : D.period = P.period) (hleft : D.leftClass = P.rowClass)
    (hright : D.rightClass = P.colClass)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    (gauge : ∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
      ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b)
    (notHard : ¬ IsTuringHard (EdgeProblem.sorted F B).member.2)
    {k e a : ℕ} (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (he : 0 < e)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1) (halgρ : ∀ i, IsAlgebraic ℚ (ρ i : ℂ))
    (Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    (hfix : RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    (S : D.PaidQuotientPump 0) (i₀ : Fin P.order) (hpos : 0 < S.real_table i₀ i₀)
    (hcube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ)
    (blk : Fin k) {d : ℕ} (cube : Fin d ≃ Cube e) (T : Cycles.Tensor e)
    (hnzT : ∃ x : Fin 4 → Cube e, T (List.ofFn x) ≠ 0)
    (halgT : ∀ x : Fin 4 → Cube e, IsAlgebraic ℚ (T (List.ofFn x)))
    (hdr : AtomDrawn D ![P.rowSize, P.colSize] lab (fun _ => ()) () (stdTables _ Rc) stdCharge
      stdSides cube blk T)
    (hdrm : AtomDrawn D ![P.rowSize, P.colSize] lab (fun _ => ()) () (stdTables _ Rc) stdCharge
      stdSides cube blk (Cycles.mirrorT T)) :
    ∃ tt : Fin e → Bool → Bool → Bool → Bool → ℂ,
      (∀ x t y b : Cube e, T [x, t, y, b] = ∏ i, tt i (x i) (t i) (y i) (b i)) ∧
        ∀ i, IsFourMatchgate (walsh4 (tt i)) := by
  obtain ⟨-, -, had, tors⟩ := liftCore_laws P D hleft hright gauge
  have hK : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard := by
    have e : (Matrix.of fun i j => F.complexEmbedding (D.core i j / ((1 : F.Kˣ) : F.K))) =
        Matrix.of fun i j => F.complexEmbedding (D.core i j) := by
      ext i j; simp
    rw [← e]; exact had
  have htors : ∀ i j, D.core i j ^ D.period = 1 := by
    intro i j; have := tors i j; rw [hper]; simpa using this
  have ha : 0 < a := Fin.pos (lab ⟨0, P.order_pos⟩).2
  have hw0 : (![P.rowSize, P.colSize] : Fin 2 → ℕ) 0 ≠ 0 := P.rowSize_pos.ne'
  have hw1 : (![P.rowSize, P.colSize] : Fin 2 → ℕ) 1 ≠ 0 := P.colSize_pos.ne'
  have hwid := widths_of_lift P D hleft hright
  obtain ⟨F', old, hold, hS, hpal, Dm, hDm⟩ := exists_pumpPalette_field F a ρ T halgT halgρ
  have premise : AtomPremise F' a ρ T :=
    ⟨F, old, l, r, P.order, B, D, κ, ![P.rowSize, P.colSize], k, lab, Rc, _, cube, blk, S, i₀, hρ,
      hK, hfix, htors, hpos, hcube, hold, hκ, scaled, hwid,
      fun s => by fin_cases s; exacts [hw0, hw1], notHard, hdr, hdrm⟩
  have half := half_of_bitEdge F' (pumpPal a ρ T) (bitEdge_mem_pumpPal a ρ T) ha.ne' hρ Dm hDm
  obtain ⟨m, grp, frame, -, hframe⟩ :=
    exists_frame_frameZero F' (pumpPal a ρ T) half (threadChartHyp F' a ρ T hS hpal half premise)
  exact fourProduct_of_class (PlaneClass.ofFrame F' (pumpPal a ρ T) hS hpal frame hframe) he
    (thread_cycles_hyp F' a ρ T hS hpal he premise m grp frame hframe)
    (GenMem.atom (threaded_mem_pumpPal a ρ T)) hnzT

/-- The data of the averaged pump of a pump at the dephased data (Theorem 28.6), with the
hypothesis on the quotients and the paid quotient pump at the form `cubeR lab ρ`. -/
theorem averagedPump_threadData (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order) (Y : Matrix (Fin P.order) (Fin P.order) ℝ)
    (hH : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard)
    (hS : ∃ S : D.PaidQuotientPump 0, S.real_table.map ((↑) : ℝ → ℂ) =
      (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
       ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) • piMat hH (Y.map ((↑) : ℝ → ℂ))))
    {k e a : ℕ} (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1)
    (hAP : (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
      ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) • piMat hH (Y.map ((↑) : ℝ → ℂ))) =
        cubeR lab ρ) :
    RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)) ∧
      Nonempty (RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j))) ∧
      ∃ (S : D.PaidQuotientPump 0) (i₀ : Fin P.order), 0 < S.real_table i₀ i₀ ∧
        S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ := by
  have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
  have hfix := ratioDiagonal_of_averagedPump hH Y lab ρ hAP
  obtain ⟨S, hS⟩ := hS
  rw [hAP] at hS
  let i₀ : Fin P.order := ⟨0, P.order_pos⟩
  have h1 : S.real_table i₀ i₀ = 1 := by
    have := congrFun (congrFun hS i₀) i₀
    rw [Matrix.map_apply, cubeR_diag] at this
    exact_mod_cast this
  refine ⟨hfix, exists_ratioCube hH hρ hfix, S, i₀, by rw [h1]; exact one_pos, ?_⟩
  rw [h1, hS]
  simp

/-- **Lemma 29.5 (threaded values: products of transformed matchgates)**, as printed. Suppose that
the problem of the bipartite twinned Hadamard matrix `B` (with a periodic lift `P`) is not
`#P`-hard, and let `t₀ = c • N` be a pump of it. The lift has a choice `D` (phases, core and
scaling `κ` with `B(x, y) = κ θ_x H(a_x, b_y) θ_y`, the core gauged to that of the lift by roots of
unity), and the statement holds at every such choice, the choice being fixed but arbitrary
(Section 6). Its averaged pump is that of Theorem 28.6: at the choice `D`, with the normalized
class-level reading `Y` of the pump, the averaged pump `S̄ = (m / tr Y) Φ^∞(Y)` has the form `I_p ⊗ W_κ ⊗ J_a` for some labelling. Let
`S̄ = cubeR lab ρ = I_p ⊗ W_κ ⊗ J_a` (with `e ≥ 1` and algebraic `κ_t = ρ_t ∈ (0,1)`). Then the
hypothesis on the quotients holds for it, and for every two-terminal value `F` (an exact table
`t` read on the classes as `G`), every summand `j = blk` with `F_j ≠ 0`, and every `T` as in
Theorem 29.2 at these data (a nonzero function of four bit vectors with algebraic values, which
with its conjugate mirror image is read at `j` from plane gadgets with four left terminals over
the list of the core, its conjugate, `E_col` and `E_bl`, a number `c₀ > 0`, and, in the
interleaved order `(x, t, y, b)` or in the nested order `(x, t, t', y)`: `T = 0` unless
`κ^δ = κ^δ'`, and `T = c₀ F_j(x, y)` when `δ = δ'` and `κ^δ` is taken once), there are functions
`T_1, …, T_e` of four bits, each a transformed matchgate, with
`T(x₁, x₂, x₃, x₄) = ∏_i T_i(x_{1,i}, x_{2,i}, x_{3,i}, x_{4,i})`. -/
theorem lemma_29_5_printed_full :
    ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (P : PeriodicLift fun x y => F.complexEmbedding (B x y)),
      ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
      ∀ {t₀ : Matrix (Fin l) (Fin l) F.K}, t₀ ∈ sortedExactTables (Matrix.of B) P.period →
      ∀ {N : Matrix (Fin l) (Fin l) ℝ} {c : ℂ}, c ≠ 0 → IsPump N →
        t₀.map F.complexEmbedding = c • N.map Complex.ofReal →
      (∃ (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K), κ ≠ 0 ∧
        D.period = P.period ∧ D.couponExponent = P.period ∧
        D.leftClass = P.rowClass ∧ D.rightClass = P.colClass ∧
        (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
          D.rightPhase y)) ∧
        ∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
          ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) ∧
      ∀ (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K), κ ≠ 0 →
        D.period = P.period → D.leftClass = P.rowClass → D.rightClass = P.colClass →
        (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
          D.rightPhase y)) →
        (∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
          ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) →
        ∃ (Y : Matrix (Fin P.order) (Fin P.order) ℝ) (c₀ : ℂ), c₀ ≠ 0 ∧
          (∀ x y, F.complexEmbedding (t₀ x y) = c₀ * (Y (P.rowClass x) (P.rowClass y) : ℂ)) ∧
          NormalizedPump Y ∧
          ∃ hH : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard,
            (∃ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ),
              1 ≤ e ∧ (∀ i, 0 < ρ i ∧ ρ i < 1) ∧ (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) ∧
              (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
               ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) •
                piMat hH (Y.map ((↑) : ℝ → ℂ))) = cubeR lab ρ) ∧
            ∀ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ), 0 < e →
              (∀ i, 0 < ρ i ∧ ρ i < 1) → (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) →
              (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
               ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) •
                piMat hH (Y.map ((↑) : ℝ → ℂ))) = cubeR lab ρ →
              Nonempty (RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j))) ∧
              ∀ (Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
                (blk : Fin k), ∀ t ∈ sortedExactTables (Matrix.of B) P.period,
                ∀ G : Fin P.order × Fin P.order → ℂ,
                (∀ x y, F.complexEmbedding (t x y) = G (P.rowClass x, P.rowClass y)) →
                blockComp lab blk G ≠ 0 →
                ∀ {d : ℕ} (cube : Fin d ≃ Cube e) (T : Cycles.Tensor e) (c₀ : ℝ), 0 < c₀ →
                  (∃ x : Fin 4 → Cube e, T (List.ofFn x) ≠ 0) →
                  (∀ x : Fin 4 → Cube e, IsAlgebraic ℚ (T (List.ofFn x))) →
                  AtomDrawn D ![P.rowSize, P.colSize] lab (fun _ => ()) () (stdTables _ Rc)
                    stdCharge stdSides cube blk T →
                  AtomDrawn D ![P.rowSize, P.colSize] lab (fun _ => ()) () (stdTables _ Rc)
                    stdCharge stdSides cube blk (Cycles.mirrorT T) →
                  (((∀ x t y b, kpow ρ (bxor t x) ≠ kpow ρ (bxor b x) → T [x, t, y, b] = 0) ∧
                      CrossShift ρ (fun x t y b => T [x, t, y, b]) (c₀ : ℂ)
                        (fun x y => blockComp lab blk G (x, y))) ∨
                    ((∀ x t t' y, kpow ρ (bxor t x) ≠ kpow ρ (bxor t' y) → T [x, t, t', y] = 0) ∧
                      ParShift ρ (fun x t t' y => T [x, t, t', y]) (c₀ : ℂ)
                        (fun x y => blockComp lab blk G (x, y)))) →
                  ∃ tt : Fin e → Bool → Bool → Bool → Bool → ℂ,
                    (∀ x t y b : Cube e, T [x, t, y, b] = ∏ i, tt i (x i) (t i) (y i) (b i)) ∧
                      ∀ i, IsFourMatchgate (walsh4 (tt i)) := by
  intro l r F B P notHard t₀ ht₀ N c hc hN hread
  obtain ⟨equalDiagonal, equalRows⟩ := pump_shape_of_notHard F B P notHard ht₀ hc hN hread
  refine ⟨?_, fun D κ hκ h1 h3 h4 h5 h6 => ?_⟩
  · obtain ⟨D, κ, h1, h2, h3, h4, -, -, hκ, h5, h6⟩ :=
      SymPlGH.Structure.Primary.exists_twinPhaseData P P.period P.period_pos dvd_rfl
    exact ⟨D, κ, hκ, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨Y, c₀', hc₀', h7, hY, hH, hS, form⟩ :=
    SymPlGH.Paper.Averaging.averagedPump_isingProduct_firstPower_at F B P ht₀ hc hN hread
      equalDiagonal equalRows D κ hκ h3 h4 h5 h6
  refine ⟨Y, c₀', hc₀', h7, hY, hH, form notHard, ?_⟩
  intro k e a lab ρ he hρ halg hAP
  obtain ⟨hfix, hRc, S, i₀, hpos, hcube⟩ :=
    averagedPump_threadData F B P D Y hH hS lab ρ hρ hAP
  refine ⟨hRc, fun Rc blk t ht G hG hnz d cube T c₀ hc₀ hnzT halgT hdr hdrm _ => ?_⟩
  exact product_of_drawn F B P D κ hκ h1 h3 h4 h5 h6 notHard lab ρ he hρ halg Rc hfix S i₀ hpos
    hcube blk cube T hnzT halgT hdr hdrm

/-- **Lemma 29.5 (threaded values: products of transformed matchgates).** The printed statement: `lemma_29_5_printed_full`. -/
alias lemma_29_5_printed := lemma_29_5_printed_full

/-- **Corollary 29.8 (finitely many lines)**, as printed. Suppose that the problem of the
bipartite twinned Hadamard matrix `B` is not `#P`-hard, and let `t₀ = c • N` be a pump of it,
with the averaged pump of Theorem 28.6 at the dephased data `D` (as in `lemma_29_5_printed_full`).
Let `S̄ = cubeR lab ρ = I_p ⊗ W_κ ⊗ J_a` be the averaged pump. Then for every two-terminal value
`F` (an exact table `t` read on the classes as `G`) and every summand `j = blk` there are a number
`c` and bit vectors `β, β', σ` with `F_j(s₁, s₂) = c χ_β(s₁) χ_β'(s₂)` for all `s₁, s₂`, or
`F_j(s₁, s₂) = c χ_β(s₁) [s₂ = s₁ + σ]` for all `s₁, s₂`. -/
theorem corollary_29_8_printed_full :
    ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (P : PeriodicLift fun x y => F.complexEmbedding (B x y)),
      ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
      ∀ {t₀ : Matrix (Fin l) (Fin l) F.K}, t₀ ∈ sortedExactTables (Matrix.of B) P.period →
      ∀ {N : Matrix (Fin l) (Fin l) ℝ} {c : ℂ}, c ≠ 0 → IsPump N →
        t₀.map F.complexEmbedding = c • N.map Complex.ofReal →
      ∃ (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K), κ ≠ 0 ∧
        D.period = P.period ∧ D.couponExponent = P.period ∧
        D.leftClass = P.rowClass ∧ D.rightClass = P.colClass ∧
        (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
          D.rightPhase y)) ∧
        (∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
          ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) ∧
        ∃ (Y : Matrix (Fin P.order) (Fin P.order) ℝ) (c₀ : ℂ), c₀ ≠ 0 ∧
          (∀ x y, F.complexEmbedding (t₀ x y) = c₀ * (Y (P.rowClass x) (P.rowClass y) : ℂ)) ∧
          NormalizedPump Y ∧
          ∃ hH : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard,
            (∃ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ),
              1 ≤ e ∧ (∀ i, 0 < ρ i ∧ ρ i < 1) ∧ (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) ∧
              (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
               ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) •
                piMat hH (Y.map ((↑) : ℝ → ℂ))) = cubeR lab ρ) ∧
            ∀ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ), 0 < e →
              (∀ i, 0 < ρ i ∧ ρ i < 1) → (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) →
              (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
               ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) •
                piMat hH (Y.map ((↑) : ℝ → ℂ))) = cubeR lab ρ →
              ∀ (blk : Fin k), ∀ t ∈ sortedExactTables (Matrix.of B) P.period,
                ∀ G : Fin P.order × Fin P.order → ℂ,
                (∀ x y, F.complexEmbedding (t x y) = G (P.rowClass x, P.rowClass y)) →
                (∃ (c : ℂ) (β β' : Fin e → Bool), ∀ x y,
                    blockComp lab blk G (x, y) = c * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∨
                  ∃ (c : ℂ) (β σ : Fin e → Bool), ∀ x y,
                    blockComp lab blk G (x, y) =
                      c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (σ i) then 1 else 0)) := by
  intro l r F B P notHard t₀ ht₀ N c hc hN hread
  obtain ⟨equalDiagonal, equalRows⟩ := pump_shape_of_notHard F B P notHard ht₀ hc hN hread
  obtain ⟨D, κ, hκ, h1, h2, h3, h4, h5, h6, Y, c₀', hc₀', h7, hY, hH, hS, form⟩ :=
    SymPlGH.Paper.Averaging.averagedPump_isingProduct_firstPower F B P ht₀ hc hN hread
      equalDiagonal equalRows
  refine ⟨D, κ, hκ, h1, h2, h3, h4, h5, h6, Y, c₀', hc₀', h7, hY, hH, form notHard, ?_⟩
  intro k e a lab ρ he hρ halg hAP blk t ht G hG
  obtain ⟨hfix, ⟨Rc⟩, S, i₀, hpos, hcube⟩ :=
    averagedPump_threadData F B P D Y hH hS lab ρ hρ hAP
  exact corollary_29_8_printed_core F B P D κ hκ h1 h2 h3 h4 h5 h6 notHard k e a lab ρ blk he hρ halg Rc
    hfix S i₀ hpos hcube t ht G hG

/-- **Corollary 29.8 (finitely many lines).** The printed statement: `corollary_29_8_printed_full`. -/
alias corollary_29_8_printed := corollary_29_8_printed_full

end SymPlGH.Paper.PrintedFirstPFD2
