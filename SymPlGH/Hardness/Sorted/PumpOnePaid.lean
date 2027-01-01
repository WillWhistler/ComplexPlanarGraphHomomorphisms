module

public import SymPlGH.Hardness.Sorted.PumpOneCube

/-!
# The fixed pump of the actual pump as a paid label

Section 28, the cube form of the fixed pump, and Theorem 28.6 (at a constraint the
corresponding uncompressed native tensor is put, with `R` for `D`). The fixed
pump `R = Π(Y^{∘l})` of `exists_fixedCube_of_actualPump` is a label of a
paid native language: the stationary chord of the paid parallel power
(`exists_jointPaidDiamondStationaryQuery_withLimit`) appends it to the
paid language of the actual gadget, which keeps the original native table.
`exists_paidFixedCube_of_actualPump` returns this language
(`PaidNativeSchurBinary 0 0 Rnat`) with the reading of its selected label
on the row shore as `δ (I_k ⊗ ⊗ W(ρ_t) ⊗ J_a)`, besides the conclusion of
`exists_fixedCube_of_actualPump`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData Channel
open PlanarHom PlanarHom.PrescribedDomains PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical Matrix

variable {l r : ℕ}

/-- **The fixed pump of the actual pump, paid** (Section 28, with
Theorem 28.6, `R` used for `D`): the conclusion of
`exists_fixedCube_of_actualPump`, together with a paid native language
whose selected label reads `R = δ (I_k ⊗ ⊗ W(ρ_t) ⊗ J_a)` on the row
shore. -/
theorem exists_paidFixedCube_of_actualPump (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (notHard : ¬ IsTuringHard (EdgeProblem.sorted F B).member.2)
    {t : Matrix (Fin l) (Fin l) F.K} (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    {N : Matrix (Fin l) (Fin l) ℝ} {c : ℂ} (hc : c ≠ 0) (hN : IsPump N)
    (hread : t.map F.complexEmbedding = c • N.map Complex.ofReal) :
    ∃ (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K), κ ≠ 0 ∧
      D.period = P.period ∧ D.couponExponent = P.period ∧
      D.leftClass = P.rowClass ∧ D.rightClass = P.colClass ∧
      (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
        D.rightPhase y)) ∧
      (∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
        ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) ∧
      ∃ (Y : Matrix (Fin P.order) (Fin P.order) ℝ) (c₀ : ℂ), c₀ ≠ 0 ∧
        (∀ x y, F.complexEmbedding (t x y) = c₀ * (Y (P.rowClass x) (P.rowClass y) : ℂ)) ∧
        ∃ (hH : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard) (n k e a : ℕ)
          (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (δ : ℝ),
          0 < δ ∧ 1 ≤ e ∧ (∀ i, 0 < ρ i ∧ ρ i < 1) ∧ (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) ∧
          (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
           piMat hH ((hpow Y (n + 1)).map ((↑) : ℝ → ℂ))) = (δ : ℂ) • cubeR lab ρ ∧
          Nonempty (RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j))) ∧
          RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)) ∧
          ∃ (S : D.PaidQuotientPump 0) (i₀ : Fin P.order),
            S.real_table.map ((↑) : ℝ → ℂ) = (δ : ℂ) • cubeR lab ρ ∧ S.real_table i₀ i₀ = δ ∧
            0 < S.real_table i₀ i₀ ∧
            S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ := by
  classical
  have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
  let ι := F.complexEmbedding
  -- the dephased data
  obtain ⟨D, κ, hper, hcoup, hleft, hright, -, -, hκ, scaled, gauge⟩ :=
    SymPlGH.Structure.Primary.exists_twinPhaseData P P.period P.period_pos dvd_rfl
  obtain ⟨reduced, zeroFree, had, tors⟩ := liftCore_laws P D hleft hright gauge
  have nonhard := not_hard_original D hκ scaled notHard
  refine ⟨D, κ, hκ, hper, hcoup, hleft, hright, scaled, gauge, ?_⟩
  let H : Matrix (Fin P.order) (Fin P.order) ℂ := Matrix.of fun i j => ι (D.core i j)
  have hH : H.IsHadamard := by
    have e : (Matrix.of fun i j => F.complexEmbedding (D.core i j / ((1 : F.Kˣ) : F.K))) = H := by
      ext i j; simp [H, ι]
    rw [← e]; exact had
  -- readings of the pump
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
  have hN0 : (N x0 x0 : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  -- the normalized native interaction `Â = A / u` and its real reading `N / N x0 x0`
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
  obtain ⟨paidA⟩ := (NativeSchurBinary.actual (D := D) G privateTag (s := 0) (t := 0) plane edges).has_payment
  have paidHat : D.PaidNativeSchurBinary 0 0 Ahat := paidA.divPayment u
  -- the class-level reading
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
  have Spsd : S.PosSemidef := by
    have : S = (N x0 x0)⁻¹ • N.submatrix rep rep := by
      ext a b; simp [S, div_eq_inv_mul]
    rw [this]
    exact (hN.2.1.submatrix rep).smul (inv_nonneg.mpr hx0.le)
  clear_value S
  -- `S` is a pump
  have Spump : IsPump S := by
    rw [isPump_iff_not_sq Snn Spsd]
    rintro ⟨s, hs⟩
    apply not_sq_eq_smul_of_isPump hN (s * N x0 x0 * P.rowSize)
    ext i j
    have hij := congrFun (congrFun hs (P.rowClass i)) (P.rowClass j)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    have hNij : ∀ i j, N i j = N x0 x0 * S (P.rowClass i) (P.rowClass j) := fun i j => by
      rw [← readS]; field_simp
    rw [Finset.sum_congr rfl fun k _ => by rw [hNij i k, hNij k j], hNij i j]
    have hsum := P.sum_rowClass (fun b => N x0 x0 * S (P.rowClass i) b *
      (N x0 x0 * S b (P.rowClass j)))
    rw [hsum, nsmul_eq_mul]
    have : ∑ b, N x0 x0 * S (P.rowClass i) b * (N x0 x0 * S b (P.rowClass j)) =
        N x0 x0 ^ 2 * ∑ b, S (P.rowClass i) b * S b (P.rowClass j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hij]
    ring
  -- Nonempty domains
  have : Nonempty (crossDomains l r 0) := ⟨leftDomainEquiv l r x0⟩
  have : Nonempty (crossDomains l r 1) :=
    ⟨(D.quotientClass_surjective reduced 1 ⟨0, P.order_pos⟩).choose⟩
  obtain ⟨width0, width0_pos, fib0⟩ :=
    D.exists_uniform_quotientClass_fibres reduced zeroFree P.order_pos nonhard 0
  obtain ⟨width1, width1_pos, fib1⟩ :=
    D.exists_uniform_quotientClass_fibres reduced zeroFree P.order_pos nonhard 1
  have domRow : ∀ x : crossDomains l r 0, ∃ i : Fin l, x.val = Fin.castAdd r i := fun x =>
    SymPlGH.Structure.Rectangular.exists_row_of_mem_crossDomains x.property
  have projRow : ∀ i : Fin l, D.quotientClass (Fin.castAdd r i) = P.rowClass i := fun i => by
    rw [quotientClass_castAdd, hleft]
  -- Theorem 26.1 through the paid readouts
  obtain ⟨rowsC, diagC, -⟩ := D.paidNeutralClassReturn_positive_readouts_constant reduced zeroFree
    nonhard paidHat (fun x : crossDomains l r 0 => D.quotientClass x.val)
    (D.quotientClass_surjective reduced 0)
    (fun x y h => (D.nativeTwins_iff_quotientClass 0 x y).mp h) width0 width0_pos fib0 S
    (fun x y => by
      obtain ⟨i, hi⟩ := domRow x
      obtain ⟨j, hj⟩ := domRow y
      rw [hi, hj, readHat, readS, projRow, projRow])
    Snn
  obtain ⟨a0, ha0⟩ := IsPump.exists_diag_pos Spump
  set d := S a0 a0 with hd_def
  have hdiag : ∀ a, S a a = 0 ∨ S a a = d := fun a => by
    rcases (Spump.2.1.diag_nonneg (i := a)).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (diagC a a0 h ha0)
  have rowPos : ∀ a, 0 < S a a → 0 < ∑ j, S a j := fun a h =>
    h.trans_le (Finset.single_le_sum (fun j _ => Snn a j) (Finset.mem_univ a))
  have hrows : ∀ a, S a a = d → ∑ j, S a j = ∑ j, S a0 j := fun a h =>
    rowsC a a0 (rowPos a (h ▸ ha0)) (rowPos a0 ha0)
  have Ynorm := normalizedPump_of_isPump Spump ha0 hdiag hrows
  set Y := d⁻¹ • S with hY_def
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  refine ⟨Y, c * N x0 x0 * d, mul_ne_zero (mul_ne_zero hc hN0) hd0, fun x y => ?_, ?_⟩
  · rw [readAt]
    have := readS x y
    simp only [hY_def, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [← this]
    field_simp
    rw [Complex.ofReal_div]
    field_simp
  -- the fixed pump
  obtain ⟨l₁, hl₁, R, hRpi, Rpump, Rdiag, Rrows⟩ := exists_fixedPump hH Ynorm
  obtain ⟨n, rfl⟩ : ∃ n, l₁ = n + 1 := ⟨l₁ - 1, by omega⟩
  -- the paid parallel power
  let dK : F.K := Ahat (Fin.castAdd r (rep a0)) (Fin.castAdd r (rep a0))
  have hdK : ι dK = (d : ℂ) := by
    simp only [dK]
    rw [readHat, readS, hrep]
  have hdK0 : dK ≠ 0 := fun h => hd0 (by rw [← hdK, h, map_zero])
  have readY : ∀ i j : Fin l, ι ((Ahat (Fin.castAdd r i) (Fin.castAdd r j) / dK) ^ (n + 1)) =
      (hpow Y (n + 1) (P.rowClass i) (P.rowClass j) : ℂ) := fun i j => by
    rw [map_pow, map_div₀, readHat, hdK, readS]
    simp only [hpow, Matrix.of_apply, hY_def, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  let paidPow := (paidHat.divPayment dK).hadamardPowerPayment (n + 1)
  have Ypow := Ynorm.isPump_hpow (n + 1) (by omega)
  obtain ⟨Q, hQreal⟩ : ∃ Q : D.PaidQuotientPump 0, Q.real_table = hpow Y (n + 1) := ⟨{
    ambientTable := fun i j => (Ahat i j / dK) ^ (n + 1)
    payment := paidPow
    table := fun a b => (Ahat (Fin.castAdd r (rep a)) (Fin.castAdd r (rep b)) / dK) ^ (n + 1)
    pullback := fun x y => by
      obtain ⟨i, hi⟩ := domRow x
      obtain ⟨j, hj⟩ := domRow y
      rw [hi, hj, projRow, projRow]
      apply ι.injective
      rw [readY, readY, hrep, hrep]
    real_table := hpow Y (n + 1)
    read := fun a b => by
      have := readY (rep a) (rep b)
      rwa [hrep, hrep] at this
    nonnegative := fun a b => (Ynorm.hpow (n + 1) (by omega)).nonneg a b
    psd := Ypow.2.1
    spectral := Ypow.2.2 }, rfl⟩
  -- the stationary limit is paid and equals `Π(Y^{∘l})`
  obtain ⟨classes, hlim, ⟨query⟩⟩ := Q.exists_jointPaidDiamondStationaryQuery_withLimit
    P.order_pos ![width0, width1] (fun s => by fin_cases s <;> simpa)
    (fun s a => by fin_cases s; exacts [fib0 a, fib1 a]) 1 P.period P.period_pos had tors
  have hK' : (F.complexEmbedding.mapMatrix
      (Matrix.of fun i j => D.orientedCore 0 i j / ((1 : F.Kˣ) : F.K))) = H := by
    ext i j; simp [H, ι, TwinPhaseCompletionData.orientedCore]
  rw [hK'] at hlim
  have hlimit := limit_eq_piMat hH _ _ hlim
  rw [hQreal] at hlimit
  have hRmean : R = entryClassMean classes (hpow Y (n + 1)) := by
    have e : R.map ((↑) : ℝ → ℂ) = (entryClassMean classes (hpow Y (n + 1))).map ((↑) : ℝ → ℂ) := by
      rw [hRpi]; exact hlimit.symm
    ext a b
    have := congrFun (congrFun e a) b
    simp only [Matrix.map_apply] at this
    exact_mod_cast this
  -- the classification of `R`
  have readR : ∀ x y : crossDomains l r 0,
      F.complexEmbedding ((appendOne Q.payment.tables
        (fun i j => entryClassMean classes Q.table (D.quotientClass i) (D.quotientClass j)))
          (Fin.last _) x.val y.val) =
        (R (D.quotientClass x.val) (D.quotientClass y.val) : ℂ) := fun x y => by
    refine (congrArg F.complexEmbedding (appendOne_last_apply _ _ _ _)).trans ?_
    rw [entryClassMean_map, hRmean]
    have : Q.table.map F.complexEmbedding = (hpow Y (n + 1)).map Complex.ofRealHom := by
      ext a b; rw [← hQreal]; exact Q.read a b
    rw [this, ← entryClassMean_map]
    rfl
  have Rcls : PlanarHom.Structures.NonnegativeClass R :=
    nonnegativeClass_of_paidClassReturn F D.originalPresentation.symmetricBlockPresentation
      (appendOne Q.payment.tables
        (fun i j => entryClassMean classes Q.table (D.quotientClass i) (D.quotientClass j)))
      (Fin.elim0 : Fin 0 → Fin (l + r) → F.K) (crossDomains l r)
      (appendOne Q.payment.policy (fun s t => s = 0 ∧ t = 0)) emptyPolicies (Fin.last _) 0
      (by rw [appendOne_aux]; exact ⟨rfl, rfl⟩)
      (fun x : crossDomains l r 0 => D.quotientClass x.val) (D.quotientClass_surjective reduced 0)
      width0 width0_pos fib0 R (fun i j => symm_of_posSemidef Rpump.2.1 i j) Rpump.1 readR query
      nonhard
  -- The weighted cube
  have hδ : 0 < Y.trace / Fintype.card (Fin P.order) :=
    div_pos Ynorm.trace_pos (by exact_mod_cast Fintype.card_pos)
  have fixed : RatioDiagonal (R.map ((↑) : ℝ → ℂ)) H := by
    apply ratioDiagonal_of_phi_fixed hH
    rw [hRpi]; exact phi_piMat hH _
  obtain ⟨k, e, a, lab, ρ, he, hρ, hcube, hratio⟩ :=
    exists_ratioCube_of_nonnegativeClass hH R Rpump hδ Rdiag Rrows fixed Rcls
  -- the paid language with `R` appended, as a paid quotient pump
  let Rnat : Matrix (Fin (l + r)) (Fin (l + r)) F.K :=
    fun i j => entryClassMean classes Q.table (D.quotientClass i) (D.quotientClass j)
  let paidR : D.PaidNativeSchurBinary 0 0 Rnat := {
    count := Q.payment.count + 1
    tables := appendOne Q.payment.tables Rnat
    policy := appendOne Q.payment.policy (fun s t => s = 0 ∧ t = 0)
    original := Fin.castAdd 1 Q.payment.original
    selected := Fin.last _
    originalTable := by rw [appendOne_old]; exact Q.payment.originalTable
    originalPolicy := by rw [appendOne_old]; exact Q.payment.originalPolicy
    selectedTable := appendOne_aux _ _
    placed := by rw [appendOne_aux]; exact ⟨rfl, rfl⟩
    access := query }
  have readTable : ∀ a b, F.complexEmbedding (entryClassMean classes Q.table a b) = (R a b : ℂ) :=
    fun a b => by
      rw [entryClassMean_map, hRmean]
      have : Q.table.map F.complexEmbedding = (hpow Y (n + 1)).map Complex.ofRealHom := by
        ext a b; rw [← hQreal]; exact Q.read a b
      rw [this, ← entryClassMean_map]
      rfl
  let S : D.PaidQuotientPump 0 := {
    ambientTable := Rnat
    payment := paidR
    table := entryClassMean classes Q.table
    pullback := fun _ _ => rfl
    real_table := R
    read := readTable
    nonnegative := Rpump.1
    psd := Rpump.2.1
    spectral := Rpump.2.2 }
  have hRi : R ⟨0, P.order_pos⟩ ⟨0, P.order_pos⟩ = Y.trace / Fintype.card (Fin P.order) := Rdiag _
  have cubeFix : RatioDiagonal (cubeR lab ρ) H := by
    intro c' d'
    obtain ⟨μ, hμ⟩ := fixed c' d'
    refine ⟨μ / (Y.trace / Fintype.card (Fin P.order) : ℝ), ?_⟩
    have hδ' : ((Y.trace / Fintype.card (Fin P.order) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    rw [hcube, Matrix.smul_mulVec] at hμ
    ext r'
    have := congrFun hμ r'
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    field_simp
    rw [← this]
    ring
  refine ⟨hH, n, k, e, a, lab, ρ, _, hδ, he, hρ, fun i => ?_, by rw [← hRpi, hcube], hratio,
    cubeFix, S, ⟨0, P.order_pos⟩, hcube, hRi, by rw [show S.real_table = R from rfl, hRi]; exact hδ, by rw [show S.real_table = R from rfl, hRi]; exact hcube⟩
  -- the parameters are algebraic
  obtain ⟨⟨g, x⟩, w⟩ := lab ⟨0, P.order_pos⟩
  let x' : Fin e → Bool := Function.update x i (!x i)
  let r₀ := lab.symm ((g, x), w)
  let r₁ := lab.symm ((g, x'), w)
  have entry : ∀ a b, (R a b : ℂ) = ι (entryClassMean classes Q.table a b) := fun a b => by
    rw [entryClassMean_map, hRmean]
    have : Q.table.map F.complexEmbedding = (hpow Y (n + 1)).map Complex.ofRealHom := by
      ext a b; rw [← hQreal]; exact Q.read a b
    rw [this, ← entryClassMean_map]
    rfl
  have c₀₁ : (R r₀ r₁ : ℂ) = (Y.trace / Fintype.card (Fin P.order) : ℝ) * ρ i := by
    have := congrFun (congrFun hcube r₀) r₁
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, cubeR, Matrix.of_apply, r₀, r₁,
      Equiv.apply_symm_apply, cubeT, ↓reduceIte, frameTable] at this
    rw [this]
    congr 1
    rw [Fintype.prod_eq_single i]
    · simp [x']
    · intro j hj
      simp [x', Function.update_of_ne hj]
  have c₀₀ : (R r₀ r₀ : ℂ) = (Y.trace / Fintype.card (Fin P.order) : ℝ) := by
    have := congrFun (congrFun hcube r₀) r₀
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, cubeR, Matrix.of_apply, r₀,
      Equiv.apply_symm_apply, cubeT, ↓reduceIte, frameTable] at this
    rw [this]; simp
  have hδc : ((Y.trace / Fintype.card (Fin P.order) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have : (ρ i : ℂ) = ι (entryClassMean classes Q.table r₀ r₁ / entryClassMean classes Q.table r₀ r₀) := by
    rw [map_div₀, ← entry, ← entry, c₀₁, c₀₀]
    field_simp
  rw [this]
  exact ExactFieldPresentation.isAlgebraic_complexEmbedding F _


end SymPlGH.Hardness.Sorted.PumpOne
