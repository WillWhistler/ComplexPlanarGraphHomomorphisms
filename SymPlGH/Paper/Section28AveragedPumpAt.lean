module

public import SymPlGH.Paper.Averaging.AveragedPump
public import SymPlGH.Paper.Section28AveragedPumpFirstPower

/-!
# The averaged pump at every choice (Theorem 28.6)

Theorem 28.6 is about the twinned Hadamard matrix with its choice, which is fixed (Section 6):
the statement holds at every choice `D` of the lift, with the phases `κ, θ` and the core of the
choice related to the lift by the scaling `B(x, y) = κ θ_x H(a_x, b_y) θ_y` and the gauge by
roots of unity; no normalisation of the core is used.

* `averagedPump_isingProduct_at`: the averaged pump at the least surviving power, at a choice;
* `averagedPump_isingProduct_firstPower_at`: the averaged pump `(m / tr Y) Φ^∞(Y)`, at a choice.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Averaging

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.PumpOne
open PlanarHom PlanarHom.PrescribedDomains PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical Matrix

variable {l r : ℕ}

/-- **The averaged pump is an Ising product, at a choice.** The statement of
`averagedPump_isingProduct` at every choice `D` of the lift, with its scaling `κ`, the scaled
form of `B` and the gauge of the core. -/
theorem averagedPump_isingProduct_at (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    {t : Matrix (Fin l) (Fin l) F.K} (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    {N : Matrix (Fin l) (Fin l) ℝ} {c : ℂ} (hc : c ≠ 0) (hN : IsPump N)
    (hread : t.map F.complexEmbedding = c • N.map Complex.ofReal)
    (equalDiagonal : ∀ x x', 0 < N x x → 0 < N x' x' → N x x = N x' x')
    (equalRows : ∀ x x', 0 < N x x → 0 < N x' x' → ∑ y, N x y = ∑ y, N x' y)
    (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K) (hκ : κ ≠ 0)
    (hleft : D.leftClass = P.rowClass) (hright : D.rightClass = P.colClass)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    (gauge : ∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
      ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) :
    ∃ (Y : Matrix (Fin P.order) (Fin P.order) ℝ) (c₀ : ℂ), c₀ ≠ 0 ∧
      (∀ x y, F.complexEmbedding (t x y) = c₀ * (Y (P.rowClass x) (P.rowClass y) : ℂ)) ∧
      NormalizedPump Y ∧
      ∃ (hH : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard) (n : ℕ),
        (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
         IsLeast {j | AveragingSurvives hH Y j} n) ∧
        (∃ S : D.PaidQuotientPump 0, S.real_table.map ((↑) : ℝ → ℂ) =
          (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
           ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) •
            piMat hH ((hpow Y n).map ((↑) : ℝ → ℂ)))) ∧
        (¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
          ∃ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ),
            1 ≤ e ∧ (∀ i, 0 < ρ i ∧ ρ i < 1) ∧ (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) ∧
            (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
             ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) •
              piMat hH ((hpow Y n).map ((↑) : ℝ → ℂ))) = cubeR lab ρ) := by
  classical
  have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
  let ι := F.complexEmbedding
  -- the laws of the choice
  obtain ⟨reduced, zeroFree, had, tors⟩ := liftCore_laws P D hleft hright gauge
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
  have hSdef : ∀ a b, S a b = N (rep a) (rep b) / N x0 x0 := fun _ _ => rfl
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
  have hNij : ∀ i j, N i j = N x0 x0 * S (P.rowClass i) (P.rowClass j) := fun i j => by
    rw [← readS]; field_simp
  -- `S` is a pump
  have Spump : IsPump S := by
    rw [isPump_iff_not_sq Snn Spsd]
    rintro ⟨s, hs⟩
    apply not_sq_eq_smul_of_isPump hN (s * N x0 x0 * P.rowSize)
    ext i j
    have hij := congrFun (congrFun hs (P.rowClass i)) (P.rowClass j)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    rw [Finset.sum_congr rfl fun k _ => by rw [hNij i k, hNij k j], hNij i j]
    have hsum := P.sum_rowClass (fun b => N x0 x0 * S (P.rowClass i) b *
      (N x0 x0 * S b (P.rowClass j)))
    rw [hsum, nsmul_eq_mul]
    have : ∑ b, N x0 x0 * S (P.rowClass i) b * (N x0 x0 * S b (P.rowClass j)) =
        N x0 x0 ^ 2 * ∑ b, S (P.rowClass i) b * S b (P.rowClass j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hij]
    ring
  -- the widths of the classes, read off the lift
  let width : Fin 2 → ℕ := ![P.rowSize, P.colSize]
  have fib : ∀ s a, Nat.card {i : crossDomains l r s // D.quotientClass i.val = a} = width s :=
    fun s a => ThreadClauseProof.widths_of_lift P D hleft hright s a
  have widthPos : ∀ s, 0 < width s := fun s => by
    fin_cases s
    · exact P.rowSize_pos
    · exact P.colSize_pos
  have fib0 : ∀ a, Nat.card {i : crossDomains l r 0 // D.quotientClass i.val = a} = P.rowSize :=
    fun a => fib 0 a
  have : Nonempty (crossDomains l r 0) := ⟨leftDomainEquiv l r x0⟩
  have domRow : ∀ x : crossDomains l r 0, ∃ i : Fin l, x.val = Fin.castAdd r i := fun x =>
    SymPlGH.Structure.Rectangular.exists_row_of_mem_crossDomains x.property
  have projRow : ∀ i : Fin l, D.quotientClass (Fin.castAdd r i) = P.rowClass i := fun i => by
    rw [quotientClass_castAdd, hleft]
  -- the averaged pump exists: the diagonal and the row sums of `S` are constant where positive
  obtain ⟨a0, ha0⟩ := IsPump.exists_diag_pos Spump
  set d := S a0 a0 with hd_def
  have diagPos : ∀ a, 0 < S a a → 0 < N (rep a) (rep a) := fun a h => by
    rw [hSdef] at h
    exact (div_pos_iff_of_pos_right hx0).mp h
  have hdiag : ∀ a, S a a = 0 ∨ S a a = d := fun a => by
    rcases (Spump.2.1.diag_nonneg (i := a)).eq_or_lt with h | h
    · exact Or.inl h.symm
    · right
      rw [hd_def, hSdef, hSdef, equalDiagonal _ _ (diagPos a h) (diagPos a0 ha0)]
  have rowN : ∀ a, ∑ y, N (rep a) y = N x0 x0 * P.rowSize * ∑ b, S a b := fun a => by
    have e1 : ∑ y, N (rep a) y = ∑ y, N x0 x0 * S a (P.rowClass y) :=
      Finset.sum_congr rfl fun y _ => by rw [hNij, hrep]
    rw [e1, P.sum_rowClass (fun b => N x0 x0 * S a b), nsmul_eq_mul, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hrows : ∀ a, S a a = d → ∑ j, S a j = ∑ j, S a0 j := fun a h => by
    have hpos : 0 < S a a := h ▸ ha0
    have := equalRows _ _ (diagPos a hpos) (diagPos a0 ha0)
    rw [rowN, rowN] at this
    have hne : N x0 x0 * (P.rowSize : ℝ) ≠ 0 :=
      mul_ne_zero hx0.ne' (by exact_mod_cast P.rowSize_pos.ne')
    exact mul_left_cancel₀ hne this
  have Ynorm := normalizedPump_of_isPump Spump ha0 hdiag hrows
  set Y := d⁻¹ • S with hY_def
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  refine ⟨Y, c * N x0 x0 * d, mul_ne_zero (mul_ne_zero hc hN0) hd0, fun x y => ?_, Ynorm, hH, ?_⟩
  · rw [readAt]
    have := readS x y
    simp only [hY_def, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [← this]
    field_simp
    rw [Complex.ofReal_div]
    field_simp
  -- the least surviving power
  have exists_survives : ∃ j, AveragingSurvives hH Y j := by
    obtain ⟨l₁, hl₁, R, h1, h2, h3, h4⟩ := exists_fixedPump hH Ynorm
    exact ⟨l₁, hl₁, R, h1, h2, h3, h4⟩
  let n₁ := Nat.find exists_survives
  have least : IsLeast {j | AveragingSurvives hH Y j} n₁ :=
    ⟨Nat.find_spec exists_survives, fun j hj => Nat.find_min' exists_survives hj⟩
  obtain ⟨hl₁, R, hRpi, Rpump, Rdiag, Rrows⟩ := Nat.find_spec exists_survives
  obtain ⟨n, hn⟩ : ∃ n, n₁ = n + 1 := ⟨n₁ - 1, by omega⟩
  have hn' : Nat.find exists_survives = n + 1 := hn
  rw [hn'] at hRpi Rrows
  rw [hn] at least
  refine ⟨n + 1, least, ?_⟩
  -- the paid parallel power
  let dK : F.K := Ahat (Fin.castAdd r (rep a0)) (Fin.castAdd r (rep a0))
  have hdK : ι dK = (d : ℂ) := by
    simp only [dK]
    rw [readHat, readS, hrep]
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
  -- the stationary limit is paid and equals `Π(Y^{∘(n+1)})`; no hypothesis on hardness
  obtain ⟨classes, hlim, ⟨query⟩⟩ := Q.exists_jointPaidDiamondStationaryQuery_withLimit
    P.order_pos width widthPos fib 1 P.period P.period_pos had tors
  have hK' : (F.complexEmbedding.mapMatrix
      (Matrix.of fun i j => D.orientedCore 0 i j / ((1 : F.Kˣ) : F.K))) = H := by
    ext i j; simp [H, ι, TwinPhaseCompletionData.orientedCore]
  rw [hK'] at hlim
  have hlimit := limit_eq_piMat hH _ _ hlim
  rw [hQreal] at hlimit
  have hRmean : R = entryClassMean classes (hpow Y (n + 1)) := by
    have e : R.map ((↑) : ℝ → ℂ) =
        (entryClassMean classes (hpow Y (n + 1))).map ((↑) : ℝ → ℂ) := by
      rw [hRpi]; exact hlimit.symm
    ext a b
    have := congrFun (congrFun e a) b
    simp only [Matrix.map_apply] at this
    exact_mod_cast this
  have readTable : ∀ a b, F.complexEmbedding (entryClassMean classes Q.table a b) = (R a b : ℂ) :=
    fun a b => by
      rw [entryClassMean_map, hRmean]
      have : Q.table.map F.complexEmbedding = (hpow Y (n + 1)).map Complex.ofRealHom := by
        ext a b; rw [← hQreal]; exact Q.read a b
      rw [this, ← entryClassMean_map]
      rfl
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
  -- the diagonal value `δ = tr Y / m` of `R`
  set δ : ℝ := Y.trace / Fintype.card (Fin P.order) with hδ_def
  have hδ : 0 < δ := div_pos Ynorm.trace_pos (by exact_mod_cast Fintype.card_pos)
  let i₀ : Fin P.order := ⟨0, P.order_pos⟩
  let uR : F.K := entryClassMean classes Q.table i₀ i₀
  have huR : ι uR = (δ : ℂ) := by rw [readTable, Rdiag]
  have huR0 : uR ≠ 0 := fun h => by
    have := huR; rw [h, map_zero] at this; exact (by exact_mod_cast hδ.ne' : (δ : ℂ) ≠ 0) this.symm
  -- the averaged pump as a paid quotient pump
  have avPump : IsPump (δ⁻¹ • R.submatrix (Equiv.refl _) (Equiv.refl _)) :=
    isPump_smul_submatrix Rpump (Equiv.refl _) (inv_pos.mpr hδ)
  have avEq : δ⁻¹ • R.submatrix (Equiv.refl (Fin P.order)) (Equiv.refl _) = δ⁻¹ • R := by
    ext a b; rfl
  rw [avEq] at avPump
  obtain ⟨avNn, avPsd, avSpec⟩ := avPump
  let Sav : D.PaidQuotientPump 0 := {
    ambientTable := fun i j => Rnat i j / uR
    payment := paidR.divPayment uR
    table := fun a b => entryClassMean classes Q.table a b / uR
    pullback := fun _ _ => rfl
    real_table := δ⁻¹ • R
    read := fun a b => by
      rw [map_div₀, readTable, huR]
      simp only [Matrix.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    nonnegative := avNn
    psd := avPsd
    spectral := avSpec }
  have hcard : ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) = ((δ⁻¹ : ℝ) : ℂ) := by
    rw [hδ_def]; push_cast; rw [inv_div]
  refine ⟨⟨Sav, ?_⟩, fun notHard => ?_⟩
  · change (δ⁻¹ • R).map ((↑) : ℝ → ℂ) = _
    rw [hcard, ← hRpi]
    ext a b
    simp
  -- the form under nonhardness
  have nonhard := not_hard_original D hκ scaled notHard
  have readR : ∀ x y : crossDomains l r 0,
      F.complexEmbedding ((appendOne Q.payment.tables
        (fun i j => entryClassMean classes Q.table (D.quotientClass i) (D.quotientClass j)))
          (Fin.last _) x.val y.val) =
        (R (D.quotientClass x.val) (D.quotientClass y.val) : ℂ) := fun x y => by
    refine (congrArg F.complexEmbedding (appendOne_last_apply _ _ _ _)).trans ?_
    exact readTable _ _
  have Rcls : PlanarHom.Structures.NonnegativeClass R :=
    nonnegativeClass_of_paidClassReturn F D.originalPresentation.symmetricBlockPresentation
      (appendOne Q.payment.tables
        (fun i j => entryClassMean classes Q.table (D.quotientClass i) (D.quotientClass j)))
      (Fin.elim0 : Fin 0 → Fin (l + r) → F.K) (crossDomains l r)
      (appendOne Q.payment.policy (fun s t => s = 0 ∧ t = 0)) emptyPolicies (Fin.last _) 0
      (by rw [appendOne_aux]; exact ⟨rfl, rfl⟩)
      (fun x : crossDomains l r 0 => D.quotientClass x.val) (D.quotientClass_surjective reduced 0)
      P.rowSize P.rowSize_pos fib0 R (fun i j => symm_of_posSemidef Rpump.2.1 i j) Rpump.1 readR
      query nonhard
  have fixed : RatioDiagonal (R.map ((↑) : ℝ → ℂ)) H := by
    apply ratioDiagonal_of_phi_fixed hH
    rw [hRpi]; exact phi_piMat hH _
  obtain ⟨k, e, a, lab, ρ, he, hρ, hcube, -⟩ :=
    exists_ratioCube_of_nonnegativeClass hH R Rpump hδ Rdiag Rrows fixed Rcls
  refine ⟨k, e, a, lab, ρ, he, hρ, fun i => ?_, ?_⟩
  swap
  · rw [hcard, ← hRpi, hcube, smul_smul]
    have : ((δ⁻¹ : ℝ) : ℂ) * (δ : ℂ) = 1 := by
      push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hδ.ne')
    rw [this, one_smul]
  -- the parameters are algebraic
  obtain ⟨⟨g, x⟩, w⟩ := lab i₀
  let x' : Fin e → Bool := Function.update x i (!x i)
  let r₀ := lab.symm ((g, x), w)
  let r₁ := lab.symm ((g, x'), w)
  have c₀₁ : (R r₀ r₁ : ℂ) = (δ : ℂ) * ρ i := by
    have := congrFun (congrFun hcube r₀) r₁
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, cubeR, Matrix.of_apply, r₀, r₁,
      Equiv.apply_symm_apply, cubeT, ↓reduceIte, frameTable] at this
    rw [this]
    congr 1
    rw [Fintype.prod_eq_single i]
    · simp [x']
    · intro j hj
      simp [x', Function.update_of_ne hj]
  have c₀₀ : (R r₀ r₀ : ℂ) = (δ : ℂ) := by
    have := congrFun (congrFun hcube r₀) r₀
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, cubeR, Matrix.of_apply, r₀,
      Equiv.apply_symm_apply, cubeT, ↓reduceIte, frameTable] at this
    rw [this]; simp
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have : (ρ i : ℂ) =
      ι (entryClassMean classes Q.table r₀ r₁ / entryClassMean classes Q.table r₀ r₀) := by
    rw [map_div₀, readTable, readTable, c₀₁, c₀₀]
    field_simp
  rw [this]
  exact ExactFieldPresentation.isAlgebraic_complexEmbedding F _


/-- **Theorem 28.6, the averaged pump `(m / tr Y) Φ^∞(Y)`, at a choice**: the statement of
`averagedPump_isingProduct_firstPower` at every choice `D` of the lift. -/
theorem averagedPump_isingProduct_firstPower_at (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    {t : Matrix (Fin l) (Fin l) F.K} (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    {N : Matrix (Fin l) (Fin l) ℝ} {c : ℂ} (hc : c ≠ 0) (hN : IsPump N)
    (hread : t.map F.complexEmbedding = c • N.map Complex.ofReal)
    (equalDiagonal : ∀ x x', 0 < N x x → 0 < N x' x' → N x x = N x' x')
    (equalRows : ∀ x x', 0 < N x x → 0 < N x' x' → ∑ y, N x y = ∑ y, N x' y)
    (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K) (hκ : κ ≠ 0)
    (hleft : D.leftClass = P.rowClass) (hright : D.rightClass = P.colClass)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    (gauge : ∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
      ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) :
    ∃ (Y : Matrix (Fin P.order) (Fin P.order) ℝ) (c₀ : ℂ), c₀ ≠ 0 ∧
      (∀ x y, F.complexEmbedding (t x y) = c₀ * (Y (P.rowClass x) (P.rowClass y) : ℂ)) ∧
      NormalizedPump Y ∧
      ∃ hH : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard,
        (∃ S : D.PaidQuotientPump 0, S.real_table.map ((↑) : ℝ → ℂ) =
          (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
           ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) •
            piMat hH (Y.map ((↑) : ℝ → ℂ)))) ∧
        (¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
          ∃ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ),
            1 ≤ e ∧ (∀ i, 0 < ρ i ∧ ρ i < 1) ∧ (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) ∧
            (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
             ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) •
              piMat hH (Y.map ((↑) : ℝ → ℂ))) = cubeR lab ρ) := by
  obtain ⟨Y, c₀, hc₀, h7, hY, hH, n, least, paid, form⟩ :=
    averagedPump_isingProduct_at F B P ht hc hN hread equalDiagonal equalRows D κ hκ hleft hright
      scaled gauge
  have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
  have n1 : n = 1 := le_antisymm (least.2 (averagingSurvives_one hH hY)) least.1.1
  subst n1
  rw [hpow_one] at paid form
  exact ⟨Y, c₀, hc₀, h7, hY, hH, paid, form⟩

end SymPlGH.Paper.Averaging
