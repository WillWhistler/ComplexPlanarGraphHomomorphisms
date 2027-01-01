module

public import SymPlGH.Paper.ThreadStep.Contribution
public import SymPlGH.Hardness.Sorted.ThreadCompress

/-!
# The multiplier of the threaded gadget (Theorem 29.2)

Theorem 29.2 of the paper: on the two extreme sectors (every row of the thread a duplicate, or
every row an opposite duplicate, of the row to which it is attached) the value `T` of the threaded
gadget is `C F_j`, where `F_j` is the value of the gadget `Γ` and, for the scalar `1`,

  `C = t ^ (k - 1) · t̄ ^ (k + 1) · (t' m / t̄) ^ k`,

with `k` the number of steps of the walk, `t` and `t'` the numbers of twins in a class on the
left and on the right, `t̄` the number of copies (the third coordinates of the labels) and `m` the
order of the Hadamard factor.

The library proves the identity with the twins already summed into the classes
(`Thread.threadSum_twist`, constant `t̄ ^ (k + 1) (m / t̄) ^ k`). Here the twins are summed
inside the value, as in the proof of the theorem:

* a column vertex contributes, at each index `c` of its class, its moment `∑_τ φ(c, τ) ^ deg`
  (`t'` twins with the phases `φ`) times the entries of the Hadamard factor on its edges
  (`ThreadStep.partContr`); a new column vertex `c*` has degree `2ℓ` and the moment `t'`;
* an inner row `ρ_1, …, ρ_{k-1}` of the thread contributes its moment at its degree, with `t`
  twins with the phases `ψ` (`threadRowMoments`); the thread rows are neutral, of degree `2ℓ`
  (`rowDeg_thread`), so this moment is `t`;
* the scalar of the matrix is `1`: the edges carry the entries of the Hadamard factor.

`threadValue` is the value of the threaded network at fixed labels of the old rows and classes of
the columns, summed over the labels of the thread rows, with the inserted equalities.

* `threadValue_twist`: on an extreme sector, `threadValue = t^(k-1) t̄^(k+1) (t' k 2^e)^k` times
  the value `netContr` of `Γ`.
* `compTw_pure`, `compTw_copy`, `compTw_anti`: after the outer sums (labels and moments of the
  inner old rows, classes of the columns, third coordinates of the terminals), with the multiplier
  in the form of the paper, `threadMultiplier t t' t̄ m k = t^(k-1) t̄^(k+1) (t' m / t̄)^k`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ThreadMultiplier

open Finset SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.Thread
open SymPlGH.Paper.ThreadStep
open scoped BigOperators

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K}

/-- **The multiplier of Theorem 29.2** for the scalar `1`:
`t ^ (k - 1) · t̄ ^ (k + 1) · (t' m / t̄) ^ k`. -/
def threadMultiplier (t t' tbar m k : ℕ) : ℂ :=
  (t : ℂ) ^ (k - 1) * (tbar : ℂ) ^ (k + 1) * ((t' : ℂ) * m / tbar) ^ k

/-! ### Empty parts have degree `2ℓ` -/

/-- Every empty part of the network has degree `2ℓ`. -/
def EmptyDeg (ℓ : ℕ) (N : List (Part ι κ)) : Prop :=
  ∀ p ∈ N, ∀ col fz e₁ e₂ e₃ e₄, p = Part.empty col fz e₁ e₂ e₃ e₄ → partDeg ℓ p = 2 * ℓ

theorem emptyDeg_of_trunks (ℓ : ℕ) {N : List (Part ι κ)}
    (h : ∀ p ∈ N, ∃ col fld es, p = Part.trunk col fld es) : EmptyDeg ℓ N := by
  intro p hp col fz e₁ e₂ e₃ e₄ hpe
  obtain ⟨col', fld, es, rfl⟩ := h p hp
  cases hpe

theorem emptyDeg_step {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ}
    (hs : Step N N' f t r r') (hN : EmptyDeg ℓ N) : EmptyDeg ℓ N' := by
  cases hs with
  | trunk hperm hf ht =>
    intro p hp col fz e₁ e₂ e₃ e₄ hpe
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hpe
    rcases List.mem_cons.mp hp with rfl | hp
    · exact partDeg_cstar ℓ hℓ _ _ _ _ _ _
    · exact hN p (hperm.symm.subset (List.mem_cons_of_mem _ hp)) col fz e₁ e₂ e₃ e₄ hpe
  | empty hperm hpair hcol =>
    intro p hp col fz e₁ e₂ e₃ e₄ hpe
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [partDeg_resplit ℓ hpair]
      obtain ⟨fz₀, d₁, d₂, d₃, d₄, hp₀⟩ := hcol
      exact hN _ (hperm.symm.subset List.mem_cons_self) _ fz₀ d₁ d₂ d₃ d₄ hp₀
    rcases List.mem_cons.mp hp with rfl | hp
    · exact partDeg_cstar ℓ hℓ _ _ _ _ _ _
    · exact hN p (hperm.symm.subset (List.mem_cons_of_mem _ hp)) col fz e₁ e₂ e₃ e₄ hpe

theorem emptyDeg_history {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {n base : ℕ} (H : History κ R n base)
    (h0 : EmptyDeg ℓ (H.N 0)) : ∀ m ≤ n, EmptyDeg ℓ (H.N m) := by
  intro m hm
  induction m with
  | zero => exact h0
  | succ m ih => exact emptyDeg_step hℓ (H.step m hm) (ih (Nat.le_of_succ_le hm))

/-! ### A nonzero value forces the comparisons -/

theorem partContr_empty {tw ℓ : ℕ} {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ ℓ = 1)
    (L : ℕ → ι) (cl : κ → R.J) {col : κ} {fz : Bool} {e₁ e₂ e₃ e₄ : Edge}
    (hdeg : partDeg ℓ (Part.empty (ι := ι) col fz e₁ e₂ e₃ e₄) = 2 * ℓ) :
    partContr R ℓ φ L cl (.empty col fz e₁ e₂ e₃ e₄) =
      tw * partU R L cl (.empty col fz e₁ e₂ e₃ e₄) *
        partVal R (lbl (lab := lab) L) cl (.empty col fz e₁ e₂ e₃ e₄) := by
  simp only [partContr, partU, partVal, hdeg, moment_two_mul (hφ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [kev_eq R L hc]
  ring

theorem partVal_ne_zero_of_netContr {tw ℓ : ℕ} {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ ℓ = 1)
    (L : ℕ → ι) (cl : κ → R.J) {N : List (Part ι κ)} (hE : EmptyDeg ℓ N)
    (hv : netContr R ℓ φ L cl N ≠ 0) {p : Part ι κ} (hp : p ∈ N) {P Q : ℕ × ℕ}
    (hc : Comp p P Q) : partVal R (lbl (lab := lab) L) cl p ≠ 0 := by
  cases p with
  | trunk => exact hc.elim
  | empty col fz e₁ e₂ e₃ e₄ =>
    intro h0
    apply hv
    refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hp, ?_⟩)
    rw [partContr_empty hφ L cl (hE _ hp col fz e₁ e₂ e₃ e₄ rfl), h0, mul_zero]

/-- Equal values of `R̃` along the comparisons, from nonzero vertex functions of the parts that
compare. -/
theorem pairVal_eq_of_conn' {ℓ : ℕ → Lab k e} {cl : κ → R.J} {N : List (Part ι κ)}
    (hv : ∀ p ∈ N, ∀ P Q, Comp p P Q → partVal R ℓ cl p ≠ 0) {P Q : ℕ × ℕ} (h : Conn N P Q) :
    pairVal ρ ℓ P = pairVal ρ ℓ Q := by
  induction h with
  | rel P Q hPQ =>
    rcases hPQ with ⟨p, hp, hc⟩ | hsw
    · exact pairVal_eq_of_part (R := R) (cl := cl) (hv p hp _ _ hc) hc
    · rw [hsw]; exact cubeT_symm ρ _ _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### The contributions along the history -/

theorem edges_rows {p : Part ι κ} {y : Edge} (hy : y ∈ edges p) : y.1 ∈ rowsOf p := by
  cases p with
  | trunk col fld es => exact List.mem_map.mpr ⟨y, hy, rfl⟩
  | empty col fz e₁ e₂ e₃ e₄ =>
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [rowsOf]

theorem netContr_congr {tw ℓ : ℕ} (φ : ι → Fin tw → ℂ) (cl : κ → R.J) {N : List (Part ι κ)}
    {L L' : ℕ → ι} (h : ∀ p ∈ N, ∀ r ∈ rowsOf p, L r = L' r) :
    netContr R ℓ φ L cl N = netContr R ℓ φ L' cl N := by
  simp only [netContr]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hr := h p hp
  cases p with
  | trunk col fld es =>
    simp only [partContr]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    refine List.map_congr_left fun x hx => ?_
    simp only [kev, hr x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)]
  | empty col fz e₁ e₂ e₃ e₄ =>
    simp only [partContr, kev, rowsOf] at hr ⊢
    rw [hr e₁.1 (by simp), hr e₂.1 (by simp), hr e₃.1 (by simp), hr e₄.1 (by simp)]

/-- **The steps of the thread multiply the contributions by `(t' m / t̄) ^ k`**, at a (twisted)
copy: if every thread row `ρ_m` carries `σ` of the label of its hub. -/
theorem netContr_history {σ : Lab k e → Lab k e} (T : Twist R σ) {tw ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ ℓ = 1) {n base : ℕ} (H : History κ R n base)
    (L : ℕ → ι) (cl : κ → R.J)
    (hcopy : ∀ m ≤ n, lbl (lab := lab) L (base + m) = σ (lbl (lab := lab) L (H.hub' m))) :
    netContr R ℓ φ L cl (H.N n) =
      ((tw * (k * 2 ^ e) : ℕ) : ℂ) ^ n * netContr R ℓ φ L cl (H.N 0) := by
  suffices ∀ m ≤ n, netContr R ℓ φ L cl (H.N m) =
      ((tw * (k * 2 ^ e) : ℕ) : ℂ) ^ m * netContr R ℓ φ L cl (H.N 0) from this n le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [netContr_step T hℓ hφ L cl (H.step m hm) ?_ ?_, ih (Nat.le_of_succ_le hm), pow_succ]
    · ring
    · rw [hcopy m (Nat.le_of_succ_le hm), H.hub_t m hm]
    · rw [show base + m + 1 = base + (m + 1) by ring, hcopy (m + 1) hm, H.hub_f m]

/-! ### The rows of the thread are neutral -/

/-- The degrees of the thread rows: `ρ_m` gains `ℓ` at the step `m + 1` (as the row `r`) and
`ℓ` at the step `m` (as the new row `r'`). -/
theorem rowDeg_thread_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {n base : ℕ} {H : History κ R n base}
    (hT : Threaded H) (m : ℕ) :
    ∀ j ≤ n, rowDeg ℓ (H.N j) (base + m) =
      (if m < j then ℓ else 0) + (if 1 ≤ m ∧ m ≤ j then ℓ else 0) := by
  intro j hj
  induction j with
  | zero =>
    rw [rowDeg_eq_zero ℓ fun p hp y hy => ?_]
    · simp only [Nat.not_lt_zero, ite_false]
      split_ifs with h
      · omega
      · rfl
    · have := hT.old p hp y.1 (edges_rows hy)
      omega
  | succ j ih =>
    rw [rowDeg_step ℓ hℓ (H.step j hj) (base + m), ih (Nat.le_of_succ_le hj)]
    split_ifs <;> omega

/-- **An inner row of the thread has degree `2ℓ`.** -/
theorem rowDeg_thread {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {n base : ℕ} {H : History κ R n base}
    (hT : Threaded H) {m : ℕ} (h1 : 0 < m) (hm : m < n) :
    rowDeg ℓ (H.N n) (base + m) = 2 * ℓ := by
  rw [rowDeg_thread_le hℓ hT m n le_rfl]
  split_ifs <;> omega

/-! ### The threaded value with the twins -/

/-- The moments of the inner rows `ρ_1, …, ρ_{n-1}` of the thread, each with `t` twins with the
phases `ψ`, at its degree. -/
def threadRowMoments {tl n base : ℕ} (ℓ : ℕ) (ψ : ι → Fin tl → ℂ) (H : History κ R n base)
    (L : ℕ → ι) : ℂ :=
  ∏ m ∈ Finset.Ioo 0 n, moment (ψ (L (base + m))) (rowDeg ℓ (H.N n) (base + m))

theorem threadRowMoments_eq {tl n base ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ψ : ι → Fin tl → ℂ}
    (hψ : ∀ c τ, ψ c τ ^ ℓ = 1) {H : History κ R n base} (hT : Threaded H) (L : ℕ → ι) :
    threadRowMoments ℓ ψ H L = (tl : ℂ) ^ (n - 1) := by
  unfold threadRowMoments
  rw [Finset.prod_congr rfl fun m hm => by
    rw [rowDeg_thread hℓ hT (Finset.mem_Ioo.mp hm).1 (Finset.mem_Ioo.mp hm).2,
      moment_two_mul (hψ _)]]
  rw [Finset.prod_const, Nat.card_Ioo, Nat.sub_zero]

/-- **The value of the threaded network with the twins summed**, at the labels `Lold` of the old
rows and the classes `cl` of the columns: the sum over the labels `(y_m, u_m)` of the thread rows,
with the thread ends labelled `xt` and `xb`, of the inserted equalities, the moments of the inner
thread rows, and the contributions of the column vertices. -/
def threadValue {tw tl n base : ℕ} (H : History κ R n base) (ℓ : ℕ) (φ : ι → Fin tw → ℂ)
    (ψ : ι → Fin tl → ℂ) (Lold : ℕ → ι) (cl : κ → R.J) (xt xb : Lab k e) : ℂ :=
  ∑ y : Fin (n + 1) → Lab k e, ∑ u : Fin (n + 1) → Fin a,
    (if y 0 = xt ∧ y (Fin.last n) = xb then 1 else 0) *
      (∏ m : Fin (n + 1), tie (y m) (lbl (lab := lab) (fullLab lab base n Lold y u) (H.hub' m))) *
      threadRowMoments ℓ ψ H (fullLab lab base n Lold y u) *
      netContr R ℓ φ (fullLab lab base n Lold y u) cl (H.N n)

/-- **Theorem 29.2 on an extreme sector, at fixed old labels**: with the thread end `ρ_0`
labelled `σ(i_λ0)` (`σ` the identity or the antipode), the threaded value is
`t^(n-1) t̄^(n+1) (t' k 2^e)^n` times the value of `Γ`. -/
theorem threadValue_twist {σ : Lab k e → Lab k e} (T : Twist R σ) (hσ : ∀ i, (σ i).1 = i.1)
    (rigid : Rigid ρ σ) {tw tl n base ℓ : ℕ} (hℓ : 1 ≤ ℓ) {φ : ι → Fin tw → ℂ}
    (hφ : ∀ c τ, φ c τ ^ ℓ = 1) {ψ : ι → Fin tl → ℂ} (hψ : ∀ c τ, ψ c τ ^ ℓ = 1)
    {H : History κ R n base} (hT : Threaded H) (h0 : EmptyDeg ℓ (H.N 0)) (Lold : ℕ → ι)
    (cl : κ → R.J) (d : Lab k e) :
    threadValue H ℓ φ ψ Lold cl (σ (lbl (lab := lab) Lold (H.hub' 0)))
        (ystar σ H Lold d (Fin.last n)) =
      (tl : ℂ) ^ (n - 1) * (a : ℂ) ^ (n + 1) * ((tw * (k * 2 ^ e) : ℕ) : ℂ) ^ n *
        netContr R ℓ φ Lold cl (H.N 0) := by
  have hEn := emptyDeg_history hℓ H h0 n le_rfl
  have hys0 : ystar σ H Lold d 0 = σ (lbl (lab := lab) Lold (H.hub' 0)) := by
    simp only [ystar, Fin.val_zero]
    rw [ysAux_stable σ _ _ d (Nat.zero_lt_one) (by omega : 1 ≤ n + 1)]
    simp only [ysAux, lt_irrefl, ↓reduceIte, hT.hub0]
  -- every other thread labelling contributes zero
  have hzero : ∀ y, y ≠ (ystar σ H Lold d) → ∀ u, (if y 0 = σ (lbl (lab := lab) Lold (H.hub' 0)) ∧
      y (Fin.last n) = (ystar σ H Lold d) (Fin.last n) then (1 : ℂ) else 0) *
      (∏ m : Fin (n + 1), tie (y m) (lbl (lab := lab) (fullLab lab base n Lold y u) (H.hub' m))) *
      threadRowMoments ℓ ψ H (fullLab lab base n Lold y u) *
      netContr R ℓ φ (fullLab lab base n Lold y u) cl (H.N n) = 0 := by
    intro y hy u
    by_cases hi : y 0 = σ (lbl (lab := lab) Lold (H.hub' 0)) ∧
      y (Fin.last n) = (ystar σ H Lold d) (Fin.last n)
    · by_cases hv : netContr R ℓ φ (fullLab lab base n Lold y u) cl (H.N n) = 0
      · rw [hv, mul_zero]
      · exfalso
        apply hy
        refine eq_ystar σ hT Lold d (u := u) fun m => ?_
        have := (pairVal_eq_of_conn' (R := R) (cl := cl)
          (fun p hp P Q hc => partVal_ne_zero_of_netContr hφ _ cl hEn hv hp hc)
          (H.conn_chain m (Fin.is_le m))).symm
        simp only [pairVal] at this
        rw [lbl_fullLab_old hT.hub0] at this
        have e0 := lbl_fullLab_thread (lab := lab) (base := base) (Lold := Lold) (y := y) (u := u) 0
        have em := lbl_fullLab_thread (lab := lab) (base := base) (Lold := Lold) (y := y) (u := u) m
        simp only [Fin.val_zero, add_zero] at e0
        rw [em, e0, hi.1] at this
        exact rigid _ _ _ this
    · simp [hi]
  unfold threadValue
  rw [Finset.sum_eq_single (ystar σ H Lold d)
    (fun y _ hy => Finset.sum_eq_zero fun u _ => hzero y hy u) (by simp)]
  -- the copy labelling
  have hval : ∀ u : Fin (n + 1) → Fin a,
      (if (ystar σ H Lold d) 0 = σ (lbl (lab := lab) Lold (H.hub' 0)) ∧
          (ystar σ H Lold d) (Fin.last n) = (ystar σ H Lold d) (Fin.last n)
        then (1 : ℂ) else 0) *
      (∏ m : Fin (n + 1), tie ((ystar σ H Lold d) m)
        (lbl (lab := lab) (fullLab lab base n Lold (ystar σ H Lold d) u) (H.hub' m))) *
      threadRowMoments ℓ ψ H (fullLab lab base n Lold (ystar σ H Lold d) u) *
      netContr R ℓ φ (fullLab lab base n Lold (ystar σ H Lold d) u) cl (H.N n) =
        (tl : ℂ) ^ (n - 1) * ((tw * (k * 2 ^ e) : ℕ) : ℂ) ^ n *
          netContr R ℓ φ Lold cl (H.N 0) := by
    intro u
    have hties : ∏ m : Fin (n + 1), tie ((ystar σ H Lold d) m)
        (lbl (lab := lab) (fullLab lab base n Lold (ystar σ H Lold d) u) (H.hub' m)) = 1 := by
      refine Finset.prod_eq_one fun m _ => ?_
      rw [ystar_spec σ hT Lold d u m]
      simp [tie, hσ]
    rw [iteT ⟨hys0, rfl⟩, hties, one_mul, one_mul, threadRowMoments_eq hℓ hψ hT,
      netContr_history T hℓ hφ H _ cl ?_]
    · rw [netContr_congr φ cl fun p hp r hr => fullLab_old (hT.old p hp r hr)]
      ring
    · intro m hm
      have := ystar_spec σ hT Lold d u ⟨m, by omega⟩
      rw [show base + m = base + ((⟨m, by omega⟩ : Fin (n + 1)) : ℕ) from rfl,
        lbl_fullLab_thread]
      exact this
  rw [Finset.sum_congr rfl fun u _ => hval u]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-! ### After the outer sums, in the form of the paper -/

variable {Ω : Type} [Fintype Ω]

/-- The threaded value with the twins, after the outer sums with the weights `W` (the labels and
moments of the inner old rows, the classes of the columns, the third coordinates of the
terminals). -/
def compTw {tw tl n base : ℕ} (H : History κ R n base) (ℓ : ℕ) (φ : ι → Fin tw → ℂ)
    (ψ : ι → Fin tl → ℂ) (W : Ω → ℂ) (Lo : Ω → ℕ → ι) (clo : Ω → κ → R.J) (xt xb : Lab k e) : ℂ :=
  ∑ ω, W ω * threadValue H ℓ φ ψ (Lo ω) (clo ω) xt xb

/-- The value of `Γ` with the twins, after the same outer sums. -/
def compGw {tw n base : ℕ} (H : History κ R n base) (ℓ : ℕ) (φ : ι → Fin tw → ℂ) (W : Ω → ℂ)
    (Lo : Ω → ℕ → ι) (clo : Ω → κ → R.J) : ℂ :=
  ∑ ω, W ω * netContr R ℓ φ (Lo ω) (clo ω) (H.N 0)

include lab in
/-- `m / t̄ = k · 2^e`: the order `m` of the Hadamard factor is `k · 2^e · t̄`. -/
theorem natCast_mul_card (ha : 0 < a) (tw : ℕ) :
    ((tw * (k * 2 ^ e) : ℕ) : ℂ) = (tw : ℂ) * (Fintype.card ι : ℂ) / a := by
  have hcard : Fintype.card ι = k * 2 ^ e * a := by
    rw [Fintype.card_congr lab]
    simp [Fintype.card_prod, Lab]
  rw [hcard]
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp

/-- **Theorem 29.2 on the extreme sectors, with the multiplier of the paper**: for a twist `σ`
(the identity: every thread row a duplicate; the antipode: every thread row an opposite
duplicate), with the ends of the thread labelled `x₀` and `xₕ` at their hubs,
`T(σ x₀, σ xₕ) = C · F` with `C = t^(n-1) t̄^(n+1) (t' m / t̄)^n` for the scalar `1`, `n` steps,
`t` and `t'` twins on the left and on the right, `t̄` copies, and `m` the order of the Hadamard
factor. -/
theorem compTw_pure {σ : Lab k e → Lab k e} (T : Twist R σ) (hσ : ∀ i, (σ i).1 = i.1)
    (rigid : Rigid ρ σ) {tw tl n base ℓ : ℕ} (hℓ : 1 ≤ ℓ) {φ : ι → Fin tw → ℂ}
    (hφ : ∀ c τ, φ c τ ^ ℓ = 1) {ψ : ι → Fin tl → ℂ} (hψ : ∀ c τ, ψ c τ ^ ℓ = 1)
    {H : History κ R n base} (h0 : EmptyDeg ℓ (H.N 0)) (ha : 0 < a) {W : Ω → ℂ}
    {Lo : Ω → ℕ → ι} {clo : Ω → κ → R.J} {x₀ xh : Lab k e} (hE : Ends H Lo x₀ xh) :
    compTw H ℓ φ ψ W Lo clo (σ x₀) (σ xh) =
      threadMultiplier tl tw a (Fintype.card ι) n * compGw H ℓ φ W Lo clo := by
  unfold compTw compGw threadMultiplier
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hlast : ystar σ H (Lo ω) x₀ (Fin.last n) = σ xh := by
    have := ystar_spec σ hE.threaded (Lo ω) x₀ (u := fun _ => (lab (Lo ω 0)).2) (Fin.last n)
    rw [this, Fin.val_last, lbl_fullLab_old hE.threaded.hubh, hE.lblh]
  have := threadValue_twist T hσ rigid hℓ hφ hψ hE.threaded h0 (Lo ω) (clo ω) x₀
  rw [hE.lbl0, hlast, natCast_mul_card (lab := lab) ha] at this
  rw [this]
  ring

/-- **The extreme sector `δ = δ' = 0`**: every thread row a duplicate. -/
theorem compTw_copy (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) {tw tl n base ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ ℓ = 1) {ψ : ι → Fin tl → ℂ}
    (hψ : ∀ c τ, ψ c τ ^ ℓ = 1) {H : History κ R n base} (h0 : EmptyDeg ℓ (H.N 0)) (ha : 0 < a)
    {W : Ω → ℂ} {Lo : Ω → ℕ → ι} {clo : Ω → κ → R.J} {x₀ xh : Lab k e}
    (hE : Ends H Lo x₀ xh) :
    compTw H ℓ φ ψ W Lo clo x₀ xh =
      threadMultiplier tl tw a (Fintype.card ι) n * compGw H ℓ φ W Lo clo :=
  compTw_pure (σ := id) (Twist.copy R) (fun _ => rfl) (rigid_id hρ) hℓ hφ hψ h0 ha hE

/-- **The extreme sector `δ = δ' = 1`**: every thread row an opposite duplicate. -/
theorem compTw_anti (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) {tw tl n base ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ ℓ = 1) {ψ : ι → Fin tl → ℂ}
    (hψ : ∀ c τ, ψ c τ ^ ℓ = 1) {H : History κ R n base} (h0 : EmptyDeg ℓ (H.N 0)) (ha : 0 < a)
    {W : Ω → ℂ} {Lo : Ω → ℕ → ι} {clo : Ω → κ → R.J} {x₀ xh : Lab k e}
    (hE : Ends H Lo x₀ xh) :
    compTw H ℓ φ ψ W Lo clo (anti x₀) (anti xh) =
      threadMultiplier tl tw a (Fintype.card ι) n * compGw H ℓ φ W Lo clo := by
  obtain ⟨T⟩ := Twist.exists_anti (R := R) hρ
  exact compTw_pure T (fun _ => rfl) (rigid_anti hρ) hℓ hφ hψ h0 ha hE

end SymPlGH.Paper.ThreadMultiplier
