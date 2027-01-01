module

public import SymPlGH.Hardness.Sorted.ThreadValue

/-!
# Thread: the threaded tensor

Theorem 29.2. The value of the threaded network with the
`K`-edges themselves (`netK`, each edge `K(r, c)^{(s)}`) factors as the
product of the `U`-factors and the ratio value (`netK_eq`). The
`U`-factors of a thread row cancel in pairs (the thread rows `ρ, ρ'` are joined
to `c^L` and to `c`, two parts of one column, by edges of opposite signs), so they are unchanged by every
stage (`netU_step`).

The threaded tensor at fixed labels of the old rows and fixed column
classes sums the labels `(y_m, u_m)` of the thread rows `ρ_0, …, ρ_h`, with
the block ties `E(ρ_m, λ_m)` and with the labels `x_t`, `x_b` of the thread
ends prescribed (`threadSum`).

* `threadSum_eq_zero`: **(i)** it vanishes unless
  `R̃(i_λ0, x_t) = R̃(i_λh, x_b)` (equal weights of `δ_0` and `δ_h`).
* `threadSum_twist`: **(ii)** on the extreme sectors (`x_t = i_λ0`,
  respectively `x_t = S i_λ0`) it is `a^{h+1} n^h` times the value of `G`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel
open scoped ComplexConjugate BigOperators

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K)

/-- The `U`-factor of an edge. -/
def uev (L : ℕ → ι) (j : R.J) (x : Edge) : ℂ := sgn x.2 (R.U (L x.1) j)

/-- The `K`-factor of an edge at the column `c`. -/
def kev (K : Matrix ι ι ℂ) (L : ℕ → ι) (c : ι) (x : Edge) : ℂ := sgn x.2 (K (L x.1) c)

/-- The `U`-factors of a part. -/
def partU (L : ℕ → ι) (cl : κ → R.J) : Part ι κ → ℂ
  | .trunk col _ es => (es.map (uev R L (cl col))).prod
  | .empty col _ e₁ e₂ e₃ e₄ =>
      uev R L (cl col) e₁ * uev R L (cl col) e₂ * uev R L (cl col) e₃ * uev R L (cl col) e₄

/-- The vertex function of a part with the `K`-edges. -/
def partK (L : ℕ → ι) (cl : κ → R.J) : Part ι κ → ℂ
  | .trunk col fld es => ∑ c ∈ cols R (cl col), fld c * (es.map (kev K L c)).prod
  | .empty col _ e₁ e₂ e₃ e₄ => ∑ c ∈ cols R (cl col), kev K L c e₁ * kev K L c e₂ * kev K L c e₃ * kev K L c e₄

/-- The product of the `U`-weights of the parts of a network. -/
def netU (L : ℕ → ι) (cl : κ → R.J) (N : List (Part ι κ)) : ℂ := (N.map (partU R L cl)).prod

/-- **The value of a network of `K`-edges** at full row labels `L` and
column classes `cl`. -/
def netK (L : ℕ → ι) (cl : κ → R.J) (N : List (Part ι κ)) : ℂ := (N.map (partK R L cl)).prod

/-- The labels `i = (g, x)` of the rows. -/
def lbl (L : ℕ → ι) (r : ℕ) : Lab k e := (lab (L r)).1

/-- Each `K`-edge value factors into its `U`-value and its `V`-value at a column of the class. -/
theorem kev_eq (L : ℕ → ι) {j : R.J} {c : ι} (hc : c ∈ cols R j) (x : Edge) :
    kev K L c x = uev R L j x * ev R (lbl (lab := lab) L) j c x := by
  have hcj : R.cls c = j := by simpa [cols] using hc
  simp only [kev, uev, ev, lbl, R.fact, hcj, sgn_mul]

/-- The `K`-value of a part factors into its `U`-value and its `V`-value. -/
theorem partK_eq (L : ℕ → ι) (cl : κ → R.J) (p : Part ι κ) :
    partK R L cl p = partU R L cl p * partVal R (lbl (lab := lab) L) cl p := by
  cases p with
  | trunk col fld es =>
    simp only [partK, partU, partVal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [List.map_congr_left fun x _ => kev_eq R L hc x, List.prod_map_mul]
    ring
  | empty col fz e₁ e₂ e₃ e₄ =>
    simp only [partK, partU, partVal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [kev_eq R L hc]
    ring

/-- The `K`-value of the network factors into its `U`-value and its `V`-value. -/
theorem netK_eq (L : ℕ → ι) (cl : κ → R.J) (N : List (Part ι κ)) :
    netK R L cl N = netU R L cl N * netVal R (lbl (lab := lab) L) cl N := by
  simp only [netK, netU, netVal]
  rw [List.map_congr_left fun p _ => partK_eq R L cl p, List.prod_map_mul]

/-- The `U`-values of the two signs of an edge cancel. -/
theorem uev_cancel (L : ℕ → ι) (j : R.J) (r : ℕ) (s : Bool) :
    uev R L j (r, s) * uev R L j (r, !s) = 1 :=
  sgn_mul_sgn_not s (R.U_unit _ _)

/-- **The `U`-factors are unchanged by a stage** (for Theorem 29.2). -/
theorem netU_step (L : ℕ → ι) (cl : κ → R.J) {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ}
    (hs : Step N N' f t r r') : netU R L cl N' = netU R L cl N := by
  have pairs : ∀ j : R.J, uev R L j (r', f.2) * uev R L j (r, t.2) *
      (uev R L j t * uev R L j (r, !t.2) * uev R L j (r', !f.2) * uev R L j f) =
      uev R L j f * uev R L j t := by
    intro j
    have h1 := uev_cancel R L j r t.2
    have h2 := uev_cancel R L j r' f.2
    linear_combination (uev R L j f * uev R L j t * uev R L j (r', f.2) * uev R L j (r', !f.2)) *
      h1 + (uev R L j f * uev R L j t) * h2
  cases hs with
  | trunk hN hf ht =>
    rename_i rest col fld es
    simp only [netU]
    rw [((hN.map (partU R L cl))).prod_eq]
    simp only [List.map_cons, List.prod_cons, partU]
    have hp : es.Perm (f :: t :: (es.erase f).erase t) :=
      (List.perm_cons_erase hf).trans (List.Perm.cons f (List.perm_cons_erase ht))
    rw [(hp.map (uev R L (cl col))).prod_eq]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    have := pairs (cl col)
    linear_combination ((List.map (uev R L (cl col)) ((es.erase f).erase t)).prod *
      (List.map (partU R L cl) rest).prod) * this
  | empty hN hp hcol =>
    rename_i rest p col o₁ o₂
    simp only [netU]
    rw [((hN.map (partU R L cl))).prod_eq]
    simp only [List.map_cons, List.prod_cons]
    obtain ⟨fz, e₁, e₂, e₃, e₄, rfl⟩ := hcol
    have hval : partU R L cl (.empty col fz e₁ e₂ e₃ e₄) =
        uev R L (cl col) o₁ * uev R L (cl col) o₂ * (uev R L (cl col) f * uev R L (cl col) t) := by
      obtain ⟨col', h | h | h | h⟩ := hp <;> cases h <;> simp only [partU] <;> ring
    rw [hval]
    simp only [partU]
    have := pairs (cl col)
    linear_combination (uev R L (cl col) o₁ * uev R L (cl col) o₂ *
      (List.map (partU R L cl) rest).prod) * this

/-- The rows of a part. -/
def rowsOf : Part ι κ → List ℕ
  | .trunk _ _ es => es.map Prod.fst
  | .empty _ _ e₁ e₂ e₃ e₄ => [e₁.1, e₂.1, e₃.1, e₄.1]

/-- The `K`-network value depends on the row labels only at the rows of its parts. -/
theorem netK_congr (cl : κ → R.J) {N : List (Part ι κ)} {L L' : ℕ → ι}
    (h : ∀ p ∈ N, ∀ r ∈ rowsOf p, L r = L' r) : netK R L cl N = netK R L' cl N := by
  simp only [netK]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hr := h p hp
  cases p with
  | trunk col fld es =>
    simp only [partK]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    refine List.map_congr_left fun x hx => ?_
    simp only [kev, hr x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)]
  | empty col fz e₁ e₂ e₃ e₄ =>
    simp only [partK, kev, rowsOf] at hr ⊢
    rw [hr e₁.1 (by simp), hr e₂.1 (by simp), hr e₃.1 (by simp), hr e₄.1 (by simp)]

variable {R}

namespace History

variable {h base : ℕ} (H : History κ R h base)

/-- The `U`-value of the network is the same at every stage of the history. -/
theorem netU_eq (L : ℕ → ι) (cl : κ → R.J) : netU R L cl (H.N h) = netU R L cl (H.N 0) := by
  suffices ∀ m ≤ h, netU R L cl (H.N m) = netU R L cl (H.N 0) from this h le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih => rw [netU_step R L cl (H.step m hm), ih (Nat.le_of_succ_le hm)]

end History

/-- The side conditions of the threaded gadget used for its value: the
network of `G` lives on the old rows `r < base`, every hub is an old row or
an earlier thread row, and the two thread ends are tied to old rows. -/
structure Threaded {h base : ℕ} (H : History κ R h base) : Prop where
  old : ∀ p ∈ H.N 0, ∀ r ∈ rowsOf p, r < base
  hub_lt : ∀ m ≤ h, H.hub' m < base + m
  hub0 : H.hub' 0 < base
  hubh : H.hub' h < base

variable {h base : ℕ}

/-- The full row labels: the old rows from `Lold`, the thread row `ρ_m`
from `(y_m, u_m)`. -/
def fullLab (lab : ι ≃ Lab k e × Fin a) (base h : ℕ) (Lold : ℕ → ι) (y : Fin (h + 1) → Lab k e)
    (u : Fin (h + 1) → Fin a) (n : ℕ) : ι :=
  if hn : base ≤ n ∧ n - base < h + 1 then lab.symm (y ⟨n - base, hn.2⟩, u ⟨n - base, hn.2⟩)
  else Lold n

/-- The full labelling agrees with the old labelling below the base. -/
theorem fullLab_old {Lold : ℕ → ι} {y : Fin (h + 1) → Lab k e} {u : Fin (h + 1) → Fin a} {n : ℕ}
    (hn : n < base) : fullLab lab base h Lold y u n = Lold n := by
  simp [fullLab, show ¬ base ≤ n by omega]

/-- The label of the full labelling at a thread row is the thread label. -/
theorem lbl_fullLab_thread {Lold : ℕ → ι} {y : Fin (h + 1) → Lab k e} {u : Fin (h + 1) → Fin a}
    (m : Fin (h + 1)) : lbl (lab := lab) (fullLab lab base h Lold y u) (base + m) = y m := by
  simp [lbl, fullLab, Fin.is_le m]

/-- The label of the full labelling agrees with that of the old labelling below the base. -/
theorem lbl_fullLab_old {Lold : ℕ → ι} {y : Fin (h + 1) → Lab k e} {u : Fin (h + 1) → Fin a}
    {n : ℕ} (hn : n < base) :
    lbl (lab := lab) (fullLab lab base h Lold y u) n = lbl (lab := lab) Lold n := by
  simp [lbl, fullLab_old hn]

/-- The block tie `E` on labels: `[g = g']`. -/
def tie (i i' : Lab k e) : ℂ := if i.1 = i'.1 then 1 else 0

/-- **The threaded tensor** at fixed old labels and column classes: the sum
over the labels of the thread rows with the block ties, the thread ends
labelled `x_t` (at `ρ_0`) and `x_b` (at `ρ_h`). -/
def threadSum (H : History κ R h base) (Lold : ℕ → ι) (cl : κ → R.J) (xt xb : Lab k e) : ℂ :=
  ∑ y : Fin (h + 1) → Lab k e, ∑ u : Fin (h + 1) → Fin a,
    (if y 0 = xt ∧ y (Fin.last h) = xb then 1 else 0) *
      (∏ m : Fin (h + 1), tie (y m) (lbl (lab := lab) (fullLab lab base h Lold y u) (H.hub' m))) *
      netK R (fullLab lab base h Lold y u) cl (H.N h)

/-- **For Theorem 29.2**: the threaded tensor vanishes unless the
differences at the two thread ends have equal weight. -/
theorem threadSum_eq_zero {H : History κ R h base} (hT : Threaded H) (Lold : ℕ → ι) (cl : κ → R.J)
    {xt xb : Lab k e}
    (hne : cubeT ρ (lbl (lab := lab) Lold (H.hub' h)) xb ≠ cubeT ρ (lbl (lab := lab) Lold (H.hub' 0)) xt) :
    threadSum H Lold cl xt xb = 0 := by
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun u _ => ?_
  by_cases hi : y 0 = xt ∧ y (Fin.last h) = xb
  · rw [netK_eq]
    by_cases hv : netVal R (lbl (lab := lab) (fullLab lab base h Lold y u)) cl (H.N h) = 0
    · rw [hv]; ring
    · exfalso
      have := H.pairVal_eq _ cl hv h le_rfl
      simp only [pairVal] at this
      rw [lbl_fullLab_old hT.hubh, lbl_fullLab_old hT.hub0] at this
      have e0 := lbl_fullLab_thread (lab := lab) (base := base) (Lold := Lold) (y := y) (u := u) 0
      have eh := lbl_fullLab_thread (lab := lab) (base := base) (Lold := Lold) (y := y) (u := u) (Fin.last h)
      simp only [Fin.val_zero, add_zero, Fin.val_last] at e0 eh
      rw [eh, e0, hi.1, hi.2] at this
      exact hne this
  · simp [hi]

/-! ### The extreme sectors -/

/-- The labels of the thread rows at a (twisted) copy, by recursion along
the thread: `y_m = σ(i_λm)`, where the hub `λ_m` is an old row or an earlier
thread row. -/
def ysAux (σ : Lab k e → Lab k e) (lO : ℕ → Lab k e) (hub : ℕ → ℕ) (base : ℕ) (d : Lab k e) :
    ℕ → ℕ → Lab k e
  | 0 => fun _ => d
  | m + 1 => fun i => if i < m then ysAux σ lO hub base d m i
      else σ (if hub m < base then lO (hub m) else ysAux σ lO hub base d m (hub m - base))

/-- The auxiliary end labels at an index are stable once computed. -/
theorem ysAux_stable (σ : Lab k e → Lab k e) (lO : ℕ → Lab k e) (hub : ℕ → ℕ) (d : Lab k e)
    {i m m' : ℕ} (him : i < m) (hmm : m ≤ m') :
    ysAux σ lO hub base d m' i = ysAux σ lO hub base d m i := by
  induction m', hmm using Nat.le_induction with
  | base => rfl
  | succ m' hle ih => simp only [ysAux, show i < m' by omega, ↓reduceIte, ih]

/-- The copy labels of the thread rows. -/
def ystar (σ : Lab k e → Lab k e) (H : History κ R h base) (Lold : ℕ → ι) (d : Lab k e) :
    Fin (h + 1) → Lab k e :=
  fun i => ysAux σ (lbl (lab := lab) Lold) H.hub' base d (h + 1) i

/-- The twisted end labels are the twist of the labels of the full labelling at the hubs. -/
theorem ystar_spec (σ : Lab k e → Lab k e) {H : History κ R h base} (hT : Threaded H)
    (Lold : ℕ → ι) (d : Lab k e) (u : Fin (h + 1) → Fin a) (m : Fin (h + 1)) :
    ystar σ H Lold d m =
      σ (lbl (lab := lab) (fullLab lab base h Lold (ystar σ H Lold d) u) (H.hub' m)) := by
  have hm := Fin.is_le m
  simp only [ystar]
  rw [ysAux_stable σ _ _ d (Nat.lt_succ_self m) (by omega : (m : ℕ) + 1 ≤ h + 1)]
  simp only [ysAux, lt_irrefl, ↓reduceIte]
  congr 1
  by_cases hb : H.hub' m < base
  · rw [iteT hb, lbl_fullLab_old hb]
  · rw [iteF hb]
    have hlt := hT.hub_lt m hm
    obtain ⟨j, hj⟩ : ∃ j, H.hub' m = base + j := ⟨H.hub' m - base, by omega⟩
    have hjm : j < m := by omega
    rw [hj, show base + j = base + ((⟨j, by omega⟩ : Fin (h + 1)) : ℕ) from rfl,
      lbl_fullLab_thread]
    simp only [ystar, Nat.add_sub_cancel_left]
    exact (ysAux_stable σ _ _ d hjm (by omega)).symm

/-- Labels satisfying the twisted thread recursion are the twisted end labels. -/
theorem eq_ystar (σ : Lab k e → Lab k e) {H : History κ R h base} (hT : Threaded H)
    (Lold : ℕ → ι) (d : Lab k e) {y : Fin (h + 1) → Lab k e} {u : Fin (h + 1) → Fin a}
    (hy : ∀ m : Fin (h + 1), y m = σ (lbl (lab := lab) (fullLab lab base h Lold y u) (H.hub' m))) :
    y = ystar σ H Lold d := by
  funext m
  obtain ⟨m, hm⟩ := m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [hy ⟨m, hm⟩, ystar_spec σ hT Lold d u ⟨m, hm⟩]
    congr 1
    by_cases hb : H.hub' m < base
    · rw [lbl_fullLab_old hb, lbl_fullLab_old hb]
    · have hlt := hT.hub_lt m (by omega)
      obtain ⟨j, hj⟩ : ∃ j, H.hub' m = base + j := ⟨H.hub' m - base, by omega⟩
      have hjm : j < m := by omega
      rw [hj, show base + j = base + ((⟨j, by omega⟩ : Fin (h + 1)) : ℕ) from rfl,
        lbl_fullLab_thread, lbl_fullLab_thread]
      exact ih j hjm (by omega)

/-- `σ` determines the label from one value of `R̃` (the identity at the
value `1`, the antipode at the value `∏ ρ_t`). -/
def Rigid (ρ : Fin e → ℝ) (σ : Lab k e → Lab k e) : Prop :=
  ∀ i i₀ j : Lab k e, cubeT ρ i j = cubeT ρ i₀ (σ i₀) → j = σ i

/-- For parameters in `(0, 1)`, the identity twist is rigid. -/
theorem rigid_id (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) : Rigid (k := k) ρ id := by
  intro i i₀ j h
  have h1 : cubeT ρ i₀ (id i₀) = 1 := by simp [cubeT, frameTable]
  rw [h1] at h
  simp only [cubeT] at h
  split_ifs at h with hg
  · have hr : frameTable ρ i.2 j.2 = 1 := by exact_mod_cast h
    have hall := (prod_eq_one_iff_of_unit_interval (fun t => if i.2 t = j.2 t then 1 else ρ t)
      (fun t => by split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨(hρ t).1.le, (hρ t).2.le⟩])).mp hr
    have hx : i.2 = j.2 := funext fun t => by
      have := hall t
      by_contra hne
      simp only [hne, ↓reduceIte] at this
      exact (hρ t).2.ne this
    exact (Prod.ext hg hx).symm
  · exact absurd h zero_ne_one

/-- For parameters in `(0, 1)`, the antipodal twist is rigid. -/
theorem rigid_anti (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) : Rigid (k := k) ρ anti := by
  intro i i₀ j h
  rw [cubeT_anti] at h
  exact eq_anti_of_cubeT hρ h

/-- **For Theorem 29.2**: on an extreme sector (the thread end `ρ_0`
labelled `σ(i_λ0)` with `σ` the identity or the antipode) the threaded
tensor is `a^{h+1} n^h` times the value of `G`. -/
theorem threadSum_twist {σ : Lab k e → Lab k e} (T : Twist R σ) (hσ : ∀ i, (σ i).1 = i.1)
    (rigid : Rigid ρ σ) {H : History κ R h base} (hT : Threaded H) (Lold : ℕ → ι)
    (cl : κ → R.J) (d : Lab k e) :
    threadSum H Lold cl (σ (lbl (lab := lab) Lold (H.hub' 0))) (ystar σ H Lold d (Fin.last h)) =
      (a : ℂ) ^ (h + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ h * netK R Lold cl (H.N 0) := by
  have hys0 : ystar σ H Lold d 0 = σ (lbl (lab := lab) Lold (H.hub' 0)) := by
    simp only [ystar, Fin.val_zero]
    rw [ysAux_stable σ _ _ d (Nat.zero_lt_one) (by omega : 1 ≤ h + 1)]
    simp only [ysAux, lt_irrefl, ↓reduceIte, hT.hub0]
  -- every other thread labelling contributes zero
  have hzero : ∀ y, y ≠ (ystar σ H Lold d) → ∀ u, (if y 0 = σ (lbl (lab := lab) Lold (H.hub' 0)) ∧
      y (Fin.last h) = (ystar σ H Lold d) (Fin.last h) then (1 : ℂ) else 0) *
      (∏ m : Fin (h + 1), tie (y m) (lbl (lab := lab) (fullLab lab base h Lold y u) (H.hub' m))) *
      netK R (fullLab lab base h Lold y u) cl (H.N h) = 0 := by
    intro y hy u
    by_cases hi : y 0 = σ (lbl (lab := lab) Lold (H.hub' 0)) ∧ y (Fin.last h) = (ystar σ H Lold d) (Fin.last h)
    · rw [netK_eq]
      by_cases hv : netVal R (lbl (lab := lab) (fullLab lab base h Lold y u)) cl (H.N h) = 0
      · rw [hv]; ring
      · exfalso
        apply hy
        refine eq_ystar σ hT Lold d (u := u) fun m => ?_
        have := H.pairVal_eq _ cl hv m (Fin.is_le m)
        simp only [pairVal] at this
        rw [lbl_fullLab_old hT.hub0] at this
        have e0 := lbl_fullLab_thread (lab := lab) (base := base) (Lold := Lold) (y := y) (u := u) 0
        have em := lbl_fullLab_thread (lab := lab) (base := base) (Lold := Lold) (y := y) (u := u) m
        simp only [Fin.val_zero, add_zero] at e0
        rw [em, e0, hi.1] at this
        exact rigid _ _ _ this
    · simp [hi]
  unfold threadSum
  rw [Finset.sum_eq_single (ystar σ H Lold d) (fun y _ hy => Finset.sum_eq_zero fun u _ => hzero y hy u)
    (by simp)]
  -- the copy labelling
  have hval : ∀ u : Fin (h + 1) → Fin a,
      (if (ystar σ H Lold d) 0 = σ (lbl (lab := lab) Lold (H.hub' 0)) ∧ (ystar σ H Lold d) (Fin.last h) = (ystar σ H Lold d) (Fin.last h)
        then (1 : ℂ) else 0) *
      (∏ m : Fin (h + 1), tie ((ystar σ H Lold d) m) (lbl (lab := lab) (fullLab lab base h Lold (ystar σ H Lold d) u) (H.hub' m))) *
      netK R (fullLab lab base h Lold (ystar σ H Lold d) u) cl (H.N h) =
        ((k * 2 ^ e : ℕ) : ℂ) ^ h * netK R Lold cl (H.N 0) := by
    intro u
    have hties : ∏ m : Fin (h + 1),
        tie ((ystar σ H Lold d) m) (lbl (lab := lab) (fullLab lab base h Lold (ystar σ H Lold d) u) (H.hub' m)) = 1 := by
      refine Finset.prod_eq_one fun m _ => ?_
      rw [ystar_spec σ hT Lold d u m]
      simp [tie, hσ]
    rw [iteT ⟨hys0, rfl⟩, hties, one_mul, one_mul, netK_eq, H.netU_eq,
      H.netVal_eq T _ cl ?_]
    · rw [← mul_assoc, mul_comm (netU _ _ _ _), mul_assoc, ← netK_eq]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      exact netK_congr R cl fun p hp r hr => fullLab_old (hT.old p hp r hr)
    · intro m hm
      have := ystar_spec σ hT Lold d u ⟨m, by omega⟩
      rw [show base + m = base + ((⟨m, by omega⟩ : Fin (h + 1)) : ℕ) from rfl,
        lbl_fullLab_thread]
      exact this
  rw [Finset.sum_congr rfl fun u _ => hval u]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

end SymPlGH.Hardness.Sorted.Thread
