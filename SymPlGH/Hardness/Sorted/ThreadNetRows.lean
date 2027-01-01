module

public import SymPlGH.Hardness.Sorted.ThreadNetBasic

/-!
# Thread: the compressed tensor as a sum over the colours of the rows

Theorem 29.2. The compressed threaded tensor
`compT` at the block `l` sums the labels of the inner old rows, the
coordinates `u` of the terminals `r₁, r₂` (whose labels are `(l, x₁)`,
`(l, x₂)`), the labels `(y_m, u_m)` of the thread rows with `y_0 = x_t`,
`y_h = x_b`, and the column classes. Each such choice is one colouring
`g` of the rows `RowIx` by native colours (`rowAssign`), and the choices
are exactly the colourings whose four port rows `r₁, ρ_0, r₂, ρ_h` carry
the labels `(l, x₁), (l, x_t), (l, x₂), (l, x_b)` (`sum_rowAssign`). With
the column classes summed (`sum_cl_prod`), `compT` is the sum over these
colourings `g` of the row weights, the block ties and the sum over the
colours of the parts with one class on every column (`compT_eq_rows`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel
open scoped BigOperators

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} (O : OldRows ι) {h : ℕ}

/-- The ports of the threaded gadget in the crossing order:
`r₁, ρ_0, r₂, ρ_h`. -/
def canonRow (O : OldRows ι) (h : ℕ) : Fin 4 → RowIx O.base h :=
  ![.inl ⟨O.r₁, O.r₁_lt⟩, .inr 0, .inl ⟨O.r₂, O.r₂_lt⟩, .inr (Fin.last h)]

/-- The free labels of the rows: the inner old rows, the coordinates of
the two terminals, the labels of the thread rows. -/
abbrev RowLab (O : OldRows ι) (h : ℕ) (k e a : ℕ) : Type :=
  (O.Inner → ι) × (Fin a × Fin a) × (Fin (h + 1) → Lab k e) × (Fin (h + 1) → Fin a)

/-- **The colouring of the rows** given by the free labels at the block `l`,
the terminals labelled `(l, x₁)`, `(l, x₂)`. -/
def rowAssign (lab : ι ≃ Lab k e × Fin a) (l : Fin k) (x₁ x₂ : Fin e → Bool)
    (w : RowLab O h k e a) : RowIx O.base h → ι
  | .inl r => if r.val = O.r₁ then lab.symm ((l, x₁), w.2.1.1)
      else if r.val = O.r₂ then lab.symm ((l, x₂), w.2.1.2)
      else if hr : r.val ≠ O.r₁ ∧ r.val ≠ O.r₂ then w.1 ⟨r, hr⟩ else lab.symm ((l, x₁), w.2.1.1)
  | .inr m => lab.symm (w.2.2.1 m, w.2.2.2 m)

/-- The rows of a colouring of `RowIx`, as a function of the row number. -/
def rowFun (g : RowIx O.base h → ι) (n : ℕ) : ι := g (rowOfNat O.base h n)

/-- Converting a number in range to a row index and back gives the number. -/
theorem rowNat_rowOfNat {base h n : ℕ} (hn : n < base + h + 1) :
    rowNat (rowOfNat base h n) = n := by
  unfold rowOfNat
  split_ifs with h1
  · rfl
  · simp only [rowNat]; omega

/-- The full labelling at a row number is the row assignment at that row. -/
theorem fullLab_rowNat (l : Fin k) (x₁ x₂ : Fin e → Bool) (ω : OuterLab R O κ)
    (yv : Fin (h + 1) → Lab k e) (uv : Fin (h + 1) → Fin a) (q : RowIx O.base h) :
    fullLab lab O.base h (outerLo R O l x₁ x₂ ω) yv uv (rowNat q) =
      rowAssign O lab l x₁ x₂ (ω.1, ω.2.2, yv, uv) q := by
  cases q with
  | inl r =>
    rw [rowNat, fullLab_old r.isLt]
    simp only [outerLo, rowAssign, r.isLt, true_and]
  | inr m =>
    have hm := m.isLt
    simp only [rowNat, fullLab, rowAssign, le_add_iff_nonneg_right, zero_le, Nat.add_sub_cancel_left,
      true_and, hm, ↓reduceDIte, Fin.eta]

/-- The labels read back from a colouring of the rows. -/
def rowPre (g : RowIx O.base h → ι) : RowLab O h k e a :=
  (fun r => g (.inl r.1), ((lab (g (.inl ⟨O.r₁, O.r₁_lt⟩))).2, (lab (g (.inl ⟨O.r₂, O.r₂_lt⟩))).2),
    fun m => (lab (g (.inr m))).1, fun m => (lab (g (.inr m))).2)

/-- The port condition: the four port rows carry the labels
`(l, lb 0), …, (l, lb 3)` in the order `r₁, ρ_0, r₂, ρ_h`. -/
def PortLab (l : Fin k) (lb : Fin 4 → (Fin e → Bool)) (g : RowIx O.base h → ι) : Prop :=
  ∀ p : Fin 4, (lab (g (canonRow O h p))).1 = (l, lb p)

instance (l : Fin k) (lb : Fin 4 → (Fin e → Bool)) (g : RowIx O.base h → ι) :
    Decidable (PortLab O (lab := lab) l lb g) := by
  unfold PortLab; infer_instance

/-- The row assignment of `w` is `g` and `w` has row labels `(l, lb 1)` at stage zero and `(l, lb
    3)` at the last stage exactly when `g` has the port labels of `l` and `lb` and `w` is the row
    data of `g`. -/
theorem rowAssign_iff (l : Fin k) (lb : Fin 4 → (Fin e → Bool)) (w : RowLab O h k e a)
    (g : RowIx O.base h → ι) :
    (rowAssign O lab l (lb 0) (lb 2) w = g ∧ (w.2.2.1 0 = (l, lb 1) ∧ w.2.2.1 (Fin.last h) = (l, lb 3))) ↔
      (PortLab O (lab := lab) l lb g ∧ w = rowPre O (lab := lab) g) := by
  have r12 := O.r₁_ne
  constructor
  · rintro ⟨rfl, h0, hh⟩
    refine ⟨fun p => ?_, ?_⟩
    · fin_cases p <;> simp [canonRow, rowAssign, h0, hh, r12.symm]
    · obtain ⟨gi, ⟨u₁, u₂⟩, yv, uv⟩ := w
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · funext r
        simp [rowPre, rowAssign, r.2.1, r.2.2]
      · simp [rowPre, rowAssign, r12.symm]
      · funext m; simp [rowPre, rowAssign]
      · funext m; simp [rowPre, rowAssign]
  · rintro ⟨hP, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · funext q
      cases q with
      | inl r =>
        simp only [rowAssign, rowPre]
        by_cases h1 : r.val = O.r₁
        · have er : r = ⟨O.r₁, O.r₁_lt⟩ := Fin.ext h1
          subst er
          have e1 : (lab (g (.inl ⟨O.r₁, O.r₁_lt⟩))).1 = (l, lb 0) := hP 0
          simp only [↓reduceIte]
          rw [← e1, Prod.mk.eta, Equiv.symm_apply_apply]
        · by_cases h2 : r.val = O.r₂
          · have er : r = ⟨O.r₂, O.r₂_lt⟩ := Fin.ext h2
            subst er
            have e2 : (lab (g (.inl ⟨O.r₂, O.r₂_lt⟩))).1 = (l, lb 2) := hP 2
            simp only [h1, ↓reduceIte]
            rw [← e2, Prod.mk.eta, Equiv.symm_apply_apply]
          · simp [h1, h2]
      | inr m => simp [rowAssign, rowPre]
    · have := hP 1; simpa [canonRow, rowPre] using this
    · have := hP 3; simpa [canonRow, rowPre] using this

/-- **The free labels are the colourings of the rows with the port
labels.** -/
theorem sum_rowAssign (l : Fin k) (lb : Fin 4 → (Fin e → Bool)) (F : (RowIx O.base h → ι) → ℂ) :
    ∑ w : RowLab O h k e a, (if w.2.2.1 0 = (l, lb 1) ∧ w.2.2.1 (Fin.last h) = (l, lb 3) then 1 else 0) *
        F (rowAssign O lab l (lb 0) (lb 2) w) =
      ∑ g : RowIx O.base h → ι, (if PortLab O (lab := lab) l lb g then 1 else 0) * F g := by
  have step : ∀ w : RowLab O h k e a,
      (if w.2.2.1 0 = (l, lb 1) ∧ w.2.2.1 (Fin.last h) = (l, lb 3) then (1 : ℂ) else 0) *
        F (rowAssign O lab l (lb 0) (lb 2) w) =
      ∑ g : RowIx O.base h → ι, (if rowAssign O lab l (lb 0) (lb 2) w = g ∧
        (w.2.2.1 0 = (l, lb 1) ∧ w.2.2.1 (Fin.last h) = (l, lb 3)) then 1 else 0) * F g := by
    intro w
    simp_rw [ite_and, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_congr _ _ step]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun g => ?_
  classical
  by_cases hP : PortLab O (lab := lab) l lb g
  · rw [ite_eq_left hP, one_mul]
    rw [Fintype.sum_congr _ _ fun w => by
      rw [if_congr ((rowAssign_iff O l lb w g).trans (and_iff_right hP)) rfl rfl]]
    simp
  · rw [ite_eq_right hP, zero_mul]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [ite_eq_right fun hA => hP ((rowAssign_iff O l lb w g).mp hA).1, zero_mul]

/-! ### The compressed tensor over the rows -/

/-- The weight of a row: the row weight of an inner old row, `1` at the
terminals and the thread rows. -/
def rowW (q : RowIx O.base h) (c : ι) : ℂ :=
  match q with
  | .inl r => if r.val ≠ O.r₁ ∧ r.val ≠ O.r₂ then O.weight r c else 1
  | .inr _ => 1

variable [Fintype κ] [DecidableEq κ]

/-- The sum over the colours of the parts, with one class on every column,
of the fields and the `K`-factors of the parts, at the row colours `g`. -/
def partSum (H : History κ R h O.base) (g : RowIx O.base h → ι) : ℂ :=
  ∑ c : Fin (H.N h).length → ι,
    (if ∀ i j, (H.N h)[i].colOf = (H.N h)[j].colOf → R.cls (c i) = R.cls (c j) then 1 else 0) *
      ∏ i : Fin (H.N h).length, ((H.N h)[i].fldOf (c i) * ((H.N h)[i].edgesOf.map (kev K (rowFun O g) (c i))).prod)

/-- The value of a colouring of the rows: row weights, block ties, parts. -/
def rowVal (H : History κ R h O.base) (g : RowIx O.base h → ι) : ℂ :=
  (∏ q, rowW O q (g q)) *
    (∏ m : Fin (h + 1), tie (lab (g (.inr m))).1 (lab (g (rowOfNat O.base h (H.hub' m)))).1) *
      partSum O H g

/-- The outer weight is the product of the row weights of the row assignment. -/
theorem outerW_eq (x₁ x₂ : Fin e → Bool) (ω : OuterLab R O κ) (w : RowLab O h k e a)
    (hw : w.1 = ω.1) (l : Fin k) :
    outerW R O x₁ x₂ ω = ∏ q, rowW O q (rowAssign O lab l x₁ x₂ w q) := by
  rw [Fintype.prod_sum_type]
  simp only [rowW, Finset.prod_const_one, mul_one]
  rw [← Finset.prod_filter, outerW, ← hw]
  rw [Finset.prod_subtype (p := fun r : Fin O.base => r.val ≠ O.r₁ ∧ r.val ≠ O.r₂)
    (Finset.univ.filter fun r : Fin O.base => r.val ≠ O.r₁ ∧ r.val ≠ O.r₂) (fun r => by simp)]
  refine Fintype.prod_congr _ _ fun r => ?_
  simp [rowAssign, r.2.1, r.2.2]

/-- The full labelling is the row function of the row assignment. -/
theorem fullLab_eq_rowFun (l : Fin k) (x₁ x₂ : Fin e → Bool) (ω : OuterLab R O κ)
    (yv : Fin (h + 1) → Lab k e) (uv : Fin (h + 1) → Fin a) {n : ℕ} (hn : n < O.base + h + 1) :
    fullLab lab O.base h (outerLo R O l x₁ x₂ ω) yv uv n =
      rowFun O (rowAssign O lab l x₁ x₂ (ω.1, ω.2.2, yv, uv)) n := by
  rw [rowFun, ← fullLab_rowNat, rowNat_rowOfNat hn]

/-- Summing the `K`-network over column labels gives the part sum. -/
theorem sum_cl_netK (H : History κ R h O.base)
    (hcol : ∀ q : κ, ∃ i : Fin (H.N h).length, (H.N h)[i].colOf = q) (g : RowIx O.base h → ι) :
    ∑ cl : κ → R.J, netK R (rowFun O g) cl (H.N h) = partSum O H g := by
  simp_rw [netK_eq_prod, partK_eq_edges]
  exact sum_cl_prod R (fun i => (H.N h)[i].colOf) hcol
    (fun i c => (H.N h)[i].fldOf c * ((H.N h)[i].edgesOf.map (kev K (rowFun O g) c)).prod)

/-- **The compressed threaded tensor as a sum over the colourings of the
rows with the port labels** (for Theorem 29.2). -/
theorem compT_eq_rows (H : History κ R h O.base) (hT : Threaded H)
    (hrows : ∀ p ∈ H.N h, ∀ r ∈ rowsOf p, r < O.base + h + 1)
    (hcol : ∀ q : κ, ∃ i : Fin (H.N h).length, (H.N h)[i].colOf = q) (l : Fin k) (lb : Fin 4 → (Fin e → Bool)) :
    compT H (outerW R O (lb 0) (lb 2)) (outerLo R O l (lb 0) (lb 2)) (outerCl R O (lb 0) (lb 2))
        (l, lb 1) (l, lb 3) =
      ∑ g : RowIx O.base h → ι, (if PortLab O (lab := lab) l lb g then 1 else 0) * rowVal O H g := by
  rw [← sum_rowAssign]
  -- one summand
  have term : ∀ (ω : OuterLab R O κ) (yv : Fin (h + 1) → Lab k e) (uv : Fin (h + 1) → Fin a),
      outerW R O (lb 0) (lb 2) ω *
        ((if yv 0 = (l, lb 1) ∧ yv (Fin.last h) = (l, lb 3) then 1 else 0) *
          (∏ m : Fin (h + 1), tie (yv m)
            (lbl (lab := lab) (fullLab lab O.base h (outerLo R O l (lb 0) (lb 2) ω) yv uv) (H.hub' m))) *
          netK R (fullLab lab O.base h (outerLo R O l (lb 0) (lb 2) ω) yv uv) (outerCl R O (lb 0) (lb 2) ω)
            (H.N h)) =
      (if yv 0 = (l, lb 1) ∧ yv (Fin.last h) = (l, lb 3) then 1 else 0) *
        ((∏ q, rowW O q (rowAssign O lab l (lb 0) (lb 2) (ω.1, ω.2.2, yv, uv) q)) *
          (∏ m : Fin (h + 1), tie (lab (rowAssign O lab l (lb 0) (lb 2) (ω.1, ω.2.2, yv, uv) (.inr m))).1
            (lab (rowAssign O lab l (lb 0) (lb 2) (ω.1, ω.2.2, yv, uv)
              (rowOfNat O.base h (H.hub' m)))).1) *
          netK R (rowFun O (rowAssign O lab l (lb 0) (lb 2) (ω.1, ω.2.2, yv, uv))) ω.2.1 (H.N h)) := by
    intro ω yv uv
    rw [outerW_eq O (lb 0) (lb 2) ω (ω.1, ω.2.2, yv, uv) rfl l]
    have hties : ∀ m : Fin (h + 1), tie (yv m)
        (lbl (lab := lab) (fullLab lab O.base h (outerLo R O l (lb 0) (lb 2) ω) yv uv) (H.hub' m)) =
        tie (lab (rowAssign O lab l (lb 0) (lb 2) (ω.1, ω.2.2, yv, uv) (.inr m))).1
          (lab (rowAssign O lab l (lb 0) (lb 2) (ω.1, ω.2.2, yv, uv)
            (rowOfNat O.base h (H.hub' m)))).1 := by
      intro m
      have hm := hT.hub_lt m (Fin.is_le m)
      rw [lbl, fullLab_eq_rowFun O l (lb 0) (lb 2) ω yv uv (by omega)]
      simp [rowAssign, rowFun]
    have hnet : netK R (fullLab lab O.base h (outerLo R O l (lb 0) (lb 2) ω) yv uv)
        (outerCl R O (lb 0) (lb 2) ω) (H.N h) =
        netK R (rowFun O (rowAssign O lab l (lb 0) (lb 2) (ω.1, ω.2.2, yv, uv))) ω.2.1 (H.N h) :=
      netK_congr R _ fun p hp r hr => fullLab_eq_rowFun O l (lb 0) (lb 2) ω yv uv (hrows p hp r hr)
    rw [Finset.prod_congr rfl fun m _ => hties m, hnet]
    ring
  unfold compT threadSum
  simp_rw [Finset.mul_sum, term]
  simp only [rowVal, ← sum_cl_netK O H hcol, Finset.mul_sum]
  simp only [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun gi => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun u₁ => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun u₂ => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun yv => ?_
  rw [Finset.sum_comm]

end SymPlGH.Hardness.Sorted.Thread
