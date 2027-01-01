module

public import SymPlGH.Hardness.Sorted.ThreadNetValue
public import SymPlGH.Hardness.Sorted.ThreadGadget

/-!
# The threaded gadget at full labels of its terminals

The value of the threaded gadget with the two terminals `r₁`, `r₂` of the gadget at full labels
`c₁`, `c₂` (summand, bit vector and third coordinate each, in one summand or in two), the two ends
`ρ_0`, `ρ_h` of the thread at labels `x_t`, `x_b` of a summand and a bit vector, and the third
coordinates of the two ends summed, and nothing else.

* `fullLo`, `fullW`, `fullCl`: the outer family of the sums inside the gadget at full labels of
  the terminals (labels of the inner old rows and classes of the columns);
* `compT_eq_rowsF`: the compressed threaded tensor of this family is the sum over the colourings
  of the rows whose terminals carry `c₁`, `c₂` and whose thread ends carry `x_t`, `x_b`;
* `ThreadNet.value_at`, `ThreadNet.valueF`: the value of the network graph at colours of its
  ports, and summed over the third coordinates of the two thread ends;
* `GadgetNet.compG_initPartsF`: the compressed tensor of the network of the gadget is its
  class-level table at `c₁`, `c₂`;
* `compT_eq_zero_of_summand`: the tensor vanishes unless `ρ_0` has the summand of the row to
  which it is attached, and `ρ_h` that of its own row;
* `cubeT_ne_of_weight_ne'`: unequal weights of two bit differences are unequal values of the
  coupling table, in two summands.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ThreadedLabelled

open Finset SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.Thread
open SymPlGH.Hardness.Sorted.Pump (typedWeightedValue blockTie)
open scoped BigOperators ComplexConjugate

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ}

/-! ### The outer family at full labels -/

section Outer

variable (R : RatioCube lab ρ K) (O : OldRows ι)

/-- The outer labels at full labels of the terminals: labels of the inner old rows and classes
of the columns. -/
abbrev OuterFull (κ : Type) : Type := (O.Inner → ι) × (κ → R.J)

/-- The row labels of the old rows, the terminals at `c₁`, `c₂`. -/
def fullLoI (c₁ c₂ : ι) (gi : O.Inner → ι) (r : ℕ) : ι :=
  if r = O.r₁ then c₁
  else if r = O.r₂ then c₂
  else if hr : r < O.base ∧ (r ≠ O.r₁ ∧ r ≠ O.r₂) then gi ⟨⟨r, hr.1⟩, hr.2⟩
  else c₁

/-- **The row labels** at an outer label, the terminals at `c₁`, `c₂`. -/
def fullLo (c₁ c₂ : ι) (ω : OuterFull R O κ) : ℕ → ι := fullLoI O c₁ c₂ ω.1

/-- **The column classes** at an outer label. -/
def fullCl (ω : OuterFull R O κ) : κ → R.J := ω.2

/-- **The weight** of an outer label: the product of the row weights of the inner old rows. -/
def fullW (ω : OuterFull R O κ) : ℂ := ∏ r : O.Inner, O.weight r.1.val (ω.1 r)

theorem fullLo_r₁ (c₁ c₂ : ι) (ω : OuterFull R O κ) : fullLo R O c₁ c₂ ω O.r₁ = c₁ := by
  simp [fullLo, fullLoI]

theorem fullLo_r₂ (c₁ c₂ : ι) (ω : OuterFull R O κ) : fullLo R O c₁ c₂ ω O.r₂ = c₂ := by
  simp [fullLo, fullLoI, O.r₁_ne.symm]

end Outer

/-! ### The compressed tensor over the colourings of the rows -/

section Rows

variable {R : RatioCube lab ρ K} (O : OldRows ι) {h : ℕ}

/-- The free labels of the rows at full labels of the terminals: the inner old rows, the labels
of the thread rows. -/
abbrev RowLabF (O : OldRows ι) (h : ℕ) (k e a : ℕ) : Type :=
  (O.Inner → ι) × (Fin (h + 1) → Lab k e) × (Fin (h + 1) → Fin a)

/-- **The colouring of the rows** given by the free labels, the terminals at `c₁`, `c₂`. -/
def rowAssignF (lab : ι ≃ Lab k e × Fin a) (c₁ c₂ : ι) (w : RowLabF O h k e a) :
    RowIx O.base h → ι
  | .inl r => if r.val = O.r₁ then c₁
      else if r.val = O.r₂ then c₂
      else if hr : r.val ≠ O.r₁ ∧ r.val ≠ O.r₂ then w.1 ⟨r, hr⟩ else c₁
  | .inr m => lab.symm (w.2.1 m, w.2.2 m)

/-- The labels read back from a colouring of the rows. -/
def rowPreF (g : RowIx O.base h → ι) : RowLabF O h k e a :=
  (fun r => g (.inl r.1), fun m => (lab (g (.inr m))).1, fun m => (lab (g (.inr m))).2)

/-- The port condition at full labels: the terminals carry `c₁`, `c₂`, and the thread ends
`ρ_0`, `ρ_h` the labels `x_t`, `x_b`. -/
def PortLabF (c₁ c₂ : ι) (xt xb : Lab k e) (g : RowIx O.base h → ι) : Prop :=
  g (canonRow O h 0) = c₁ ∧ (lab (g (canonRow O h 1))).1 = xt ∧ g (canonRow O h 2) = c₂ ∧
    (lab (g (canonRow O h 3))).1 = xb

instance (c₁ c₂ : ι) (xt xb : Lab k e) (g : RowIx O.base h → ι) :
    Decidable (PortLabF O (lab := lab) c₁ c₂ xt xb g) := by
  unfold PortLabF; infer_instance

theorem rowAssignF_iff (c₁ c₂ : ι) (xt xb : Lab k e) (w : RowLabF O h k e a)
    (g : RowIx O.base h → ι) :
    (rowAssignF O lab c₁ c₂ w = g ∧ (w.2.1 0 = xt ∧ w.2.1 (Fin.last h) = xb)) ↔
      (PortLabF O (lab := lab) c₁ c₂ xt xb g ∧ w = rowPreF O (lab := lab) g) := by
  have r12 := O.r₁_ne
  constructor
  · rintro ⟨rfl, h0, hh⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [canonRow, rowAssignF]
    · simp [canonRow, rowAssignF, h0]
    · simp [canonRow, rowAssignF, r12.symm]
    · simp [canonRow, rowAssignF, hh]
    · obtain ⟨gi, yv, uv⟩ := w
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext r
        simp [rowPreF, rowAssignF, r.2.1, r.2.2]
      · funext m; simp [rowPreF, rowAssignF]
      · funext m; simp [rowPreF, rowAssignF]
  · rintro ⟨⟨hP0, hP1, hP2, hP3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · funext q
      cases q with
      | inl r =>
        simp only [rowAssignF, rowPreF]
        by_cases h1 : r.val = O.r₁
        · have er : r = ⟨O.r₁, O.r₁_lt⟩ := Fin.ext h1
          subst er
          simp only [↓reduceIte]
          exact hP0.symm
        · by_cases h2 : r.val = O.r₂
          · have er : r = ⟨O.r₂, O.r₂_lt⟩ := Fin.ext h2
            subst er
            simp only [h1, ↓reduceIte]
            exact hP2.symm
          · simp [h1, h2]
      | inr m => simp [rowAssignF, rowPreF]
    · simpa [canonRow, rowPreF] using hP1
    · simpa [canonRow, rowPreF] using hP3

/-- **The free labels are the colourings of the rows with the port labels**, at full labels of
the terminals. -/
theorem sum_rowAssignF (c₁ c₂ : ι) (xt xb : Lab k e) (F : (RowIx O.base h → ι) → ℂ) :
    ∑ w : RowLabF O h k e a, (if w.2.1 0 = xt ∧ w.2.1 (Fin.last h) = xb then 1 else 0) *
        F (rowAssignF O lab c₁ c₂ w) =
      ∑ g : RowIx O.base h → ι, (if PortLabF O (lab := lab) c₁ c₂ xt xb g then 1 else 0) * F g := by
  have step : ∀ w : RowLabF O h k e a,
      (if w.2.1 0 = xt ∧ w.2.1 (Fin.last h) = xb then (1 : ℂ) else 0) *
        F (rowAssignF O lab c₁ c₂ w) =
      ∑ g : RowIx O.base h → ι, (if rowAssignF O lab c₁ c₂ w = g ∧
        (w.2.1 0 = xt ∧ w.2.1 (Fin.last h) = xb) then 1 else 0) * F g := by
    intro w
    simp_rw [ite_and, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_congr _ _ step]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun g => ?_
  classical
  by_cases hP : PortLabF O (lab := lab) c₁ c₂ xt xb g
  · rw [ite_eq_left hP, one_mul]
    rw [Fintype.sum_congr _ _ fun w => by
      rw [if_congr ((rowAssignF_iff O c₁ c₂ xt xb w g).trans (and_iff_right hP)) rfl rfl]]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (rowPreF O (lab := lab) g)
      (fun x _ hx => (ite_eq_right_iff).mpr fun hx' => absurd hx' hx) (by simp)]
    exact ite_eq_left rfl
  · rw [ite_eq_right hP, zero_mul]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [ite_eq_right fun hA => hP ((rowAssignF_iff O c₁ c₂ xt xb w g).mp hA).1, zero_mul]

theorem fullLab_rowNatF (c₁ c₂ : ι) (ω : OuterFull R O κ) (yv : Fin (h + 1) → Lab k e)
    (uv : Fin (h + 1) → Fin a) (q : RowIx O.base h) :
    fullLab lab O.base h (fullLo R O c₁ c₂ ω) yv uv (rowNat q) =
      rowAssignF O lab c₁ c₂ (ω.1, yv, uv) q := by
  cases q with
  | inl r =>
    rw [rowNat, fullLab_old r.isLt]
    simp only [fullLo, fullLoI, rowAssignF, r.isLt, true_and]
  | inr m =>
    have hm := m.isLt
    simp only [rowNat, fullLab, rowAssignF, le_add_iff_nonneg_right, zero_le, Nat.add_sub_cancel_left,
      true_and, hm, ↓reduceDIte, Fin.eta]

theorem fullW_eq (c₁ c₂ : ι) (ω : OuterFull R O κ) (w : RowLabF O h k e a) (hw : w.1 = ω.1) :
    fullW R O ω = ∏ q, rowW O q (rowAssignF O lab c₁ c₂ w q) := by
  rw [Fintype.prod_sum_type]
  simp only [rowW, Finset.prod_const_one, mul_one]
  rw [← Finset.prod_filter, fullW, ← hw]
  rw [Finset.prod_subtype (p := fun r : Fin O.base => r.val ≠ O.r₁ ∧ r.val ≠ O.r₂)
    (Finset.univ.filter fun r : Fin O.base => r.val ≠ O.r₁ ∧ r.val ≠ O.r₂) (fun r => by simp)]
  refine Fintype.prod_congr _ _ fun r => ?_
  simp [rowAssignF, r.2.1, r.2.2]

theorem fullLab_eq_rowFunF (c₁ c₂ : ι) (ω : OuterFull R O κ) (yv : Fin (h + 1) → Lab k e)
    (uv : Fin (h + 1) → Fin a) {n : ℕ} (hn : n < O.base + h + 1) :
    fullLab lab O.base h (fullLo R O c₁ c₂ ω) yv uv n =
      rowFun O (rowAssignF O lab c₁ c₂ (ω.1, yv, uv)) n := by
  rw [rowFun, ← fullLab_rowNatF, rowNat_rowOfNat hn]

variable [Fintype κ] [DecidableEq κ]

/-- **The compressed threaded tensor at full labels of the terminals as a sum over the
colourings of the rows with the port labels.** -/
theorem compT_eq_rowsF (H : History κ R h O.base) (hT : Threaded H)
    (hrows : ∀ p ∈ H.N h, ∀ r ∈ rowsOf p, r < O.base + h + 1)
    (hcol : ∀ q : κ, ∃ i : Fin (H.N h).length, (H.N h)[i].colOf = q) (c₁ c₂ : ι)
    (xt xb : Lab k e) :
    compT H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O) xt xb =
      ∑ g : RowIx O.base h → ι, (if PortLabF O (lab := lab) c₁ c₂ xt xb g then 1 else 0) *
        rowVal O H g := by
  rw [← sum_rowAssignF]
  have term : ∀ (ω : OuterFull R O κ) (yv : Fin (h + 1) → Lab k e) (uv : Fin (h + 1) → Fin a),
      fullW R O ω *
        ((if yv 0 = xt ∧ yv (Fin.last h) = xb then 1 else 0) *
          (∏ m : Fin (h + 1), tie (yv m)
            (lbl (lab := lab) (fullLab lab O.base h (fullLo R O c₁ c₂ ω) yv uv) (H.hub' m))) *
          netK R (fullLab lab O.base h (fullLo R O c₁ c₂ ω) yv uv) (fullCl R O ω) (H.N h)) =
      (if yv 0 = xt ∧ yv (Fin.last h) = xb then 1 else 0) *
        ((∏ q, rowW O q (rowAssignF O lab c₁ c₂ (ω.1, yv, uv) q)) *
          (∏ m : Fin (h + 1), tie (lab (rowAssignF O lab c₁ c₂ (ω.1, yv, uv) (.inr m))).1
            (lab (rowAssignF O lab c₁ c₂ (ω.1, yv, uv) (rowOfNat O.base h (H.hub' m)))).1) *
          netK R (rowFun O (rowAssignF O lab c₁ c₂ (ω.1, yv, uv))) ω.2 (H.N h)) := by
    intro ω yv uv
    rw [fullW_eq O c₁ c₂ ω (ω.1, yv, uv) rfl]
    have hties : ∀ m : Fin (h + 1), tie (yv m)
        (lbl (lab := lab) (fullLab lab O.base h (fullLo R O c₁ c₂ ω) yv uv) (H.hub' m)) =
        tie (lab (rowAssignF O lab c₁ c₂ (ω.1, yv, uv) (.inr m))).1
          (lab (rowAssignF O lab c₁ c₂ (ω.1, yv, uv) (rowOfNat O.base h (H.hub' m)))).1 := by
      intro m
      have hm := hT.hub_lt m (Fin.is_le m)
      rw [lbl, fullLab_eq_rowFunF O c₁ c₂ ω yv uv (by omega)]
      simp [rowAssignF, rowFun]
    have hnet : netK R (fullLab lab O.base h (fullLo R O c₁ c₂ ω) yv uv) (fullCl R O ω) (H.N h) =
        netK R (rowFun O (rowAssignF O lab c₁ c₂ (ω.1, yv, uv))) ω.2 (H.N h) :=
      netK_congr R _ fun p hp r hr => fullLab_eq_rowFunF O c₁ c₂ ω yv uv (hrows p hp r hr)
    rw [Finset.prod_congr rfl fun m _ => hties m, hnet]
    ring
  unfold compT threadSum
  simp_rw [Finset.mul_sum, term]
  simp only [rowVal, ← sum_cl_netK O H hcol, Finset.mul_sum]
  simp only [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun gi => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun yv => ?_
  rw [Finset.sum_comm]

end Rows

/-! ### The value of the network graph at colours of its ports -/

namespace ThreadNet

variable {R : RatioCube lab ρ K} {O : OldRows ι} {h : ℕ} [Fintype κ] [DecidableEq κ]
  {H : History κ R h O.base} {π : Fin 4 ≃ Fin 4} (Γ : ThreadNet O H π)
  {b : ℕ} (tables : Fin b → Matrix ι ι ℂ) (tk : Fin 4 → Fin b)

/-- **The value of the threaded gadget at colours of its ports**: the weighted typed value of the
network graph at the colours `x` of the ports is `w₀ ^ |V|` times the sum, over the colourings of
the rows that put `x` on the ports, of the value of the colouring. -/
theorem value_at (htK : tables (tk 0) = K) (htC : tables (tk 1) = fun i j => conj (K i j))
    (htT : tables (tk 2) = fun i j => if R.cls i = R.cls j then 1 else 0)
    (htB : tables (tk 3) = blockTie lab) {S : Type} (tag : ι → S) (s₀ : S)
    (htag : ∀ c, tag c = s₀) (wt : Γ.W → ι → ℂ) (w₀ : ℂ)
    (hwt : ∀ w c, wt w c = w₀ * wNorm O H (Γ.role (.inr w)) c) (x : Fin 4 → ι) :
    typedWeightedValue Γ.graph (fun ε => tables (tk (Γ.kind ε))) tag (fun _ => s₀) wt x =
      w₀ ^ Fintype.card Γ.W * ∑ g : RowIx O.base h → ι,
        (∏ p, if g (canonRow O h (π p)) = x p then (1 : ℂ) else 0) * rowVal O H g := by
  rw [Finset.mul_sum]
  unfold typedWeightedValue
  simp only [htag, implies_true, ↓reduceIte, one_mul]
  refine (Γ.sum_colourings (inst := _) _).trans ?_
  refine Fintype.sum_congr _ _ fun g => ?_
  have hw : ∀ c : Fin (H.N h).length → ι, ∏ v : Γ.W, wt v (Γ.colouring g c (.inr v)) =
      w₀ ^ Fintype.card Γ.W * ((∏ q, rowW O q (g q)) *
        ∏ i : Fin (H.N h).length, (H.N h)[i].fldOf (c i)) := by
    intro c
    simp_rw [hwt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    have := Equiv.prod_comp Γ.role (fun q => wNorm O H q (Sum.elim g c q))
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type] at this
    simp only [wNorm, Γ.role_port, Sum.elim_inl, Sum.elim_inr, Thread.ThreadNet.rowW_canon, Finset.prod_const_one,
      one_mul] at this
    rw [← this]
    rfl
  rw [rowVal, partSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun c => ?_
  trans ((∏ p, (if Γ.colouring g c (.inl p) = x p then (1 : ℂ) else 0)) *
      ∏ v, wt v (Γ.colouring g c (.inr v))) * ∏ ε, Γ.edgeVal tables tk g c ε
  · congr 1
    congr 1
    exact Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl
  have hpin : (∏ p, (if Γ.colouring g c (.inl p) = x p then (1 : ℂ) else 0)) =
      ∏ p, if g (canonRow O h (π p)) = x p then (1 : ℂ) else 0 := by
    simp only [Thread.ThreadNet.colouring, Γ.role_port, Sum.elim_inl]
  rw [hpin, hw, Γ.prod_edges tables tk htK htC htT htB g c, Finset.prod_mul_distrib]
  ring

/-- The ports in the canonical order `r₁, ρ_0, r₂, ρ_h`, at full labels of the terminals and
the third coordinates `u_t`, `u_b` of the thread ends. -/
def pins (c₁ c₂ : ι) (xt xb : Lab k e) (ut ub : Fin a) : Fin 4 → ι :=
  ![c₁, lab.symm (xt, ut), c₂, lab.symm (xb, ub)]

theorem sum_pins (c₁ c₂ : ι) (xt xb : Lab k e) (g : RowIx O.base h → ι) :
    ∑ ut : Fin a, ∑ ub : Fin a,
        (∏ p, if g (canonRow O h (π p)) = pins (lab := lab) c₁ c₂ xt xb ut ub (π p) then (1 : ℂ)
          else 0) =
      if PortLabF O (lab := lab) c₁ c₂ xt xb g then 1 else 0 := by
  have hπ : ∀ ut ub, (∏ p, if g (canonRow O h (π p)) = pins (lab := lab) c₁ c₂ xt xb ut ub (π p)
      then (1 : ℂ) else 0) =
      ((if g (canonRow O h 0) = c₁ then (1 : ℂ) else 0) *
        (if g (canonRow O h 2) = c₂ then (1 : ℂ) else 0)) *
        ((if g (canonRow O h 1) = lab.symm (xt, ut) then (1 : ℂ) else 0) *
          (if g (canonRow O h 3) = lab.symm (xb, ub) then (1 : ℂ) else 0)) := by
    intro ut ub
    rw [Equiv.prod_comp π (fun q => if g (canonRow O h q) = pins (lab := lab) c₁ c₂ xt xb ut ub q
      then (1 : ℂ) else 0), Fin.prod_univ_four]
    rw [show pins (lab := lab) c₁ c₂ xt xb ut ub 0 = c₁ from rfl,
      show pins (lab := lab) c₁ c₂ xt xb ut ub 1 = lab.symm (xt, ut) from rfl,
      show pins (lab := lab) c₁ c₂ xt xb ut ub 2 = c₂ from rfl,
      show pins (lab := lab) c₁ c₂ xt xb ut ub 3 = lab.symm (xb, ub) from rfl]
    ring
  simp_rw [hπ, ← Finset.mul_sum]
  rw [← Finset.sum_mul, Thread.ThreadNet.sum_pin, Thread.ThreadNet.sum_pin]
  unfold PortLabF
  by_cases h0 : g (canonRow O h 0) = c₁ <;> by_cases h1 : (lab (g (canonRow O h 1))).1 = xt <;>
    by_cases h2 : g (canonRow O h 2) = c₂ <;> by_cases h3 : (lab (g (canonRow O h 3))).1 = xb <;>
    simp [h0, h1, h2, h3]

/-- **The value of the threaded gadget at full labels of the terminals** `c₁`, `c₂`, with the
thread ends at the labels `x_t`, `x_b` and their third coordinates summed: `w₀ ^ |V|` times the
compressed threaded tensor of the outer family at full labels. -/
theorem valueF (htK : tables (tk 0) = K) (htC : tables (tk 1) = fun i j => conj (K i j))
    (htT : tables (tk 2) = fun i j => if R.cls i = R.cls j then 1 else 0)
    (htB : tables (tk 3) = blockTie lab) {S : Type} (tag : ι → S) (s₀ : S)
    (htag : ∀ c, tag c = s₀) (wt : Γ.W → ι → ℂ) (w₀ : ℂ)
    (hwt : ∀ w c, wt w c = w₀ * wNorm O H (Γ.role (.inr w)) c) (c₁ c₂ : ι) (xt xb : Lab k e) :
    ∑ ut : Fin a, ∑ ub : Fin a, typedWeightedValue Γ.graph (fun ε => tables (tk (Γ.kind ε))) tag
        (fun _ => s₀) wt (fun p => pins (lab := lab) c₁ c₂ xt xb ut ub (π p)) =
      w₀ ^ Fintype.card Γ.W * compT H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O) xt xb := by
  rw [compT_eq_rowsF O H Γ.threaded Γ.rows_lt Γ.col_used c₁ c₂ xt xb]
  simp_rw [value_at Γ tables tk htK htC htT htB tag s₀ htag wt w₀ hwt, ← Finset.mul_sum]
  congr 1
  simp_rw [← sum_pins (O := O) (lab := lab) (π := π) c₁ c₂ xt xb, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ut _ => ?_
  rw [Finset.sum_comm]

end ThreadNet

/-! ### The network of the gadget at full labels -/

namespace GadgetNet

variable (R : RatioCube lab ρ K) {O : OldRows ι} (Γ : GadgetNet O)

theorem fullLoI_rowEq (c₁ c₂ : ι) (fr : GRows Γ.sort → ι) (t : Fin 2 ⊕ GRows Γ.sort) :
    fullLoI O c₁ c₂ (fr ∘ Γ.innerEquiv.symm) (Γ.rowEq t) = Sum.elim ![c₁, c₂] fr t := by
  rcases t with t | v
  · fin_cases t
    · simp [fullLoI, Γ.rowEq_r₁]
    · simp [fullLoI, Γ.rowEq_r₂, O.r₁_ne.symm]
  · have hv := (Γ.innerEquiv v).2
    rw [← Γ.innerEquiv_val v]
    simp only [fullLoI, hv.1, hv.2, ↓reduceIte, (Γ.innerEquiv v).1.isLt, ne_eq,
      not_false_eq_true, and_self, ↓reduceDIte, Function.comp_apply, Sum.elim_inr]
    rw [show (⟨⟨((Γ.innerEquiv v).1 : ℕ), (Γ.innerEquiv v).1.isLt⟩, hv⟩ : O.Inner) = Γ.innerEquiv v from
      rfl, Equiv.symm_apply_apply]

/-- **The network of the gadget at full labels** (the `h = 0` case): the compressed tensor of
the network of the gadget, with the outer family at full labels `c₁`, `c₂` of the terminals, is
the class-level table of the gadget at `c₁`, `c₂`. -/
theorem compG_initPartsF {h : ℕ} (H : History (GCols Γ.sort) R h O.base)
    (rw : GRows Γ.sort → ι → ℂ) (cw : GCols Γ.sort → ι → ℂ) (hN0 : H.N 0 = Γ.initParts cw)
    (hw : ∀ v : GRows Γ.sort, O.weight (Γ.rowEq (.inr v)).val = rw v) (c₁ c₂ : ι) :
    compG H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O) = Γ.classTable (K := K) rw cw c₁ c₂ := by
  unfold compG Thread.GadgetNet.classTable
  rw [hN0]
  simp only [Fintype.sum_prod_type]
  change ∑ gi : O.Inner → ι, ∑ cl : GCols Γ.sort → R.J,
      (∏ r : O.Inner, O.weight r.1.val (gi r)) * netK R (fullLoI O c₁ c₂ gi) cl (Γ.initParts cw) = _
  simp_rw [← Finset.mul_sum, Γ.sum_cl_init R cw]
  rw [← Equiv.sum_comp (Equiv.arrowCongr Γ.innerEquiv (Equiv.refl ι))]
  have hsplit := Γ.sum_split (fun fr fc => ((∏ v : GRows Γ.sort, rw v (fr v)) * ∏ c, cw c (fc c)) *
    ∏ ε, K (Sum.elim ![c₁, c₂] fr (Γ.rowEnd ε)) (fc (Γ.colEnd ε)))
  refine Eq.trans ?_ hsplit.symm
  refine Fintype.sum_congr _ _ fun fr => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun fc => ?_
  have hW : (∏ r : O.Inner, O.weight r.1.val ((Equiv.arrowCongr Γ.innerEquiv (Equiv.refl ι)) fr r)) =
      ∏ v : GRows Γ.sort, rw v (fr v) := by
    rw [← Equiv.prod_comp Γ.innerEquiv]
    refine Fintype.prod_congr _ _ fun v => ?_
    simp [Equiv.arrowCongr_apply, ← hw v, Γ.innerEquiv_val]
  rw [hW]
  have hK : ∀ ε, K (fullLoI O c₁ c₂ ((Equiv.arrowCongr Γ.innerEquiv (Equiv.refl ι)) fr)
      (Γ.rowEq (Γ.rowEnd ε))) (fc (Γ.colEnd ε)) =
      K (Sum.elim ![c₁, c₂] fr (Γ.rowEnd ε)) (fc (Γ.colEnd ε)) := by
    intro ε
    rw [show (Equiv.arrowCongr Γ.innerEquiv (Equiv.refl ι)) fr = fr ∘ Γ.innerEquiv.symm from rfl,
      fullLoI_rowEq Γ]
  rw [Fintype.prod_congr _ _ hK]
  ring

end GadgetNet

/-! ### The summands of the thread ends and the weights -/

section Zero

variable {R : RatioCube lab ρ K} {h base : ℕ}

/-- **The threaded tensor vanishes on a wrong summand of a thread end**: unless `ρ_0` has the
summand of its row `λ_0` and `ρ_h` that of `λ_h`, the inserted equalities at the two ends of the
thread vanish. -/
theorem threadSum_eq_zero_of_summand {H : History κ R h base} (hT : Threaded H) (Lold : ℕ → ι)
    (cl : κ → R.J) {xt xb : Lab k e}
    (hne : xt.1 ≠ (lbl (lab := lab) Lold (H.hub' 0)).1 ∨ xb.1 ≠ (lbl (lab := lab) Lold (H.hub' h)).1) :
    threadSum H Lold cl xt xb = 0 := by
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun u _ => ?_
  by_cases hi : y 0 = xt ∧ y (Fin.last h) = xb
  · have hz : ∏ m : Fin (h + 1),
        tie (y m) (lbl (lab := lab) (fullLab lab base h Lold y u) (H.hub' m)) = 0 := by
      rcases hne with hne | hne
      · refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
        rw [Fin.val_zero, lbl_fullLab_old hT.hub0, hi.1]
        simp [tie, hne]
      · refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last h)) ?_
        rw [Fin.val_last, lbl_fullLab_old hT.hubh, hi.2]
        simp [tie, hne]
    rw [hz]; ring
  · simp [hi]

variable {Ω : Type} [Fintype Ω]

/-- **The compressed tensor vanishes on a wrong summand of a thread end.** -/
theorem compT_eq_zero_of_summand {H : History κ R h base} {W : Ω → ℂ} {Lo : Ω → ℕ → ι}
    {clo : Ω → κ → R.J} {x₀ xh : Lab k e} (hE : Ends H Lo x₀ xh) {xt xb : Lab k e}
    (hne : xt.1 ≠ x₀.1 ∨ xb.1 ≠ xh.1) : compT H W Lo clo xt xb = 0 := by
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [threadSum_eq_zero_of_summand hE.threaded (Lo ω) (clo ω) (by rw [hE.lbl0, hE.lblh]; exact hne),
    mul_zero]

/-- **Unequal weights are unequal values of `R̃`**, in two summands. -/
theorem cubeT_ne_of_weight_ne' (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (g g' : Fin k)
    {x y x' y' : Fin e → Bool}
    (hw : weight (logWeight ρ) (bxor x y) ≠ weight (logWeight ρ) (bxor x' y')) :
    cubeT ρ ((g, x) : Lab k e) (g, y) ≠ cubeT ρ ((g', x') : Lab k e) (g', y') := by
  simp only [cubeT, ↓reduceIte, ne_eq, Complex.ofReal_inj]
  rw [frameTable_eq_exp hρ, frameTable_eq_exp hρ]
  intro h
  exact hw (by have := Real.exp_injective h; linarith)

end Zero

end SymPlGH.Paper.ThreadedLabelled
