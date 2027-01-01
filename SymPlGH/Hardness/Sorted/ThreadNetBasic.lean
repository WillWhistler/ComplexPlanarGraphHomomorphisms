module

public import SymPlGH.Hardness.Sorted.ThreadInstance

/-!
# Thread: the parts of the threaded network, read edge by edge

Theorem 29.2. The vertex function of a part (`partK`) is a
sum over the colours `c` of the column class of the part, of the field of
the part at `c` (the field of the column for a trunk, `1` for an empty
part) times one factor `K(i_e, c)^{(s_e)}` per `K`-edge `e`
(`partK_eq_edges`).

The rows of the threaded gadget are the old rows `r < base` and the thread
rows `ρ_m = base + m`, `m ≤ h` (`RowIx`, `rowNat`).

Two counting lemmas turn the sum over the column classes of the
threaded tensor into a sum over the colours of the parts:

* `sum_cl_prod`: when every column occurs among the parts, the sum over
  the class labels `cl : κ → J` of the product over the parts of the sums
  over the colours of the class of the part is the sum over the colours of
  the parts that have one class on every column;
* `prod_ties_eq`: when the ties between parts of one column connect all
  parts of that column, the product of the class indicators of the ties is
  the indicator of one class on every column (for Theorem 29.2: the class label of
  every column of `G` is shared by its trunk and all its empty parts through
  the column ties).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel
open scoped BigOperators

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ}

/-- The column of a part. -/
def Part.colOf : Part ι κ → κ
  | .trunk col _ _ => col
  | .empty col _ _ _ _ _ => col

/-- The `K`-edges of a part. -/
def Part.edgesOf : Part ι κ → List Edge
  | .trunk _ _ es => es
  | .empty _ _ e₁ e₂ e₃ e₄ => [e₁, e₂, e₃, e₄]

/-- The field of a part: the field of the column for a trunk, `1` for an
empty part. -/
def Part.fldOf : Part ι κ → ι → ℂ
  | .trunk _ fld _ => fld
  | .empty _ _ _ _ _ _ => fun _ => 1

variable (R : RatioCube lab ρ K)

/-- **The vertex function of a part, edge by edge.** -/
theorem partK_eq_edges (L : ℕ → ι) (cl : κ → R.J) (p : Part ι κ) :
    partK R L cl p = ∑ c ∈ cols R (cl p.colOf), p.fldOf c * (p.edgesOf.map (kev K L c)).prod := by
  cases p with
  | trunk col fld es => rfl
  | empty col fz e₁ e₂ e₃ e₄ =>
    simp only [partK, Part.colOf, Part.fldOf, Part.edgesOf, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, one_mul, mul_one, mul_assoc]

/-- The value of a network as a product over the positions of its parts. -/
theorem netK_eq_prod (L : ℕ → ι) (cl : κ → R.J) (N : List (Part ι κ)) :
    netK R L cl N = ∏ i : Fin N.length, partK R L cl N[i] := by
  unfold netK
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-! ### The rows -/

/-- The rows of the threaded gadget: the old rows and the thread rows. -/
abbrev RowIx (base h : ℕ) : Type := Fin base ⊕ Fin (h + 1)

/-- The number of a row: `r` for an old row, `base + m` for `ρ_m`. -/
def rowNat {base h : ℕ} : RowIx base h → ℕ
  | .inl r => r
  | .inr m => base + m

/-- The row of a number (the last thread row beyond the range). -/
def rowOfNat (base h n : ℕ) : RowIx base h :=
  if hn : n < base then .inl ⟨n, hn⟩ else .inr ⟨min (n - base) h, by omega⟩

/-- Converting a row index to a number and back gives the index. -/
theorem rowOfNat_rowNat {base h : ℕ} (q : RowIx base h) : rowOfNat base h (rowNat q) = q := by
  cases q with
  | inl r => simp [rowOfNat, rowNat, r.isLt]
  | inr m =>
    have hm := m.isLt
    simp only [rowOfNat, rowNat, show ¬ base + (m : ℕ) < base by omega, ↓reduceDIte,
      Sum.inr.injEq, Fin.ext_iff]
    omega

/-- The numbering of row indices is injective. -/
theorem rowNat_injective {base h : ℕ} : Function.Injective (rowNat (base := base) (h := h)) :=
  fun q q' hq => by rw [← rowOfNat_rowNat q, hq, rowOfNat_rowNat]

/-! ### Column classes -/

variable [Fintype κ] [DecidableEq κ]

/-- **The sum over the column classes** (for Theorem 29.2): when every column occurs
among the parts, summing the classes of the columns and, at every part,
the colours of its class, is summing the colours of the parts with one
class on every column. -/
theorem sum_cl_prod {n : ℕ} (col : Fin n → κ) (hsurj : ∀ q, ∃ i, col i = q) (A : Fin n → ι → ℂ) :
    ∑ cl : κ → R.J, ∏ i, ∑ c ∈ cols R (cl (col i)), A i c =
      ∑ c : Fin n → ι, (if ∀ i j, col i = col j → R.cls (c i) = R.cls (c j) then 1 else 0) *
        ∏ i, A i (c i) := by
  have step : ∀ cl : κ → R.J, ∏ i, ∑ c ∈ cols R (cl (col i)), A i c =
      ∑ c : Fin n → ι, (if ∀ i, R.cls (c i) = cl (col i) then 1 else 0) * ∏ i, A i (c i) := by
    intro cl
    have hcol : ∀ i, ∑ c ∈ cols R (cl (col i)), A i c =
        ∑ c, (if R.cls c = cl (col i) then 1 else 0) * A i c := by
      intro i
      rw [cols, Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    simp_rw [hcol]
    rw [Finset.prod_univ_sum]
    refine Fintype.sum_congr _ _ fun c => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
  simp_rw [step]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun c => ?_
  rw [← Finset.sum_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  by_cases hc : ∀ i j, col i = col j → R.cls (c i) = R.cls (c j)
  · rw [ite_eq_left hc]
    choose pick hpick using hsurj
    let cl₀ : κ → R.J := fun q => R.cls (c (pick q))
    rw [Finset.sum_eq_single cl₀]
    · rw [ite_eq_left fun i => hc i (pick (col i)) (hpick (col i)).symm]
    · intro cl _ hne
      rw [ite_eq_right]
      intro hall
      apply hne
      funext q
      rw [← hpick q, ← hall (pick q)]
      exact hc _ _ (by rw [hpick, hpick])
    · simp
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun cl _ => ?_
    rw [ite_eq_right]
    intro hall
    exact hc fun i j hij => by rw [hall i, hall j, hij]

/-- **The column ties** (for Theorem 29.2): when the ties join parts of one column
and connect all parts of every column, the product of their class
indicators is the indicator of one class on every column. -/
theorem prod_ties_eq {n : ℕ} {T : Type} [Fintype T] (col : Fin n → κ) (tA tB : T → Fin n)
    (hcol : ∀ τ, col (tA τ) = col (tB τ))
    (hconn : ∀ i j, col i = col j → Relation.EqvGen (fun i j => ∃ τ, tA τ = i ∧ tB τ = j) i j)
    (c : Fin n → ι) :
    ∏ τ, (if R.cls (c (tA τ)) = R.cls (c (tB τ)) then (1 : ℂ) else 0) =
      if ∀ i j, col i = col j → R.cls (c i) = R.cls (c j) then 1 else 0 := by
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro hall i j hij
    have key : ∀ i j, Relation.EqvGen (fun i j => ∃ τ, tA τ = i ∧ tB τ = j) i j →
        R.cls (c i) = R.cls (c j) := by
      intro i j h
      induction h with
      | rel i j hr =>
        obtain ⟨τ, rfl, rfl⟩ := hr
        exact hall τ (Finset.mem_univ _)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact key i j (hconn i j hij)
  · intro hc τ _
    exact hc _ _ (hcol τ)

end SymPlGH.Hardness.Sorted.Thread
