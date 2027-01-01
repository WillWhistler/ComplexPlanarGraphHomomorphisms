module

public import SymPlGH.Paper.ThreadStep.Degrees
public import SymPlGH.Paper.ThreadStep.Pairing

/-!
# One step of a thread: the contributions of `c` and `c*`

The contribution of a column vertex at an index `c` of its class is the
product of the entries of the Hadamard factor, or of their conjugates, on its
edges (`kev`), times its moment: the sum over the twins of `c` of their
phases raised to the degree of the vertex (`moment`, with `t'` twins in a
class on the right). A trunk carries in addition its field `fld`.

If the row `r` of a step is a duplicate of `a` and `r'` a duplicate of `a'`,
or `r` an opposite duplicate of `a` and `r'` of `a'` (a `Twist` by the
identity or by the opposite bit vector), the product of the contributions of
`c` and of `c*`, each summed over the indices of the class, is `t' m / t̄`
times the contribution of `c` before the step (`contr_trunk_step`,
`contr_resplit_step`; for the whole network `netContr_step`). Here
`m / t̄ = k · 2^e` is the number of columns of a class (`card_cols_mul`):
the Hadamard factor has order `m = k · 2^e · t̄`. The moment of `c*` is `t'`
because its degree is `2h` and the phases are `h`-th roots of unity; the
moment of `c` is unchanged because its degree is unchanged.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ThreadStep

open Finset SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.Thread
open scoped ComplexConjugate BigOperators

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K)

/-- The moment at degree `d` of an index whose `t'` twins have the phases
`φ`: `∑_τ φ(τ)^d`. -/
def moment {tw : ℕ} (φ : Fin tw → ℂ) (d : ℕ) : ℂ := ∑ τ, φ τ ^ d

/-- At degree `2h`, with phases that are `h`-th roots of unity, the moment
is the number `t'` of the twins. -/
theorem moment_two_mul {tw h : ℕ} {φ : Fin tw → ℂ} (hφ : ∀ τ, φ τ ^ h = 1) :
    moment φ (2 * h) = tw := by
  simp [moment, pow_mul', hφ]

/-- **The contribution of a column part**, summed over the indices of its
class: at each index `c`, the moment of `c` at the degree of the part times
the product of the entries on its edges (and the field of a trunk). -/
def partContr {tw : ℕ} (h : ℕ) (φ : ι → Fin tw → ℂ) (L : ℕ → ι) (cl : κ → R.J) :
    Part ι κ → ℂ
  | .trunk col fld es => ∑ c ∈ cols R (cl col),
      moment (φ c) (partDeg h (Part.trunk (ι := ι) col fld es)) * fld c * (es.map (kev K L c)).prod
  | .empty col fz e₁ e₂ e₃ e₄ => ∑ c ∈ cols R (cl col),
      moment (φ c) (partDeg h (Part.empty (ι := ι) col fz e₁ e₂ e₃ e₄)) *
        (kev K L c e₁ * kev K L c e₂ * kev K L c e₃ * kev K L c e₄)

/-- The product of the contributions of the parts of a network. -/
def netContr {tw : ℕ} (h : ℕ) (φ : ι → Fin tw → ℂ) (L : ℕ → ι) (cl : κ → R.J)
    (N : List (Part ι κ)) : ℂ :=
  (N.map (partContr R h φ L cl)).prod

/-- The number of columns of a class times the number `t̄` of the copies is
the order `m` of the Hadamard factor: a class has `m / t̄` columns. -/
theorem card_cols_mul (j : R.J) : (cols R j).card * a = Fintype.card ι := by
  rw [card_cols, Fintype.card_congr lab]
  simp [Fintype.card_prod]

variable {R}

/-- One stage multiplies the value of the network with the `K`-edges by
`m / t̄` at a twisted copy. -/
theorem netK_step {σ : Lab k e → Lab k e} (T : Twist R σ) (L : ℕ → ι) (cl : κ → R.J)
    {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ} (hs : Step N N' f t r r')
    (hr : lbl (lab := lab) L r = σ (lbl (lab := lab) L t.1))
    (hr' : lbl (lab := lab) L r' = σ (lbl (lab := lab) L f.1)) :
    netK R L cl N' = (k * 2 ^ e : ℕ) * netK R L cl N := by
  rw [netK_eq, netK_eq, netU_step R L cl hs, netVal_step T (lbl (lab := lab) L) cl hs hr hr']
  ring

/-- `partK` does not see the mark of an empty part. -/
theorem partK_empty_fz (L : ℕ → ι) (cl : κ → R.J) (col : κ) (fz fz' : Bool) (e₁ e₂ e₃ e₄ : Edge) :
    partK R L cl (.empty col fz e₁ e₂ e₃ e₄) = partK R L cl (.empty col fz' e₁ e₂ e₃ e₄) := rfl

/-- The contribution of `c*`: `t'` times its vertex function. -/
theorem partContr_cstar {tw h : ℕ} (hh : 1 ≤ h) {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ h = 1)
    (L : ℕ → ι) (cl : κ → R.J) (col : κ) (fz : Bool) (f t : Edge) (r r' : ℕ) :
    partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
      tw * partK R L cl (.empty col false t (r, !t.2) (r', !f.2) f) := by
  simp only [partContr, partK, partDeg_cstar h hh, moment_two_mul (hφ _), Finset.mul_sum]

/-- **One step at a trunk** (one step, parts (iii) and (iv)): the product of
the contributions of `c` and `c*` is `t' · m / t̄` times the contribution of
`c` before the step. -/
theorem contr_trunk_step {σ : Lab k e → Lab k e} (T : Twist R σ) {tw h : ℕ} (hh : 1 ≤ h)
    {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ h = 1) (L : ℕ → ι) (cl : κ → R.J)
    {col : κ} {fld : ι → ℂ} {es : List Edge} {f t : Edge} {r r' : ℕ} (fz : Bool)
    (hf : f ∈ es) (ht : t ∈ es.erase f)
    (hr : lbl (lab := lab) L r = σ (lbl (lab := lab) L t.1))
    (hr' : lbl (lab := lab) L r' = σ (lbl (lab := lab) L f.1)) :
    partContr R h φ L cl (.trunk col fld ((es.erase f).erase t ++ [(r', f.2), (r, t.2)])) *
        partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
      ((tw * (k * 2 ^ e) : ℕ) : ℂ) * partContr R h φ L cl (.trunk col fld es) := by
  set g : ι → ℂ := fun c => moment (φ c) (partDeg h (Part.trunk (ι := ι) col fld es)) * fld c
  have e1 : partContr R h φ L cl (.trunk col fld ((es.erase f).erase t ++ [(r', f.2), (r, t.2)])) =
      partK R L cl (.trunk col g ((es.erase f).erase t ++ [(r', f.2), (r, t.2)])) := by
    simp only [partContr, partK, g, partDeg_trunk_step h col fld hf ht r r']
  have e2 : partContr R h φ L cl (.trunk col fld es) = partK R L cl (.trunk col g es) := by
    simp only [partContr, partK, g]
  have key := netK_step T L cl (N := [.trunk col g es])
    (Step.trunk (rest := []) (List.Perm.refl _) hf ht) hr hr'
  simp only [netK, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at key
  rw [e1, e2, partContr_cstar hh hφ]
  push_cast at key ⊢
  linear_combination (tw : ℂ) * key

/-- **One step at an empty part** (one step, parts (iii) and (iv), when `c`
is itself a column vertex made by an earlier step). -/
theorem contr_resplit_step {σ : Lab k e → Lab k e} (T : Twist R σ) {tw h : ℕ} (hh : 1 ≤ h)
    {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ h = 1) (L : ℕ → ι) (cl : κ → R.J)
    {p : Part ι κ} {col : κ} {o₁ o₂ f t : Edge} {r r' : ℕ} (fz : Bool)
    (hp : HasPair p o₁ o₂ f t) (hcol : ∃ fz e₁ e₂ e₃ e₄, p = .empty col fz e₁ e₂ e₃ e₄)
    (hr : lbl (lab := lab) L r = σ (lbl (lab := lab) L t.1))
    (hr' : lbl (lab := lab) L r' = σ (lbl (lab := lab) L f.1)) :
    partContr R h φ L cl (.empty col false o₁ o₂ (r', f.2) (r, t.2)) *
        partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
      ((tw * (k * 2 ^ e) : ℕ) : ℂ) * partContr R h φ L cl p := by
  set g : ι → ℂ := fun c => moment (φ c) (partDeg h p)
  -- the part before, as a trunk with the edges `f, t, o₁, o₂`
  have e2 : partContr R h φ L cl p = partK R L cl (.trunk col g [f, t, o₁, o₂]) := by
    obtain ⟨fz₀, e₁, e₂, e₃, e₄, rfl⟩ := hcol
    have hperm := (HasPair.edges_perm hp)
    simp only [partContr, partK, g]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := (hperm.map (kev K L c)).prod_eq
    simp only [edges, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← this]
    ring
  have e1 : partContr R h φ L cl (.empty col false o₁ o₂ (r', f.2) (r, t.2)) =
      partK R L cl (.trunk col g ([o₁, o₂] ++ [(r', f.2), (r, t.2)])) := by
    simp only [partContr, partK, g, partDeg_resplit h hp r r']
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    ring
  have hf : f ∈ [f, t, o₁, o₂] := List.mem_cons_self
  have ht : t ∈ [f, t, o₁, o₂].erase f := by simp
  have hl : ([f, t, o₁, o₂].erase f).erase t = [o₁, o₂] := by simp
  have key := netK_step T L cl (N := [.trunk col g [f, t, o₁, o₂]])
    (Step.trunk (rest := []) (List.Perm.refl _) hf ht) hr hr'
  rw [hl] at key
  simp only [netK, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at key
  rw [e1, e2, partContr_cstar hh hφ]
  push_cast at key ⊢
  linear_combination (tw : ℂ) * key

theorem netContr_perm {tw : ℕ} (h : ℕ) (φ : ι → Fin tw → ℂ) (L : ℕ → ι) (cl : κ → R.J)
    {N N' : List (Part ι κ)} (hN : N.Perm N') : netContr R h φ L cl N = netContr R h φ L cl N' :=
  (hN.map _).prod_eq

theorem netContr_cons {tw : ℕ} (h : ℕ) (φ : ι → Fin tw → ℂ) (L : ℕ → ι) (cl : κ → R.J)
    (p : Part ι κ) (N : List (Part ι κ)) :
    netContr R h φ L cl (p :: N) = partContr R h φ L cl p * netContr R h φ L cl N := by
  simp [netContr]

/-- **One step multiplies the product of the contributions by `t' m / t̄`**
(one step, parts (iii) and (iv), for the whole network): if `r` is a
duplicate of `a` and `r'` of `a'` (`σ` the identity, `Twist.copy`), or `r`
an opposite duplicate of `a` and `r'` of `a'` (`σ = anti`,
`Twist.exists_anti`), the product of the contributions after the step is
`t' · k · 2^e = t' m / t̄` times that before. -/
theorem netContr_step {σ : Lab k e → Lab k e} (T : Twist R σ) {tw h : ℕ} (hh : 1 ≤ h)
    {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ h = 1) (L : ℕ → ι) (cl : κ → R.J)
    {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ} (hs : Step N N' f t r r')
    (hr : lbl (lab := lab) L r = σ (lbl (lab := lab) L t.1))
    (hr' : lbl (lab := lab) L r' = σ (lbl (lab := lab) L f.1)) :
    netContr R h φ L cl N' = ((tw * (k * 2 ^ e) : ℕ) : ℂ) * netContr R h φ L cl N := by
  cases hs with
  | trunk hN hf ht =>
    rename_i rest col fld es
    rw [netContr_perm h φ L cl hN, netContr_cons, netContr_cons, netContr_cons, ← mul_assoc,
      contr_trunk_step T hh hφ L cl false hf ht hr hr']
    ring
  | empty hN hp hcol =>
    rename_i rest p col o₁ o₂
    rw [netContr_perm h φ L cl hN, netContr_cons, netContr_cons, netContr_cons, ← mul_assoc,
      contr_resplit_step T hh hφ L cl true hp hcol hr hr']
    ring

end SymPlGH.Paper.ThreadStep
