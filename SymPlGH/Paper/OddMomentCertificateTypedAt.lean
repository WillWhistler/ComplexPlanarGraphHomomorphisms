module

public import SymPlGH.Paper.OddMomentCertificateTyped
public import SymPlGH.Paper.OddMomentCertificateSettingAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The given tensors of Section 43.1 are typed tensors, at a period `ℓ` of the choice with unit diagonal

The statements of `SymPlGH.Paper.OddMomentCertificateTyped` with the period `ℓ` of the choice with unit
diagonal fixed in Section 43.1 in place of the least period of the code: `ℓ` even, `ℓ ≥ 2`, passing the
test of a period (`periodB`). The synchronised power has `degL ℓ` digits with the exponents `expL ℓ t`;
its value on twin classes is `classPL`, and a leg is even, odd or reversed if the degree of its terminal
is `0`, `1` or `-1` modulo `ℓ`.

`givTL_typed`: each tensor of the list `givTL` of Section 43.1 is, up to a nonzero number, the value on
twin classes of a plane gadget of the power at the period `ℓ` whose terminals are typed by its legs, and
so is its reading on colour wires through `emb` and its conjugate.
-/

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
open SymPlGH.Decision.Compile.Bal.OrdPal (nCls hN momN alphaN clsN rep repF Tor filt)
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Assembly
  SymPlGH.Decision.RealTest
open SymPlGH.Decision.Diagram SymPlGH.Decision.Compile
open PlanarHom SymPlGH
open scoped BigOperators

theorem perL_even_one_lt (c : SheetCode) (ℓ : ℕ) [hP : Fact (PerAt c ℓ)] : ℓ % 2 = 0 ∧ 1 < ℓ :=
  ⟨hP.out.2.1, hP.out.1⟩

open scoped Classical in
/-- **The value on twin classes of a gadget of the power** at the period `ℓ` (Lemma 6.1, in the choice
with unit diagonal). -/
def classPL (c : SheetCode) (ℓ : ℕ) (y : ℕ → ℝ) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (α : Fin n → colL c ℓ) : ℂ :=
  ∑ β : V → colL c ℓ, (∏ v, pmomL c ℓ y (G.degree (.inr v)) (β v)) *
    ∏ e, pwHL c ℓ y (Sum.elim α β (G.src e)) (Sum.elim α β (G.dst e))

/-! ### The power at its colours -/

section Colours

/-- **The class of a colour of the power**, a tuple of rows: the tuple of their classes. -/
def clsYL (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] {q : ℕ} (y : Fin (degL ℓ) → Fin q) : colL c ℓ :=
  fun t => clsR c (y t)

/-- **The phase of a colour of the power** in the choice with unit diagonal:
`∏_t (s_{a(y_t)} α_{y_t})^{λ_t}`. -/
def thYL (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (yv : ℕ → ℝ) {q : ℕ} (y : Fin (degL ℓ) → Fin q) : ℂ :=
  ∏ t : Fin (degL ℓ), (sqd c yv (clsYL c ℓ y t) * NumC.val yv (alphaN c (y t))) ^ expL ℓ t

/-- **The power at its colours**: `θ_y θ_y' pw(H_u)(a(y), a(y'))`. -/
def MYL (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (yv : ℕ → ℝ) (q : ℕ) :
    Matrix (Fin (degL ℓ) → Fin q) (Fin (degL ℓ) → Fin q) ℂ :=
  Matrix.of fun y y' => thYL c ℓ yv y * thYL c ℓ yv y' * pwHL c ℓ yv (clsYL c ℓ y) (clsYL c ℓ y')

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  [NeZero (nCls c)] {ℓ : ℕ} [hP : Fact (PerAt c ℓ)]

include Lu hL hr hc he in
/-- **The moments of the power are the sums of the powers of the phases over a class.** -/
theorem fibre_pmomL (k : ℕ) (b : colL c ℓ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin (degL ℓ) → Fin q => clsYL c ℓ y = b), thYL c ℓ (envOf L) y ^ k =
      pmomL c ℓ (envOf L) k b := by
  classical
  rw [Finset.sum_filter]
  have h1 : ∀ y : Fin (degL ℓ) → Fin q, (if clsYL c ℓ y = b then thYL c ℓ (envOf L) y ^ k else 0) =
      ∏ t : Fin (degL ℓ), (if clsR c (y t) = b t then
        (sqd c (envOf L) (b t) * NumC.val (envOf L) (alphaN c (y t))) ^ (expL ℓ t * k) else 0) := by
    intro y
    by_cases h : clsYL c ℓ y = b
    · rw [if_pos h, thYL, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ => ?_
      have ht : clsR c (y t) = b t := congrFun h t
      rw [if_pos ht, ← pow_mul]
      show (sqd c (envOf L) (clsR c (y t)) * _) ^ _ = _
      rw [ht]
    · rw [if_neg h]
      obtain ⟨t, ht⟩ : ∃ t, clsR c (y t) ≠ b t := by
        by_contra hno; push Not at hno; exact h (funext hno)
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)).symm
  simp only [h1]
  have hsw := Finset.prod_univ_sum (fun _ : Fin (degL ℓ) => (Finset.univ : Finset (Fin q)))
    (fun t x => if clsR c x = b t then
        (sqd c (envOf L) (b t) * NumC.val (envOf L) (alphaN c x)) ^ (expL ℓ t * k) else 0)
  rw [Fintype.piFinset_univ] at hsw
  rw [← hsw]
  unfold pmomL umom
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← SymPlGH.Decision.Compile.Bal.OrdPal.fiber_momN Lu.toPeriodicLift hL hr hc he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [clsR_eq_clsOf Lu hL hr hc he]
  split_ifs
  · simp only [mul_pow, ← pow_mul]
  · rw [mul_zero]

include Lu hL hr hc he in
theorem fibre_sumL (k : ℕ) (g : colL c ℓ → ℂ) :
    ∑ y : Fin (degL ℓ) → Fin q, thYL c ℓ (envOf L) y ^ k * g (clsYL c ℓ y) = ∑ b, pmomL c ℓ (envOf L) k b * g b := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun y => clsYL c ℓ y)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← fibre_pmomL Lu hL hr hc he k b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.1 hy).2]

include Lu hL hr hc he in
theorem thYL_pow (y : Fin (degL ℓ) → Fin q) : thYL c ℓ (envOf L) y ^ ℓ = 1 := by
  unfold thYL
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun t _ => ?_
  rw [← pow_mul, mul_comm (expL ℓ t), pow_mul, mul_pow, sqd_pow_ℓ (ℓ := ℓ) Lu hL hr he,
    alphaL (ℓ := ℓ) Lu hL hr hc he, one_mul, one_pow]

include Lu hL hr hc he in
theorem thYL_ne (y : Fin (degL ℓ) → Fin q) : thYL c ℓ (envOf L) y ≠ 0 := by
  intro h
  have h1 := thYL_pow Lu hL hr hc he y
  rw [h, zero_pow (by have := (perL_even_one_lt c ℓ).2; omega)] at h1
  exact zero_ne_one h1

include Lu hL hr hc he in
theorem clsYL_surj (b : colL c ℓ) : ∃ y : Fin (degL ℓ) → Fin q, clsYL c ℓ y = b := by
  refine ⟨fun t => repF hr (b t).isLt, funext fun t => ?_⟩
  show clsR c (rep c (b t)) = b t
  unfold clsR
  have h := SymPlGH.Decision.Compile.Bal.OrdPal.clsN_rep Lu.toPeriodicLift hL hr hc he (b t).isLt
  rw [dif_pos (by rw [h]; exact (b t).isLt)]
  exact Fin.ext h

include Lu hL hr hc he in
/-- **The value of a gadget of the power at colours** is the product of the phases of the terminals to
the powers of their degrees times its value on twin classes (Lemma 6.1). -/
theorem bgv_MYL {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (pins : Fin n → Fin (degL ℓ) → Fin q) :
    boundaryGraphValue G (fun _ => MYL c ℓ (envOf L) q) (fun _ => 1) pins =
      (∏ i, thYL c ℓ (envOf L) (pins i) ^ G.degree (.inl i)) * classPL c ℓ (envOf L) G (clsYL c ℓ ∘ pins) := by
  classical
  have h := bgv_regroup (clsYL c ℓ) (thYL c ℓ (envOf L)) (fun a b => pwHL c ℓ (envOf L) a b) G pins
  unfold MYL
  rw [h]
  congr 1
  unfold classPL
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun v _ => fibre_pmomL Lu hL hr hc he _ _

include Lu hL hr hc he in
/-- The moment of the power at the period is the number of twins of a class of the power. -/
theorem pmomL_ℓ (b : colL c ℓ) : pmomL c ℓ (envOf L) ℓ b = (Lu.rowSize : ℂ) ^ degL ℓ := by
  classical
  unfold pmomL umom
  rw [← Fin.prod_const]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [mul_comm (expL ℓ t), pow_mul, sqd_pow_ℓ (ℓ := ℓ) Lu hL hr he, one_pow, one_mul,
    ← SymPlGH.Decision.Compile.Bal.OrdPal.fiber_momN Lu.toPeriodicLift hL hr hc he]
  have h1 : ∀ z : Fin q, (NumC.val (envOf L) (alphaN c z) ^ expL ℓ t) ^ ℓ = 1 := fun z => by
    rw [← pow_mul, mul_comm, pow_mul,
      alphaL (ℓ := ℓ) Lu hL hr hc he, one_pow]
  simp only [h1]
  rw [Finset.sum_boole]
  set e := SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he
  have hf : (Finset.univ.filter fun z : Fin q =>
      SymPlGH.Decision.Compile.Bal.OrdPal.clsOf Lu.toPeriodicLift hr hc hL he z = b t) =
      Finset.univ.filter fun z => Lu.rowClass z = e (b t) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv_clsN Lu hL hr hc he z]
    exact e.injective.eq_iff.symm
  rw [hf, ← Fintype.card_subtype, Lu.row_card]

include Lu hL hr he in
theorem pwHL_diag (a : colL c ℓ) : pwHL c ℓ (envOf L) a a = 1 := by
  simp only [pwHL, Matrix.of_apply]
  exact Finset.prod_eq_one fun t _ => by rw [huC_diag c _ _ (sqd_ne_zero Lu hL hr he _), one_pow]

include Lu hL hr he in
theorem pwHL_pow (a b : colL c ℓ) : pwHL c ℓ (envOf L) a b ^ ℓ = 1 := by
  simp only [pwHL, Matrix.of_apply]
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun t _ => by rw [← pow_mul, mul_comm, pow_mul, huC_pow_ℓ (ℓ := ℓ) Lu hL hr he, one_pow]

include Lu hL hr he in
theorem pwHL_pow_pred (a b : colL c ℓ) : pwHL c ℓ (envOf L) a b ^ (ℓ - 1) = star (pwHL c ℓ (envOf L) a b) := by
  have hl : 0 < ℓ := by have := (perL_even_one_lt c ℓ).2; omega
  have hu := pwHL_unit Lu hL hr he a b
  have hp := pwHL_pow Lu hL hr he a b
  calc pwHL c ℓ (envOf L) a b ^ (ℓ - 1) = pwHL c ℓ (envOf L) a b ^ (ℓ - 1) *
        (pwHL c ℓ (envOf L) a b * star (pwHL c ℓ (envOf L) a b)) := by rw [hu, mul_one]
    _ = pwHL c ℓ (envOf L) a b ^ ℓ * star (pwHL c ℓ (envOf L) a b) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hl]
    _ = _ := by rw [hp, one_mul]

variable (hdiag : ∀ a, Lu.core a a = 1)

include Lu hL hr hc he hdiag in
theorem pwHL_path (a a' : colL c ℓ) :
    ∑ b, pwHL c ℓ (envOf L) a b * pwHL c ℓ (envOf L) b a' ^ (ℓ - 1) =
      if a = a' then (Fintype.card (colL c ℓ) : ℂ) else 0 := by
  have h := pwHL_cols Lu hL hr hc he hdiag a a'
  have hs := pwHL_symm (ℓ := ℓ) Lu hr he
  have e1 : ∀ b, pwHL c ℓ (envOf L) a b * pwHL c ℓ (envOf L) b a' ^ (ℓ - 1) =
      star (star (pwHL c ℓ (envOf L) b a) * pwHL c ℓ (envOf L) b a') := fun b => by
    rw [pwHL_pow_pred Lu hL hr he, star_mul, star_star, mul_comm,
      show pwHL c ℓ (envOf L) a b = pwHL c ℓ (envOf L) b a from by
        have := congrFun (congrFun hs b) a; rw [Matrix.transpose_apply] at this; exact this]
  simp only [e1]
  rw [← star_sum, h]
  split_ifs <;> simp

end Colours

/-! ### Typed values realised by plane gadgets -/

/-- **A value on twin classes realised at colours**: a plane gadget of the power with `n` terminals of
degrees `d` whose value at colours is the product of the phases of the terminals to the powers of
their degrees times `z` at their classes. -/
def TypedAtL (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (yv : ℕ → ℝ) (q n : ℕ) (d : Fin n → ℕ)
    (z : (Fin n → colL c ℓ) → ℂ) : Prop :=
  ∃ f ∈ SymPlGH.FiniteType.degTensors (MYL c ℓ yv q) n d,
    ∀ p : Fin n → Fin (degL ℓ) → Fin q, f p = (∏ i, thYL c ℓ yv (p i) ^ d i) * z (clsYL c ℓ ∘ p)

section TypedOps

open SymPlGH.FiniteType

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  [NeZero (nCls c)] {ℓ : ℕ} [hP : Fact (PerAt c ℓ)]

theorem TypedAtL.congr {n : ℕ} {d d' : Fin n → ℕ} {z z' : (Fin n → colL c ℓ) → ℂ}
    (h : TypedAtL c ℓ (envOf L) q n d z) (hd : d = d') (hz : ∀ α, z α = z' α) : TypedAtL c ℓ (envOf L) q n d' z' := by
  subst hd
  obtain ⟨f, hf, hv⟩ := h
  exact ⟨f, hf, fun p => by rw [hv, hz]⟩

theorem TypedAtL.bare : TypedAtL c ℓ (envOf L) q 1 (fun _ => 0) (fun _ => 1) :=
  ⟨_, degTensors_bare _, fun p => by simp⟩

theorem TypedAtL.edge : TypedAtL c ℓ (envOf L) q 2 (fun _ => 1) (fun α => pwHL c ℓ (envOf L) (α 0) (α 1)) :=
  ⟨_, degTensors_edge _, fun p => by simp [MYL, Fin.prod_univ_two]⟩

theorem TypedAtL.append {n : ℕ} {d : Fin (n + 1) → ℕ} {z : (Fin (n + 1) → colL c ℓ) → ℂ}
    (h : TypedAtL c ℓ (envOf L) q (n + 1) d z) :
    TypedAtL c ℓ (envOf L) q (n + 2) (fun i => if h : (i : ℕ) < n + 1 then d ⟨i, h⟩ else 0)
      (fun α => z (fun i => α (Fin.castSucc i))) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_append _ hf, fun p => ?_⟩
  show f _ = _
  rw [hv]
  conv_rhs => rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false, dite_false, pow_zero,
    mul_one]
  rfl

include Lu hL hr hc he in
theorem TypedAtL.loop {n : ℕ} {d : Fin n → ℕ} {z : (Fin n → colL c ℓ) → ℂ}
    (h : TypedAtL c ℓ (envOf L) q n d z) (j : Fin n) :
    TypedAtL c ℓ (envOf L) q n (fun i => d i + if i = j then 2 else 0) z := by
  classical
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_loop _ hf j, fun p => ?_⟩
  simp only [hv, MYL, Matrix.of_apply, pwHL_diag Lu hL hr he, mul_one, pow_add]
  rw [Finset.prod_mul_distrib]
  have : ∏ i, thYL c ℓ (envOf L) (p i) ^ (if i = j then 2 else 0) = thYL c ℓ (envOf L) (p j) ^ 2 := by
    rw [Finset.prod_eq_single j (fun i _ hi => by rw [if_neg hi, pow_zero]) (by simp)]
    simp
  rw [this]
  ring

include Lu hL hr hc he in
theorem TypedAtL.hide {n : ℕ} {d : Fin (n + 2) → ℕ} {z : (Fin (n + 2) → colL c ℓ) → ℂ}
    (h : TypedAtL c ℓ (envOf L) q (n + 2) d z) :
    TypedAtL c ℓ (envOf L) q (n + 1) (fun i => d i.succ)
      (fun α => ∑ b, pmomL c ℓ (envOf L) (d 0) b * z (Fin.cons b α)) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_hide hf, fun p => ?_⟩
  show ∑ x, f (Fin.cons x p) = _
  simp only [hv]
  have hc' : ∀ x, clsYL c ℓ ∘ (Fin.cons x p : Fin (n + 2) → Fin (degL ℓ) → Fin q) =
      Fin.cons (clsYL c ℓ x) (clsYL c ℓ ∘ p) := fun x => by
    funext i; refine Fin.cases rfl (fun k => rfl) i
  have hp : ∀ x, ∏ i, thYL c ℓ (envOf L) ((Fin.cons x p : Fin (n + 2) → Fin (degL ℓ) → Fin q) i) ^ d i =
      thYL c ℓ (envOf L) x ^ d 0 * ∏ i, thYL c ℓ (envOf L) (p i) ^ d i.succ := fun x => by
    rw [Fin.prod_univ_succ]; rfl
  simp only [hc', hp]
  have e := fibre_sumL Lu hL hr hc he (d 0) (fun b => z (Fin.cons b (clsYL c ℓ ∘ p)))
  calc ∑ x, thYL c ℓ (envOf L) x ^ d 0 * (∏ i, thYL c ℓ (envOf L) (p i) ^ d i.succ) * z (Fin.cons (clsYL c ℓ x) (clsYL c ℓ ∘ p))
      = (∏ i, thYL c ℓ (envOf L) (p i) ^ d i.succ) *
          ∑ x, thYL c ℓ (envOf L) x ^ d 0 * z (Fin.cons (clsYL c ℓ x) (clsYL c ℓ ∘ p)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [e]

theorem TypedAtL.rotate {a b : ℕ} {d : Fin (a + b) → ℕ} {z : (Fin (a + b) → colL c ℓ) → ℂ}
    (h : TypedAtL c ℓ (envOf L) q (a + b) d z) :
    TypedAtL c ℓ (envOf L) q (b + a) (d ∘ finAddFlip.symm) (fun α => z (α ∘ finAddFlip)) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_rotateBlocks hf, fun p => ?_⟩
  show f _ = _
  rw [hv]
  congr 1
  rw [← Equiv.prod_comp finAddFlip (fun j => thYL c ℓ (envOf L) (p j) ^ (d ∘ finAddFlip.symm) j)]
  simp

variable (hdiag : ∀ a, Lu.core a a = 1)

include Lu hL hr hc he hdiag in
theorem sum_pathXL (y X : Fin (degL ℓ) → Fin q) :
    ∑ w, MYL c ℓ (envOf L) q w X ^ (ℓ - 1) * MYL c ℓ (envOf L) q y w ^ 1 =
      (Lu.rowSize : ℂ) ^ degL ℓ * Fintype.card (colL c ℓ) * thYL c ℓ (envOf L) y * thYL c ℓ (envOf L) X ^ (ℓ - 1) *
        (if clsYL c ℓ y = clsYL c ℓ X then 1 else 0) := by
  have hl : 0 < ℓ := by have := (perL_even_one_lt c ℓ).2; omega
  have e1 : ∀ w, MYL c ℓ (envOf L) q w X ^ (ℓ - 1) * MYL c ℓ (envOf L) q y w ^ 1 =
      thYL c ℓ (envOf L) y * thYL c ℓ (envOf L) X ^ (ℓ - 1) * (thYL c ℓ (envOf L) w ^ ℓ *
        (pwHL c ℓ (envOf L) (clsYL c ℓ y) (clsYL c ℓ w) * pwHL c ℓ (envOf L) (clsYL c ℓ w) (clsYL c ℓ X) ^ (ℓ - 1))) := by
    intro w
    simp only [MYL, Matrix.of_apply, pow_one, mul_pow]
    have e : thYL c ℓ (envOf L) w ^ ℓ = thYL c ℓ (envOf L) w ^ (ℓ - 1) * thYL c ℓ (envOf L) w := by
      rw [← pow_succ, Nat.sub_add_cancel hl]
    rw [e]
    ring
  simp only [e1]
  rw [← Finset.mul_sum, fibre_sumL Lu hL hr hc he (ℓ)
    (fun b => pwHL c ℓ (envOf L) (clsYL c ℓ y) b * pwHL c ℓ (envOf L) b (clsYL c ℓ X) ^ (ℓ - 1))]
  simp only [pmomL_ℓ Lu hL hr hc he]
  rw [← Finset.mul_sum, pwHL_path Lu hL hr hc he hdiag]
  split_ifs <;> ring

include Lu hL hr hc he hdiag in
theorem sum_pathYL (y X : Fin (degL ℓ) → Fin q) :
    ∑ w, MYL c ℓ (envOf L) q w X ^ 1 * MYL c ℓ (envOf L) q y w ^ (ℓ - 1) =
      (Lu.rowSize : ℂ) ^ degL ℓ * Fintype.card (colL c ℓ) * thYL c ℓ (envOf L) X * thYL c ℓ (envOf L) y ^ (ℓ - 1) *
        (if clsYL c ℓ y = clsYL c ℓ X then 1 else 0) := by
  have hs : ∀ u v, MYL c ℓ (envOf L) q u v = MYL c ℓ (envOf L) q v u := fun u v => by
    simp only [MYL, Matrix.of_apply]
    rw [show pwHL c ℓ (envOf L) (clsYL c ℓ u) (clsYL c ℓ v) = pwHL c ℓ (envOf L) (clsYL c ℓ v) (clsYL c ℓ u) from by
      have := congrFun (congrFun (pwHL_symm (ℓ := ℓ) Lu hr he) (clsYL c ℓ v)) (clsYL c ℓ u)
      rw [Matrix.transpose_apply] at this; exact this]
    ring
  have e := sum_pathXL Lu hL hr hc he hdiag X y
  have e2 : ∀ w, MYL c ℓ (envOf L) q w X ^ 1 * MYL c ℓ (envOf L) q y w ^ (ℓ - 1) =
      MYL c ℓ (envOf L) q w y ^ (ℓ - 1) * MYL c ℓ (envOf L) q X w ^ 1 := fun w => by
    rw [hs w X, hs y w, mul_comm]
  simp only [e2, e]
  by_cases h : clsYL c ℓ y = clsYL c ℓ X
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

include Lu hL hr hc he hdiag in
/-- **An equality path from the first to the last terminal**, an edge at the last and a conjugate
edge at the first. -/
theorem TypedAtL.pathX {n : ℕ} {d : Fin (n + 2) → ℕ} {z : (Fin (n + 2) → colL c ℓ) → ℂ}
    (h : TypedAtL c ℓ (envOf L) q (n + 2) d z) :
    TypedAtL c ℓ (envOf L) q (n + 2)
      (fun i => d i + (if (i : ℕ) = 0 then ℓ - 1 else 0) + (if (i : ℕ) = n + 1 then 1 else 0))
      (fun α => (Lu.rowSize : ℂ) ^ degL ℓ * Fintype.card (colL c ℓ) *
        (if α (Fin.last (n + 1)) = α 0 then 1 else 0) * z α) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_path2 _ (ℓ - 1) 1 hf, fun p => ?_⟩
  simp only [hv, sum_pathXL Lu hL hr hc he hdiag, pow_add, Finset.prod_mul_distrib]
  rw [ite_val_prod0 (fun i => thYL c ℓ (envOf L) (p i)), ite_val_prodL (fun i => thYL c ℓ (envOf L) (p i))]
  simp only [Function.comp_apply]
  ring

include Lu hL hr hc he hdiag in
/-- **An equality path from the first to the last terminal**, an edge at the first and a conjugate
edge at the last. -/
theorem TypedAtL.pathY {n : ℕ} {d : Fin (n + 2) → ℕ} {z : (Fin (n + 2) → colL c ℓ) → ℂ}
    (h : TypedAtL c ℓ (envOf L) q (n + 2) d z) :
    TypedAtL c ℓ (envOf L) q (n + 2)
      (fun i => d i + (if (i : ℕ) = 0 then 1 else 0) + (if (i : ℕ) = n + 1 then ℓ - 1 else 0))
      (fun α => (Lu.rowSize : ℂ) ^ degL ℓ * Fintype.card (colL c ℓ) *
        (if α (Fin.last (n + 1)) = α 0 then 1 else 0) * z α) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_path2 _ 1 (ℓ - 1) hf, fun p => ?_⟩
  simp only [hv, sum_pathYL Lu hL hr hc he hdiag, pow_add, Finset.prod_mul_distrib]
  rw [ite_val_prod0 (fun i => thYL c ℓ (envOf L) (p i)), ite_val_prodL (fun i => thYL c ℓ (envOf L) (p i))]
  simp only [Function.comp_apply]
  ring

include Lu hL hr hc he in
/-- **A typed value is the value on twin classes of a plane gadget** of the power with the same degrees. -/
theorem TypedAtL.realise {n : ℕ} {d : Fin n → ℕ} {z : (Fin n → colL c ℓ) → ℂ}
    (h : TypedAtL c ℓ (envOf L) q n d z) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) = d i) ∧
        ∀ α, z α = classPL c ℓ (envOf L) G α := by
  obtain ⟨f, ⟨V, E, _, _, G, hD, hdeg, rfl⟩, hv⟩ := h
  refine ⟨V, E, inferInstance, inferInstance, G, hD, hdeg, fun α => ?_⟩
  choose pin hpin using fun i => clsYL_surj Lu hL hr hc he (α i)
  have hα : clsYL c ℓ ∘ pin = α := funext hpin
  have h1 := hv pin
  rw [bgv_MYL Lu hL hr hc he, hα] at h1
  simp only [hdeg] at h1
  have hne : ∏ i, thYL c ℓ (envOf L) (pin i) ^ d i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (thYL_ne Lu hL hr hc he _)
  exact (mul_left_cancel₀ hne h1).symm

end TypedOps

/-! ### The gadgets of the given tensors -/

section Gadgets

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  [NeZero (nCls c)] {ℓ : ℕ} [hP : Fact (PerAt c ℓ)] (hdiag : ∀ a, Lu.core a a = 1)

/-- The number `t m'` of an equality path. -/
abbrev rhoPL (Lu : OrdinaryLift D) (c : SheetCode) (ℓ : ℕ) : ℂ := (Lu.rowSize : ℂ) ^ degL ℓ * Fintype.card (colL c ℓ)

include Lu hL hr hc he in
theorem TypedAtL.loopsAt {n : ℕ} {d : Fin n → ℕ} {z : (Fin n → colL c ℓ) → ℂ}
    (h : TypedAtL c ℓ (envOf L) q n d z) (j : Fin n) :
    ∀ k : ℕ, TypedAtL c ℓ (envOf L) q n (fun i => d i + if i = j then 2 * k else 0) z
  | 0 => h.congr (by funext i; simp) (fun _ => rfl)
  | k + 1 => by
    have := (TypedAtL.loopsAt h j k).loop Lu hL hr hc he j
    refine this.congr ?_ (fun _ => rfl)
    funext i
    split_ifs <;> omega

include Lu hL hr hc he hdiag in
/-- **The equality of a reversed and an odd leg**: an edge at the second terminal and a conjugate
edge at the first. -/
theorem gadL_YX : TypedAtL c ℓ (envOf L) q 2 (fun i => if (i : ℕ) = 0 then ℓ - 1 else 1)
    (fun α => rhoPL Lu c ℓ * (if α 1 = α 0 then 1 else 0)) := by
  have h := ((TypedAtL.bare (c := c) (ℓ := ℓ) (L := L) (q := q)).append).pathX Lu hL hr hc he hdiag
  refine h.congr ?_ ?_
  · funext i; fin_cases i <;> simp
  · intro α; simp [rhoPL]

include Lu hL hr hc he hdiag in
/-- **The equality of two even legs**: two equality paths in opposite directions. -/
theorem gadL_AA : TypedAtL c ℓ (envOf L) q 2 (fun _ => ℓ)
    (fun α => rhoPL Lu c ℓ ^ 2 * (if α 1 = α 0 then 1 else 0)) := by
  have hl : 0 < ℓ := by have := (perL_even_one_lt c ℓ).2; omega
  have h := (gadL_YX (ℓ := ℓ) Lu hL hr hc he hdiag).pathY Lu hL hr hc he hdiag
  refine h.congr ?_ ?_
  · funext i; fin_cases i <;> simp <;> omega
  · intro α; simp only [Fin.last]; split_ifs <;> simp_all [rhoPL] <;> ring

include Lu hL hr hc he hdiag in
/-- **The equality of two reversed legs**: the equality path with loops at its odd end. -/
theorem gadL_YY : TypedAtL c ℓ (envOf L) q 2 (fun _ => ℓ - 1)
    (fun α => rhoPL Lu c ℓ * (if α 1 = α 0 then 1 else 0)) := by
  have hl := (perL_even_one_lt c ℓ)
  have h := (gadL_YX (ℓ := ℓ) Lu hL hr hc he hdiag).loopsAt Lu hL hr hc he 1 (ℓ / 2 - 1)
  refine h.congr ?_ (fun _ => rfl)
  funext i; fin_cases i <;> simp; omega

include Lu hL hr hc he hdiag in
/-- **The copying tensor of an even leg**: two even equalities at the first terminal. -/
theorem gadL_AAA : TypedAtL c ℓ (envOf L) q 3 (fun i => if (i : ℕ) = 0 then 2 * ℓ else ℓ)
    (fun α => rhoPL Lu c ℓ ^ 4 * (if α 1 = α 0 then 1 else 0) * (if α 2 = α 0 then 1 else 0)) := by
  have hl : 0 < ℓ := by have := (perL_even_one_lt c ℓ).2; omega
  have h := (((gadL_AA (ℓ := ℓ) Lu hL hr hc he hdiag).append).pathX Lu hL hr hc he hdiag).pathY Lu hL hr hc he hdiag
  refine h.congr ?_ ?_
  · funext i; fin_cases i <;> simp <;> omega
  · intro α; simp only [Fin.last]; split_ifs <;> simp_all [rhoPL] <;> ring

include Lu hL hr hc he hdiag in
/-- **The equality of a reversed, an odd and an even leg.** -/
theorem gadL_YXA : TypedAtL c ℓ (envOf L) q 3
    (fun i => if (i : ℕ) = 0 then 2 * ℓ - 1 else if (i : ℕ) = 1 then 1 else ℓ)
    (fun α => rhoPL Lu c ℓ ^ 3 * (if α 1 = α 0 then 1 else 0) * (if α 2 = α 0 then 1 else 0)) := by
  have hl : 0 < ℓ := by have := (perL_even_one_lt c ℓ).2; omega
  have h := (((gadL_YX (ℓ := ℓ) Lu hL hr hc he hdiag).append).pathX Lu hL hr hc he hdiag).pathY Lu hL hr hc he hdiag
  refine h.congr ?_ ?_
  · funext i; fin_cases i <;> simp <;> omega
  · intro α; simp only [Fin.last]; split_ifs <;> simp_all [rhoPL] <;> ring

include Lu hL hr hc he hdiag in
/-- **The equality of a reversed, an even and an odd leg.** -/
theorem gadL_YAX : TypedAtL c ℓ (envOf L) q 3
    (fun i => if (i : ℕ) = 0 then 2 * ℓ - 1 else if (i : ℕ) = 1 then ℓ else 1)
    (fun α => rhoPL Lu c ℓ ^ 3 * (if α 1 = α 0 then 1 else 0) * (if α 2 = α 0 then 1 else 0)) := by
  have hl : 0 < ℓ := by have := (perL_even_one_lt c ℓ).2; omega
  have h := ((gadL_AA (ℓ := ℓ) Lu hL hr hc he hdiag).append).pathX Lu hL hr hc he hdiag
  refine h.congr ?_ ?_
  · funext i; fin_cases i <;> simp <;> omega
  · intro α; simp only [Fin.last]; split_ifs <;> simp_all [rhoPL] <;> ring

theorem sum_deltaL (k : ℕ) (g : colL c ℓ → ℂ) (a : colL c ℓ) :
    ∑ b, g b * (if a = b then 1 else 0) = g a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb), mul_zero]) (by simp)]
  simp

include Lu hL hr hc he hdiag in
/-- **A moment at an odd degree on an odd leg**: the equality path with loops at its reversed end,
which is then closed. -/
theorem gadL_momX {n0 : ℕ} (hn : n0 < ℓ) (hodd : n0 % 2 = 1) :
    TypedAtL c ℓ (envOf L) q 1 (fun _ => 1) (fun α => rhoPL Lu c ℓ * pmomL c ℓ (envOf L) n0 (α 0)) := by
  have hl : 0 < ℓ := by have := (perL_even_one_lt c ℓ).2; omega
  have h := ((gadL_YX (ℓ := ℓ) Lu hL hr hc he hdiag).loopsAt Lu hL hr hc he 0 ((n0 + 1) / 2)).hide Lu hL hr hc he
  refine h.congr ?_ ?_
  · funext i; fin_cases i; simp
  · intro α
    have hd : ℓ - 1 + 2 * ((n0 + 1) / 2) = n0 + ℓ * 1 := by omega
    simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.cons_one, Fin.cons_zero, hd]
    have e : ∀ b, pmomL c ℓ (envOf L) (n0 + ℓ * 1) b * (rhoPL Lu c ℓ * if α 0 = b then 1 else 0) =
        (rhoPL Lu c ℓ * pmomL c ℓ (envOf L) n0 b) * (if α 0 = b then 1 else 0) := fun b => by
      rw [pmomL_mod Lu hL hr hc he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]; ring
    simp only [e]
    exact sum_deltaL 0 (fun b => rhoPL Lu c ℓ * pmomL c ℓ (envOf L) n0 b) (α 0)

include Lu hL hr hc he hdiag in
/-- **A moment at an even degree on an even leg**: the even equality with loops at one end, which is
then closed. -/
theorem gadL_momA {n0 : ℕ} (hn : n0 < ℓ) (hev : n0 % 2 = 0) :
    TypedAtL c ℓ (envOf L) q 1 (fun _ => ℓ) (fun α => rhoPL Lu c ℓ ^ 2 * pmomL c ℓ (envOf L) n0 (α 0)) := by
  have hl : 0 < ℓ := by have := (perL_even_one_lt c ℓ).2; omega
  have h := ((gadL_AA (ℓ := ℓ) Lu hL hr hc he hdiag).loopsAt Lu hL hr hc he 0 (n0 / 2)).hide Lu hL hr hc he
  refine h.congr ?_ ?_
  · funext i; fin_cases i; simp
  · intro α
    have hd : ℓ + 2 * (n0 / 2) = n0 + ℓ * 1 := by omega
    simp only [Fin.isValue, ↓reduceIte, Fin.cons_one, Fin.cons_zero, hd]
    have e : ∀ b, pmomL c ℓ (envOf L) (n0 + ℓ * 1) b * (rhoPL Lu c ℓ ^ 2 * if α 0 = b then 1 else 0) =
        (rhoPL Lu c ℓ ^ 2 * pmomL c ℓ (envOf L) n0 b) * (if α 0 = b then 1 else 0) := fun b => by
      rw [pmomL_mod Lu hL hr hc he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]; ring
    simp only [e]
    exact sum_deltaL 0 (fun b => rhoPL Lu c ℓ ^ 2 * pmomL c ℓ (envOf L) n0 b) (α 0)

end Gadgets

/-! ### Section 43.1: the given tensors are typed tensors -/

section Final

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  [NeZero (nCls c)] {ℓ : ℕ} [hP : Fact (PerAt c ℓ)]

/-- The conclusion of `givTL_typed` for one typed tensor `(ss, σ)`. -/
def TypedTensorL (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (y : ℕ → ℝ) (ss : List Srt) (σ : List (colL c ℓ) → ℂ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin ss.length ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) % ℓ = legRes ℓ (ss.get i)) ∧
    ∃ κ : ℂ, κ ≠ 0 ∧
      (∀ (l : List (colL c ℓ)) (h : l.length = ss.length), σ l = κ * classPL c ℓ y G (fun i => l.get (Fin.cast h.symm i))) ∧
      ∀ z, read (psiTL c ℓ y) ss σ z = κ * read (psiTL c ℓ y) ss
        (fun l => if h : l.length = ss.length then classPL c ℓ y G (fun i => l.get (Fin.cast h.symm i)) else 0) z

include Lu hL hr hc he in
theorem typedTensorL_of {ss : List Srt} {σ : List (colL c ℓ) → ℂ} {d : Fin ss.length → ℕ}
    {z : (Fin ss.length → colL c ℓ) → ℂ} (h : TypedAtL c ℓ (envOf L) q ss.length d z)
    (hres : ∀ i, d i % ℓ = legRes ℓ (ss.get i)) (κ : ℂ) (hκ : κ ≠ 0)
    (hσ : ∀ α, σ (List.ofFn α) = κ * z α) : TypedTensorL c ℓ (envOf L) ss σ := by
  obtain ⟨V, E, _, _, G, hDr, hdeg, hz⟩ := h.realise Lu hL hr hc he
  have ha : ∀ (l : List (colL c ℓ)) (h : l.length = ss.length),
      σ l = κ * classPL c ℓ (envOf L) G (fun i => l.get (Fin.cast h.symm i)) := fun l h => by
    have e : l = List.ofFn (fun i : Fin ss.length => l.get (Fin.cast h.symm i)) := by
      conv_lhs => rw [← List.ofFn_get l]
      exact List.ofFn_congr h l.get
    have hh := hσ (fun i : Fin ss.length => l.get (Fin.cast h.symm i))
    rw [← e] at hh
    rw [hh, hz]
  refine ⟨V, E, inferInstance, inferInstance, G, hDr, fun i => by rw [hdeg]; exact hres i, κ, hκ, ha, fun w => ?_⟩
  unfold read
  rcases hrd : rd (psiTL c ℓ (envOf L)) ss w with _ | r
  · simp
  · have hl := (rd_length (psiTL c ℓ (envOf L)) ss w r hrd).1
    simp only [dif_pos hl, ha r.1 hl]
    ring

theorem rhoPL_ne (Lu : OrdinaryLift D) (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] : rhoPL Lu c ℓ ≠ 0 := by
  unfold rhoPL
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 Lu.rowSize_pos.ne')) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end Final

/-- **The given tensors of Section 43.1 are typed tensors** (Section 17.5, Section 43.1): each tensor
`(ss, σ)` of the list `givTL` is, up to a nonzero number `κ`, the value on twin classes of a plane gadget of
the synchronised power at a period `ℓ` of the choice with unit diagonal (even, at least `2`, passing the
test of a period) whose terminals have the degrees of its legs modulo `ℓ` (`0` for an even,
`1` for an odd and `-1` for a reversed leg), and so is its reading on colour wires through `emb` and its
conjugate. This includes the equality of two reversed legs: loops bring the degree to the residue `-1`,
and with unit diagonal they change no value on twin classes. -/
theorem givTL_typed {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    (ℓ : ℕ) (hℓ1 : 1 < ℓ) (hℓ2 : ℓ % 2 = 0) (hℓB : SymPlGH.Decision.Compile.Bal.OrdPal.periodB c ℓ = true)
    [NeZero (nCls c)] :
    ∀ e ∈ givTL c ℓ (envOf L), TypedTensorL c ℓ (envOf L) e.1 e.2 := by
  haveI : Fact (PerAt c ℓ) := ⟨⟨hℓ1, hℓ2, hℓB⟩⟩
  obtain ⟨Lu, hU⟩ := (SymPlGH.Paper.OddMomentSharp.periodB_iff_exists_lift hd hS hℓ1 hℓ2).1 hℓB
  obtain ⟨-, hr, hc, -⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  have hL := hD.1
  have he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y) := fun x y => hD.2 x y
  obtain ⟨-, -, hdiag, -, -⟩ := hU
  have hl1 := (perL_even_one_lt c ℓ).2
  have hρ := rhoPL_ne Lu c ℓ
  have m0 : ℓ % ℓ = 0 := Nat.mod_self _
  have m2 : 2 * ℓ % ℓ = 0 := Nat.mul_mod_left _ _
  have m1 : 1 % ℓ = 1 := Nat.mod_eq_of_lt hl1
  have mY : (ℓ - 1) % ℓ = ℓ - 1 := Nat.mod_eq_of_lt (by omega)
  have mY2 : (2 * ℓ - 1) % ℓ = ℓ - 1 := by
    rw [show 2 * ℓ - 1 = (ℓ - 1) + ℓ * 1 by omega, Nat.add_mul_mod_self_left, mY]
  have h3 : ∀ (a b d : colL c ℓ) (k : ℂ), k ≠ 0 →
      (eqT [a, b, d] : ℂ) = k⁻¹ * (k * (if b = a then 1 else 0) * (if d = a then 1 else 0)) := by
    intro a b d k hk
    rw [eqT_three]
    by_cases h1 : b = a
    · subst h1
      by_cases h2 : d = b
      · subst h2; simp [hk]
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  have resYXA : ∀ j : Fin 3, (fun i : Fin 3 => if (i : ℕ) = 0 then 2 * ℓ - 1 else if (i : ℕ) = 1 then 1
      else ℓ) j % ℓ = legRes ℓ (([.Y, .X, .A] : List Srt).get j) := fun j => by
    fin_cases j <;> simp [legRes, m0, m1, mY2]
  have resYAX : ∀ j : Fin 3, (fun i : Fin 3 => if (i : ℕ) = 0 then 2 * ℓ - 1 else if (i : ℕ) = 1 then ℓ
      else 1) j % ℓ = legRes ℓ (([.Y, .A, .X] : List Srt).get j) := fun j => by
    fin_cases j <;> simp [legRes, m0, m1, mY2]
  intro e he'
  simp only [givTL, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he'
  rcases he' with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨n, hn, rfl⟩)
  · exact typedTensorL_of Lu hL hr hc he (ss := [.A]) TypedAtL.bare (fun i => by fin_cases i; simp [legRes])
      1 one_ne_zero fun α => by simp [eqT_one]
  · exact typedTensorL_of Lu hL hr hc he (ss := [.A, .A, .A]) (gadL_AAA Lu hL hr hc he hdiag)
      (fun i => by fin_cases i <;> simp [legRes, m0, m2]) _ (inv_ne_zero (pow_ne_zero 4 hρ))
      fun α => by simp only [List.ofFn_succ, List.ofFn_zero]; rw [h3 _ _ _ _ (pow_ne_zero 4 hρ)]; simp [mul_assoc]
  · exact typedTensorL_of Lu hL hr hc he (ss := [.A]) TypedAtL.bare (fun i => by fin_cases i; simp [legRes])
      1 one_ne_zero fun α => by simp [eqT_one]
  · exact typedTensorL_of Lu hL hr hc he (ss := [.A, .A, .A]) (gadL_AAA Lu hL hr hc he hdiag)
      (fun i => by fin_cases i <;> simp [legRes, m0, m2]) _ (inv_ne_zero (pow_ne_zero 4 hρ))
      fun α => by simp only [List.ofFn_succ, List.ofFn_zero]; rw [h3 _ _ _ _ (pow_ne_zero 4 hρ)]; simp [mul_assoc]
  · -- [X, Y, A]
    exact typedTensorL_of Lu hL hr hc he (ss := [.X, .Y, .A])
      (TypedAtL.rotate (a := 2) (b := 1) (gadL_YAX Lu hL hr hc he hdiag))
      (fun i => by
        rw [show ([.X, .Y, .A] : List Srt).get i = ([.Y, .A, .X] : List Srt).get ((@finAddFlip 2 1).symm i) by
          fin_cases i <;> decide]
        exact resYAX ((@finAddFlip 2 1).symm i)) _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans ((allcomp_iff (@finAddFlip 2 1) α).symm.trans
          (all3_iff (α ∘ @finAddFlip 2 1)).symm)) (pow_ne_zero 3 hρ)
  · -- [X, A, Y]
    exact typedTensorL_of Lu hL hr hc he (ss := [.X, .A, .Y])
      (TypedAtL.rotate (a := 1) (b := 2) (gadL_YXA Lu hL hr hc he hdiag))
      (fun i => by
        rw [show ([.X, .A, .Y] : List Srt).get i = ([.Y, .X, .A] : List Srt).get ((@finAddFlip 1 2).symm i) by
          fin_cases i <;> decide]
        exact resYXA ((@finAddFlip 1 2).symm i)) _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans ((allcomp_iff (@finAddFlip 1 2) α).symm.trans
          (all3_iff (α ∘ @finAddFlip 1 2)).symm)) (pow_ne_zero 3 hρ)
  · -- [Y, X, A]
    exact typedTensorL_of Lu hL hr hc he (ss := [.Y, .X, .A]) (gadL_YXA Lu hL hr hc he hdiag)
      resYXA _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans (all3_iff α).symm) (pow_ne_zero 3 hρ)
  · -- [Y, A, X]
    exact typedTensorL_of Lu hL hr hc he (ss := [.Y, .A, .X]) (gadL_YAX Lu hL hr hc he hdiag)
      resYAX _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans (all3_iff α).symm) (pow_ne_zero 3 hρ)
  · -- [A, X, Y]
    exact typedTensorL_of Lu hL hr hc he (ss := [.A, .X, .Y])
      (TypedAtL.rotate (a := 1) (b := 2) (gadL_YAX Lu hL hr hc he hdiag))
      (fun i => by
        rw [show ([.A, .X, .Y] : List Srt).get i = ([.Y, .A, .X] : List Srt).get ((@finAddFlip 1 2).symm i) by
          fin_cases i <;> decide]
        exact resYAX ((@finAddFlip 1 2).symm i)) _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans ((allcomp_iff (@finAddFlip 1 2) α).symm.trans
          (all3_iff (α ∘ @finAddFlip 1 2)).symm)) (pow_ne_zero 3 hρ)
  · -- [A, Y, X]
    exact typedTensorL_of Lu hL hr hc he (ss := [.A, .Y, .X])
      (TypedAtL.rotate (a := 2) (b := 1) (gadL_YXA Lu hL hr hc he hdiag))
      (fun i => by
        rw [show ([.A, .Y, .X] : List Srt).get i = ([.Y, .X, .A] : List Srt).get ((@finAddFlip 2 1).symm i) by
          fin_cases i <;> decide]
        exact resYXA ((@finAddFlip 2 1).symm i)) _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans ((allcomp_iff (@finAddFlip 2 1) α).symm.trans
          (all3_iff (α ∘ @finAddFlip 2 1)).symm)) (pow_ne_zero 3 hρ)
  · -- [Y, Y]
    exact typedTensorL_of Lu hL hr hc he (ss := [.Y, .Y]) (gadL_YY Lu hL hr hc he hdiag)
      (fun i => by fin_cases i <;> simp [legRes, mY]) _ (inv_ne_zero hρ)
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_pair]
        split_ifs with h1 h2 h2
        · rw [mul_one, inv_mul_cancel₀ hρ]
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp
  · -- [X, X]
    exact typedTensorL_of Lu hL hr hc he (ss := [.X, .X]) TypedAtL.edge
      (fun i => by fin_cases i <;> simp [legRes, m1]) _ (inv_ne_zero (sqmL_ne_zero c ℓ))
      fun α => by simp [List.ofFn_succ, pairW, edgeTL]
  · -- [A, A]
    exact typedTensorL_of Lu hL hr hc he (ss := [.A, .A]) (gadL_AA (ℓ := ℓ) Lu hL hr hc he hdiag)
      (fun i => by fin_cases i <;> simp [legRes, m0]) _ (inv_ne_zero (pow_ne_zero 2 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_pair]
        split_ifs with h1 h2 h2
        · rw [mul_one, inv_mul_cancel₀ (pow_ne_zero 2 hρ)]
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp
  · -- the moments
    simp only [nzDegL, List.mem_filter, List.mem_range, decide_eq_true_eq] at hn
    obtain ⟨hlt, hnz⟩ := hn
    have hpn := pnormL_ne_zero c ℓ (envOf L) hnz
    by_cases hp : n % 2 = 0
    · exact typedTensorL_of Lu hL hr hc he (ss := [if n % 2 = 0 then .A else .X]) (gadL_momA Lu hL hr hc he hdiag hlt hp)
        (fun i => by fin_cases i; simp [legRes, hp, m0]) ((pnormL c ℓ (envOf L) n : ℂ) * rhoPL Lu c ℓ ^ 2)⁻¹
        (inv_ne_zero (mul_ne_zero hpn (pow_ne_zero 2 hρ)))
        fun α => by
          simp only [List.ofFn_succ, List.ofFn_zero, spiderEff_one, nmomL]
          exact div_eq_aux _ _ _ hpn (pow_ne_zero 2 hρ)
    · have ho : n % 2 = 1 := by omega
      exact typedTensorL_of Lu hL hr hc he (ss := [if n % 2 = 0 then .A else .X]) (gadL_momX Lu hL hr hc he hdiag hlt ho)
        (fun i => by fin_cases i; simp [legRes, hp, m1]) ((pnormL c ℓ (envOf L) n : ℂ) * rhoPL Lu c ℓ)⁻¹
        (inv_ne_zero (mul_ne_zero hpn hρ))
        fun α => by
          simp only [List.ofFn_succ, List.ofFn_zero, spiderEff_one, nmomL]
          exact div_eq_aux _ _ _ hpn hρ

end SymPlGH.Paper.OddMomentCertificate
