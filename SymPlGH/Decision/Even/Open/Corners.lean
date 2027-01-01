module

public import SymPlGH.Decision.Even.Open.Grown
public import SymPlGH.Even.Direct.HostCube
public import SymPlGH.Core.Checkerboard.CheckerboardHostCorners

@[expose] public section

attribute [local simp] Function.swap

/-!
# Corners and fringe leaves of a host word

Lemma 14.7 (for a host product `F` of fringes with input word `Y`, `P_i F(y) = Σ_j F(h^Y_{ji} y) P_j` and
`P_i F(y) P_j = F(h^Y_{ji} y) P_j`: for an own leaf this is the own equation, for an opposite leaf one uses
`T = T̃ s_1^*` and its opposite equation, and for a product the first equality is applied twice) with Theorem
42.1 and Lemma 14.4.

The corners of the source host are the rank-one projections `P_x` (the shore L) and `Q_y` (the shore R)
of a Hadamard matrix `H` of order `n`. A fringe leaf of the shore `s` is `j_s(T) = Σ_x T(x) Proj_s(x)` for
a map `T` from its input word to the strand (`jLeaf`). In the order `P Q` a pair of corners is expanded
in the order `Q P` with the coefficients of the crossing `s_1` of the two shores, and conversely
(`Pc_mul_Qc`, `Qc_mul_Pc`).

* `OppSquareR`, `OppSquareL`: the opposite squares of a decoder of `A_R` and of `A_L` (Theorem 42.1,
  test 3), in the form of the role laws of the certificate.
* `CornerLawP`: the corner law of Lemma 14.7 at `P` for a host matrix depending on an assignment of
  its input word. `cornerLawP_own` (an own leaf, from the own square), `cornerLawP_opp` (an opposite
  leaf, from the opposite square), `cornerLawP_one`, `cornerLawP_mul` (products), and
  `cornerLawP_sandwich`: `P_i F(y) P_j = F(h^Y_{j i} y) P_j`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition Matrix
open scoped BigOperators

variable {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)

/-- The corner of the shore L at the colour `x`: `P_x = e_x e_xᵀ`. -/
abbrev Pc (x : Fin n) : Matrix (Fin n) (Fin n) ℂ := checkerboardRowProjection x

/-- The corner of the shore R at the colour `y`: `Q_y = n⁻¹ H_{·y} H_{·y}^*`. -/
abbrev Qc (y : Fin n) : Matrix (Fin n) (Fin n) ℂ := checkerboardColumnProjection H y

/-- The corner of the shore `s` (`false` the shore L). -/
def corner (s : Bool) (x : Fin n) : Matrix (Fin n) (Fin n) ℂ := if s then Qc H x else Pc x

/-- **A fringe leaf of the shore `s`** (Section 14): `j_s(T) = Σ_x T(x) Proj_s(x)`. -/
def jLeaf (s : Bool) (T : ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ := ∑ x : Fin n, T x.val • corner H s x

section Hadamard

variable {H} (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0)

include hH in
/-- Every entry of the Hadamard table is unimodular. -/
theorem had_unit (a b : Fin n) : H a b * star (H a b) = 1 :=
  Unitary.mul_star_self_of_mem (hH.apply_mem a b)

include hH in
/-- The rows of the Hadamard table are orthogonal with squared norm `n`. -/
theorem had_row (a b : Fin n) : ∑ y : Fin n, H a y * star (H b y) = if a = b then (n : ℂ) else 0 := by
  have h := congrFun (congrFun hH.mul_conjTranspose a) b
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
    using h

include hH in
/-- The columns of the Hadamard table are orthogonal with squared norm `n`. -/
theorem had_col (a b : Fin n) : ∑ c : Fin n, star (H c a) * H c b = if a = b then (n : ℂ) else 0 := by
  have h := congrFun (congrFun hH.conjTranspose_mul a) b
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
    using h

/-- The natural-indexed entry of `H` at in-range indices is the entry of `H`. -/
theorem natEntry_fin (a b : Fin n) : natEntry H a.val b.val = H a b := by
  simp [natEntry]

/-- The coordinate projections `P_i` are orthogonal idempotents. -/
theorem Pc_mul_Pc (i t : Fin n) : Pc i * Pc t = if t = i then Pc i else 0 := by
  ext a b
  simp only [Matrix.mul_apply, checkerboardRowProjection_apply]
  by_cases h : t = i
  · subst h
    simp only [ite_true]
    rw [Finset.sum_eq_single t (fun c _ hc => by simp [hc]) (by simp)]
    by_cases ha : a = t <;> by_cases hb : b = t <;> simp [ha, hb, Pc, checkerboardRowProjection_apply]
  · simp only [h, ite_false, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c = i
    · subst hc
      have : ¬ c = t := fun e => h e.symm
      simp [this]
    · simp [hc]

include hH hn in
/-- The Hadamard projections `Q_j` are orthogonal idempotents. -/
theorem Qc_mul_Qc (j t : Fin n) : Qc H j * Qc H t = if t = j then Qc H j else 0 := by
  ext a b
  simp only [Matrix.mul_apply, checkerboardColumnProjection_apply, Fintype.card_fin]
  have expand : ∀ c : Fin n, (n : ℂ)⁻¹ * (H a j * star (H c j)) * ((n : ℂ)⁻¹ * (H c t * star (H b t))) =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H a j * star (H b t)) * (star (H c j) * H c t) := fun c => by ring
  simp only [expand, ← Finset.mul_sum, had_col hH]
  split_ifs with h₁ h₂ h₂
  · subst h₁
    simp only [checkerboardColumnProjection_apply, Fintype.card_fin]
    field_simp
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · simp

include hH hn in
/-- **A corner `Q` before a corner `P`** (Lemma 14.4): `Q_y P_x = Σ_{c,f} s_1(f, c; y, x) P_f Q_c`. -/
theorem Qc_mul_Pc (y x : Fin n) :
    Qc H y * Pc x = ∑ c : Fin n, ∑ f : Fin n, crossingEntry H f.val c.val y.val x.val • (Pc f * Qc H c) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, checkerboardRowProjection_apply,
    checkerboardColumnProjection_apply, Fintype.card_fin]
  have left : ∑ m : Fin n, (n : ℂ)⁻¹ * (H a y * star (H m y)) * (if m = x ∧ b = x then (1 : ℂ) else 0) =
      if b = x then (n : ℂ)⁻¹ * (H a y * star (H x y)) else 0 := by
    rw [Finset.sum_eq_single x]
    · by_cases h : b = x <;> simp [h]
    · intro m _ hm; simp [hm]
    · simp
  have right : ∑ c : Fin n, ∑ f : Fin n, crossingEntry H f.val c.val y.val x.val *
      ∑ m : Fin n, (if a = f ∧ m = f then (1 : ℂ) else 0) * ((n : ℂ)⁻¹ * (H m c * star (H b c))) =
      ∑ c : Fin n, crossingEntry H a.val c.val y.val x.val * ((n : ℂ)⁻¹ * (H a c * star (H b c))) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro m _ hm; simp [hm]
      · simp
    · intro f _ hf
      rw [Finset.sum_eq_zero]
      · simp
      · intro m _; simp [Ne.symm hf]
    · simp
  rw [left, right]
  have term : ∀ c : Fin n, crossingEntry H a.val c.val y.val x.val * ((n : ℂ)⁻¹ * (H a c * star (H b c))) =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * star (H x y) * H a y) * (H x c * star (H b c)) := by
    intro c
    simp only [crossingEntry, natEntry_fin]
    linear_combination ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * star (H x y) * H a y * (H x c * star (H b c))) * had_unit hH a c
  simp only [term, ← Finset.mul_sum, had_row hH]
  split_ifs with h₁ h₂ h₂
  · subst h₂; field_simp
  · exact absurd h₁ (fun e => h₂ e.symm)
  · exact absurd h₂.symm h₁
  · simp

include hH hn in
/-- **A corner `P` before a corner `Q`** (Lemma 14.4): `P_i Q_y = Σ_{u,t} conj(s_1(i, y; t, u)) Q_t P_u`. -/
theorem Pc_mul_Qc (i y : Fin n) :
    Pc i * Qc H y = ∑ u : Fin n, ∑ t : Fin n, star (crossingEntry H i.val y.val t.val u.val) • (Qc H t * Pc u) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, checkerboardRowProjection_apply,
    checkerboardColumnProjection_apply, Fintype.card_fin]
  have left : ∑ c : Fin n, (if a = i ∧ c = i then (1 : ℂ) else 0) * ((n : ℂ)⁻¹ * (H c y * star (H b y))) =
      if a = i then (n : ℂ)⁻¹ * (H i y * star (H b y)) else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : a = i <;> simp [h]
    · intro c _ hc; simp [hc]
    · simp
  have right : ∑ u : Fin n, ∑ t : Fin n, star (crossingEntry H i.val y.val t.val u.val) *
      ∑ c : Fin n, (n : ℂ)⁻¹ * (H a t * star (H c t)) * (if c = u ∧ b = u then 1 else 0) =
      ∑ t : Fin n, star (crossingEntry H i.val y.val t.val b.val) * ((n : ℂ)⁻¹ * (H a t * star (H b t))) := by
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [hc]
      · simp
    · intro u _ hu
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Finset.sum_eq_zero]
      · simp
      · intro c _
        have : ¬(c = u ∧ b = u) := fun h => hu h.2.symm
        simp [this]
    · simp
  rw [left, right]
  have term : ∀ t : Fin n, star (crossingEntry H i.val y.val t.val b.val) * ((n : ℂ)⁻¹ * (H a t * star (H b t))) =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * star (H b y) * H i y) * (H a t * star (H i t)) := by
    intro t
    simp only [crossingEntry, natEntry_fin, star_mul, star_star, star_inv₀, star_natCast]
    linear_combination ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * star (H b y) * H i y * (H a t * star (H i t))) * had_unit hH b t
  simp only [term, ← Finset.mul_sum, had_row hH]
  split_ifs with h
  · subst h
    field_simp
  · simp

end Hadamard

/-! ### Opposite squares and the corner law at `P` -/

variable (n) in
/-- **The opposite square of a decoder of `A_R`** (Theorem 42.1, test 3: `s_1^*(1 ⊗ l) = (l ⊗ 1) p^W_L`),
for the passage `hL` of `A_L`: at the input colour `x` of `A_L`, the outputs `c` of the decoder and `f` of
`A_L`. -/
def OppSquareR (dim : ℕ → ℕ) (hL : Blocks ℂ) (w : Word) (T : ℕ → List ℕ → ℂ) : Prop :=
  ∀ x f c, x < n → f < n → c < n → ∀ y, Valid dim w y →
    ∑ z : Fin n, star (crossingEntry H x z.val c f) * T z.val y =
      sumOver dim w (fun y' => T c y' * wordBlock n hL w f x y' y)

variable (n) in
/-- **The opposite square of a decoder of `A_L`** (Theorem 42.1, test 3, the exchanged equation
`s_1(1 ⊗ k) = (k ⊗ 1) p^Z_R`), for the passage `hR` of `A_R`: at the input colour `y` of `A_R`, the
outputs `f` of the decoder and `c` of `A_R`. -/
def OppSquareL (dim : ℕ → ℕ) (hR : Blocks ℂ) (w : Word) (T : ℕ → List ℕ → ℂ) : Prop :=
  ∀ y f c, y < n → f < n → c < n → ∀ z, Valid dim w z →
    ∑ x : Fin n, crossingEntry H f c y x.val * T x.val z =
      sumOver dim w (fun z' => T f z' * wordBlock n hR w c y z' z)

/-- Sums over valid assignments agree for summands that agree on valid assignments. -/
theorem sumOver_congr' {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) :
    ∀ (w : Word) {f g : List ℕ → M}, (∀ l, Valid dim w l → f l = g l) → sumOver dim w f = sumOver dim w g
  | [], f, g, same => same [] List.Forall₂.nil
  | a :: w, f, g, same => by
      simp only [sumOver]
      exact Finset.sum_congr rfl fun i _ =>
        sumOver_congr' dim w fun l valid => same _ (List.Forall₂.cons i.isLt valid)

/-- A sum over assignments of scalar multiples of a fixed `X` is the summed scalar times `X`. -/
theorem sumOver_smul_const {M : Type} [AddCommMonoid M] [Module ℂ M] (dim : ℕ → ℕ) :
    ∀ (w : Word) (f : List ℕ → ℂ) (X : M), sumOver dim w (fun l => f l • X) = (sumOver dim w f) • X
  | [], f, X => rfl
  | a :: w, f, X => by
      simp only [sumOver]
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => sumOver_smul_const dim w _ X

/-- Right multiplication by a fixed matrix moves out of a sum over assignments. -/
theorem sumOver_mul_mat (dim : ℕ → ℕ) :
    ∀ (w : Word) (F : List ℕ → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ),
      sumOver dim w (fun l => F l * X) = sumOver dim w F * X
  | [], F, X => rfl
  | a :: w, F, X => by
      simp only [sumOver]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => sumOver_mul_mat dim w _ X

/-- Left multiplication by a fixed matrix moves out of a sum over assignments. -/
theorem mat_mul_sumOver (dim : ℕ → ℕ) :
    ∀ (w : Word) (X : Matrix (Fin n) (Fin n) ℂ) (F : List ℕ → Matrix (Fin n) (Fin n) ℂ),
      sumOver dim w (fun l => X * F l) = X * sumOver dim w F
  | [], X, F => rfl
  | a :: w, X, F => by
      simp only [sumOver]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mat_mul_sumOver dim w X _

/-- A sum over assignments commutes with a finite sum. -/
theorem sumOver_fin_sum' {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) {m : ℕ} :
    ∀ (W : Word) (F : Fin m → List ℕ → M),
      sumOver dim W (fun l => ∑ i : Fin m, F i l) = ∑ i : Fin m, sumOver dim W (F i) :=
  sumOver_fin_sum dim

variable (n) in
/-- **The corner law at `P`** (Lemma 14.7): `P_i F(y) = Σ_j F(h^Y_{j i} y) P_j` for a host matrix `F`
on the assignments of its input word `w`, with the blocks `hL` of the passage of `A_L`. -/
def CornerLawP (dim : ℕ → ℕ) (hL : Blocks ℂ) (w : Word) (F : List ℕ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i : Fin n, ∀ y, Valid dim w y →
    Pc i * F y = ∑ j : Fin n, sumOver dim w (fun y' => wordBlock n hL w j.val i.val y' y • (F y' * Pc j))

/-- **An own leaf of the shore L passes the corner `P`** (Lemma 14.6: for an own leaf this is the own
equation). -/
theorem cornerLawP_own {dim : ℕ → ℕ} {hL : Blocks ℂ} {w : Word} {T : ℕ → List ℕ → ℂ}
    (hT : OwnSquare n dim hL w T) : CornerLawP n dim hL w (fun y => jLeaf H false (fun x => T x y)) := by
  intro i y hy
  have left : Pc i * jLeaf H false (fun x => T x y) = T i.val y • Pc i := by
    simp only [jLeaf, corner, Bool.false_eq_true, ite_false, Finset.mul_sum, Matrix.mul_smul, Pc_mul_Pc,
      smul_ite, smul_zero]
    rw [Finset.sum_eq_single i (fun t _ ht => by simp [ht]) (by simp)]
    simp
  have right : ∀ (j : Fin n) (y' : List ℕ), jLeaf H false (fun x => T x y') * Pc j = T j.val y' • Pc j := by
    intro j y'
    simp only [jLeaf, corner, Bool.false_eq_true, ite_false, Finset.sum_mul, Matrix.smul_mul, Pc_mul_Pc,
      smul_ite, smul_zero]
    rw [Finset.sum_eq_single j (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp
  rw [left]
  simp only [right, smul_smul]
  have each : ∀ j : Fin n, sumOver dim w (fun y' => (wordBlock n hL w j.val i.val y' y * T j.val y') • Pc j) =
      (if i = j then T i.val y else 0) • Pc j := by
    intro j
    rw [sumOver_smul_const]
    congr 1
    have own := hT i.val j.val i.isLt j.isLt y hy
    rw [show (sumOver dim w fun y' => wordBlock n hL w j.val i.val y' y * T j.val y') =
      sumOver dim w (fun y' => T j.val y' * wordBlock n hL w j.val i.val y' y) from
        sumOver_congr dim w fun _ _ => mul_comm _ _, own]
    by_cases e : i = j
    · subst e; simp
    · have : ¬ i.val = j.val := fun h => e (Fin.ext h)
      simp [e, this]
  simp only [each]
  rw [Finset.sum_eq_single i (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp

/-- **An opposite leaf of the shore R passes the corner `P`** (Lemma 14.6: for an opposite leaf, with
`T = T̃ s_1^*` and its opposite equation; Lemma 14.9). -/
theorem cornerLawP_opp (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0) {dim : ℕ → ℕ} {hL : Blocks ℂ} {w : Word}
    {T : ℕ → List ℕ → ℂ} (hT : OppSquareR n H dim hL w T) :
    CornerLawP n dim hL w (fun y => jLeaf H true (fun z => T z y)) := by
  intro i y hy
  have left : Pc i * jLeaf H true (fun z => T z y) = ∑ u : Fin n, ∑ t : Fin n,
      (∑ z : Fin n, star (crossingEntry H i.val z.val t.val u.val) * T z.val y) • (Qc H t * Pc u) := by
    simp only [jLeaf, corner, ite_true, Finset.mul_sum, Matrix.mul_smul, Pc_mul_Qc hH hn, Finset.smul_sum,
      smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => by rw [mul_comm]
  rw [left]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [jLeaf, corner, ite_true, Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  rw [sumOver_fin_sum']
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sumOver_smul_const]
  congr 1
  rw [hT i.val u.val t.val i.isLt u.isLt t.isLt y hy]
  exact sumOver_congr dim w fun y' _ => mul_comm _ _

/-- The empty host product passes every corner. -/
theorem cornerLawP_one (dim : ℕ → ℕ) (hL : Blocks ℂ) : CornerLawP n dim hL [] (fun _ => 1) := by
  intro i y hy
  cases hy
  simp only [sumOver, wordBlock, Matrix.one_mul, Matrix.mul_one, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single i (fun t _ ht => by
    have : ¬ t.val = i.val := fun h => ht (Fin.ext h)
    simp [this]) (by simp)]
  simp

/-- A scalar moves into a sum over assignments. -/
theorem smul_sumOver' {M : Type} [AddCommMonoid M] [Module ℂ M] (dim : ℕ → ℕ) :
    ∀ (w : Word) (c : ℂ) (F : List ℕ → M), c • sumOver dim w F = sumOver dim w (fun l => c • F l)
  | [], c, F => rfl
  | a :: w, c, F => by
      simp only [sumOver]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_sumOver' dim w c _

/-- **The corner law of a host product** (Lemma 14.7: for a product the first equality is applied twice,
giving the sequential block formula). -/
theorem cornerLawP_mul {dim : ℕ → ℕ} {hL : Blocks ℂ} {u v : Word} {F G : List ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hF : CornerLawP n dim hL u F) (hG : CornerLawP n dim hL v G) :
    CornerLawP n dim hL (u ++ v) (fun y => F (y.take u.length) * G (y.drop u.length)) := by
  intro i y hy
  obtain ⟨y₁, y₂, rfl, h₁, h₂⟩ := valid_append_iff.mp hy
  have l₁ : y₁.length = u.length := h₁.length
  have rhs : ∀ j : Fin n, sumOver dim (u ++ v) (fun y' => wordBlock n hL (u ++ v) j.val i.val y' (y₁ ++ y₂) •
      (F (y'.take u.length) * G (y'.drop u.length) * Pc j)) =
      ∑ k : Fin n, sumOver dim u (fun y'₁ => sumOver dim v (fun y'₂ =>
        (wordBlock n hL u k.val i.val y'₁ y₁ * wordBlock n hL v j.val k.val y'₂ y₂) • (F y'₁ * G y'₂ * Pc j))) := by
    intro j
    rw [sumOver_append_words, ← sumOver_fin_sum']
    refine sumOver_congr' dim u fun y'₁ v'₁ => ?_
    rw [← sumOver_fin_sum']
    refine sumOver_congr' dim v fun y'₂ _ => ?_
    have m₁ : y'₁.length = u.length := v'₁.length
    rw [← m₁, List.take_left' rfl, List.drop_left' rfl,
      wordBlock_append n hL v j.val y'₂ y₂ u i.val y'₁ y₁ i.isLt m₁ l₁, Finset.sum_smul]
  simp only [rhs]
  rw [← l₁, List.take_left' rfl, List.drop_left' rfl, ← Matrix.mul_assoc, hF i y₁ h₁, Finset.sum_mul,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sumOver_mul_mat, ← sumOver_fin_sum']
  refine sumOver_congr' dim u fun y'₁ _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_assoc, hG k y₂ h₂, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mat_mul_sumOver, smul_sumOver']
  refine sumOver_congr' dim v fun y'₂ _ => ?_
  rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- **A corner on both sides of a host matrix** (Lemma 14.7, the corner law: `P_i F(y) P_j = F(h^Y_{j i} y) P_j`). -/
theorem cornerLawP_sandwich {dim : ℕ → ℕ} {hL : Blocks ℂ} {w : Word} {F : List ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hF : CornerLawP n dim hL w F) (i j : Fin n) (y : List ℕ) (hy : Valid dim w y) :
    Pc i * F y * Pc j = sumOver dim w (fun y' => wordBlock n hL w j.val i.val y' y • (F y' * Pc j)) := by
  rw [hF i y hy, Finset.sum_mul]
  simp only [← sumOver_mul_mat, Matrix.smul_mul, Matrix.mul_assoc, Pc_mul_Pc, mul_ite, mul_zero, smul_ite,
    smul_zero]
  rw [Finset.sum_eq_single j]
  · exact sumOver_congr' dim w fun y' _ => by simp
  · intro k _ hk
    have : ¬ j = k := fun e => hk e.symm
    simp [this]
  · simp

end SymPlGH.Decision.Even.Open
