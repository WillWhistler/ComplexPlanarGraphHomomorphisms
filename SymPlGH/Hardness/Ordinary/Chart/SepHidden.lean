module

public import SymPlGH.Hardness.Ordinary.Chart.HiddenLaw
public import SymPlGH.Hardness.Ordinary.Chart.Sector
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The hidden sums of the word gadget

See Section 35. On the labels
`(o, Y, a)` (outer label, payload, hidden label) of the hidden law, the
gauged core is `Ĥ(u, v) = C_{o_u o_v}(Y_u, Y_v) U_{o_u}(a_u, o_v) U_{o_v}(a_v, o_u)`.
With the identity `E` of outer label and payload at the two ends of the last
wire and a middle matrix `M` that is block diagonal in the outer label and
free of hidden labels, the five hidden sums of the word gadget are character
sums; they force the outer label of `λb` to be `k = j *_i j` and the two
outer labels of the terminals to agree (`wordSum_eq`):

  `W(α, α') = [i = i'] h^5 Σ_j U_i(a, j) conj U_i(a', j) Σ_{Y, Y'', Z}
     m_j(Y'', Y) C_ij(X, Y)^3 conj C_ik(X, Z) C_kj(Z, Y)^2 conj C_kj(Z, Y'')^2
     C_ki(Z, X') conj C_ij(X', Y'')^2 conj C_ij(X', Y)`.

The facts on the groups `(O, *_i)` used are the inverse law `mul_sq_inv` and the square law `mul_sq_sq`
(Section 35).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.GHStatement
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace HiddenLaw

variable (H : HiddenLaw P L X)

/-! ### Characters -/

/-- The columns of each character table are orthogonal with squared norm `h`. -/
alias U_colOrth := SymPlGH.Hardness.Ordinary.Chart.HiddenLaw.U_col_orth'

/-- Each row of a character table has squared norm `h`. -/
theorem u_rowSum (i a : Fin H.h) : ∑ t, H.U i a t * star (H.U i a t) = H.h := by
  have := congrFun (congrFun (H.U_orth i) a) a
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this

/-- Left multiplication in the hidden group is bijective. -/
theorem mul_left_bijective (i t : Fin H.h) : Function.Bijective (H.mul i t) := by
  refine Finite.injective_iff_bijective.mp fun s s' hs => ?_
  obtain ⟨k, hk⟩ := H.mul_inv i t
  have e : ∀ r, H.mul i k (H.mul i t r) = r := fun r => by
    rw [← H.mul_assoc, H.mul_comm i k t, hk, H.mul_comm, H.mul_one]
  rw [← e s, ← e s', hs]

/-- Every character table entry has unit modulus. -/
alias U_unimodular := SymPlGH.Hardness.Ordinary.Chart.HiddenLaw.u_unimod

/-- The square of a character table entry is the entry at the square. -/
theorem U_two (i a t : Fin H.h) : H.U i a t ^ 2 = H.U i a (H.mul i t t) := by
  rw [H.U_mul, sq]

/-! ### The groups -/

/-- The inverse law: `j *_i j` is the inverse of `i` in `(O, *_j)`. -/
theorem mul_sq_inv (i j : Fin H.h) : H.mul j i (H.mul i j j) = j := H.mul_inv_compat i j j

/-- The hidden group multiplication satisfies `(a b)(c d) = (a c)(b d)`. -/
theorem mul_mul_mul_comm (j a b c d : Fin H.h) :
    H.mul j (H.mul j a b) (H.mul j c d) = H.mul j (H.mul j a c) (H.mul j b d) := by
  rw [H.mul_assoc, ← H.mul_assoc j b c d, H.mul_comm j b c, H.mul_assoc j c b d,
    ← H.mul_assoc j a c]

/-- The square law: `(i *_j i) *_j (k *_j k) = j` for `k = j *_i j`. -/
theorem mul_sq_sq (i j : Fin H.h) :
    H.mul j (H.mul j i i) (H.mul j (H.mul i j j) (H.mul i j j)) = j := by
  rw [H.mul_mul_mul_comm, H.mul_sq_inv, H.mul_one]

/-! ### Labels -/

/-- Labels `(o, Y, a)`: outer label, payload, hidden label. -/
abbrev Lab := Fin H.h × (Fin H.s × Cube H.e) × Fin H.h

/-- The gauged core on labels. -/
def Hh (u v : H.Lab) : ℂ := H.C u.1 v.1 u.2.1 v.2.1 * H.U u.1 u.2.2 v.1 * H.U v.1 v.2.2 u.1

/-- Equality of outer label and payload. -/
def eind (u v : H.Lab) : ℂ := if (u.1, u.2.1) = (v.1, v.2.1) then 1 else 0

/-- A middle matrix, block diagonal in the outer label and free of hidden labels. -/
def mof (mm : Fin H.h → Matrix (Fin H.s × Cube H.e) (Fin H.s × Cube H.e) ℂ) (u v : H.Lab) : ℂ :=
  if u.1 = v.1 then mm u.1 u.2.1 v.2.1 else 0

/-- A sum over hidden-law labels splits as a sum over outer labels, payloads and hidden labels. -/
theorem sum_lab (F : H.Lab → ℂ) : ∑ v, F v = ∑ o, ∑ Y, ∑ c, F (o, Y, c) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun o _ => Fintype.sum_prod_type _

/-- Summing against the E-indicator on the right sums over the hidden label. -/
theorem sum_Eind_left (u : H.Lab) (F : H.Lab → ℂ) :
    ∑ v, H.eind u v * F v = ∑ c, F (u.1, u.2.1, c) := by
  rw [H.sum_lab]
  have : ∀ o Y, ∑ c, H.eind u (o, Y, c) * F (o, Y, c) =
      if (u.1, u.2.1) = (o, Y) then ∑ c, F (o, Y, c) else 0 := by
    intro o Y
    by_cases h : (u.1, u.2.1) = (o, Y)
    · simp [eind, h]
    · simp [eind, h]
  simp_rw [this]
  rw [← Fintype.sum_prod_type' (f := fun o Y => if (u.1, u.2.1) = (o, Y) then ∑ c, F (o, Y, c)
    else 0)]
  rw [Finset.sum_ite_eq]
  simp

/-- Summing against the E-indicator on the left sums over the hidden label. -/
theorem sum_Eind_right (u : H.Lab) (F : H.Lab → ℂ) :
    ∑ v, F v * H.eind v u = ∑ c, F (u.1, u.2.1, c) := by
  rw [← H.sum_Eind_left u F]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : H.eind v u = H.eind u v := by
    unfold eind
    by_cases h : (u.1, u.2.1) = (v.1, v.2.1)
    · simp [h]
    · have h' : ¬ (v.1, v.2.1) = (u.1, u.2.1) := fun h' => h h'.symm
      rw [ite_eq_right_iff.mpr (fun h'' => absurd h'' h), ite_eq_right_iff.mpr (fun h'' => absurd h'' h')]
  rw [this, _root_.mul_comm]

/-- Summing against the middle family sums over payloads and hidden labels. -/
theorem sum_Mof (mm : Fin H.h → Matrix (Fin H.s × Cube H.e) (Fin H.s × Cube H.e) ℂ) (b : H.Lab)
    (F : H.Lab → ℂ) :
    ∑ m, F m * H.mof mm m b = ∑ Y, ∑ d, F (b.1, Y, d) * mm b.1 Y b.2.1 := by
  rw [H.sum_lab]
  simp only [mof]
  rw [Finset.sum_eq_single b.1]
  · simp
  · intro o _ ho
    simp [ho]
  · simp

/-! ### The five hidden sums -/

/-- Summing `Hh (u₁, u₂, c) b ^ 2 · conj (Hh (u₁, u₂, c) w)` over the hidden label `c` gives `h`
    times the indicator of `u₁ b₁ b₁ = w₁` in the hidden group, times a product of middle-matrix
    and character-table entries of `u`, `b` and `w`. -/
theorem hsum_c1 (u b w : H.Lab) :
    ∑ c, H.Hh (u.1, u.2.1, c) b ^ 2 * star (H.Hh (u.1, u.2.1, c) w) =
      (H.h : ℂ) * (if H.mul u.1 b.1 b.1 = w.1 then 1 else 0) *
        (H.C u.1 b.1 u.2.1 b.2.1 ^ 2 * H.U b.1 b.2.2 u.1 ^ 2 *
          star (H.C u.1 w.1 u.2.1 w.2.1 * H.U w.1 w.2.2 u.1)) := by
  have e : ∀ c, H.Hh (u.1, u.2.1, c) b ^ 2 * star (H.Hh (u.1, u.2.1, c) w) =
      (H.C u.1 b.1 u.2.1 b.2.1 ^ 2 * H.U b.1 b.2.2 u.1 ^ 2 *
        star (H.C u.1 w.1 u.2.1 w.2.1 * H.U w.1 w.2.2 u.1)) *
          (H.U u.1 c (H.mul u.1 b.1 b.1) * star (H.U u.1 c w.1)) := by
    intro c
    simp only [Hh, star_mul', ← H.U_two]
    ring
  simp_rw [e, ← Finset.mul_sum, H.U_colOrth]
  split_ifs <;> ring

/-- Summing `Hh w (u'₁, u'₂, c) · conj (Hh (u'₁, u'₂, c) m) ^ 2` over the hidden label `c` gives
    `h` times the indicator of `w₁ = u'₁ m₁ m₁` in the hidden group, times a product of
    middle-matrix and character-table entries of `w`, `u'` and `m`. -/
theorem hsum_c3 (w u' m : H.Lab) :
    ∑ c, H.Hh w (u'.1, u'.2.1, c) * star (H.Hh (u'.1, u'.2.1, c) m) ^ 2 =
      (H.h : ℂ) * (if w.1 = H.mul u'.1 m.1 m.1 then 1 else 0) *
        (H.C w.1 u'.1 w.2.1 u'.2.1 * H.U w.1 w.2.2 u'.1 *
          star (H.C u'.1 m.1 u'.2.1 m.2.1 * H.U m.1 m.2.2 u'.1) ^ 2) := by
  have e : ∀ c, H.Hh w (u'.1, u'.2.1, c) * star (H.Hh (u'.1, u'.2.1, c) m) ^ 2 =
      (H.C w.1 u'.1 w.2.1 u'.2.1 * H.U w.1 w.2.2 u'.1 *
          star (H.C u'.1 m.1 u'.2.1 m.2.1 * H.U m.1 m.2.2 u'.1) ^ 2) *
        (H.U u'.1 c w.1 * star (H.U u'.1 c (H.mul u'.1 m.1 m.1))) := by
    intro c
    simp only [Hh, star_mul', star_pow, ← H.U_two]
    ring
  simp_rw [e, ← Finset.mul_sum, H.U_colOrth]
  split_ifs <;> ring

/-- The hidden sum over `d` is `h` times the indicator of the group relation. -/
theorem hsum_d (j l i' : Fin H.h) (K : ℂ) :
    ∑ d, K * (star (H.U j d l) ^ 2 * star (H.U j d i') ^ 2) =
      K * ((H.h : ℂ) * if H.mul j (H.mul j l l) (H.mul j i' i') = j then 1 else 0) := by
  rw [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have e : ∀ d, star (H.U j d l) ^ 2 * star (H.U j d i') ^ 2 =
      star (H.U j d (H.mul j (H.mul j l l) (H.mul j i' i')) * star (H.U j d j)) := by
    intro d
    simp only [H.U_one, star_one, H.U_mul, star_mul']
    ring
  simp_rw [e, ← star_sum, H.U_colOrth]
  split_ifs <;> simp

/-- The second hidden sum is `h` times the indicator that `u₁' = u₁`. -/
theorem hsum_c2 (l b1 u1 u1' : Fin H.h) (K : ℂ) :
    ∑ c, K * (H.U l c b1 ^ 2 * star (H.U l c u1) * (H.U l c u1' * star (H.U l c b1) ^ 2)) =
      K * ((H.h : ℂ) * if u1' = u1 then 1 else 0) := by
  rw [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have e : ∀ c, H.U l c b1 ^ 2 * star (H.U l c u1) * (H.U l c u1' * star (H.U l c b1) ^ 2) =
      H.U l c u1' * star (H.U l c u1) := by
    intro c
    have := H.U_unimodular l c b1
    linear_combination (H.U l c u1' * star (H.U l c u1)) *
      (star (H.U l c b1) * H.U l c b1 + 1) * this
  simp_rw [e, H.U_colOrth]
  split_ifs <;> simp

/-- The base hidden sum is `h`. -/
theorem hsum_b0 (i j : Fin H.h) (K : ℂ) :
    ∑ c, K * (H.U j c i * star (H.U j c i) * (H.U j c i ^ 2 * H.U j c (H.mul i j j) ^ 2)) =
      K * H.h := by
  rw [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have e : ∀ c, H.U j c i * star (H.U j c i) * (H.U j c i ^ 2 * H.U j c (H.mul i j j) ^ 2) =
      H.U j c j * star (H.U j c j) := by
    intro c
    have hu := H.U_unimodular j c i
    rw [H.U_two, H.U_two, ← H.U_mul, H.mul_sq_sq, H.U_one, star_one, _root_.mul_one,
      _root_.mul_comm (H.U j c i), hu, one_mul]
  simp_rw [e, H.U_colOrth]
  simp

/-! ### The stages of the word sum -/

variable (mm : Fin H.h → Matrix (Fin H.s × Cube H.e) (Fin H.s × Cube H.e) ℂ)

/-- The sum over `λa`. -/
def FA (u b w : H.Lab) : ℂ := ∑ la, H.eind u la * H.Hh la b ^ 2 * star (H.Hh la w)

/-- The sum over `λc`. -/
def FB (w u' m : H.Lab) : ℂ := ∑ lc, H.Hh w lc * star (H.Hh lc m) ^ 2 * H.eind lc u'

/-- The sum over `μ` (with `λc` summed). -/
def FC (u' w b : H.Lab) : ℂ := ∑ m, star (H.Hh w m) ^ 2 * H.mof mm m b * H.FB w u' m

/-- The sum over `λb` (with `λa, μ, λc` summed). -/
def FD (u u' b : H.Lab) : ℂ := ∑ w, H.Hh w b ^ 2 * H.FA u b w * H.FC mm u' w b

/-- The factor `FA u b w` is `h` times the indicator of `u₁ b₁ b₁ = w₁` in the hidden group, times
    a product of middle-matrix and character-table entries of `u`, `b` and `w`. -/
theorem fA_eq (u b w : H.Lab) : H.FA u b w =
    (H.h : ℂ) * (if H.mul u.1 b.1 b.1 = w.1 then 1 else 0) *
      (H.C u.1 b.1 u.2.1 b.2.1 ^ 2 * H.U b.1 b.2.2 u.1 ^ 2 *
        star (H.C u.1 w.1 u.2.1 w.2.1 * H.U w.1 w.2.2 u.1)) := by
  unfold FA
  simp only [_root_.mul_assoc]
  rw [H.sum_Eind_left u (fun v => H.Hh v b ^ 2 * star (H.Hh v w)), H.hsum_c1 u b w]
  ring

/-- The factor `FB w u' m` is `h` times the indicator of `w₁ = u'₁ m₁ m₁` in the hidden group,
    times a product of middle-matrix and character-table entries of `w`, `u'` and `m`. -/
theorem fB_eq (w u' m : H.Lab) : H.FB w u' m =
    (H.h : ℂ) * (if w.1 = H.mul u'.1 m.1 m.1 then 1 else 0) *
      (H.C w.1 u'.1 w.2.1 u'.2.1 * H.U w.1 w.2.2 u'.1 *
        star (H.C u'.1 m.1 u'.2.1 m.2.1 * H.U m.1 m.2.2 u'.1) ^ 2) := by
  unfold FB
  rw [H.sum_Eind_right u' (fun v => H.Hh w v * star (H.Hh v m) ^ 2)]
  exact H.hsum_c3 w u' m

/-- The factor `FC u' w b` is `h ^ 2` times the indicators of `w₁ = u'₁ b₁ b₁` and of `b₁ (w₁ w₁)
    (u'₁ u'₁) = b₁` in the hidden group, times a product of middle-matrix and character-table
    entries and a sum over payloads `Y`. -/
theorem fC_eq (u' w b : H.Lab) : H.FC mm u' w b =
    (H.h : ℂ) * (if w.1 = H.mul u'.1 b.1 b.1 then 1 else 0) *
      ((H.h : ℂ) * if H.mul b.1 (H.mul b.1 w.1 w.1) (H.mul b.1 u'.1 u'.1) = b.1 then 1 else 0) *
      (H.C w.1 u'.1 w.2.1 u'.2.1 * H.U w.1 w.2.2 u'.1 * star (H.U w.1 w.2.2 b.1) ^ 2) *
      ∑ Y, mm b.1 Y b.2.1 * star (H.C w.1 b.1 w.2.1 Y) ^ 2 * star (H.C u'.1 b.1 u'.2.1 Y) ^ 2 := by
  unfold FC
  have e0 : ∀ m, star (H.Hh w m) ^ 2 * H.mof mm m b * H.FB w u' m =
      (star (H.Hh w m) ^ 2 * H.FB w u' m) * H.mof mm m b := fun m => by ring
  simp_rw [e0]
  rw [H.sum_Mof mm b (fun m => star (H.Hh w m) ^ 2 * H.FB w u' m)]
  have e : ∀ Y d, star (H.Hh w (b.1, Y, d)) ^ 2 * H.FB w u' (b.1, Y, d) * mm b.1 Y b.2.1 =
      ((H.h : ℂ) * (if w.1 = H.mul u'.1 b.1 b.1 then 1 else 0) *
        (H.C w.1 u'.1 w.2.1 u'.2.1 * H.U w.1 w.2.2 u'.1 * star (H.U w.1 w.2.2 b.1) ^ 2) *
        (mm b.1 Y b.2.1 * star (H.C w.1 b.1 w.2.1 Y) ^ 2 * star (H.C u'.1 b.1 u'.2.1 Y) ^ 2)) *
      (star (H.U b.1 d w.1) ^ 2 * star (H.U b.1 d u'.1) ^ 2) := by
    intro Y d
    rw [H.fB_eq]
    simp only [Hh, star_mul']
    ring
  simp_rw [e, H.hsum_d]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by ring

/-- The coefficient of the sum over `λb` at outer label `l` and payload `Z`. -/
def GD (u u' b : H.Lab) (l : Fin H.h) (Z : Fin H.s × Cube H.e) : ℂ :=
  (H.h : ℂ) * (if l = H.mul u'.1 b.1 b.1 then 1 else 0) *
      ((H.h : ℂ) * if H.mul b.1 (H.mul b.1 l l) (H.mul b.1 u'.1 u'.1) = b.1 then 1 else 0) *
    (H.h : ℂ) * (H.C u.1 b.1 u.2.1 b.2.1 ^ 2 * H.U b.1 b.2.2 u.1 ^ 2 * H.U b.1 b.2.2 l ^ 2) *
    (H.C l b.1 Z b.2.1 ^ 2 * star (H.C u.1 l u.2.1 Z) * H.C l u'.1 Z u'.2.1 *
      ∑ Y, mm b.1 Y b.2.1 * star (H.C l b.1 Z Y) ^ 2 * star (H.C u'.1 b.1 u'.2.1 Y) ^ 2)

/-- The factor `FD u u' b` is `h` times the indicator of `u'₁ = u₁`, times the sum over payloads
    `Z` of `GD u u' b (u₁ b₁ b₁) Z`. -/
theorem fD_eq (u u' b : H.Lab) : H.FD mm u u' b =
    ∑ Z, H.GD mm u u' b (H.mul u.1 b.1 b.1) Z * ((H.h : ℂ) * if u'.1 = u.1 then 1 else 0) := by
  unfold FD
  rw [H.sum_lab]
  have e : ∀ l Z c, H.Hh (l, Z, c) b ^ 2 * H.FA u b (l, Z, c) * H.FC mm u' (l, Z, c) b =
      (if H.mul u.1 b.1 b.1 = l then 1 else 0) * (H.GD mm u u' b l Z *
        (H.U l c b.1 ^ 2 * star (H.U l c u.1) * (H.U l c u'.1 * star (H.U l c b.1) ^ 2))) := by
    intro l Z c
    rw [H.fA_eq, H.fC_eq]
    simp only [Hh, GD, star_mul']
    ring
  simp_rw [e]
  rw [Finset.sum_eq_single (H.mul u.1 b.1 b.1)]
  · simp only [ite_true, one_mul, H.hsum_c2]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

/-- The word sum on labels. -/
def wordSum (u u' : H.Lab) : ℂ :=
  ∑ b, ∑ lc, ∑ m, ∑ lb, ∑ la, H.Hh u b * H.eind u la * H.Hh la b ^ 2 * star (H.Hh la lb) *
    H.Hh lb b ^ 2 * star (H.Hh lb m) ^ 2 * H.mof mm m b * H.Hh lb lc * star (H.Hh lc m) ^ 2 *
      H.eind lc u' * star (H.Hh u' b)

/-- A fourfold sum over `lc, m, lb, la` equals the same sum taken in the order `lb, m, lc, la`. -/
theorem sum_reorder {α : Type} [Fintype α] (f : α → α → α → α → ℂ) :
    ∑ lc, ∑ m, ∑ lb, ∑ la, f lc m lb la = ∑ lb, ∑ m, ∑ lc, ∑ la, f lc m lb la := by
  calc ∑ lc, ∑ m, ∑ lb, ∑ la, f lc m lb la = ∑ lc, ∑ lb, ∑ m, ∑ la, f lc m lb la :=
        Finset.sum_congr rfl fun lc _ => Finset.sum_comm
    _ = ∑ lb, ∑ lc, ∑ m, ∑ la, f lc m lb la := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun lb _ => Finset.sum_comm

/-- The word sum is the sum over `b` of the edge products times `FD`. -/
theorem wordSum_eq_FD (u u' : H.Lab) :
    H.wordSum mm u u' = ∑ b, H.Hh u b * star (H.Hh u' b) * H.FD mm u u' b := by
  unfold wordSum FD FA FC FB
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_reorder]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun lb _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun lc _ => Finset.sum_congr rfl fun la _ => ?_
  ring

/-- The inner sum of the word sum at outer labels `i, j`, payloads `X, X'` and
`Y`, with `k = j *_i j`. -/
def innerZ (i j : Fin H.h) (X X' Y : Fin H.s × Cube H.e) : ℂ :=
  ∑ Z, H.C (H.mul i j j) j Z Y ^ 2 * star (H.C i (H.mul i j j) X Z) * H.C (H.mul i j j) i Z X' *
    ∑ Y'', mm j Y'' Y * star (H.C (H.mul i j j) j Z Y'') ^ 2 * star (H.C i j X' Y'') ^ 2

/-- **The hidden sums of the word gadget** (for Lemma 35.8). -/
theorem wordSum_eq (u u' : H.Lab) : H.wordSum mm u u' =
    if u'.1 = u.1 then (H.h : ℂ) ^ 5 * ∑ j, H.U u.1 u.2.2 j * star (H.U u.1 u'.2.2 j) *
      ∑ Y, H.C u.1 j u.2.1 Y * star (H.C u.1 j u'.2.1 Y) * H.C u.1 j u.2.1 Y ^ 2 *
        H.innerZ mm u.1 j u.2.1 u'.2.1 Y
    else 0 := by
  rw [H.wordSum_eq_FD]
  simp_rw [H.fD_eq]
  rcases u' with ⟨o', Y', a'⟩
  by_cases hou : o' = u.1
  · subst hou
    simp only [ite_true, _root_.mul_one]
    rw [H.sum_lab]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hk : H.mul j (H.mul j (H.mul u.1 j j) (H.mul u.1 j j)) (H.mul j u.1 u.1) = j := by
      rw [H.mul_comm j (H.mul j _ _), H.mul_sq_sq]
    have e : ∀ c, H.Hh u (j, Y, c) * star (H.Hh (u.1, Y', a') (j, Y, c)) *
        ∑ Z, H.GD mm u (u.1, Y', a') (j, Y, c) (H.mul u.1 j j) Z * (H.h : ℂ) =
        ((H.h : ℂ) ^ 4 * (H.U u.1 u.2.2 j * star (H.U u.1 a' j)) *
          (H.C u.1 j u.2.1 Y * star (H.C u.1 j Y' Y) * H.C u.1 j u.2.1 Y ^ 2 *
            H.innerZ mm u.1 j u.2.1 Y' Y)) *
        (H.U j c u.1 * star (H.U j c u.1) * (H.U j c u.1 ^ 2 * H.U j c (H.mul u.1 j j) ^ 2)) := by
      intro c
      simp only [GD, hk, ite_true, _root_.mul_one, innerZ, Hh, star_mul', Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Y'' _ => ?_
      ring
    simp_rw [e, H.hsum_b0]
    ring
  · simp [hou]

end HiddenLaw

end SymPlGH.Hardness.Ordinary.Chart
