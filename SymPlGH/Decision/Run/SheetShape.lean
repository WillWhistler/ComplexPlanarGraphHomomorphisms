module

public import SymPlGH.Structure.Sheet.Normalize
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Pairing

/-!
# Shapes of presentations and their equations

Lemmas 25.1 and 45.3: the test of M2 asks for a reduced
presentation of the lifted table. With the labels fixed, a presentation is a
solution of finitely many polynomial equations and inequations in finitely
many complex unknowns, once the orders of the roots of unity are bounded
(`Structure.GridPresentation.normalize_pow`).

A **shape** `(m, e, n₁, n₂, n₃, n₄)` fixes `m` core labels, `e` axes and the
labels of the rows and columns: the core label of row `x` is digit `x` of
`n₁` in base `m`, its word is digit `x` of `n₂` in base `2^e`, read as `e`
bits (`wordOf`); `n₃`, `n₄` do the same for the columns. `Disc` collects the
conditions on the labels alone. `Sem` is the list of equations on the
complex unknowns `u` at a fixed layout (`iK`, `iT`, `iT'`, `iH`, `iB`,
`iB'`): scalar, parameters, phases, core, the bits of the sign characters of
the moment laws, for the first `N` moments.

`Vals`, `decode`, `Agree`: every assignment of the families of unknowns is
read off one vector of `size` complex numbers.
-/

@[expose] public section

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Structure
open scoped ComplexConjugate

/-! ### Digits and bits -/

/-- Digit `x` of `n` in base `k`. -/
def dig (k n x : ℕ) : ℕ := n / k ^ x % k

/-- Every base-`k` digit is below `k`. -/
theorem dig_lt {k : ℕ} (hk : 0 < k) (n x : ℕ) : dig k n x < k := Nat.mod_lt _ hk

/-- The digits of the code of a function `Fin n → Fin k` are its values. -/
theorem dig_finFunction {k n : ℕ} (f : Fin n → Fin k) (x : Fin n) :
    dig k (finFunctionFinEquiv f) x = f x := by
  have h : ((finFunctionFinEquiv.symm (finFunctionFinEquiv f)) x : ℕ) =
      (finFunctionFinEquiv f : ℕ) / k ^ (x : ℕ) % k := rfl
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- Bit `j` of `w`. -/
def bit (w j : ℕ) : Bool := decide (dig 2 w j = 1)

/-- The word of `e` bits of `w`. -/
def wordOf (e w : ℕ) : Fin e → Bool := fun j => bit w j

/-- Words of `e` bits are determined by their codes below `2^e`. -/
theorem wordOf_inj {e w w' : ℕ} (hw : w < 2 ^ e) (hw' : w' < 2 ^ e)
    (h : wordOf e w = wordOf e w') : w = w' := by
  have key : finFunctionFinEquiv.symm (⟨w, hw⟩ : Fin (2 ^ e)) =
      finFunctionFinEquiv.symm (⟨w', hw'⟩ : Fin (2 ^ e)) := by
    funext j
    apply Fin.ext
    change dig 2 w j = dig 2 w' j
    have h1 := dig_lt (k := 2) (by norm_num) w j
    have h2 := dig_lt (k := 2) (by norm_num) w' j
    have h3 := congrFun h j
    simp only [wordOf, bit, decide_eq_decide] at h3
    omega
  have := finFunctionFinEquiv.symm.injective key
  exact congrArg Fin.val this

/-- Every word of `e` bits has a code below `2^e`. -/
theorem wordOf_surj {e : ℕ} (s : Fin e → Bool) : ∃ w < 2 ^ e, wordOf e w = s := by
  refine ⟨finFunctionFinEquiv (fun j => if s j then (1 : Fin 2) else 0), Fin.is_lt _, ?_⟩
  funext j
  simp only [wordOf, bit, dig_finFunction]
  cases s j <;> simp

/-- The code `0` is the zero word. -/
theorem wordOf_zero (e : ℕ) : wordOf e 0 = fun _ => false := by
  funext j
  simp [wordOf, bit, dig]

/-! ### Shapes -/

/-- `(m, e, n₁, n₂, n₃, n₄)`. -/
abbrev Shape := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

namespace Shape

variable (g : Shape)

/-- The number `m` of a shape. -/
def m : ℕ := g.1
/-- The number `e` of a shape. -/
def e : ℕ := g.2.1
/-- The number `n₁` of a shape. -/
def n1 : ℕ := g.2.2.1
/-- The number `n₂` of a shape. -/
def n2 : ℕ := g.2.2.2.1
/-- The number `n₃` of a shape. -/
def n3 : ℕ := g.2.2.2.2.1
/-- The number `n₄` of a shape. -/
def n4 : ℕ := g.2.2.2.2.2

/-- Core label and word of row `x`, of column `y`. -/
def lc (x : ℕ) : ℕ := dig g.m g.n1 x
/-- The left word of row `x`: its digit in base `2^e` of `n₂`. -/
def lw (x : ℕ) : ℕ := dig (2 ^ g.e) g.n2 x
/-- The right class of column `y`: its digit in base `m` of `n₃`. -/
def rc (y : ℕ) : ℕ := dig g.m g.n3 y
/-- The right word of column `y`: its digit in base `2^e` of `n₄`. -/
def rw (y : ℕ) : ℕ := dig (2 ^ g.e) g.n4 y

/-- Every left word code of a shape is below `2^e`. -/
theorem lw_lt (x : ℕ) : g.lw x < 2 ^ g.e := dig_lt (Nat.two_pow_pos _) _ _
/-- Every right word code of a shape is below `2^e`. -/
theorem rw_lt (y : ℕ) : g.rw y < 2 ^ g.e := dig_lt (Nat.two_pow_pos _) _ _

end Shape

/-- The conditions of a shape on the labels: core labels exist, every label
pair occurs on each shore, and in ordinary mode both shores carry the same
labels. -/
def Disc (l r : ℕ) (ord : Bool) (g : Shape) : Prop :=
  0 < g.m ∧ (∀ a < g.m, ∀ w < 2 ^ g.e, ∃ x < l, g.lc x = a ∧ g.lw x = w) ∧
    (∀ b < g.m, ∀ w < 2 ^ g.e, ∃ y < r, g.rc y = b ∧ g.rw y = w) ∧
    (ord = true → g.n3 = g.n1 ∧ g.n4 = g.n2 ∧ r = l)

/-! ### Layout of the unknowns -/

/-- The variable index `7j + 1`. -/
def iK (j : ℕ) : ℕ := 7 * j + 1
/-- The variable index `7x + 2`. -/
def iT (x : ℕ) : ℕ := 7 * x + 2
/-- The variable index `7y + 3`. -/
def iT' (y : ℕ) : ℕ := 7 * y + 3
/-- The variable index `7 ⟨a, b⟩ + 4`. -/
def iH (a b : ℕ) : ℕ := 7 * Nat.pair a b + 4
/-- The variable index `7 ⟨d, j⟩ + 5`. -/
def iB (d j : ℕ) : ℕ := 7 * Nat.pair d j + 5
/-- The variable index `7 ⟨d, j⟩ + 6`. -/
def iB' (d j : ℕ) : ℕ := 7 * Nat.pair d j + 6

/-- The number of complex unknowns. -/
def size (l r N : ℕ) (g : Shape) : ℕ := 7 * (l + r + g.e + (g.m + N + g.e) ^ 2 + 1)

/-! ### The equations -/

/-- The parameter factor of two words. -/
noncomputable def wfC (e : ℕ) (κ : ℕ → ℂ) (v w : ℕ) : ℂ :=
  ∏ j ∈ Finset.range e, if bit v j = bit w j then 1 else κ j

/-- The sign character with bits `t` at the word `w`. -/
noncomputable def sgnC (e : ℕ) (t : ℕ → ℂ) (w : ℕ) : ℂ :=
  ∏ j ∈ Finset.range e, if bit w j then 1 - 2 * t j else 1

/-- The moment `d` of the rows of core label `a` and word `w`. -/
noncomputable def momC (n : ℕ) (cl wl : ℕ → ℕ) (θ : ℕ → ℂ) (a w d : ℕ) : ℂ :=
  ∑ x ∈ Finset.range n, if cl x = a ∧ wl x = w then θ x ^ d else 0

/-- **The equations of a presentation of shape `g`** of the table `A`, with
the phases and core entries of `N`-th power one. -/
structure Sem (A : ℕ → ℕ → ℂ) (l r N : ℕ) (ord : Bool) (g : Shape) (u : ℕ → ℂ) : Prop where
  scale : u 0 ≠ 0
  axis : ∀ j < g.e, u (iK j) ≠ 0 ∧ u (iK j) ≠ 1 ∧ u (iK j) ≠ -1 ∧ u (iK j) ≠ Complex.I ∧
    u (iK j) ≠ -Complex.I
  left : ∀ x < l, u (iT x) ^ N = 1
  right : ∀ y < r, u (iT' y) ^ N = 1
  core : ∀ a < g.m, ∀ b < g.m, u (iH a b) ^ N = 1
  bitL : ∀ d < N, ∀ j < g.e, u (iB d j) * u (iB d j) = u (iB d j)
  bitR : ∀ d < N, ∀ j < g.e, u (iB' d j) * u (iB' d j) = u (iB' d j)
  had : ∀ a < g.m, ∀ a' < g.m, ∑ b ∈ Finset.range g.m, u (iH a b) * conj (u (iH a' b)) =
    if a = a' then (g.m : ℂ) else 0
  entry : ∀ x < l, ∀ y < r, A x y = u 0 * u (iT x) * u (iT' y) * u (iH (g.lc x) (g.rc y)) *
    wfC g.e (fun j => u (iK j)) (g.lw x) (g.rw y)
  momL : ∀ d < N, ∀ a < g.m, ∀ w < 2 ^ g.e,
    momC l g.lc g.lw (fun x => u (iT x)) a w d =
      momC l g.lc g.lw (fun x => u (iT x)) a 0 d * sgnC g.e (fun j => u (iB d j)) w
  momR : ∀ d < N, ∀ b < g.m, ∀ w < 2 ^ g.e,
    momC r g.rc g.rw (fun y => u (iT' y)) b w d =
      momC r g.rc g.rw (fun y => u (iT' y)) b 0 d * sgnC g.e (fun j => u (iB' d j)) w
  ord : ord = true → (∀ y < r, u (iT' y) = u (iT y)) ∧ ∀ a < g.m, ∀ b < g.m, u (iH a b) = u (iH b a)

/-! ### Assignments -/

/-- Values of the families of unknowns. -/
structure Vals where
  s : ℂ
  κ : ℕ → ℂ
  θ : ℕ → ℂ
  θ' : ℕ → ℂ
  H : ℕ → ℕ → ℂ
  t : ℕ → ℕ → ℂ
  t' : ℕ → ℕ → ℂ

/-- The vector of unknowns of an assignment. -/
noncomputable def decode (v : Vals) (i : ℕ) : ℂ :=
  match i % 7 with
  | 0 => v.s
  | 1 => v.κ (i / 7)
  | 2 => v.θ (i / 7)
  | 3 => v.θ' (i / 7)
  | 4 => v.H (Nat.unpair (i / 7)).1 (Nat.unpair (i / 7)).2
  | 5 => v.t (Nat.unpair (i / 7)).1 (Nat.unpair (i / 7)).2
  | _ => v.t' (Nat.unpair (i / 7)).1 (Nat.unpair (i / 7)).2

/-- The unknowns `u` carry the assignment `v` on the layout of `(l, r, N, g)`. -/
structure Agree (l r N : ℕ) (g : Shape) (v : Vals) (u : ℕ → ℂ) : Prop where
  s : u 0 = v.s
  κ : ∀ j < g.e, u (iK j) = v.κ j
  θ : ∀ x < l, u (iT x) = v.θ x
  θ' : ∀ y < r, u (iT' y) = v.θ' y
  H : ∀ a < g.m, ∀ b < g.m, u (iH a b) = v.H a b
  t : ∀ d < N, ∀ j < g.e, u (iB d j) = v.t d j
  t' : ∀ d < N, ∀ j < g.e, u (iB' d j) = v.t' d j

/-- The pairing of two numbers below `n` is below `n²`. -/
theorem pair_lt_sq {a b n : ℕ} (ha : a < n) (hb : b < n) : Nat.pair a b < n ^ 2 := by
  have h := Nat.pair_lt_max_add_one_sq a b
  have : max a b + 1 ≤ n := by omega
  calc Nat.pair a b < (max a b + 1) ^ 2 := h
    _ ≤ n ^ 2 := Nat.pow_le_pow_left this 2

/-- Every assignment is read off a vector of `size` unknowns. -/
theorem agree_of_eq (l r N : ℕ) (g : Shape) (v : Vals) (u : ℕ → ℂ)
    (h : ∀ i < size l r N g, u i = decode v i) : Agree l r N g v u := by
  have hsz : ∀ k, k < l + r + g.e + (g.m + N + g.e) ^ 2 + 1 → 7 * k + 6 < size l r N g := by
    intro k hk; unfold size; omega
  have hsq : (g.m + N + g.e) ^ 2 ≤ l + r + g.e + (g.m + N + g.e) ^ 2 := by omega
  refine ⟨?_, fun j hj => ?_, fun x hx => ?_, fun y hy => ?_, fun a ha b hb => ?_,
    fun d hd j hj => ?_, fun d hd j hj => ?_⟩
  · rw [h 0 (by unfold size; omega)]; rfl
  · rw [h _ (by have := hsz j (by omega); unfold iK; omega)]
    simp only [decode, iK]
    rw [show (7 * j + 1) % 7 = 1 by omega, show (7 * j + 1) / 7 = j by omega]
    rfl
  · rw [h _ (by have := hsz x (by omega); unfold iT; omega)]
    simp only [decode, iT]
    rw [show (7 * x + 2) % 7 = 2 by omega, show (7 * x + 2) / 7 = x by omega]
    rfl
  · rw [h _ (by have := hsz y (by omega); unfold iT'; omega)]
    simp only [decode, iT']
    rw [show (7 * y + 3) % 7 = 3 by omega, show (7 * y + 3) / 7 = y by omega]
    rfl
  · have hp := pair_lt_sq (n := g.m + N + g.e) (a := a) (b := b) (by omega) (by omega)
    rw [h _ (by have := hsz (Nat.pair a b) (by omega); unfold iH; omega)]
    simp only [decode, iH]
    rw [show (7 * Nat.pair a b + 4) % 7 = 4 by omega,
      show (7 * Nat.pair a b + 4) / 7 = Nat.pair a b by omega, Nat.unpair_pair]
    rfl
  · have hp := pair_lt_sq (n := g.m + N + g.e) (a := d) (b := j) (by omega) (by omega)
    rw [h _ (by have := hsz (Nat.pair d j) (by omega); unfold iB; omega)]
    simp only [decode, iB]
    rw [show (7 * Nat.pair d j + 5) % 7 = 5 by omega,
      show (7 * Nat.pair d j + 5) / 7 = Nat.pair d j by omega, Nat.unpair_pair]
    rfl
  · have hp := pair_lt_sq (n := g.m + N + g.e) (a := d) (b := j) (by omega) (by omega)
    rw [h _ (by have := hsz (Nat.pair d j) (by omega); unfold iB'; omega)]
    simp only [decode, iB']
    rw [show (7 * Nat.pair d j + 6) % 7 = 6 by omega,
      show (7 * Nat.pair d j + 6) / 7 = Nat.pair d j by omega, Nat.unpair_pair]
    rfl

end SymPlGH.Decision.Run.Sheet
