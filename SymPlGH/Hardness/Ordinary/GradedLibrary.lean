module

public import SymPlGH.Hardness.Ordinary.ScalarTheorem
public import SymPlGH.Problem.Actual.ActualBinaryEndpointLoops
public import SymPlGH.Problem.Graph.GraphBinaryFramePropagation
public import SymPlGH.FiniteType.TwoMarkGadgets
public import SymPlGH.FiniteType.SheetAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The graded binary library of an ordinary sheet

Section 6 (conventions for open diagrams and the parity
library) in the binary form used by Theorem 30.1.

An **actual binary** is a two-terminal plane gadget value of the edge, up
to a nonzero scalar (`PlanarBinaryGraphValue`). Its **type** `(a, b)`
(`Cov`) records how it changes when an exposed colour moves inside its
class: by the phase of that colour to the power `a` at the first end and
`b` at the second (Section 6: the physical tensor equals the class tensor
pulled back along the class map times `∏ β_{x_j}^{d_j}`). Types add
under parallel composition, a loop at an end adds two, and series
composition keeps the outer types. A binary of type `(0, 0)` modulo the
period is twin constant: it is an **even** binary, the pullback of its
**class matrix** `res T` read on one representative per class.

The class matrices compose as in the class library of Section 6:

* `res_mul`: series composition at a vertex whose two incident types sum
  to a multiple of the period (a neutral junction) multiplies class
  matrices, with the scalar `t` (class size);
* `res_path`: the odd path `S, S̄` is `tq · I` on classes.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom
open scoped BigOperators Matrix

variable {q : ℕ} (P : Presentation q) (L : OrdLift P)

/-- The edge matrix of the presentation. -/
abbrev edge : Matrix (Fin q) (Fin q) P.field.K := Matrix.of P.interaction.table

/-- An actual binary: a two-terminal plane gadget value of the edge, up
to a nonzero scalar. -/
def Actual (T : Matrix (Fin q) (Fin q) P.field.K) : Prop :=
  PlanarBinaryGraphValue ({edge P} : Set (Matrix (Fin q) (Fin q) P.field.K)) T

/-- Twin covariance of exponent `a` at the first end. -/
def CovL (a : ℕ) (T : Matrix (Fin q) (Fin q) P.field.K) : Prop :=
  ∀ x x' z, L.rowClass x = L.rowClass x' →
    P.field.complexEmbedding (T x z) * L.rowPhase x' ^ a =
      P.field.complexEmbedding (T x' z) * L.rowPhase x ^ a

/-- Twin covariance of exponent `b` at the second end. -/
def CovR (b : ℕ) (T : Matrix (Fin q) (Fin q) P.field.K) : Prop :=
  ∀ z y y', L.rowClass y = L.rowClass y' →
    P.field.complexEmbedding (T z y) * L.rowPhase y' ^ b =
      P.field.complexEmbedding (T z y') * L.rowPhase y ^ b

/-- The library of actual binaries of type `(a, b)`. -/
def Lib (a b : ℕ) : Set (Matrix (Fin q) (Fin q) P.field.K) :=
  {T | Actual P T ∧ CovL P L a T ∧ CovR P L b T}

/-- The class matrix: the binary on one representative per class. -/
def res (T : Matrix (Fin q) (Fin q) P.field.K) : Matrix (Fin L.order) (Fin L.order) P.field.K :=
  fun i j => T (classRep P L i) (classRep P L j)

/-! ### Phases -/

/-- Every row phase of the lift is nonzero. -/
theorem phase_ne_zero (x : Fin q) : L.rowPhase x ≠ 0 :=
  OrdinaryLift.rowPhase_ne_zero (M := edge P) L x

/-- Every row phase raised to the period is one. -/
theorem phase_pow_period (x : Fin q) : L.rowPhase x ^ L.period = 1 :=
  OrdinaryLift.rowPhase_torsion' (M := edge P) L x

/-- Powers of a row phase depend only on the exponent modulo the period. -/
theorem phase_pow_mod (x : Fin q) (n : ℕ) : L.rowPhase x ^ n = L.rowPhase x ^ (n % L.period) := by
  conv_lhs => rw [← Nat.mod_add_div n L.period, pow_add, pow_mul, phase_pow_period, one_pow,
    mul_one]

/-- The edge entry at two physical colours is the scale times their row phases times the core entry
    of their classes. -/
theorem edge_entry (x y : Fin q) :
    P.field.complexEmbedding (edge P x y) =
      L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) :=
  OrdinaryLift.entry' (M := edge P) L x y

/-! ### Covariance algebra -/

variable {P L}

/-- Left covariance of type `a` depends only on `a` modulo the period. -/
theorem CovL.mod {a : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (h : CovL P L a T) :
    CovL P L (a % L.period) T := by
  intro x x' z hx
  rw [← phase_pow_mod, ← phase_pow_mod]
  exact h x x' z hx

/-- Left covariance of type `a mod p` gives left covariance of type `a`. -/
theorem CovL.of_mod {a : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K}
    (h : CovL P L (a % L.period) T) : CovL P L a T := by
  intro x x' z hx
  rw [phase_pow_mod P L x', phase_pow_mod P L x]
  exact h x x' z hx

/-- Right covariance of type `b` depends only on `b` modulo the period. -/
theorem CovR.mod {b : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (h : CovR P L b T) :
    CovR P L (b % L.period) T := by
  intro z y y' hy
  rw [← phase_pow_mod, ← phase_pow_mod]
  exact h z y y' hy

/-- Right covariance of type `b mod p` gives right covariance of type `b`. -/
theorem CovR.of_mod {b : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K}
    (h : CovR P L (b % L.period) T) : CovR P L b T := by
  intro z y y' hy
  rw [phase_pow_mod P L y', phase_pow_mod P L y]
  exact h z y y' hy

/-- Left covariance depends on the type only modulo the period. -/
theorem covL_congr {a b : ℕ} (hab : a % L.period = b % L.period)
    {T : Matrix (Fin q) (Fin q) P.field.K} (h : CovL P L a T) : CovL P L b T :=
  CovL.of_mod (hab ▸ h.mod)

/-- Right covariance depends on the type only modulo the period. -/
theorem covR_congr {a b : ℕ} (hab : a % L.period = b % L.period)
    {T : Matrix (Fin q) (Fin q) P.field.K} (h : CovR P L a T) : CovR P L b T :=
  CovR.of_mod (hab ▸ h.mod)

variable (P L) in
/-- The edge is left covariant of type one. -/
theorem covL_edge : CovL P L 1 (edge P) := by
  intro x x' z hx
  rw [edge_entry, edge_entry, hx]
  ring

variable (P L) in
/-- The edge is right covariant of type one. -/
theorem covR_edge : CovR P L 1 (edge P) := by
  intro z y y' hy
  rw [edge_entry, edge_entry, hy]
  ring

/-- A product whose left factor is left covariant of type `a` is left covariant of type `a`. -/
theorem CovL.mul {a : ℕ} {T U : Matrix (Fin q) (Fin q) P.field.K} (h : CovL P L a T) :
    CovL P L a (T * U) := by
  intro x x' z hx
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e := h x x' m hx
  linear_combination (P.field.complexEmbedding (U m z)) * e

/-- A product whose right factor is right covariant of type `b` is right covariant of type `b`. -/
theorem CovR.mul {b : ℕ} {T U : Matrix (Fin q) (Fin q) P.field.K} (h : CovR P L b U) :
    CovR P L b (T * U) := by
  intro z y y' hy
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e := h m y y' hy
  linear_combination (P.field.complexEmbedding (T z m)) * e

/-- The entrywise product of left covariant binaries of types `a` and `c` is left covariant of type
    `a + c`. -/
theorem CovL.hadamard {a c : ℕ} {T U : Matrix (Fin q) (Fin q) P.field.K} (hT : CovL P L a T)
    (hU : CovL P L c U) : CovL P L (a + c) (Matrix.of fun i j => T i j * U i j) := by
  intro x x' z hx
  simp only [Matrix.of_apply, map_mul, pow_add]
  have e1 := hT x x' z hx
  have e2 := hU x x' z hx
  linear_combination (P.field.complexEmbedding (U x z) * L.rowPhase x' ^ c) * e1 +
    (P.field.complexEmbedding (T x' z) * L.rowPhase x ^ a) * e2

/-- The entrywise product of right covariant binaries of types `b` and `d` is right covariant of
    type `b + d`. -/
theorem CovR.hadamard {b d : ℕ} {T U : Matrix (Fin q) (Fin q) P.field.K} (hT : CovR P L b T)
    (hU : CovR P L d U) : CovR P L (b + d) (Matrix.of fun i j => T i j * U i j) := by
  intro z y y' hy
  simp only [Matrix.of_apply, map_mul, pow_add]
  have e1 := hT z y y' hy
  have e2 := hU z y y' hy
  linear_combination (P.field.complexEmbedding (U z y) * L.rowPhase y' ^ d) * e1 +
    (P.field.complexEmbedding (T z y') * L.rowPhase y ^ b) * e2

/-- The entrywise `(n + 1)`-st power of a left covariant binary of type `a` is left covariant of
    type `a (n + 1)`. -/
theorem CovL.pow {a : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : CovL P L a T) :
    ∀ n : ℕ, CovL P L (a * (n + 1)) (Matrix.of fun i j => T i j ^ (n + 1))
  | 0 => by simp only [zero_add, pow_one, mul_one]; exact hT
  | n + 1 => by
    have := (hT.pow n).hadamard hT
    have e : a * (n + 1 + 1) = a * (n + 1) + a := by ring
    rw [e]
    simpa only [Matrix.of_apply, pow_succ] using this

/-- The entrywise `(n + 1)`-st power of a right covariant binary of type `b` is right covariant of
    type `b (n + 1)`. -/
theorem CovR.pow {b : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : CovR P L b T) :
    ∀ n : ℕ, CovR P L (b * (n + 1)) (Matrix.of fun i j => T i j ^ (n + 1))
  | 0 => by simp only [zero_add, pow_one, mul_one]; exact hT
  | n + 1 => by
    have := (hT.pow n).hadamard hT
    have e : b * (n + 1 + 1) = b * (n + 1) + b := by ring
    rw [e]
    simpa only [Matrix.of_apply, pow_succ] using this

/-- Left covariance is preserved by scalar multiplication. -/
theorem CovL.smul {a : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : CovL P L a T)
    (c : P.field.K) : CovL P L a (c • T) := by
  intro x x' z hx
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
  linear_combination (P.field.complexEmbedding c) * hT x x' z hx

/-- Right covariance is preserved by scalar multiplication. -/
theorem CovR.smul {b : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : CovR P L b T)
    (c : P.field.K) : CovR P L b (c • T) := by
  intro z y y' hy
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
  linear_combination (P.field.complexEmbedding c) * hT z y y' hy

/-- The transpose of a left covariant binary of type `a` is right covariant of type `a`. -/
theorem CovL.transpose {a : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : CovL P L a T) :
    CovR P L a Tᵀ := fun z y y' hy => hT y y' z hy

/-- The transpose of a right covariant binary of type `b` is left covariant of type `b`. -/
theorem CovR.transpose {b : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : CovR P L b T) :
    CovL P L b Tᵀ := fun x x' z hx => hT z x x' hx

/-- Diagonal loops at the two ends. -/
theorem CovL.loops {a : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : CovL P L a T)
    (l r : ℕ) : CovL P L (a + 2 * l) (Matrix.of fun i j => edge P i i ^ l * T i j * edge P j j ^ r) := by
  intro x x' z hx
  have h1 : P.field.complexEmbedding (P.interaction.table x x) = _ := edge_entry P L x x
  have h2 : P.field.complexEmbedding (P.interaction.table x' x') = _ := edge_entry P L x' x'
  simp only [Matrix.of_apply, map_mul, map_pow, pow_add, pow_mul]
  rw [h1, h2, hx]
  have e := hT x x' z hx
  linear_combination (L.scale * L.core (L.rowClass x') (L.rowClass x')) ^ l *
    (P.field.complexEmbedding (P.interaction.table z z)) ^ r *
      ((L.rowPhase x) ^ 2 * L.rowPhase x' ^ 2) ^ l * e

/-- Adding `l` loops at the left and `r` loops at the right of a right covariant binary of type `b`
    gives type `b + 2 r`. -/
theorem CovR.loops {b : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : CovR P L b T)
    (l r : ℕ) : CovR P L (b + 2 * r) (Matrix.of fun i j => edge P i i ^ l * T i j * edge P j j ^ r) := by
  intro z y y' hy
  have h1 : P.field.complexEmbedding (P.interaction.table y y) = _ := edge_entry P L y y
  have h2 : P.field.complexEmbedding (P.interaction.table y' y') = _ := edge_entry P L y' y'
  simp only [Matrix.of_apply, map_mul, map_pow, pow_add, pow_mul]
  rw [h1, h2, hy]
  have e := hT z y y' hy
  linear_combination (L.scale * L.core (L.rowClass y') (L.rowClass y')) ^ r *
    (P.field.complexEmbedding (P.interaction.table z z)) ^ l *
      ((L.rowPhase y) ^ 2 * L.rowPhase y' ^ 2) ^ r * e

/-! ### The library -/

variable (P L) in
/-- The edge lies in the library of type `(1, 1)`. -/
theorem lib_edge : edge P ∈ Lib P L 1 1 :=
  ⟨PlanarBinaryGraphValue.of_label _ _ rfl, covL_edge P L, covR_edge P L⟩

/-- The product of library binaries of types `(a, b)` and `(c, d)` lies in the library of type `(a,
    d)`. -/
theorem lib_mul {a b c d : ℕ} {T U : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L a b)
    (hU : U ∈ Lib P L c d) : T * U ∈ Lib P L a d :=
  ⟨hT.1.mul hU.1, hT.2.1.mul, hU.2.2.mul⟩

/-- The entrywise product of library binaries of types `(a, b)` and `(c, d)` lies in the library of
    type `(a + c, b + d)`. -/
theorem lib_hadamard {a b c d : ℕ} {T U : Matrix (Fin q) (Fin q) P.field.K}
    (hT : T ∈ Lib P L a b) (hU : U ∈ Lib P L c d) :
    (Matrix.of fun i j => T i j * U i j) ∈ Lib P L (a + c) (b + d) :=
  ⟨hT.1.hadamard hU.1, hT.2.1.hadamard hU.2.1, hT.2.2.hadamard hU.2.2⟩

/-- The entrywise `(n + 1)`-st power of a library binary of type `(a, b)` lies in the library of
    type `(a (n + 1), b (n + 1))`. -/
theorem lib_pow {a b : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L a b) (n : ℕ) :
    (Matrix.of fun i j => T i j ^ (n + 1)) ∈ Lib P L (a * (n + 1)) (b * (n + 1)) :=
  ⟨hT.1.pointwise_pow (n + 1) n.succ_pos, hT.2.1.pow n, hT.2.2.pow n⟩

/-- Adding `l` and `r` loops at the two ends of a library binary of type `(a, b)` gives type `(a +
    2 l, b + 2 r)`. -/
theorem lib_loops {a b : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L a b)
    (l r : ℕ) : (Matrix.of fun i j => edge P i i ^ l * T i j * edge P j j ^ r) ∈
      Lib P L (a + 2 * l) (b + 2 * r) :=
  ⟨hT.1.endpoint_loops (edge P) rfl l r, hT.2.1.loops l r, hT.2.2.loops l r⟩

/-- The transpose of a library binary of type `(a, b)` lies in the library of type `(b, a)`. -/
theorem lib_transpose {a b : ℕ} {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L a b) :
    Tᵀ ∈ Lib P L b a :=
  ⟨hT.1.transpose, hT.2.2.transpose, hT.2.1.transpose⟩

/-- Library membership depends on the types only modulo the period. -/
theorem lib_congr {a b a' b' : ℕ} (ha : a % L.period = a' % L.period)
    (hb : b % L.period = b' % L.period) {T : Matrix (Fin q) (Fin q) P.field.K}
    (hT : T ∈ Lib P L a b) : T ∈ Lib P L a' b' :=
  ⟨hT.1, covL_congr ha hT.2.1, covR_congr hb hT.2.2⟩

/-! ### Class matrices -/

/-- An even binary is the pullback of its class matrix. -/
theorem eq_res_of_even {T : Matrix (Fin q) (Fin q) P.field.K} (hL : CovL P L 0 T)
    (hR : CovR P L 0 T) (x y : Fin q) :
    T x y = res P L T (L.rowClass x) (L.rowClass y) := by
  apply P.field.complexEmbedding.injective
  have e1 := hL x (classRep P L (L.rowClass x)) y (classRep_spec P L _).symm
  have e2 := hR (classRep P L (L.rowClass x)) y (classRep P L (L.rowClass y))
    (classRep_spec P L _).symm
  simp only [pow_zero, mul_one] at e1 e2
  rw [e1, e2]
  rfl

/-- **Neutral junction**: series composition at a vertex whose incident
types sum to a multiple of the period multiplies class matrices, times
the class size. -/
theorem res_mul {b c : ℕ} (hbc : (b + c) % L.period = 0) {T U : Matrix (Fin q) (Fin q) P.field.K}
    (hT : CovR P L b T) (hU : CovL P L c U) :
    res P L (T * U) = (L.rowSize : P.field.K) • (res P L T * res P L U) := by
  ext i j
  simp only [res, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ z, T (classRep P L i) z * U z (classRep P L j) =
      T (classRep P L i) (classRep P L (L.rowClass z)) *
        U (classRep P L (L.rowClass z)) (classRep P L j) := by
    intro z
    apply P.field.complexEmbedding.injective
    have hz : L.rowClass z = L.rowClass (classRep P L (L.rowClass z)) := (classRep_spec P L _).symm
    have e1 := hT (classRep P L i) z _ hz
    have e2 := hU z _ (classRep P L j) hz
    have p1 : L.rowPhase z ^ (b + c) = 1 := by rw [phase_pow_mod, hbc, pow_zero]
    have p2 : L.rowPhase (classRep P L (L.rowClass z)) ^ (b + c) = 1 := by
      rw [phase_pow_mod, hbc, pow_zero]
    rw [pow_add] at p1 p2
    simp only [map_mul]
    linear_combination (P.field.complexEmbedding (U z (classRep P L j)) *
        L.rowPhase (classRep P L (L.rowClass z)) ^ c) * e1 +
      (P.field.complexEmbedding (T (classRep P L i) (classRep P L (L.rowClass z))) *
        L.rowPhase z ^ b) * e2 -
      (P.field.complexEmbedding (T (classRep P L i) z) *
        P.field.complexEmbedding (U z (classRep P L j))) * p2 +
      (P.field.complexEmbedding (T (classRep P L i) (classRep P L (L.rowClass z))) *
        P.field.complexEmbedding (U (classRep P L (L.rowClass z)) (classRep P L j))) * p1
  rw [Finset.sum_congr rfl fun z _ => hterm z]
  rw [L.toPeriodicLift.sum_rowClass (fun a => T (classRep P L i) (classRep P L a) *
    U (classRep P L a) (classRep P L j)), nsmul_eq_mul]

/-- The class matrix of an entrywise product is the entrywise product of the class matrices. -/
theorem res_hadamard (T U : Matrix (Fin q) (Fin q) P.field.K) :
    res P L (Matrix.of fun i j => T i j * U i j) =
      Matrix.of fun i j => res P L T i j * res P L U i j := rfl

/-- The class matrix of a transpose is the transpose of the class matrix. -/
theorem res_transpose (T : Matrix (Fin q) (Fin q) P.field.K) :
    res P L Tᵀ = (res P L T)ᵀ := rfl

variable (P L)

/-- The odd path `S, S̄`: one edge, then `h - 1` parallel edges. -/
def oddPath : Matrix (Fin q) (Fin q) P.field.K :=
  edge P * Matrix.of fun i j => edge P i j ^ (L.period - 1)

/-- The odd path lies in the library of type `(1, p - 1)`, where `p` is the period. -/
theorem oddPath_mem : oddPath P L ∈ Lib P L 1 (L.period - 1) := by
  have h := lib_pow (lib_edge P L) (L.period - 2)
  have e : L.period - 2 + 1 = L.period - 1 := by have := L.two_le_period; omega
  rw [e, one_mul] at h
  exact lib_mul (lib_edge P L) h

/-- The diagonal value of the odd path on classes. -/
def pathScalar : P.field.K := res P L (oddPath P L) ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩

/-- The class matrix of the odd path is the scalar `scale ^ p · colSize · order` on the diagonal. -/
theorem res_oddPath_image (i j : Fin L.order) :
    P.field.complexEmbedding (res P L (oddPath P L) i j) =
      if i = j then L.scale ^ L.period * (L.colSize * L.order : ℂ) else 0 := by
  have hv : P.field.complexEmbedding
      (∑ m, edge P (classRep P L i) m * edge P m (classRep P L j) ^ (L.period - 1)) =
      L.scale ^ L.period * (L.colSize * L.order : ℂ) * L.rowPhase (classRep P L i) *
        L.rowPhase (classRep P L j) ^ (L.period - 1) *
          if L.rowClass (classRep P L i) = L.rowClass (classRep P L j) then 1 else 0 :=
    OrdinaryLift.path_value (M := edge P) L (classRep P L i) (classRep P L j)
  have e : res P L (oddPath P L) i j =
      ∑ m, edge P (classRep P L i) m * edge P m (classRep P L j) ^ (L.period - 1) := by
    simp [res, oddPath, Matrix.mul_apply]
  rw [e]
  refine hv.trans ?_
  rw [classRep_spec, classRep_spec]
  by_cases hij : i = j
  · subst hij
    have hp : L.rowPhase (classRep P L i) * L.rowPhase (classRep P L i) ^ (L.period - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel L.period_pos, phase_pow_period]
    simp only [ite_true, mul_one, mul_assoc]
    rw [hp, mul_one]
  · simp [hij]

/-- The path scalar reads as `scale ^ p · colSize · order`. -/
theorem pathScalar_image : P.field.complexEmbedding (pathScalar P L) =
    L.scale ^ L.period * (L.colSize * L.order : ℂ) := by
  rw [pathScalar, res_oddPath_image]; simp

/-- The path scalar is nonzero. -/
theorem pathScalar_ne_zero : pathScalar P L ≠ 0 := by
  intro h
  have := pathScalar_image P L
  rw [h, map_zero] at this
  have hs := L.scale_ne_zero
  have hc : (L.colSize : ℂ) ≠ 0 := by exact_mod_cast L.colSize_pos.ne'
  have ho : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  exact (mul_ne_zero (pow_ne_zero _ hs) (mul_ne_zero hc ho)) this.symm

/-- **Section 6**: each path with neutral middle has value `tqI` on classes. -/
theorem res_oddPath : res P L (oddPath P L) = pathScalar P L • 1 := by
  ext i j
  apply P.field.complexEmbedding.injective
  rw [res_oddPath_image, Matrix.smul_apply, smul_eq_mul, map_mul, pathScalar_image]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end SymPlGH.Hardness.Ordinary
