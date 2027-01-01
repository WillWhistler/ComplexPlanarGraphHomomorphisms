module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The two-control test of the transports

See Section 17. Let `P` be an orthogonal projection (the
aggregate probe), `M_y(x)` orthogonal projections commuting with `P` whose rows are orthogonal
resolutions of the identity (the blocks of the passage of the probe over a strand), and `T` an
operator preserving the range of `P`, with `T*` preserving it, unitary there, satisfying the row
identity `(Σ_x w(x) M_y(x)) P = w(y) T P` of a nonzero field `w`. Then:

* (the good row, Lemma 17.8) on every row `y` with `w(y) ≠ 0`, `T` commutes with `M_y(z)` on the range
  of `P` (`good_row`);
* (the two-control test, Lemma 17.8) if moreover `B := Σ_(x,y) M_y(x) T M_y(x) T* M_y(x)` satisfies
  `B² = q B` (its finite type: `B/q` is a projection, by (FT1)), then `T` commutes with every block
  on the range of `P` (`transport_commutes_blocks`), which is the commutation of the transport with the passage.

The text closes the outer controls of `L L′` and uses (FT2) on `B_w = Σ M T M T*`, after (FT1) and the projection
criterion (`P Q P` is a projection exactly when `P Q = Q P`) for the commutation of the two controlled projections;
the operator `B` used here is positive without that criterion, and one application of
(FT1) suffices. All arguments are traces of
operators `W W*`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `tr(W W*)` is the sum of the squared moduli of the entries. -/
theorem trace_mul_conjTranspose_self (W : Matrix ι ι ℂ) :
    (W * Wᴴ).trace = ((∑ i, ∑ j, Complex.normSq (W i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  rfl

/-- **A sum of operators `W W*` vanishes only if each `W` does.** -/
theorem eq_zero_of_sum_mul_conjTranspose {κ : Type} [Fintype κ] (W : κ → Matrix ι ι ℂ)
    (h : ∑ k, W k * (W k)ᴴ = 0) (k : κ) : W k = 0 := by
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sum, Matrix.trace_zero] at ht
  simp only [trace_mul_conjTranspose_self] at ht
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at ht
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun k => ∑ i, ∑ j, Complex.normSq (W k i j))
    (fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Complex.normSq_nonneg _)).mp ht k (Finset.mem_univ k)
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => ∑ j, Complex.normSq (W k i j))
    (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)).mp hk i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j => Complex.normSq (W k i j)) (fun j _ => Complex.normSq_nonneg _)).mp hi j
    (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hj

/-- **The good row, operator form**: if `M P T` satisfy the relations of a block, the probe and a
transport, and `M T P = λ M P`, then `T` and `T*` commute with `M` on the range of `P`. -/
theorem good_row_core (M P T : Matrix ι ι ℂ) (lam : ℂ) (F1 : T * P = P * (T * P))
    (F2 : Tᴴ * P = P * (Tᴴ * P)) (F3 : T * (Tᴴ * P) = P) (F4 : M * P = P * M) (F5 : P * P = P)
    (F6 : M * M = M) (hPh : Pᴴ = P) (hMh : Mᴴ = M) (hN : M * (T * P) = lam • (M * P)) :
    T * (M * P) = M * (T * P) ∧ Tᴴ * (M * P) = M * (Tᴴ * P) := by
  have hPMP : P * (M * P) = M * P := by rw [← Matrix.mul_assoc, ← F4, Matrix.mul_assoc, F5]
  have hMPMP : M * P * (M * P) = M * P := by
    rw [Matrix.mul_assoc, hPMP, ← Matrix.mul_assoc, F6]
  have hMPh : (M * P)ᴴ = M * P := by
    rw [Matrix.conjTranspose_mul, hPh, hMh, ← F4]
  have hstar : P * Tᴴ * M = star lam • (M * P) := by
    have h := congrArg Matrix.conjTranspose hN
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh, hMh, Matrix.conjTranspose_smul,
      hMPh] at h
    rw [← h, Matrix.mul_assoc]
  have hTsA : Tᴴ * (M * P) = star lam • (M * P) := by
    calc Tᴴ * (M * P) = Tᴴ * (P * (M * P)) := by rw [hPMP]
      _ = P * (Tᴴ * P) * (M * P) := by
          rw [← Matrix.mul_assoc]; exact congrArg (· * (M * P)) F2
      _ = P * Tᴴ * M * P := by simp only [Matrix.mul_assoc, hPMP]
      _ = star lam • (M * P) := by
          rw [hstar, Matrix.smul_mul, Matrix.mul_assoc, F5]
  have hTTs : T * (Tᴴ * (M * P)) = M * P := by
    calc T * (Tᴴ * (M * P)) = T * (Tᴴ * (P * (M * P))) := by rw [hPMP]
      _ = (T * (Tᴴ * P)) * (M * P) := by simp only [Matrix.mul_assoc]
      _ = M * P := by rw [F3, hPMP]
  have hA1 : M * P = star lam • (T * (M * P)) := by
    calc M * P = T * (Tᴴ * (M * P)) := hTTs.symm
      _ = star lam • (T * (M * P)) := by rw [hTsA, Matrix.mul_smul]
  have hATA : M * P * (T * (M * P)) = lam • (M * P) := by
    calc M * P * (T * (M * P)) = M * P * (T * (P * (M * P))) := by rw [hPMP]
      _ = M * (P * (T * P)) * (M * P) := by simp only [Matrix.mul_assoc]
      _ = lam • (M * P) := by rw [← F1, hN, Matrix.smul_mul, hMPMP]
  have hnorm : (star lam * lam) • (M * P) = M * P := by
    have h : M * P * (M * P) = M * P * (star lam • (T * (M * P))) := by rw [← hA1]
    rw [hMPMP, Matrix.mul_smul, hATA, smul_smul] at h
    exact h.symm
  have hTA : T * (M * P) = lam • (M * P) := by
    have h3 : (star lam * lam) • (T * (M * P)) = T * (M * P) := by
      rw [← Matrix.mul_smul, hnorm]
    calc T * (M * P) = (star lam * lam) • (T * (M * P)) := h3.symm
      _ = lam • (star lam • (T * (M * P))) := by rw [smul_smul, mul_comm]
      _ = lam • (M * P) := by rw [← hA1]
  constructor
  · rw [hTA, ← hN]
  · rw [hTsA]
    have hAT := congrArg Matrix.conjTranspose hTA
    rw [Matrix.conjTranspose_mul, hMPh, Matrix.conjTranspose_smul, hMPh] at hAT
    calc star lam • (M * P) = star lam • (M * P * P) := by rw [Matrix.mul_assoc, F5]
      _ = M * P * Tᴴ * P := by rw [← Matrix.smul_mul, hAT]
      _ = M * (P * (Tᴴ * P)) := by simp only [Matrix.mul_assoc]
      _ = M * (Tᴴ * P) := by rw [← F2]

/-- **Orthogonal projections summing to the identity are mutually orthogonal**. -/
theorem proj_orth_of_sum {κ : Type} [Fintype κ] [DecidableEq κ] (M : κ → Matrix ι ι ℂ)
    (idem : ∀ x, M x * M x = M x) (herm : ∀ x, (M x)ᴴ = M x) (sum : ∑ x, M x = 1) {x z : κ}
    (h : x ≠ z) : M z * M x = 0 := by
  let W : {x // x ≠ z} → Matrix ι ι ℂ := fun x => M z * M x
  have hW : ∀ x, M z * M x * (M z * M x)ᴴ = M z * M x * M z := by
    intro x
    rw [Matrix.conjTranspose_mul, herm, herm, Matrix.mul_assoc, ← Matrix.mul_assoc (M x),
      idem, ← Matrix.mul_assoc]
  have htot : ∑ x, M z * M x * (M z * M x)ᴴ = M z := by
    simp only [hW, ← Finset.sum_mul, ← Finset.mul_sum, sum, Matrix.mul_one, idem]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ z, hW, idem, idem, add_eq_left] at htot
  exact eq_zero_of_sum_mul_conjTranspose W htot ⟨x, h⟩

/-- The data of the two-control test. -/
structure TwoControl {X : Type} [Fintype X] [DecidableEq X] where
  P : Matrix ι ι ℂ
  M : X → X → Matrix ι ι ℂ
  T : Matrix ι ι ℂ
  P_idem : P * P = P
  P_herm : Pᴴ = P
  M_idem : ∀ y x, M y x * M y x = M y x
  M_herm : ∀ y x, (M y x)ᴴ = M y x
  M_P : ∀ y x, M y x * P = P * M y x
  row_orth : ∀ y x z, x ≠ z → M y z * M y x = 0
  row_sum : ∀ y, ∑ x, M y x = 1
  T_P : T * P = P * T * P
  Tstar_P : Tᴴ * P = P * Tᴴ * P
  iso : Tᴴ * T * P = P
  coiso : T * Tᴴ * P = P

namespace TwoControl

variable {X : Type} [Fintype X] [DecidableEq X] (C : TwoControl (ι := ι) (X := X))

/-- **The good row** (Section 17): on a row `y` with `w(y) ≠ 0`, `T` commutes with the blocks of
the row on the range of the probe, and so does `T*`. -/
theorem good_row (w : X → ℂ) (y : X) (hy : w y ≠ 0)
    (rowId : (∑ x, w x • C.M y x) * C.P = w y • (C.T * C.P)) (z : X) :
    C.T * (C.M y z * C.P) = C.M y z * (C.T * C.P) ∧
      C.Tᴴ * (C.M y z * C.P) = C.M y z * (C.Tᴴ * C.P) := by
  have hrow : C.M y z * (∑ x, w x • C.M y x) = w z • C.M y z := by
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul]
    rw [Finset.sum_eq_single z]
    · rw [C.M_idem]
    · intro x _ hx
      rw [C.row_orth y x z hx, smul_zero]
    · simp
  have hN : C.M y z * (C.T * C.P) = (w z / w y) • (C.M y z * C.P) := by
    have h : C.M y z * ((∑ x, w x • C.M y x) * C.P) = C.M y z * (w y • (C.T * C.P)) := by
      rw [rowId]
    rw [← Matrix.mul_assoc, hrow, Matrix.mul_smul, Matrix.smul_mul] at h
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, h, smul_smul, inv_mul_cancel₀ hy, one_smul]
  have F1 : C.T * C.P = C.P * (C.T * C.P) := by
    have := C.T_P; rwa [Matrix.mul_assoc] at this
  have F2 : C.Tᴴ * C.P = C.P * (C.Tᴴ * C.P) := by
    have := C.Tstar_P; rwa [Matrix.mul_assoc] at this
  have F3 : C.T * (C.Tᴴ * C.P) = C.P := by rw [← Matrix.mul_assoc, C.coiso]
  exact good_row_core (C.M y z) C.P C.T _ F1 F2 F3 (C.M_P y z) C.P_idem (C.M_idem y z) C.P_herm
    (C.M_herm y z) hN

end TwoControl

/-- `A` preserves the range of `P`. -/
def ProbePres (P A : Matrix ι ι ℂ) : Prop := A * P = P * (A * P)

/-- Maps preserving the probe are closed under products. -/
theorem ProbePres.mul {P A B : Matrix ι ι ℂ} (hA : ProbePres P A) (hB : ProbePres P B) : ProbePres P (A * B) := by
  unfold ProbePres at *
  calc A * B * P = A * (B * P) := Matrix.mul_assoc _ _ _
    _ = A * (P * (B * P)) := by rw [← hB]
    _ = A * P * (B * P) := (Matrix.mul_assoc _ _ _).symm
    _ = P * (A * P) * (B * P) := by rw [← hA]
    _ = P * (A * (P * (B * P))) := by simp only [Matrix.mul_assoc]
    _ = P * (A * B * P) := by rw [← hB, Matrix.mul_assoc A]

namespace TwoControl

variable {X : Type} [Fintype X] [DecidableEq X] (C : TwoControl (ι := ι) (X := X))

/-- The closed two-control operator `B = Σ_(x,y) M_y(x) T M_y(x) T* M_y(x)`. -/
def B : Matrix ι ι ℂ := ∑ y, ∑ x, C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x

/-- Each control block preserves the probe. -/
theorem presM (y x : X) : ProbePres C.P (C.M y x) := by
  unfold ProbePres
  rw [← Matrix.mul_assoc, ← C.M_P, Matrix.mul_assoc, C.P_idem]

/-- The transport `T` preserves the probe. -/
theorem pres_t : ProbePres C.P C.T := by have := C.T_P; rwa [Matrix.mul_assoc] at this

/-- The adjoint transport `Tᴴ` preserves the probe. -/
theorem pres_ts : ProbePres C.P C.Tᴴ := by have := C.Tstar_P; rwa [Matrix.mul_assoc] at this

end TwoControl

/-- Maps preserving the probe are closed under finite sums. -/
theorem ProbePres.sum {P : Matrix ι ι ℂ} {κ : Type} [Fintype κ] {A : κ → Matrix ι ι ℂ}
    (h : ∀ k, ProbePres P (A k)) : ProbePres P (∑ k, A k) := by
  unfold ProbePres at *
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => h k

namespace TwoControl

variable {X : Type} [Fintype X] [DecidableEq X] (C : TwoControl (ι := ι) (X := X))

/-- Each term of the two-control test preserves the probe. -/
theorem term_pres (y x : X) :
    ProbePres C.P (C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x) :=
  ((((C.presM y x).mul C.pres_t).mul (C.presM y x)).mul C.pres_ts).mul (C.presM y x)

/-- The two-control operator preserves the probe. -/
theorem B_pres : ProbePres C.P C.B := ProbePres.sum fun y => ProbePres.sum fun x => C.term_pres y x

/-- Each term `M T M Tᴴ M` of the two-control test factors as `(M T M)(M T M)ᴴ`. -/
theorem term_eq (y x : X) : C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x =
    (C.M y x * C.T * C.M y x) * (C.M y x * C.T * C.M y x)ᴴ := by
  simp only [Matrix.conjTranspose_mul, C.M_herm, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (C.M y x) (C.M y x), C.M_idem]

/-- The two-control operator is self-adjoint. -/
theorem B_herm : C.Bᴴ = C.B := by
  unfold B
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [C.term_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The probe projection commutes with the two-control operator `B`. -/
theorem P_B : C.P * C.B = C.B * C.P := by
  have h := C.B_pres
  unfold ProbePres at h
  have h2 := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, C.B_herm,
    C.P_herm] at h2
  rw [h, ← Matrix.mul_assoc, ← h2]

/-- On a good row the closed term is the block itself on the probe. -/
theorem term_good (w : X → ℂ) (y : X) (hy : w y ≠ 0)
    (rowId : (∑ x, w x • C.M y x) * C.P = w y • (C.T * C.P)) (x : X) :
    C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * C.P = C.M y x * C.P := by
  obtain ⟨h1, h2⟩ := C.good_row w y hy rowId x
  have F2 : C.Tᴴ * C.P = C.P * (C.Tᴴ * C.P) := C.pres_ts
  have F3 : C.T * (C.Tᴴ * C.P) = C.P := by rw [← Matrix.mul_assoc, C.coiso]
  calc C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * C.P
      = C.M y x * (C.T * (C.M y x * (C.Tᴴ * (C.M y x * C.P)))) := by simp only [Matrix.mul_assoc]
    _ = C.M y x * (C.T * (C.M y x * (C.M y x * (C.Tᴴ * C.P)))) := by rw [h2]
    _ = C.M y x * (C.T * (C.M y x * (C.P * (C.Tᴴ * C.P)))) := by
        rw [← Matrix.mul_assoc (C.M y x) (C.M y x), C.M_idem, ← F2]
    _ = C.M y x * ((C.T * (C.M y x * C.P)) * (C.Tᴴ * C.P)) := by simp only [Matrix.mul_assoc]
    _ = C.M y x * ((C.M y x * (C.T * C.P)) * (C.Tᴴ * C.P)) := by rw [h1]
    _ = C.M y x * (C.M y x * (C.T * (C.P * (C.Tᴴ * C.P)))) := by simp only [Matrix.mul_assoc]
    _ = C.M y x * C.P := by rw [← F2, F3, ← Matrix.mul_assoc, C.M_idem]

end TwoControl

namespace TwoControl

variable {X : Type} [Fintype X] [DecidableEq X] (C : TwoControl (ι := ι) (X := X))

/-- The control blocks `M y x` sum to `card X` times the identity. -/
theorem sum_M : ∑ y, ∑ x, C.M y x = (Fintype.card X : ℂ) • (1 : Matrix ι ι ℂ) := by
  simp only [C.row_sum, Finset.sum_const, Finset.card_univ]
  exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm

/-- **The closed operator is the scalar `q` on the probe**, when `B/q` is idempotent (FT1) and some
row is good. -/
theorem B_mul_P (w : X → ℂ) (y₀ : X) (hy₀ : w y₀ ≠ 0)
    (rowId : (∑ x, w x • C.M y₀ x) * C.P = w y₀ • (C.T * C.P))
    (hB : C.B * C.B = (Fintype.card X : ℂ) • C.B) :
    C.B * C.P = (Fintype.card X : ℂ) • C.P := by
  have hq : (Fintype.card X : ℂ) ≠ 0 := by
    have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨y₀⟩
    exact_mod_cast this.ne'
  set q : ℂ := ((Fintype.card X : ℕ) : ℂ) with hqdef
  set R := C.P - q⁻¹ • (C.B * C.P) with hR
  have hBR : C.B * R = 0 := by
    have e : C.B * (q⁻¹ • (C.B * C.P)) = C.B * C.P := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hB, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ hq, one_smul]
    rw [hR, Matrix.mul_sub, e, sub_self]
  have hPR : C.P * R = R := by
    rw [hR, Matrix.mul_sub, C.P_idem, Matrix.mul_smul, ← Matrix.mul_assoc, C.P_B,
      Matrix.mul_assoc, C.P_idem]
  -- `Rᴴ B R = 0` gives `Yᴴ R = 0` for every term `Y = M T M`
  have hsum : ∑ p : X × X, (Rᴴ * (C.M p.1 p.2 * C.T * C.M p.1 p.2)) *
      (Rᴴ * (C.M p.1 p.2 * C.T * C.M p.1 p.2))ᴴ = 0 := by
    have h0 : Rᴴ * C.B * R = 0 := by rw [Matrix.mul_assoc, hBR, Matrix.mul_zero]
    rw [← h0, Fintype.sum_prod_type]
    unfold B
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [C.term_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hY : ∀ y x, C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * R = 0 := by
    intro y x
    have h := eq_zero_of_sum_mul_conjTranspose _ hsum (y, x)
    have h2 := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at h2
    rw [C.term_eq, Matrix.mul_assoc, h2, Matrix.mul_zero]
  have hR0 : R = 0 := by
    calc R = ∑ x, C.M y₀ x * R := by rw [← Matrix.sum_mul, C.row_sum, Matrix.one_mul]
      _ = ∑ x, C.M y₀ x * C.T * C.M y₀ x * C.Tᴴ * C.M y₀ x * R := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hPR, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ C.P, C.term_good w y₀ hy₀ rowId x]
      _ = 0 := Finset.sum_eq_zero fun x _ => hY y₀ x
  have h := sub_eq_zero.mp hR0
  calc C.B * C.P = q • (q⁻¹ • (C.B * C.P)) := by rw [smul_smul, mul_inv_cancel₀ hq, one_smul]
    _ = q • C.P := by rw [← h]

end TwoControl

namespace TwoControl

variable {X : Type} [Fintype X] [DecidableEq X] (C : TwoControl (ι := ι) (X := X))

/-- The conjugated block `T M T*` on the probe. -/
def Q (y x : X) : Matrix ι ι ℂ := C.T * (C.M y x * (C.Tᴴ * C.P))

/-- The probe projection is absorbed on the left of each `Q y x`. -/
theorem P_Q (y x : X) : C.P * C.Q y x = C.Q y x := by
  have h := ((C.pres_t.mul (C.presM y x)).mul C.pres_ts)
  unfold ProbePres at h
  unfold Q
  simp only [Matrix.mul_assoc] at h
  exact h.symm

/-- The probe projection is absorbed on the right of each `Q y x`. -/
theorem Q_P (y x : X) : C.Q y x * C.P = C.Q y x := by
  unfold Q; simp only [Matrix.mul_assoc, C.P_idem]

/-- Each `Q y x` is self-adjoint. -/
theorem Q_herm (y x : X) : (C.Q y x)ᴴ = C.Q y x := by
  have h1 : (C.Q y x)ᴴ = (C.Q y x)ᴴ * C.P := by
    conv_lhs => rw [← C.P_Q y x]
    rw [Matrix.conjTranspose_mul, C.P_herm]
  rw [h1]
  unfold Q
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, C.P_herm, C.M_herm,
    Matrix.mul_assoc]
  have h := C.P_Q y x
  unfold Q at h
  rw [h]

/-- Each `Q y x` is idempotent. -/
theorem Q_idem (y x : X) : C.Q y x * C.Q y x = C.Q y x := by
  have hMTs : C.M y x * (C.Tᴴ * C.P) = C.P * (C.M y x * (C.Tᴴ * C.P)) := by
    have h := (C.presM y x).mul C.pres_ts
    unfold ProbePres at h
    simp only [Matrix.mul_assoc] at h
    exact h
  have hiso : C.Tᴴ * (C.T * C.P) = C.P := by rw [← Matrix.mul_assoc, C.iso]
  unfold Q
  calc C.T * (C.M y x * (C.Tᴴ * C.P)) * (C.T * (C.M y x * (C.Tᴴ * C.P)))
      = C.T * (C.M y x * (C.Tᴴ * (C.P * (C.T * (C.M y x * (C.Tᴴ * C.P)))))) := by
        simp only [Matrix.mul_assoc]
    _ = C.T * (C.M y x * (C.Tᴴ * (C.T * (C.M y x * (C.Tᴴ * C.P))))) := by
        have h := C.P_Q y x
        unfold Q at h
        rw [h]
    _ = C.T * (C.M y x * (C.Tᴴ * (C.T * (C.P * (C.M y x * (C.Tᴴ * C.P)))))) := by rw [← hMTs]
    _ = C.T * (C.M y x * ((C.Tᴴ * (C.T * C.P)) * (C.M y x * (C.Tᴴ * C.P)))) := by
        simp only [Matrix.mul_assoc]
    _ = C.T * (C.M y x * (C.Tᴴ * C.P)) := by
        rw [hiso, ← hMTs, ← Matrix.mul_assoc (C.M y x) (C.M y x), C.M_idem]

end TwoControl

namespace TwoControl

variable {X : Type} [Fintype X] [DecidableEq X] (C : TwoControl (ι := ι) (X := X))

/-- Each `M y x * P` is self-adjoint. -/
theorem MP_herm (y x : X) : (C.M y x * C.P)ᴴ = C.M y x * C.P := by
  rw [Matrix.conjTranspose_mul, C.P_herm, C.M_herm, ← C.M_P]

/-- Each term of the two-control test, followed by `P`, factors through `Q y x`. -/
theorem term_P (y x : X) :
    C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * C.P = C.M y x * C.P * C.Q y x * (C.M y x * C.P) := by
  have hPMP : C.P * (C.M y x * C.P) = C.M y x * C.P := by
    rw [← Matrix.mul_assoc, ← C.M_P, Matrix.mul_assoc, C.P_idem]
  calc C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * C.P
      = C.M y x * (C.T * (C.M y x * (C.Tᴴ * (C.P * (C.M y x * C.P))))) := by
        rw [hPMP]; simp only [Matrix.mul_assoc]
    _ = C.M y x * (C.P * C.Q y x) * (C.M y x * C.P) := by
        rw [C.P_Q]; unfold Q; simp only [Matrix.mul_assoc]
    _ = C.M y x * C.P * C.Q y x * (C.M y x * C.P) := by simp only [Matrix.mul_assoc]

/-- **The two-control test** (Lemma 17.8): if some row is good and `B/q` is idempotent,
`T` commutes with every block on the range of the probe. -/
theorem transport_commutes_blocks (w : X → ℂ) (y₀ : X) (hy₀ : w y₀ ≠ 0)
    (rowId : ∀ y, (∑ x, w x • C.M y x) * C.P = w y • (C.T * C.P))
    (hB : C.B * C.B = (Fintype.card X : ℂ) • C.B) (y x : X) :
    C.T * (C.M y x * C.P) = C.M y x * (C.T * C.P) := by
  have hBP := C.B_mul_P w y₀ hy₀ (rowId y₀) hB
  -- the defects `Z = M P (P - Q)`
  let Z : X × X → Matrix ι ι ℂ := fun p => C.M p.1 p.2 * C.P * (C.P - C.Q p.1 p.2)
  have hZZ : ∀ p : X × X, Z p * (Z p)ᴴ =
      C.M p.1 p.2 * C.P - C.M p.1 p.2 * C.T * C.M p.1 p.2 * C.Tᴴ * C.M p.1 p.2 * C.P := by
    intro p
    obtain ⟨y, x⟩ := p
    have hPQh : (C.P - C.Q y x)ᴴ = C.P - C.Q y x := by
      rw [Matrix.conjTranspose_sub, C.P_herm, C.Q_herm]
    have hPQ2 : (C.P - C.Q y x) * (C.P - C.Q y x) = C.P - C.Q y x := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, C.P_idem, C.P_Q, C.Q_P, C.Q_idem]
      abel
    have hMPP : C.M y x * C.P * C.P = C.M y x * C.P := by rw [Matrix.mul_assoc, C.P_idem]
    have hMPMP : C.M y x * C.P * (C.M y x * C.P) = C.M y x * C.P := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.P, ← C.M_P, Matrix.mul_assoc, C.P_idem,
        ← Matrix.mul_assoc, C.M_idem]
    simp only [Z]
    rw [Matrix.conjTranspose_mul, hPQh, C.MP_herm, C.term_P]
    calc C.M y x * C.P * (C.P - C.Q y x) * ((C.P - C.Q y x) * (C.M y x * C.P))
        = C.M y x * C.P * ((C.P - C.Q y x) * (C.P - C.Q y x)) * (C.M y x * C.P) := by
          simp only [Matrix.mul_assoc]
      _ = C.M y x * C.P * C.P * (C.M y x * C.P) - C.M y x * C.P * C.Q y x * (C.M y x * C.P) := by
          rw [hPQ2, Matrix.mul_sub, Matrix.sub_mul]
      _ = C.M y x * C.P - C.M y x * C.P * C.Q y x * (C.M y x * C.P) := by rw [hMPP, hMPMP]
  have hsumZ : ∑ p : X × X, Z p * (Z p)ᴴ = 0 := by
    simp only [hZZ]
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have e1 : ∑ y, ∑ x, C.M y x * C.P = (Fintype.card X : ℂ) • C.P := by
      simp only [← Finset.sum_mul, C.sum_M, Matrix.smul_mul, Matrix.one_mul]
    have e2 : ∑ y, ∑ x, C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * C.P = C.B * C.P := by
      unfold B
      simp only [Finset.sum_mul]
    rw [e1, e2, hBP, sub_self]
  have hZ0 : ∀ y x, C.M y x * C.P = C.Q y x * (C.M y x * C.P) := by
    intro y x
    have h := eq_zero_of_sum_mul_conjTranspose Z hsumZ (y, x)
    simp only [Z] at h
    have h1 : C.M y x * C.P = C.M y x * C.P * C.Q y x := by
      rw [Matrix.mul_sub, sub_eq_zero, Matrix.mul_assoc, C.P_idem] at h
      exact h
    have h2 := congrArg Matrix.conjTranspose h1
    rw [C.MP_herm, Matrix.conjTranspose_mul, C.Q_herm, C.MP_herm] at h2
    exact h2
  -- the differences `W = Q - M P` are projections summing to zero along a row
  let W : X → Matrix ι ι ℂ := fun x => C.Q y x - C.M y x * C.P
  have hWW : ∀ x, W x * (W x)ᴴ = W x := by
    intro x
    have h1 := hZ0 y x
    have h2 : C.M y x * C.P * C.Q y x = C.M y x * C.P := by
      have := congrArg Matrix.conjTranspose h1
      rw [C.MP_herm, Matrix.conjTranspose_mul, C.MP_herm, C.Q_herm] at this
      exact this.symm
    have hMPMP : C.M y x * C.P * (C.M y x * C.P) = C.M y x * C.P := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.P, ← C.M_P, Matrix.mul_assoc, C.P_idem,
        ← Matrix.mul_assoc, C.M_idem]
    simp only [W]
    rw [Matrix.conjTranspose_sub, C.Q_herm, C.MP_herm, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, C.Q_idem, ← h1, h2, hMPMP]
    abel
  have hsumW : ∑ x, W x * (W x)ᴴ = 0 := by
    simp only [hWW, W, Finset.sum_sub_distrib]
    have e1 : ∑ x, C.Q y x = C.P := by
      unfold Q
      simp only [← Finset.mul_sum, ← Finset.sum_mul, C.row_sum, Matrix.one_mul]
      rw [← Matrix.mul_assoc, C.coiso]
    rw [e1, ← Finset.sum_mul, C.row_sum, Matrix.one_mul, sub_self]
  have hQ : C.Q y x = C.M y x * C.P := by
    have h := eq_zero_of_sum_mul_conjTranspose W hsumW x
    exact sub_eq_zero.mp h
  have hiso : C.Tᴴ * (C.T * C.P) = C.P := by rw [← Matrix.mul_assoc, C.iso]
  have hTP : C.T * C.P = C.P * (C.T * C.P) := C.pres_t
  calc C.T * (C.M y x * C.P) = C.T * (C.M y x * (C.Tᴴ * (C.T * C.P))) := by rw [hiso]
    _ = C.T * (C.M y x * (C.Tᴴ * (C.P * (C.T * C.P)))) := by rw [← hTP]
    _ = C.Q y x * (C.T * C.P) := by unfold Q; simp only [Matrix.mul_assoc]
    _ = C.M y x * (C.P * (C.T * C.P)) := by rw [hQ, Matrix.mul_assoc]
    _ = C.M y x * (C.T * C.P) := by rw [← hTP]

end TwoControl

end SymPlGH.Evaluation.Ordinary
