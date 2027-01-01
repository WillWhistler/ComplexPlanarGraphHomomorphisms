module

public import SymPlGH.Problem.Binary.BinaryAffineSemanticSupport
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentityParity
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Analysis.Complex.Basic

/-!
# Linear Boolean supports and affine-table norms

An affine support containing the zero word is closed under XOR, and
closure conversely supplies a finite family of homogeneous Boolean
rows. These characterizations and the equal-norm property apply to the
coefficient-row form of the affine class.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement SymPlGH.Core

private theorem binaryWordBits_zero {n : ℕ} :
    binaryWordBits (fun _ : Fin n => 0) = 0 := by
  funext i
  simp [binaryWordBits]

/-- The bits of an XOR of two words are the sum of their bits. -/
theorem binaryWordBits_xor {n : ℕ} (x y : Fin n → Fin 2) :
    binaryWordBits (binaryXor x y) = binaryWordBits x + binaryWordBits y := by
  have bit : ∀ a b : Fin 2,
      (if a + b = 1 then 1 else 0 : ZMod 2) =
        (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) := by decide
  funext i
  exact bit (x i) (y i)

private theorem binaryWordBits_injective {n : ℕ} :
    Function.Injective (binaryWordBits (n := n)) := by
  have bit : ∀ a b : Fin 2,
      (if a = 1 then 1 else 0 : ZMod 2) = (if b = 1 then 1 else 0) → a = b := by decide
  intro x y same
  funext i
  exact bit (x i) (y i) (congrFun same i)

/-- An affine Boolean support with nonzero vacuum is XOR-closed. -/
theorem IsBinaryAffineSupport.xor_nonzero_of_vacuum
    {K : Type} [Field K] (f : Statement.Signature K 2) (h : IsBinaryAffineSupport f)
    (vacuum : f.table (fun _ => 0) ≠ 0) (x y : Fin f.arity → Fin 2)
    (hx : f.table x ≠ 0) (hy : f.table y ≠ 0) : f.table (binaryXor x y) ≠ 0 := by
  obtain ⟨rows, exactRows⟩ := h
  apply (exactRows _).mpr
  intro row member
  have hzero := (exactRows _).mp vacuum row member
  have hxrow := (exactRows x).mp hx row member
  have hyrow := (exactRows y).mp hy row member
  simp only [binaryAffineRowEval_eq_coefficientLinear, binaryWordBits_zero, map_zero] at hzero
  simp only [binaryAffineRowEval_eq_coefficientLinear, binaryWordBits_xor, map_add]
  rw [← binaryAffineRowEval_eq_coefficientLinear, ← binaryAffineRowEval_eq_coefficientLinear,
    hxrow, hyrow, ← hzero, zero_add]

private theorem binaryAffineRowEval_of_linearMap {n : ℕ}
    (linear : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : Fin n → Fin 2) :
    binaryAffineRowEval (fun i => linear (Pi.basisFun (ZMod 2) (Fin n) i)) x =
      linear (binaryWordBits x) := by
  have expansion := congrArg linear ((Pi.basisFun (ZMod 2) (Fin n)).sum_repr (binaryWordBits x))
  rw [binaryAffineRowEval_eq_coefficientLinear]
  simpa only [Pi.basisFun_repr, map_sum, map_smul, smul_eq_mul, affineCoefficientLinear,
    LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using expansion

/-- A Boolean support with nonzero vacuum and closed under XOR has an
exact affine-row representation. -/
theorem IsBinaryAffineSupport.of_vacuum_xor
    {K : Type} [Field K] (f : Statement.Signature K 2) (vacuum : f.table (fun _ => 0) ≠ 0)
    (closed : ∀ x y, f.table x ≠ 0 → f.table y ≠ 0 → f.table (binaryXor x y) ≠ 0) :
    IsBinaryAffineSupport f := by
  classical
  let zeroMember : ∃ x, f.table x ≠ 0 ∧ binaryWordBits x = 0 :=
    ⟨fun _ => 0, vacuum, binaryWordBits_zero⟩
  let support : Submodule (ZMod 2) (Fin f.arity → ZMod 2) := {
    carrier := {v | ∃ x, f.table x ≠ 0 ∧ binaryWordBits x = v}
    zero_mem' := zeroMember
    add_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      change ∃ z, f.table z ≠ 0 ∧ binaryWordBits z = binaryWordBits x + binaryWordBits y
      exact ⟨binaryXor x y, closed x y hx hy, binaryWordBits_xor x y⟩
    smul_mem' := by
      intro a v hv
      change ∃ x, f.table x ≠ 0 ∧ binaryWordBits x = a • v
      have cases : a = 0 ∨ a = 1 := by
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases cases with rfl | rfl
      · rw [zero_smul]
        exact zeroMember
      · rw [one_smul]
        exact hv }
  let rows := (Finset.univ.filter fun row : Fin f.arity → ZMod 2 =>
    ∀ x, f.table x ≠ 0 → binaryAffineRowEval row x = 0).toList
  refine ⟨rows.map (fun row => (row, 0)), fun x => ⟨?_, ?_⟩⟩
  · intro hx row member
    obtain ⟨coeff, hcoeff, rfl⟩ := List.mem_map.mp member
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hcoeff)).2 x hx
  · intro equations
    by_contra hx
    have outside : binaryWordBits x ∉ support := by
      rintro ⟨y, hy, equal⟩
      have same := binaryWordBits_injective equal
      exact hy (same.symm ▸ hx)
    obtain ⟨linear, separates, vanishes⟩ := Submodule.exists_le_ker_of_notMem outside
    let coeff : Fin f.arity → ZMod 2 := fun i =>
      linear (Pi.basisFun (ZMod 2) (Fin f.arity) i)
    have hcoeff : coeff ∈ rows := by
      apply Finset.mem_toList.mpr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, fun y hy => ?_⟩
      rw [show binaryAffineRowEval coeff y = linear (binaryWordBits y) from
        binaryAffineRowEval_of_linearMap linear y]
      exact LinearMap.mem_ker.mp (vanishes ⟨y, hy, rfl⟩)
    have evaluated := equations (coeff, 0) (List.mem_map.mpr ⟨coeff, hcoeff, rfl⟩)
    exact separates ((binaryAffineRowEval_of_linearMap linear x).symm.trans evaluated)

/-- An indicator with affine support has affine phase zero. -/
theorem IsBinaryAffineSupport.isCFGWBinaryAffine_of_zero_one
    {K : Type} [Field K] (ι : K) (f : Statement.Signature K 2) (h : IsBinaryAffineSupport f)
    (indicator : ∀ x, f.table x = 0 ∨ f.table x = 1) : IsCFGWBinaryAffine ι f := by
  obtain ⟨rows, exactRows⟩ := h
  refine ⟨1, rows, [], fun x => ?_⟩
  by_cases hs : BinaryAffineSupport rows x
  · have hn := (exactRows x).mpr hs
    rcases indicator x with zero | one
    · exact (hn zero).elim
    · simp [hs, one, fourthPhase, affineCoefficientRawExponent]
  · have hz : f.table x = 0 := by
      by_contra hn
      exact hs ((exactRows x).mp hn)
    simp [hs, hz]

/-- All nonzero entries of a complex affine signature have the same
norm, since every term of its phase is a power of `Complex.I`. -/
theorem IsCFGWBinaryAffine.complex_nonzero_norm_eq
    (f : Statement.Signature ℂ 2) (h : IsCFGWBinaryAffine Complex.I f)
    (x y : Fin f.arity → Fin 2) (hx : f.table x ≠ 0) (hy : f.table y ≠ 0) :
    ‖f.table x‖ = ‖f.table y‖ := by
  obtain ⟨scalar, rows, terms, table⟩ := h
  have normOf (z : Fin f.arity → Fin 2) (nonzero : f.table z ≠ 0) :
      ‖f.table z‖ = ‖scalar‖ := by
    rw [table]
    split_ifs with supported
    · simp [fourthPhase, norm_pow, Complex.norm_I]
    · exact (nonzero (by simp [table, supported])).elim
  exact (normOf x hx).trans (normOf y hy).symm

end SymPlGH.GHStatement
