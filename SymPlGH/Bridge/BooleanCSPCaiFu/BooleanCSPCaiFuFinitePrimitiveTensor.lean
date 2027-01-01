module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSignedAffinePermutation

/-!
# Parity of finite tensors of Cai–Fu primitive factors

An ordered tensor tree records nonzero generalized-equality factors.
Parity of the full Hadamard transform descends to every leaf. The
signed affine witnesses for the leaves then combine by tensor and
give a Definition 2.9 polynomial witness for the full table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem.CSP
open SymPlGH.Problem.Matching
open SymPlGH.Core.CaiFu
open SymPlGH.Algorithm.Pfaffian
open scoped Classical BigOperators

variable {K : Type} [Field K]

/-- A finite ordered tensor expression with a nonzero antipodal
two-point factor at each leaf. The zero entries of a leaf are allowed;
only the whole leaf table must be nonzero somewhere. -/
inductive CaiFuFinitePrimitiveTensor (K : Type) [Field K] : ℕ → Type where
  | leaf {n : ℕ}
      (table : (Fin n → Fin 2) → K)
      (alpha beta : Fin n → Fin 2)
      (anchor : Fin n)
      (antipodal : ∀ port, alpha port ≠ beta port)
      (support : ∀ bits, table bits ≠ 0 →
        bits = alpha ∨ bits = beta)
      (nonzero : ∃ bits, table bits ≠ 0) :
      CaiFuFinitePrimitiveTensor K n
  | tensor {n m : ℕ}
      (left : CaiFuFinitePrimitiveTensor K n)
      (right : CaiFuFinitePrimitiveTensor K m) :
      CaiFuFinitePrimitiveTensor K (n + m)

/-- The table denoted by an ordered primitive tensor tree. -/
def CaiFuFinitePrimitiveTensor.table {n : ℕ}
    (tree : CaiFuFinitePrimitiveTensor K n) :
    (Fin n → Fin 2) → K :=
  match tree with
  | .leaf table .. => table
  | .tensor left right =>
      caiFuTableTensor left.table right.table

/-- Nonzero primitive leaves give a nonzero table at every tensor
node. -/
theorem CaiFuFinitePrimitiveTensor.nonzero {n : ℕ}
    (tree : CaiFuFinitePrimitiveTensor K n) :
    ∃ bits, tree.table bits ≠ 0 := by
  induction tree with
  | leaf table _ _ _ _ _ hnonzero =>
      exact hnonzero
  | tensor left right ihLeft ihRight =>
      obtain ⟨leftBits, hleft⟩ := ihLeft
      obtain ⟨rightBits, hright⟩ := ihRight
      refine ⟨Fin.addCases leftBits rightBits, ?_⟩
      simpa [CaiFuFinitePrimitiveTensor.table,
        caiFuTableTensor] using mul_ne_zero hleft hright

/-- A scalar multiplies the value of a signed affine table without
changing its support equations or selected sign ports. -/
noncomputable def CaiFuSignedAffineData.scale
    {n : ℕ} {table : (Fin n → Fin 2) → K}
    (data : CaiFuSignedAffineData table) (scalar : K) :
    CaiFuSignedAffineData (fun bits => scalar * table bits) where
  supportRows := data.supportRows
  supportWidth := data.supportWidth
  scalar := scalar * data.scalar
  selected := data.selected
  exact := by
    intro bits
    rw [data.exact bits]
    by_cases hsupport : ∀ row ∈ data.supportRows,
        BoolParityRow.Satisfied row
          (List.ofFn fun port => decide (bits port = 1))
    · simp only [ite_eq_left hsupport]
      ring
    · simp only [ite_eq_right hsupport, mul_zero]

/-- The exact representation needed to connect a semantic primitive
partition to the finite ordered tensor theorem. The permutation sends
the tensor's ordered ports to the table's physical ports. -/
structure CaiFuPrimitiveTensorRealization
    (P : Presentation 2) {n : ℕ}
    (table : (Fin n → Fin 2) → P.K) where
  tree : CaiFuFinitePrimitiveTensor P.K n
  scalar : P.K
  scalar_ne_zero : scalar ≠ 0
  permutation : Fin n ≃ Fin n
  exact : ∀ bits, table bits =
    caiFuSignedPermuteTable permutation
      (fun orderedBits => scalar * tree.table orderedBits)
        bits

end SymPlGH.Bridge
