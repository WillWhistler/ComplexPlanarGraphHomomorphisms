module

public import SymPlGH.Structure.Sheet.WordProbeTheorem
public import SymPlGH.Problem.SymmetricPositiveBinaryPayment

/-!
# A positive Ising product in the bit vectors, nonbipartite block: base `1/2`, insertable

A complement to Lemma 25.3 (a positive Ising product in the bit vectors) for a nonbipartite
block. For a lifted symmetric edge with a reduced ordinary presentation, the proof gives the
base `c = 1/2`: there are integers `k(x, y) ≥ 0`, with `k(x, y) = 0` exactly when `x` and `y`
carry the same bit vector, such that the positive matrix `Y` with the entries `2^{-k(x, y)}` is a
limit of binary gadget values of the symmetric matrix; `Y(x, y) = 1` exactly when the bit
vectors agree; and `Y` is insertable: it can be added to the edge in one exact field, the
problem with both tables reducing to the problem of the edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Structure
open SymPlGH.Assembly PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Bridge (qbarComplexEmbedding)

/-- **The matrix `2^{-k}` of a nonbipartite block is a limit of binary gadget values and
insertable.** For a lifted symmetric edge `P` with a reduced ordinary presentation `G` there is
`k : Fin q → Fin q → ℕ` with `k i j = 0` exactly when `i` and `j` carry the same bit vector,
such that the table `Y i j = 2^{-k i j}` lies in the binary graph closure of `P`, `Y i j = 1`
exactly when the bit vectors agree, and `Y` is paid in an exact field together with the edge:
a query over the original edge and `Y` reduces to the problem of `P`. -/
theorem exists_halfPowerProbe_insertable {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced) :
    ∃ k : Fin q → Fin q → ℕ, (∀ i j, k i j = 0 ↔ G.leftWord i = G.leftWord j) ∧
      (∀ i j, (2⁻¹ : ℚ) ^ k i j = 1 ↔ G.leftWord i = G.leftWord j) ∧
      (fun ij : Fin q × Fin q => (((2⁻¹ : ℚ) ^ k ij.1 ij.2 : ℚ) : ℂ)) ∈ P.binaryGraphClosure ∧
      ∃ (F : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] F.K)
        (b : ℕ) (M : Fin b → Matrix (Fin q) (Fin q) F.K)
        (B : Fin b → Fin 1 → Fin 1 → Prop) (original probe : Fin b),
        (∀ x, F.intoQbar (φ x) = P.field.intoQbar x) ∧
        M original = (Matrix.of P.interaction.table).map φ ∧ B original 0 0 ∧ B probe 0 0 ∧
        (∀ i j, M probe i j = (((2⁻¹ : ℚ) ^ k i j : ℚ) : F.K)) ∧
        Nonempty (DomainProductQuery F.planarHomBasis M (Fin.elim0 : Fin 0 → Fin q → F.K)
          (fun _ => 1) (symmetricFullDomain q) B NoUnaryPlacement publicInputBits.toFinEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)) := by
  have inhabited : 0 < q := lifted.1
  obtain ⟨k, zero, member⟩ := exists_wordProbe P G
    (edge_mem_binaryGraphClosure P) ordinary reduced inhabited _
    (leftFibre_card G lifted.2.2.2.1 ⟨0, inhabited⟩)
  have one (i j : Fin q) : (2⁻¹ : ℚ) ^ k i j = 1 ↔ G.leftWord i = G.leftWord j := by
    rw [← zero i j]
    constructor
    · intro h
      by_contra hk
      have e := (pow_eq_one_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 2⁻¹) hk).mp h
      norm_num at e
    · intro h
      rw [h, pow_zero]
  obtain ⟨F, φ, b, M, B, original, probe, compat, old, placedOld, placedProbe, read, paid⟩ :=
    exists_paidPositiveRationalBinary P (fun i j => (2⁻¹ : ℚ) ^ k i j)
      (fun i j => by positivity) member
  exact ⟨k, zero, one, member, F, φ, b, M, B, original, probe, compat, old, placedOld,
    placedProbe, read, paid⟩

end SymPlGH.Paper
