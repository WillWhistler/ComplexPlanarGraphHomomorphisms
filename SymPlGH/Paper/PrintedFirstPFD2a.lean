module

public import SymPlGH.Paper.Section25MatchedIndicators
public import SymPlGH.Paper.Section25PositiveTableSymmetric
public import SymPlGH.Paper.Section25EveryCell
public import SymPlGH.Paper.Classification.ReductionsPrintedThickening
public import SymPlGH.Paper.Classification.ReductionComposition

/-!
# Printed statements of Section 25, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_25_3_printed`: Lemma 25.3 (a positive binary that sees every bit).
* `lemma_25_4_printed`: Lemma 25.4 (the matched pairs).
* `theorem_25_5_printed`: Theorem 25.5 (the cell at zero reduces to the block).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstPFD2

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH
open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.Structure SymPlGH.Assembly
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Paper.MatchedBitVectors
open scoped Classical

/-! ### Lemma 25.3 -/

/-- **Lemma 25.3 (a positive Ising product in the bit vectors)**, as printed. Let `B̂` be a matrix
without magnitudes (`Lifted`) with a factorisation with the sign law (`GridPresentation`) in
which no coupling is `±i` (`Reduced`).
(a) There are `b_*` and integers `k(x, y) ≥ 0` such that the positive matrix `Y = 2^{-k}` between
the left and the right colours is `1` exactly at the pairs with `s'(y) = s(x) + b_*`; `Y` is a
limit of binary gadget values between the two sides (it lies in the polynomial closure of the
actual binary cone), and it is insertable for the bipartite problem of `B̂`.
(b) For a nonbipartite block (an ordinary factorisation of a symmetric `B̂`) there are
integers `k(x, y) = k(y, x) ≥ 0` such that the positive symmetric matrix `Y° = 2^{-k}` is `1`
exactly at the pairs of equal bit vectors; `Y°` is a limit of binary gadget values of the
symmetric matrix, and it is insertable for `Pl-GH(B̂)`. -/
theorem lemma_25_3_printed :
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (G : GridPresentation (EdgeProblem.entry (.sorted F B))),
      (EdgeProblem.sorted F B).Lifted → G.Reduced →
      ∃ (b : G.Axis → Bool) (k : Fin l → Fin r → ℕ),
        (∀ x y, (2⁻¹ : ℚ) ^ k x y = 1 ↔ IsMatched G b x y) ∧
        (fun p : crossDomains l r 0 × crossDomains l r 1 => (((2⁻¹ : ℚ) ^ k ((leftDomainEquiv l r).symm p.1)
            ((rightDomainEquiv l r).symm p.2) : ℚ) : Qbar)) ∈
          polynomialClosure ((trivialTwinData F B).actualBinaryCone 0 1) ∧
        ∃ (a : ℕ) (roster : Fin a → (trivialTwinData F B).ActualCrossUnitBinary 0 1)
          (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K)
          (result : Matrix (Fin (l+r)) (Fin (l+r)) E.K),
          (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
          (∀ (x : crossDomains l r 0) (y : crossDomains l r 1), E.intoQbar (result x.val y.val) =
            (((2⁻¹ : ℚ) ^ k ((leftDomainEquiv l r).symm x) ((rightDomainEquiv l r).symm y) : ℚ) :
              Qbar)) ∧
          Nonempty (DomainProductQuery E.planarHomBasis
            (appendOne (appendFamily (fun _ : Fin 1 => Matrix.of
                (fun x y => embed ((trivialTwinData F B).nativeTable x y)))
              (fun i => Matrix.of (fun x y =>
                embed ((trivialTwinData F B).actualBinaryValue (roster i).val x y)))) result)
            (fun i : Fin 0 => i.elim0) (fun _ => 1) (crossDomains l r)
            (appendOne (appendFamily sidePolicies (fun (_ : Fin a) x y => x = 0 ∧ y = 1))
              (fun x y => x = 0 ∧ y = 1)) emptyPolicies
            SymPlGH.GHStatement.publicInputBits.toFinEncoding
            (numberFieldEncoding F.planarHomBasis).toFinEncoding
            (value (trivialTwinData F B).originalPresentation.symmetricBlockPresentation))) ∧
    (∀ {q : ℕ} (P : Presentation q) (G : GridPresentation (EdgeProblem.entry (.ordinary P))),
      (EdgeProblem.ordinary P).Lifted → G.IsOrdinary → G.Reduced →
      ∃ k : Fin q → Fin q → ℕ, (∀ i j, k i j = k j i) ∧
        (∀ i j, k i j = 0 ↔ G.leftWord i = G.leftWord j) ∧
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
            (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P))) :=
  ⟨fun F B G lifted reduced => lemma25_3_bipartite F B G lifted reduced,
    fun P G lifted ordinary reduced =>
      SymPlGH.Paper.PositiveTableSymmetric.lemma25_3b P G lifted ordinary reduced⟩

/-! ### Lemma 25.4 -/

/-- **Lemma 25.4 (the indicator of matched bit vectors)**, as printed. Let `B̂` be as in Lemma 25.3, with `Y = 2^{-k}`
and `b_*` as in its clause (a). The indicator `[s'(y) = s(x) + b_*]` of the matched pairs, between
the left and the right colours, is insertable for the bipartite problem of `B̂`. For a
nonbipartite block the indicator `[s(y) = s(x)]` of the pairs of equal bit vectors is insertable
for `Pl-GH(B̂)`. -/
theorem lemma_25_4_printed :
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (G : GridPresentation (EdgeProblem.entry (.sorted F B))),
      (EdgeProblem.sorted F B).Lifted →
      ∀ (b : G.Axis → Bool) (k : Fin l → Fin r → ℕ), (∀ x y, k x y = 0 ↔ IsMatched G b x y) →
      (fun p : crossDomains l r 0 × crossDomains l r 1 => (((2⁻¹ : ℚ) ^ k ((leftDomainEquiv l r).symm p.1)
          ((rightDomainEquiv l r).symm p.2) : ℚ) : Qbar)) ∈
        polynomialClosure ((trivialTwinData F B).actualBinaryCone 0 1) →
      ∃ (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K) (c : ℕ)
        (M : Fin c → Matrix (Fin (l + r)) (Fin (l + r)) E.K) (P : Fin c → Fin 2 → Fin 2 → Prop)
        (edge mask : Fin c),
        (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
        M edge = Matrix.of (fun x y => embed ((trivialTwinData F B).nativeTable x y)) ∧
        P edge 0 1 ∧ P mask 0 1 ∧
        (∀ x y, E.intoQbar (M mask (Fin.castAdd r x) (Fin.natAdd l y)) =
          if IsMatched G b x y then 1 else 0) ∧
        Nonempty (DomainProductQuery E.planarHomBasis M (fun i : Fin 0 => i.elim0) (fun _ => 1)
          (crossDomains l r) P emptyPolicies
          SymPlGH.GHStatement.publicInputBits.toFinEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding
          (value (trivialTwinData F B).originalPresentation.symmetricBlockPresentation))) ∧
    (∀ {q : ℕ} (P : Presentation q) (G : GridPresentation (EdgeProblem.entry (.ordinary P))),
      (EdgeProblem.ordinary P).Lifted → G.IsOrdinary → G.Reduced →
      ∃ (F : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] F.K)
        (c : ℕ) (M : Fin c → Matrix (Fin q) (Fin q) F.K)
        (Bp : Fin c → Fin 1 → Fin 1 → Prop) (original mask : Fin c),
        (∀ x, F.intoQbar (φ x) = P.field.intoQbar x) ∧
        M original = (Matrix.of P.interaction.table).map φ ∧ Bp original 0 0 ∧ Bp mask 0 0 ∧
        (∀ i j, M mask i j = if G.leftWord i = G.leftWord j then 1 else 0) ∧
        Nonempty (DomainProductQuery F.planarHomBasis M (Fin.elim0 : Fin 0 → Fin q → F.K)
          (fun _ => 1) (symmetricFullDomain q) Bp NoUnaryPlacement publicInputBits.toFinEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P))) :=
  ⟨fun F B G lifted b k hk member =>
      SymPlGH.Paper.MatchedIndicators.matched_indicator_insertable F B G lifted b k hk member,
    fun P G lifted ordinary reduced =>
      SymPlGH.Paper.MatchedIndicators.equal_indicator_insertable P G lifted ordinary reduced⟩

/-! ### Theorem 25.5 -/

open SymPlGH.Paper.EveryCell in
/-- **Theorem 25.5 (the cell at zero reduces to the block)**, as printed, for every cell. Let `B̂`
be as in Lemma 25.3.
* For every cell `(s, s')` of `B̂` (rows of bit vector `s`, columns of bit vector `s'`), the
  bipartite problem of the cell reduces to the bipartite problem of `B̂`; so it is in FP if that
  of `B̂` is, and that of `B̂` is `#P`-hard if that of the cell is.
* For a nonbipartite block and every cell `(s, s)`, `Pl-GH` of the cell reduces to `Pl-GH(B̂)`;
  so it is in FP if `Pl-GH(B̂)` is, and `Pl-GH(B̂)` is `#P`-hard if `Pl-GH` of the cell is.
* For a nonbipartite block and every cell `(s, s')`, the bipartite problem of the cell reduces
  to `Pl-GH(B̂)`; so it is in FP if `Pl-GH(B̂)` is, and `Pl-GH(B̂)` is `#P`-hard if the bipartite
  problem of the cell is.
The cell at zero is the cell `(0, 0)`. -/
theorem theorem_25_5_printed :
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (G : GridPresentation (EdgeProblem.entry (.sorted F B))),
      (EdgeProblem.sorted F B).Lifted → G.Reduced →
      ∀ (s s' : G.Axis → Bool) {m n : ℕ} (rows : Fin m ≃ {x // G.leftWord x = s})
        (cols : Fin n ≃ {y // G.rightWord y = s'}),
      Classification.Reduces
          (unmarkedPresentation F fun i j => B (rows i).val (cols j).val).symmetricBlockPresentation
          (unmarkedPresentation F B).symmetricBlockPresentation ∧
        (HasPolynomialTimeAlgorithm (unmarkedPresentation F B).symmetricBlockPresentation →
          HasPolynomialTimeAlgorithm
            (unmarkedPresentation F fun i j => B (rows i).val (cols j).val).symmetricBlockPresentation) ∧
        (IsTuringHard
            (unmarkedPresentation F fun i j => B (rows i).val (cols j).val).symmetricBlockPresentation →
          IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation)) ∧
    (∀ {q : ℕ} (P : Presentation q) (G : GridPresentation (EdgeProblem.entry (.ordinary P))),
      (EdgeProblem.ordinary P).Lifted → G.IsOrdinary → G.Reduced →
      ∀ (s : G.Axis → Bool) {m : ℕ} (rows : Fin m ≃ {x // G.leftWord x = s}),
      Classification.Reduces (cellPresentation P G.leftWord s rows) P ∧
        (HasPolynomialTimeAlgorithm P →
          HasPolynomialTimeAlgorithm (cellPresentation P G.leftWord s rows)) ∧
        (IsTuringHard (cellPresentation P G.leftWord s rows) → IsTuringHard P)) ∧
    (∀ {q : ℕ} (P : Presentation q) (G : GridPresentation (EdgeProblem.entry (.ordinary P))),
      (EdgeProblem.ordinary P).Lifted → G.Reduced →
      ∀ (s s' : G.Axis → Bool) {m n : ℕ} (rows : Fin m ≃ {x // G.leftWord x = s})
        (cols : Fin n ≃ {y // G.rightWord y = s'}),
      Classification.Reduces
          (unmarkedPresentation P.field fun i j =>
            P.interaction.table (rows i).val (cols j).val).symmetricBlockPresentation P ∧
        (HasPolynomialTimeAlgorithm P →
          HasPolynomialTimeAlgorithm
            (unmarkedPresentation P.field fun i j =>
              P.interaction.table (rows i).val (cols j).val).symmetricBlockPresentation) ∧
        (IsTuringHard
            (unmarkedPresentation P.field fun i j =>
              P.interaction.table (rows i).val (cols j).val).symmetricBlockPresentation →
          IsTuringHard P)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l r F B G lifted reduced s s' m n rows cols
    exact theorem25_5_cell_bipartite F B G lifted reduced s s' rows cols
  · intro q P G lifted ordinary reduced s m rows
    exact theorem25_5_cell_ordinary P G lifted ordinary reduced s rows
  · intro q P G lifted reduced s s' m n rows cols
    have cell := (theorem25_5_cell_bipartite (l := q) (r := q) P.field P.interaction.table G
      lifted reduced s s' rows cols).1
    have h := Classification.Reduces.trans cell (Classification.twoSided_reduces P).2.1
    exact ⟨h, h.hasPolynomialTimeAlgorithm, h.isTuringHard⟩

end SymPlGH.Paper.PrintedFirstPFD2
