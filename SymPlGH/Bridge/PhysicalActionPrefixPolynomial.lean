module

public import SymPlGH.Bridge.PhysicalActionPrefixBitSize
public import SymPlGH.Bridge.CanonicalActionMatrixWordCostPolynomial
public import SymPlGH.Bridge.PhysicalPositiveWordFeatureRowProgram

/-!
# Polynomial bound for the arbitrary-row physical action fold

The finite action-table palette is printed by a standard TM2 from
unary degree. Its matrix-word entry coefficient is uniformly
polynomial in that source degree. The exact arbitrary-prefix formula
then yields a single polynomial bound for every intermediate state
of the threaded fold, including malformed initial row lengths.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A polynomial whose argument pays simultaneously for unary
degree, arbitrary raw initial row, and consumed word length. -/
noncomputable def physicalActionStatePolynomial
    {d : ℕ} (P : Presentation d)
    (featureExponent costConstant costExponent : ℕ) :
    Polynomial ℕ :=
  let q := Polynomial.X + 1
  let zeroBits := P.bitEncoding.size (0 : P.K)
  let matrixBits := Polynomial.C costConstant *
    q ^ (costExponent + 1)
  let vectorBits := Polynomial.C (zeroBits + 1) * q
  let entryBits :=
    2 * (Polynomial.C P.dimension *
      (3 * Polynomial.C zeroBits +
        9 * (1 + q ^ featureExponent *
          (Polynomial.C P.variableProductCost *
            (matrixBits + vectorBits + 3) + 1)) + 4) + 1)
  let stateBits :=
    2 * (2 * q) + 1 +
      2 * (q ^ featureExponent * (entryBits + 1) + 1)
  q + stateBits

/-- The explicit nonempty-prefix state budget is below the displayed
polynomial once the public word pays for all three changing inputs. -/
theorem physicalActionPrefixStateBitBound_le_polynomial
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (generators : A → Matrix X X P.K)
    (costConstant costExponent : ℕ)
    (n : ℕ) (raw : List P.K) (prefixLength N : ℕ)
    (hcost :
      P.matrixWordEntryBitCost
        (fun a : A =>
          (canonicalPrintedActionTable P generators n).entries a) ≤
        costConstant *
          (unaryNatBitEncoding.size n + 1) ^ costExponent)
    (hdegree : n + 1 ≤ N + 1)
    (hunary : unaryNatBitEncoding.size n + 1 ≤ N + 1)
    (hraw : (listBitEncoding P.bitEncoding).size raw ≤ N)
    (hprefix : prefixLength ≤ N) :
    physicalActionPrefixStateBitBound P generators n raw
      prefixLength ≤
      (physicalActionStatePolynomial P
        (Fintype.card (X × X))
        costConstant costExponent).eval N := by
  let Q := N + 1
  have hQ : 1 ≤ Q := by dsimp [Q]; omega
  have hmatrix :
      P.matrixWordEntryBitCost
        (fun a : A =>
          (canonicalPrintedActionTable P generators n).entries a) *
        (prefixLength + 1) ≤
        costConstant * Q ^ (costExponent + 1) := by
    have hcost' := hcost.trans
      (Nat.mul_le_mul_left costConstant
        (Nat.pow_le_pow_left hunary costExponent))
    have hlen : prefixLength + 1 ≤ Q := by
      dsimp [Q]
      omega
    calc
      _ ≤ (costConstant * Q ^ costExponent) * Q :=
        Nat.mul_le_mul hcost' hlen
      _ = costConstant * Q ^ (costExponent + 1) := by
        rw [pow_succ]
        ring
  have hvector :
      P.bitEncoding.size (0 : P.K) +
        (listBitEncoding P.bitEncoding).size raw ≤
        (P.bitEncoding.size (0 : P.K) + 1) * Q := by
    have hzero : P.bitEncoding.size (0 : P.K) ≤
        P.bitEncoding.size (0 : P.K) * Q := by
      simpa only [mul_one] using
        Nat.mul_le_mul_left
          (P.bitEncoding.size (0 : P.K)) hQ
    have hrawQ : (listBitEncoding P.bitEncoding).size raw ≤
        Q := by omega
    calc
      _ ≤ P.bitEncoding.size (0 : P.K) * Q + Q :=
        Nat.add_le_add hzero hrawQ
      _ = (P.bitEncoding.size (0 : P.K) + 1) * Q :=
        by ring
  have hgrid : (n + 1) ^ Fintype.card (X × X) ≤
      Q ^ Fintype.card (X × X) :=
    Nat.pow_le_pow_left hdegree _
  have hcard : Fintype.card
      (BoundedMonomialExponent (X × X) n) ≤
      Q ^ Fintype.card (X × X) :=
    (boundedFeature_card_le_grid n).trans hgrid
  unfold physicalActionPrefixStateBitBound
    physicalActionPrefixEntryBitBound
    physicalActionStatePolynomial
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  apply le_trans (b :=
    2 * (2 * Q) + 1 +
      2 * (Q ^ Fintype.card (X × X) *
        (2 * (P.dimension *
          (3 * P.bitEncoding.size 0 +
            9 * (1 + Q ^ Fintype.card (X × X) *
              (P.variableProductCost *
                (costConstant * Q ^ (costExponent + 1) +
                  (P.bitEncoding.size 0 + 1) * Q + 3) + 1)) +
            4) + 1) + 1) + 1))
  · gcongr
  · dsimp only [Q]
    omega

/-- One uniform monomial controls every prefix of every public
physical action-fold input. The field presentation, finite generator
palette, and label encoding are fixed; degree and row data are paid
for by the complete framed input word. -/
theorem physicalPositiveWordActionStep_prefixBound
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K) :
    ∃ constant exponent : ℕ,
      IntermediateStateSizeBound
        (prodBitEncoding unaryNatBitEncoding
          (listBitEncoding P.bitEncoding)) aEncoding
        (physicalPositiveWordActionStepProgram P
          aEncoding generators).run
        (monomialMajorant constant exponent) := by
  classical
  obtain ⟨costConstant, costExponent, hcost⟩ :=
    canonicalActionMatrixWordCost_polynomial
      P aEncoding generators
  let polynomial := physicalActionStatePolynomial P
    (Fintype.card (X × X)) costConstant costExponent
  obtain ⟨constant, exponent, hpolynomial⟩ :=
    polynomial_eval_le_monomial polynomial
  refine ⟨constant, exponent, ?_⟩
  intro initial entries consumed remaining hsplit
  let S := prodBitEncoding unaryNatBitEncoding
    (listBitEncoding P.bitEncoding)
  let N := (inputEncoding S aEncoding).size
    (initial, entries)
  have hunary : unaryNatBitEncoding.size initial.1 ≤ N := by
    dsimp [N, S, inputEncoding]
    simp only [prodBitEncoding_size]
    omega
  have hraw : (listBitEncoding P.bitEncoding).size
      initial.2 ≤ N := by
    dsimp [N, S, inputEncoding]
    simp only [prodBitEncoding_size]
    omega
  have hinput : S.size initial ≤ N := by
    dsimp [N, inputEncoding]
    simp only [prodBitEncoding_size]
    omega
  have hentries : (listBitEncoding aEncoding).size entries ≤ N := by
    dsimp [N, inputEncoding]
    simp only [prodBitEncoding_size]
    omega
  have hprefix : consumed.length ≤ N := by
    have hlength : consumed.length ≤ entries.length := by
      rw [hsplit]
      simp
    have hword := length_le_listBitEncodingSize
      aEncoding entries
    omega
  have hdegree : initial.1 + 1 ≤ N + 1 := by
    have h := value_le_unaryNatBitEncoding_size initial.1
    omega
  have hpolyBase : N + 1 ≤ polynomial.eval N := by
    dsimp [polynomial, physicalActionStatePolynomial]
    simp only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    omega
  have hpolyFinal : polynomial.eval N ≤
      (monomialMajorant constant exponent).eval N := by
    simpa only [monomialMajorant_eval] using hpolynomial N
  cases consumed with
  | nil =>
      simp only [stateAfter, List.foldl_nil]
      change S.size initial ≤
        (monomialMajorant constant exponent).eval N
      exact hinput.trans
        ((Nat.le_succ N).trans
          (hpolyBase.trans hpolyFinal))
  | cons a rest =>
      simp only [stateAfter]
      change S.size ((a :: rest).foldl
        (fun state letter =>
          (physicalPositiveWordActionStepProgram P
            aEncoding generators).run (state, letter)) initial) ≤
        (monomialMajorant constant exponent).eval N
      have hstate := physicalActionFoldl_arbitrary_state_size_le
        P aEncoding generators initial.1 initial.2 a rest
      dsimp only at hstate
      have hbudget :=
        physicalActionPrefixStateBitBound_le_polynomial
          P generators costConstant costExponent
          initial.1 initial.2 (a :: rest).length N
          (hcost initial.1) hdegree (by omega) hraw hprefix
      exact hstate.trans (hbudget.trans hpolyFinal)

end SymPlGH.Bridge
