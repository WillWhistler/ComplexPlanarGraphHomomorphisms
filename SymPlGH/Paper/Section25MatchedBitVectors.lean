module

public import SymPlGH.Paper.FiniteQueryReductions
public import SymPlGH.Paper.WordProbeHalfInsertable
public import SymPlGH.Paper.AbsorbLemma
public import SymPlGH.Structure.Sheet.CrossMask
public import SymPlGH.Problem.SheetProbeClosure

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 25: a positive binary that sees every bit, the matched cells, the cell at zero

Throughout, `B̂` is a matrix without magnitudes (`EdgeProblem.Lifted`) with a factorisation
with the sign law (`GridPresentation`); for a bipartite block the factorisation is any one,
for a nonbipartite block it is ordinary (`GridPresentation.IsOrdinary`). No coupling is `±i`
(`GridPresentation.Reduced`).

* No coupling `±i`, with the profile law at the bit vector `0` kept:
  `exists_reduced_keepingProfileLaw`, `exists_reduced_keepingProfileLaw_ordinary`.
* Lemma 25.3, for the bipartite problem (every factorisation): `lemma25_3_bipartite`. There
  are `b_*` and integers `k ≥ 0` vanishing exactly at the matched pairs `s'(y) = s(x) + b_*`,
  the positive matrix `Y = 2^{-k}` is a limit of binary gadget values between the two sides,
  and `Y` is insertable for the bipartite problem of `B̂`.
* Lemma 25.3, for `Pl-GH` (a nonbipartite block): `lemma25_3_nonbipartite`, with `b_* = 0`,
  `Y` a limit of binary gadget values of the symmetric matrix, insertable for `Pl-GH(B̂)`.
* Lemma 25.4: `lemma25_4_bipartite` (at the `b_*` of Lemma 25.3 for the bipartite problem) and
  `lemma25_4_nonbipartite` (at `b_* = 0`, for `Pl-GH`).
* Theorem 25.5: `theorem25_5_bipartite`, `theorem25_5_nonbipartite`, `theorem25_5_symmetric`.
-/

noncomputable section

namespace SymPlGH.Paper.MatchedBitVectors

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH
open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.Structure SymPlGH.Assembly
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

/-! ### No coupling `±i`, the profile law at the bit vector `0` kept -/

/-- **No coupling `±i`, profile law kept**, bipartite blocks: a factorisation with the sign law gives one in which no
coupling is `±i`; the profile law of the moments at the bit vector `0` is kept on each side. -/
theorem exists_reduced_keepingProfileLaw {l r : ℕ} {A : Fin l → Fin r → ℂ} (P : GridPresentation A) :
    ∃ Q : GridPresentation A, Q.Reduced ∧
      (ProfileLawAtZero P.leftCore P.leftWord P.leftPhase →
        ProfileLawAtZero Q.leftCore Q.leftWord Q.leftPhase) ∧
      (ProfileLawAtZero P.rightCore P.rightWord P.rightPhase →
        ProfileLawAtZero Q.rightCore Q.rightWord Q.rightPhase) :=
  SymPlGH.Paper.exists_reduced_gridPresentation P

/-- **No coupling `±i`, profile law kept**, nonbipartite blocks: a factorisation with the sign law for a nonbipartite
block gives one of the same kind in which no coupling is `±i`; the profile law of the moments at
the bit vector `0` is kept. -/
theorem exists_reduced_keepingProfileLaw_ordinary {q : ℕ} {A : Fin q → Fin q → ℂ} (P : GridPresentation A)
    (ordinary : P.IsOrdinary) :
    ∃ Q : GridPresentation A, Q.IsOrdinary ∧ Q.Reduced ∧
      (ProfileLawAtZero P.leftCore P.leftWord P.leftPhase →
        ProfileLawAtZero Q.leftCore Q.leftWord Q.leftPhase) :=
  let ⟨Q, h1, h2, h3, _⟩ := SymPlGH.Paper.exists_reduced_ordinaryPresentation P ordinary
  ⟨Q, h1, h2, h3⟩

/-! ### Lemmas 25.3 and 25.4 for the bipartite problem -/

variable {l r : ℕ}

local notation "Dom" => crossDomains l r

/-- The bit vectors of a left colour `x` and a right colour `y` are matched for `b`:
`s'(y) = s(x) + b`. -/
def IsMatched {A : Fin l → Fin r → ℂ} (G : GridPresentation A) (b : G.Axis → Bool)
    (x : Fin l) (y : Fin r) : Prop :=
  G.rightWord y = fun j => xor (G.leftWord x j) (b j)

theorem half_pow_eq_one_iff (k : ℕ) : (2⁻¹ : ℚ) ^ k = 1 ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    have := pow_lt_one₀ (by norm_num : (0 : ℚ) ≤ 2⁻¹) (by norm_num) hk
    linarith
  · intro h
    rw [h, pow_zero]

/-- With a coupling, the left side has at least two colours. -/
theorem large_of_axis {A : Fin l → Fin r → ℂ} (G : GridPresentation A) (hl : 0 < l)
    (j0 : G.Axis) : 1 < Fintype.card (Dom 0) := by
  rw [Fintype.card_congr (leftDomainEquiv l r).symm, Fintype.card_fin]
  let x0 : Fin l := ⟨0, hl⟩
  obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore x0) (fun _ => false)
  obtain ⟨x', -, hx'⟩ := G.left_onto (G.leftCore x0) (fun _ => true)
  have ne : x ≠ x' := by
    intro e
    have := congrFun (hx.symm.trans ((congrArg G.leftWord e).trans hx')) j0
    exact Bool.false_ne_true this
  have hxl : (x : ℕ) < l := x.isLt
  have hxl' : (x' : ℕ) < l := x'.isLt
  by_contra small
  exact ne (Fin.ext (by omega))

set_option backward.isDefEq.respectTransparency false in
/-- **Lemmas 25.3 and 25.4 for the bipartite problem.** For a matrix without magnitudes `B̂`
with a factorisation with the sign law in which no coupling is `±i`, there are `b_*` and
integers `k(x, y) ≥ 0`, zero exactly at the matched pairs, such that the positive matrix
`Y = 2^{-k}` (`1` exactly at the matched pairs) is a limit of binary gadget values between the
two sides, `Y` is insertable for the bipartite problem of `B̂` (it is added to the edge in one
exact field, and the problem with both reduces to that of `B̂`), and the bipartite problem of
`B̂_*`, the matrix with every entry at a pair that is not matched replaced by `0`, reduces to
that of `B̂`. -/
theorem lemma25_3_4_bipartite (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted) (reduced : G.Reduced) :
    ∃ (b : G.Axis → Bool) (k : Fin l → Fin r → ℕ),
      (∀ x y, k x y = 0 ↔ IsMatched G b x y) ∧
      (∀ x y, (2⁻¹ : ℚ) ^ k x y = 1 ↔ IsMatched G b x y) ∧
      (fun p : Dom 0 × Dom 1 => (((2⁻¹ : ℚ) ^ k ((leftDomainEquiv l r).symm p.1)
          ((rightDomainEquiv l r).symm p.2) : ℚ) : Qbar)) ∈
        polynomialClosure ((trivialTwinData F B).actualBinaryCone 0 1) ∧
      (∃ (a : ℕ) (roster : Fin a → (trivialTwinData F B).ActualCrossUnitBinary 0 1)
        (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K)
        (result : Matrix (Fin (l+r)) (Fin (l+r)) E.K),
        (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
        (∀ (x : Dom 0) (y : Dom 1), E.intoQbar (result x.val y.val) =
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
      ∃ (E : ExactFieldPresentation) (block : Fin l → Fin r → E.K),
        (∀ i j, E.intoQbar (block i j) =
          if IsMatched G b i j then F.intoQbar (B i j) else 0) ∧
        Nonempty (PublicFiniteQuery (unmarkedPresentation E block).symmetricBlockPresentation
          (unmarkedPresentation F B).symmetricBlockPresentation) := by
  obtain ⟨hl, hr, live, rowUniform, colUniform, -⟩ := lifted
  let x0 : Fin l := ⟨0, hl⟩
  let y0 : Fin r := ⟨0, hr⟩
  have left_fibre := leftFibre_card G rowUniform x0
  have rightFibre := rightFibre_card G colUniform y0
  have tLpos : rowClassSize (EdgeProblem.entry (.sorted F B)) x0 ≠ 0 := by
    rw [← left_fibre (G.leftCore x0) (G.leftWord x0)]
    exact (Finset.card_pos.mpr ⟨x0, by simp⟩).ne'
  have tRpos : rowClassSize (transposeTable (EdgeProblem.entry (.sorted F B))) y0 ≠ 0 := by
    rw [← rightFibre (G.rightCore y0) (G.rightWord y0)]
    exact (Finset.card_pos.mpr ⟨y0, by simp⟩).ne'
  obtain ⟨b, k, hk, member⟩ := exists_crossProbe F B G (fun _ _ => rfl) reduced hl _ _
    left_fibre rightFibre tLpos tRpos
  let T (p : Dom 0 × Dom 1) : ℚ :=
    (2⁻¹ : ℚ) ^ k ((leftDomainEquiv l r).symm p.1) ((rightDomainEquiv l r).symm p.2)
  have positive (p : Dom 0 × Dom 1) : 0 < T p := pow_pos (by norm_num) _
  have relations : (trivialTwinData F B).RespectsActualCrossRelations
      (fun i => Units.mk0 ((T i : ℚ) : Qbar) (Rat.cast_ne_zero.mpr (positive i).ne')) := by
    by_cases empty : IsEmpty G.Axis
    · intro e _
      have one : (fun i => Units.mk0 ((T i : ℚ) : Qbar) (Rat.cast_ne_zero.mpr (positive i).ne')) =
          1 := by
        funext i
        apply Units.ext
        have zero : k ((leftDomainEquiv l r).symm i.1) ((rightDomainEquiv l r).symm i.2) = 0 :=
          (hk _ _).mpr (funext fun j => (empty.false j).elim)
        simp [T, zero]
      rw [one, map_one]
    · obtain ⟨j0⟩ := not_isEmpty_iff.mp empty
      exact respects_of_positiveRational (trivialTwinData F B) (large_of_axis G hl j0) T positive
        member
  obtain ⟨a, roster, E, embed, result, fieldRead, values, paid⟩ :=
    (trivialTwinData F B).exists_actualCrossTorusPointQuery _ relations
  refine ⟨b, k, hk, fun x y => (half_pow_eq_one_iff _).trans (hk x y), member,
    ⟨a, roster, E, embed, result, fieldRead, fun x y => values x y, paid⟩, ?_⟩
  by_cases empty : IsEmpty G.Axis
  · refine ⟨F, B, fun i j => ?_, ⟨SymPlGH.GHStatement.selfQuery _⟩⟩
    have : IsMatched G b i j := funext fun j => (empty.false j).elim
    simp [this]
  · obtain ⟨j0⟩ := not_isEmpty_iff.mp empty
    obtain ⟨E', block, read, query⟩ := exists_paidCrossMask F B (large_of_axis G hl j0) k member
    exact ⟨E', block, fun i j => by rw [read]; exact if_congr (hk i j) rfl rfl, query⟩

/-- **Lemma 25.3 for the bipartite problem.** -/
theorem lemma25_3_bipartite (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted) (reduced : G.Reduced) :
    ∃ (b : G.Axis → Bool) (k : Fin l → Fin r → ℕ),
      (∀ x y, (2⁻¹ : ℚ) ^ k x y = 1 ↔ IsMatched G b x y) ∧
      (fun p : Dom 0 × Dom 1 => (((2⁻¹ : ℚ) ^ k ((leftDomainEquiv l r).symm p.1)
          ((rightDomainEquiv l r).symm p.2) : ℚ) : Qbar)) ∈
        polynomialClosure ((trivialTwinData F B).actualBinaryCone 0 1) ∧
      ∃ (a : ℕ) (roster : Fin a → (trivialTwinData F B).ActualCrossUnitBinary 0 1)
        (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K)
        (result : Matrix (Fin (l+r)) (Fin (l+r)) E.K),
        (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
        (∀ (x : Dom 0) (y : Dom 1), E.intoQbar (result x.val y.val) =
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
          (value (trivialTwinData F B).originalPresentation.symmetricBlockPresentation)) :=
  let ⟨b, k, _, h1, h2, h3, _⟩ := lemma25_3_4_bipartite F B G lifted reduced
  ⟨b, k, h1, h2, h3⟩

/-- **Lemma 25.4 for the bipartite problem**, at the `b_*` of Lemma 25.3: the bipartite
problem of `B̂_*` reduces to that of `B̂`. -/
theorem lemma25_4_bipartite (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted) (reduced : G.Reduced) :
    ∃ b : G.Axis → Bool, ∃ (E : ExactFieldPresentation) (block : Fin l → Fin r → E.K),
      (∀ i j, E.intoQbar (block i j) = if IsMatched G b i j then F.intoQbar (B i j) else 0) ∧
      Nonempty (PublicFiniteQuery (unmarkedPresentation E block).symmetricBlockPresentation
        (unmarkedPresentation F B).symmetricBlockPresentation) :=
  let ⟨b, _, _, _, _, _, h⟩ := lemma25_3_4_bipartite F B G lifted reduced
  ⟨b, h⟩

/-! ### Lemmas 25.3 and 25.4 for `Pl-GH` -/

/-- **Lemma 25.3 for `Pl-GH`**, a nonbipartite block: there are integers `k(x, y) ≥ 0`,
zero exactly at the pairs with equal bit vectors (`b_* = 0`), such that the positive matrix
`Y = 2^{-k}` (`1` exactly at those pairs) is a limit of binary gadget values of the symmetric
matrix and is insertable for `Pl-GH(B̂)`: it is added to the edge in one exact field, and the
problem with both reduces to `Pl-GH(B̂)`. -/
theorem lemma25_3_nonbipartite {q : ℕ} (P : Presentation q)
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
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)) :=
  SymPlGH.Paper.exists_halfPowerProbe_insertable P G lifted ordinary reduced

/-- **Lemma 25.4 for `Pl-GH`**, a nonbipartite block, at `b_* = 0`: `Pl-GH(B̂_*)`, with every
entry at a pair of colours with different bit vectors replaced by `0`, reduces to
`Pl-GH(B̂)`. -/
theorem lemma25_4_nonbipartite {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced) :
    (∀ i j, (SymPlGH.SheetSelector.maskedPresentation P G.leftWord).interaction.table i j =
      if G.leftWord i = G.leftWord j then P.interaction.table i j else 0) ∧
    Nonempty (PublicFiniteQuery (SymPlGH.SheetSelector.maskedPresentation P G.leftWord) P) := by
  obtain ⟨k, zero, -, member, -⟩ := lemma25_3_nonbipartite P G lifted ordinary reduced
  refine ⟨fun i j => ?_, SymPlGH.SheetSelector.nonempty_maskedQuery_of_sheetProbeClosure P
    G.leftWord k zero 2⁻¹ (by norm_num) (by norm_num) member⟩
  by_cases h : G.leftWord i = G.leftWord j
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]; exact if_neg h

/-! ### Theorem 25.5 -/

/-- **Theorem 25.5**, the bipartite problems: the bipartite problem of the cell `(0, 0)` of
`B̂` reduces to that of `B̂`; so the problem of the cell is in FP if that of `B̂` is, and the
problem of `B̂` is `#P`-hard if that of the cell is. -/
theorem theorem25_5_bipartite (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted) (reduced : G.Reduced) :
    Nonempty (PublicFiniteQuery (EdgeProblem.zeroSheet (.sorted F B) G).member.2
      (EdgeProblem.sorted F B).member.2) ∧
    (HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 →
        HasPolynomialTimeAlgorithm (EdgeProblem.zeroSheet (.sorted F B) G).member.2) ∧
    (IsTuringHard (EdgeProblem.zeroSheet (.sorted F B) G).member.2 →
        IsTuringHard (EdgeProblem.sorted F B).member.2) :=
  ⟨cellQuery_sorted F B G lifted reduced, cell_reduces_sorted F B G lifted reduced⟩

/-- **Theorem 25.5**, the problems `Pl-GH` of a nonbipartite block: `Pl-GH` of the cell
`(0, 0)` reduces to `Pl-GH(B̂)`; so the problem of the cell is in FP if that of `B̂` is, and the
problem of `B̂` is `#P`-hard if that of the cell is. -/
theorem theorem25_5_nonbipartite {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced) :
    Nonempty (PublicFiniteQuery (EdgeProblem.zeroSheet (.ordinary P) G).member.2 P) ∧
    (HasPolynomialTimeAlgorithm P →
        HasPolynomialTimeAlgorithm (EdgeProblem.zeroSheet (.ordinary P) G).member.2) ∧
    (IsTuringHard (EdgeProblem.zeroSheet (.ordinary P) G).member.2 → IsTuringHard P) :=
  ⟨cellQuery_ordinary P G lifted ordinary reduced, cell_reduces_ordinary P G lifted ordinary reduced⟩

/-- **Theorem 25.5**, the bipartite problems of a nonbipartite block: the symmetric matrix
`B̂` read with two sides, with its factorisation for a nonbipartite block read as one for a
bipartite block. -/
theorem theorem25_5_symmetric {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.sorted P.field P.interaction.table)))
    (lifted : (EdgeProblem.sorted P.field P.interaction.table).Lifted) (reduced : G.Reduced) :
    Nonempty (PublicFiniteQuery
      (EdgeProblem.zeroSheet (.sorted P.field P.interaction.table) G).member.2
      (EdgeProblem.sorted P.field P.interaction.table).member.2) ∧
    (HasPolynomialTimeAlgorithm (EdgeProblem.sorted P.field P.interaction.table).member.2 →
        HasPolynomialTimeAlgorithm
          (EdgeProblem.zeroSheet (.sorted P.field P.interaction.table) G).member.2) ∧
    (IsTuringHard (EdgeProblem.zeroSheet (.sorted P.field P.interaction.table) G).member.2 →
        IsTuringHard (EdgeProblem.sorted P.field P.interaction.table).member.2) :=
  theorem25_5_bipartite P.field P.interaction.table G lifted reduced

/-- The two readings of a symmetric matrix have one complex table, so a factorisation of a
nonbipartite block is also one for the symmetric matrix read with two sides. -/
theorem entry_ordinary_eq_sorted {q : ℕ} (P : Presentation q) :
    HEq (EdgeProblem.entry (.ordinary P)) (EdgeProblem.entry (.sorted P.field P.interaction.table)) :=
  HEq.rfl

end SymPlGH.Paper.MatchedBitVectors
