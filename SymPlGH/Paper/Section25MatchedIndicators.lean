module

public import SymPlGH.Paper.Section25MatchedBitVectors

/-!
# Lemma 25.4: the indicators of matched and of equal bit vectors are insertable

Lemma 25.4 of the paper. Let `B̂` be a matrix without magnitudes with a factorisation with the
sign law in which no coupling is `±i`.

* `matched_indicator_insertable`: for every pair `(Y, b_*)` as in Lemma 25.3(a) — integers
  `k(x, y) ≥ 0` vanishing exactly at the pairs with `s'(y) = s(x) + b_*`, whose matrix
  `Y = 2^{-k}` is a limit of binary gadget values between the two sides — the indicator of the
  matched pairs, `[s'(y) = s(x) + b_*]`, is insertable for the bipartite problem of `B̂`: it is
  added, between the two sides, to a list containing the edge, in one exact field, and the
  problem of the list reduces to the bipartite problem of `B̂`.
* `equal_indicator_insertable`: for a nonbipartite block the indicator `[s(y) = s(x)]` of the
  pairs of equal bit vectors is insertable for `Pl-GH(B̂)`.

The indicator is the unit level of `Y` (Lemma 18.4): the entries of `Y` lie in `(0, 1]` and are
`1` exactly at the matched pairs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchedIndicators

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH
open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.Structure SymPlGH.Assembly
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Paper.MatchedBitVectors
open scoped Classical

variable {l r : ℕ}

local notation "Dom" => crossDomains l r

theorem half_pow_le_one (k : ℕ) : (2⁻¹ : ℚ) ^ k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- **Lemma 25.4, first sentence.** For every pair `(Y, b_*)` as in Lemma 25.3(a), with
`Y = 2^{-k}`, the indicator of the matched pairs is insertable for the bipartite problem of `B̂`:
there is a list over one exact field `E` containing the edge (at `edge`, placed between the
sides) and a binary `mask` placed between the sides whose entry at a left colour `x` and a
right colour `y` is `1` if `s'(y) = s(x) + b_*` and `0` otherwise, with a query from the
problem of the list to the bipartite problem of `B̂`. -/
theorem matched_indicator_insertable (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted)
    (b : G.Axis → Bool) (k : Fin l → Fin r → ℕ) (hk : ∀ x y, k x y = 0 ↔ IsMatched G b x y)
    (member : (fun p : Dom 0 × Dom 1 => (((2⁻¹ : ℚ) ^ k ((leftDomainEquiv l r).symm p.1)
        ((rightDomainEquiv l r).symm p.2) : ℚ) : Qbar)) ∈
      polynomialClosure ((trivialTwinData F B).actualBinaryCone 0 1)) :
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
        (value (trivialTwinData F B).originalPresentation.symmetricBlockPresentation)) := by
  obtain ⟨hl, hr, -, -, -, -⟩ := lifted
  let L := (leftDomainEquiv l r).symm
  let R := (rightDomainEquiv l r).symm
  let T (p : Dom 0 × Dom 1) : ℚ := (2⁻¹ : ℚ) ^ k (L p.1) (R p.2)
  have positive (p : Dom 0 × Dom 1) : 0 < T p := pow_pos (by norm_num) _
  have relations : (trivialTwinData F B).RespectsActualCrossRelations
      (fun i => Units.mk0 ((T i : ℚ) : Qbar) (Rat.cast_ne_zero.mpr (positive i).ne')) := by
    by_cases empty : IsEmpty G.Axis
    · intro e _
      have one : (fun i => Units.mk0 ((T i : ℚ) : Qbar) (Rat.cast_ne_zero.mpr (positive i).ne')) =
          1 := by
        funext i
        apply Units.ext
        have zero : k (L i.1) (R i.2) = 0 :=
          (hk _ _).mpr (funext fun j => (empty.false j).elim)
        simp [T, zero]
      rw [one, map_one]
    · obtain ⟨j0⟩ := not_isEmpty_iff.mp empty
      exact respects_of_positiveRational (trivialTwinData F B) (large_of_axis G hl j0) T positive
        member
  obtain ⟨a, roster, E, embed, A, field, reads, ⟨paid⟩⟩ :=
    (trivialTwinData F B).exists_actualCrossTorusPointQuery _ relations
  let allowed (s t : Fin 2) := s = 0 ∧ t = 1
  let M := appendOne (appendFamily (fun _ : Fin 1 => Matrix.of
      (fun x y => embed ((trivialTwinData F B).nativeTable x y)))
    (fun (i : Fin a) => Matrix.of (fun x y =>
      embed ((trivialTwinData F B).actualBinaryValue (roster i).val x y)))) A
  let B' := appendOne (appendFamily sidePolicies (fun (_ : Fin a) => allowed)) allowed
  let old := ((0 : Fin 1).castAdd a).castAdd 1
  let coord := Fin.last (1 + a)
  have placed : B' coord 0 1 := by simp only [B', coord, appendOne_aux, allowed, and_self]
  have selected : M coord = A := appendOne_aux _ _
  have original : M old = Matrix.of (fun x y => embed ((trivialTwinData F B).nativeTable x y)) := by
    simp only [M, old, appendOne_old, appendFamily_old]
  have originalPos : B' old 0 1 := by
    simp [B', old, appendOne_old, appendFamily_old, sidePolicies,
      PlanarHom.TypedBipartiteContext.crossPolicy]
  have numeric (x : Dom 0) (y : Dom 1) :
      E.complexEmbedding (A x.val y.val) = ((T (x, y) : ℝ) : ℂ) := by
    change qbarComplexEmbedding (E.intoQbar (A x.val y.val)) = _
    rw [reads x y]
    change qbarComplexEmbedding ((T (x, y) : ℚ) : Qbar) = _
    rw [map_ratCast, Complex.ofReal_ratCast]
  have range (x : Dom 0) (y : Dom 1) : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      E.complexEmbedding (M coord x.val y.val / 1) = (v : ℂ) := by
    refine ⟨T (x, y), by exact_mod_cast (positive (x, y)).le, ?_, ?_⟩
    · exact_mod_cast half_pow_le_one _
    · rw [div_one, selected, numeric]
  obtain ⟨c, M', B'', keep, mask, preserves, maskPos, maskRead, use⟩ :=
    exists_paidPlacedUnitLevelMask E M (fun i : Fin 0 => i.elim0) Dom B' emptyPolicies coord 0 1
      placed 1 range paid
  refine ⟨E, embed, c, M', B'', keep old, mask, field, ?_, ?_, maskPos, fun i j => ?_, use⟩
  · rw [(preserves old).1, original]
  · rw [(preserves old).2]; exact originalPos
  · let x := leftDomainEquiv l r i
    let y := rightDomainEquiv l r j
    change E.intoQbar (M' mask x.val y.val) = _
    rw [maskRead x y, selected, div_one]
    have unit : A x.val y.val = 1 ↔ IsMatched G b i j := by
      rw [← E.complexEmbedding.injective.eq_iff, numeric, map_one, ← hk]
      have read : T (x, y) = (2⁻¹ : ℚ) ^ k i j := by
        simp only [T, L, R, x, y, Equiv.symm_apply_apply]
      rw [read]
      constructor
      · intro h
        have h' : ((2⁻¹ : ℚ) ^ k i j) = 1 := by exact_mod_cast h
        exact (half_pow_eq_one_iff _).mp h'
      · intro h
        rw [h, pow_zero]
        norm_num
    unfold unitValueMask
    by_cases h : IsMatched G b i j
    · simp [unit, h]
    · simp [unit, h]

set_option backward.isDefEq.respectTransparency false in
/-- **Lemma 25.4, second sentence.** For a nonbipartite block the indicator `[s(y) = s(x)]` of
the pairs of equal bit vectors is insertable for `Pl-GH(B̂)`: there is a list over one exact
field `E` containing the edge (at `original`) and a binary `mask` whose entry at `(x, y)` is `1`
if `s(x) = s(y)` and `0` otherwise, with a query from the problem of the list to `Pl-GH(B̂)`. -/
theorem equal_indicator_insertable {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced) :
    ∃ (F : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] F.K)
      (c : ℕ) (M : Fin c → Matrix (Fin q) (Fin q) F.K)
      (Bp : Fin c → Fin 1 → Fin 1 → Prop) (original mask : Fin c),
      (∀ x, F.intoQbar (φ x) = P.field.intoQbar x) ∧
      M original = (Matrix.of P.interaction.table).map φ ∧ Bp original 0 0 ∧ Bp mask 0 0 ∧
      (∀ i j, M mask i j = if G.leftWord i = G.leftWord j then 1 else 0) ∧
      Nonempty (DomainProductQuery F.planarHomBasis M (Fin.elim0 : Fin 0 → Fin q → F.K)
        (fun _ => 1) (symmetricFullDomain q) Bp NoUnaryPlacement publicInputBits.toFinEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)) := by
  obtain ⟨k, zero, one, -, F, φ, b, M, Bp, original, probe, compat, old, placedOld, placedProbe,
    read, ⟨paid⟩⟩ := lemma25_3_nonbipartite P G lifted ordinary reduced
  have range (x : symmetricFullDomain q 0) (y : symmetricFullDomain q 0) : ∃ v : ℝ, 0 ≤ v ∧
      v ≤ 1 ∧ F.complexEmbedding (M probe x.val y.val / 1) = (v : ℂ) := by
    refine ⟨((2⁻¹ : ℚ) ^ k x.val y.val : ℚ), ?_, ?_, ?_⟩
    · exact_mod_cast (pow_pos (by norm_num : (0 : ℚ) < 2⁻¹) _).le
    · exact_mod_cast half_pow_le_one _
    · rw [div_one, read, map_ratCast, Complex.ofReal_ratCast]
  obtain ⟨c, M', B', keep, mask, preserves, maskPos, maskRead, use⟩ :=
    exists_paidPlacedUnitLevelMask F M Fin.elim0 (symmetricFullDomain q) Bp NoUnaryPlacement
      probe 0 0 placedProbe 1 range paid
  refine ⟨F, φ, c, M', B', keep original, mask, compat, ?_, ?_, maskPos, fun i j => ?_, use⟩
  · rw [(preserves original).1, old]
  · rw [(preserves original).2]; exact placedOld
  · have hi : i ∈ symmetricFullDomain q 0 := by simp [symmetricFullDomain]
    have hj : j ∈ symmetricFullDomain q 0 := by simp [symmetricFullDomain]
    have := maskRead ⟨i, hi⟩ ⟨j, hj⟩
    simp only at this
    rw [this, div_one, read]
    unfold unitValueMask
    have e : (((2⁻¹ : ℚ) ^ k i j : ℚ) : F.K) = 1 ↔ G.leftWord i = G.leftWord j := by
      rw [← one i j]
      constructor
      · intro h
        have h' := congrArg F.complexEmbedding h
        rw [map_ratCast, map_one] at h'
        exact_mod_cast h'
      · intro h; rw [h]; simp
    by_cases h : G.leftWord i = G.leftWord j
    · rw [if_pos (e.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (e.mp h')), if_neg h]

end SymPlGH.Paper.MatchedIndicators
