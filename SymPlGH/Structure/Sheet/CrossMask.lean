module

public import SymPlGH.Structure.Sheet.CrossCone
public import SymPlGH.Problem.Masked.MaskedRationalGridBlock
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.Field.FieldRelabelFiniteQuery

/-!
# The cross mask paid at the public oracle

Corollary 4.6 and Theorem 25.5, sorted mode, with Section 18: a positive
rational table `2^{-dist}` in the closure of the actual cross cone respects
the saturated cross relations, so it is paid jointly with the edge
(`exists_actualCrossTorusPointQuery`); its unit level, the mask
`[dist = 0]`, is paid in the same language (`exists_paidPlacedUnitLevelMask`),
and the parallel product of the edge with the mask is the masked block,
which has an exact finite query to the public problem of the edge
(`orderedCrossWordToPublicFiniteQuery`). This is the argument of
`exists_paidRationalMaskedBlock` with the probe in place of the rational grid
of a dressed frame.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {l r : ℕ}

local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 25.4 mode: the masked block `B ⊙ [dist = 0]` has an exact
finite query to the public problem of the edge. -/
theorem exists_paidCrossMask (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore)) (dist : Fin l → Fin r → ℕ)
    (member : (fun p : Dom 0 × Dom 1 => (((2⁻¹ : ℚ) ^ dist ((leftDomainEquiv l r).symm p.1)
        ((rightDomainEquiv l r).symm p.2) : ℚ) : Qbar)) ∈
      polynomialClosure ((trivialTwinData F B).actualBinaryCone 0 1)) :
    ∃ (E : ExactFieldPresentation) (block : Fin l → Fin r → E.K),
      (∀ i j, E.intoQbar (block i j) = if dist i j = 0 then F.intoQbar (B i j) else 0) ∧
      Nonempty (PublicFiniteQuery (unmarkedPresentation E block).symmetricBlockPresentation
        (unmarkedPresentation F B).symmetricBlockPresentation) := by
  let D := trivialTwinData F B
  let L := (leftDomainEquiv l r).symm
  let R := (rightDomainEquiv l r).symm
  let T (p : Dom 0 × Dom 1) : ℚ := (2⁻¹ : ℚ) ^ dist (L p.1) (R p.2)
  have positive (p : Dom 0 × Dom 1) : 0 < T p := pow_pos (by norm_num) _
  have relations := respects_of_positiveRational D large T positive member
  obtain ⟨a, roster, E, lift, A, field, reads, ⟨paid⟩⟩ :=
    D.exists_actualCrossTorusPointQuery _ relations
  let allowed (s t : Fin 2) := s = 0 ∧ t = 1
  let M := appendOne (appendFamily (fun _ : Fin 1 => Matrix.of (fun x y => lift (D.nativeTable x y)))
    (fun (i : Fin a) => Matrix.of (fun x y => lift (D.actualBinaryValue (roster i).val x y)))) A
  let B' := appendOne (appendFamily sidePolicies (fun (_ : Fin a) => allowed)) allowed
  let old := ((0 : Fin 1).castAdd a).castAdd 1
  let coord := Fin.last (1+a)
  have placed : B' coord 0 1 := by simp only [B', coord, appendOne_aux, allowed, and_self]
  have selected : M coord = A := appendOne_aux _ _
  have original : M old = Matrix.of (fun x y => lift (D.nativeTable x y)) := by
    simp only [M, old, appendOne_old, appendFamily_old]
  have originalPos : B' old 0 1 := by
    simp [B', old, appendOne_old, appendFamily_old, sidePolicies,
      PlanarHom.TypedBipartiteContext.crossPolicy]
  have numeric (x : Dom 0) (y : Dom 1) : E.complexEmbedding (A x.val y.val) = ((T (x, y) : ℝ) : ℂ) := by
    change qbarComplexEmbedding (E.intoQbar (A x.val y.val)) = _
    rw [reads x y]
    change qbarComplexEmbedding ((T (x, y) : ℚ) : Qbar) = _
    rw [map_ratCast, Complex.ofReal_ratCast]
  have range (x : Dom 0) (y : Dom 1) : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      E.complexEmbedding (M coord x.val y.val / 1) = (v : ℂ) := by
    refine ⟨T (x, y), by exact_mod_cast (positive (x, y)).le, ?_, ?_⟩
    · have : T (x, y) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact_mod_cast this
    · rw [div_one, selected, numeric]
  obtain ⟨b, M', B'', keep, mask, preserves, maskPos, maskRead, ⟨use⟩⟩ := exists_paidPlacedUnitLevelMask
    E M (fun i : Fin 0 => i.elim0) Dom B' emptyPolicies coord 0 1 placed 1 range paid
  let block (i : Fin l) (j : Fin r) :=
    M' (keep old) (Fin.castAdd r i) (Fin.natAdd l j) * M' mask (Fin.castAdd r i) (Fin.natAdd l j)
  let word := [keep old, mask]
  have placedWord (label : Fin b) (mem : label ∈ word) : B'' label 0 1 := by
    simp only [word, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · rw [(preserves old).2]; exact originalPos
    · exact maskPos
  have wordRead (i : Fin l) (j : Fin r) :
      wordMatrices (fun _ : Fin 1 => word) M' 0 (Fin.castAdd r i) (Fin.natAdd l j) = block i j := by
    simp [word, wordMatrices, block]
  let query := orderedCrossWordToPublicFiniteQuery E block M' B'' word placedWord wordRead use
  refine ⟨E, block, fun i j => ?_, ?_⟩
  · let x := leftDomainEquiv l r i
    let y := rightDomainEquiv l r j
    change E.intoQbar (M' (keep old) x.val y.val * M' mask x.val y.val) = _
    rw [map_mul, (preserves old).1, original, maskRead x y, selected]
    change E.intoQbar (lift (D.nativeTable x.val y.val)) *
      E.intoQbar (unitValueMask (A x.val y.val / 1)) = _
    rw [field, trivialTwinData_native, div_one]
    have unit : A x.val y.val = 1 ↔ dist i j = 0 := by
      rw [← E.complexEmbedding.injective.eq_iff, numeric, map_one]
      have read : T (x, y) = (2⁻¹ : ℚ) ^ dist i j := by
        simp only [T, L, R, x, y, Equiv.symm_apply_apply]
      rw [read]
      constructor
      · intro h
        have h' : ((2⁻¹ : ℚ) ^ dist i j) = 1 := by exact_mod_cast h
        by_contra hne
        have : (2⁻¹ : ℚ) ^ dist i j < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hne
        linarith
      · intro h
        rw [h, pow_zero]
        norm_num
    unfold unitValueMask
    by_cases h : dist i j = 0
    · simp [unit, h]
    · simp [unit, h]
  · have recoded := query.recodeValues (ghPublicAnswerReader E) (Program.identity _)
      (ghPublicAnswerReader_run E) (fun _ => rfl)
    obtain ⟨relabel⟩ := Presentation.nonempty_fieldRelabelFiniteQuery
      D.originalPresentation.symmetricBlockPresentation (unmarkedPresentation F B).symmetricBlockPresentation
      (Equiv.refl _) (fun i j => by
        change F.intoQbar (symmetricBlock (trivialTwinData F B).originalPresentation.block i j) =
          F.intoQbar (symmetricBlock B i j)
        rw [trivialTwinData_block])
    exact ⟨relabel.comp recoded⟩

end SymPlGH.Structure
