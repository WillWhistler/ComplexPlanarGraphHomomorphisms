module

public import SymPlGH.Paper.Section23MomentCharacter
public import SymPlGH.Paper.MomentCharacterEachIndex
public import SymPlGH.Paper.NormalForm.HardnessBlocks
public import SymPlGH.Paper.Standalone.CubeDichotomy
public import SymPlGH.Paper.Section30PowerSums

/-!
# Printed statements of Sections 23 to 30, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_23_1_printed`: Lemma 23.1 (a moment is a character of the bit vector).
* `theorem_25_7_printed`: Theorem 25.7 (no normal form, hardness).
* `theorem_27_1_printed`: Theorem 27.1 (the Ising #CSP theorem).
* `lemma_30_2_printed`: Lemma 30.2 (power sums).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstD

/-! ### Lemma 23.1 -/

section Character

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Tools
open SymPlGH.Structure.Rectangular SymPlGH.Structure SymPlGH.Assembly
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.Boolean (Cube tensor W)
open SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles SymPlGH.Core
open SymPlGH.Paper.MomentCharacter SymPlGH.Structure.Characters SymPlGH.Structure.Grid
open scoped BigOperators Classical Matrix ComplexConjugate

/-- **Lemma 23.1 (a moment is a character of the bit vector)**, as printed. Let `B` be a matrix,
read with two sides, whose bipartite problem is not `#P`-hard. Let each left colour `x` have a bit
vector `s(x)`, an index `a(x)` and a nonzero number `θ_x`, each pair of a bit vector and an index
carried by the same number `t` of left colours, and let the pullback `Y` of `W(ρ)`,
`0 < ρ_j < 1`, and the binary `Gr = [a(x) = a(x')] θ_x conj θ_x'` on the left colours form an
insertable list (a paid typed language `L` holding both from the left to the left). Then for
each index `b` and degree `d` the function `u ↦ M_{u,b}(d)` is zero or a multiple of a character
`χ_β`. In particular this holds for a matrix without magnitudes whose bipartite problem is not
`#P`-hard, with the factorisation of Theorem 22.8 (the rectangular grid `G`): on each side, for
each index and degree, the moment is zero or a multiple of a character. -/
theorem lemma_23_1_printed_core :
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation →
      ∀ {e m : ℕ} (s : Fin l → Cube e) (a : Fin l → Fin m) (θ : Fin l → ℂ), (∀ x, θ x ≠ 0) →
      ∀ (t : ℕ), (∀ u c, (Finset.univ.filter fun x => s x = u ∧ a x = c).card = t) →
      ∀ (ρ : Fin e → ℝ), (∀ j, 0 < ρ j ∧ ρ j < 1) →
      ∀ (E : ExactFieldPresentation)
        (L : PaidLabels (unmarkedPresentation F B).symmetricBlockPresentation E
          (crossDomains l r))
        (Y Gr : Matrix (Fin (l + r)) (Fin (l + r)) E.K), L.Holds Y 0 0 → L.Holds Gr 0 0 →
        (∀ x x', E.complexEmbedding
            (Y (TwinPhaseCompletionData.leftDomainEquiv l r x).val
              (TwinPhaseCompletionData.leftDomainEquiv l r x').val) =
            (tensor ρ (s x) (s x') : ℂ)) →
        (∀ x x', E.complexEmbedding
            (Gr (TwinPhaseCompletionData.leftDomainEquiv l r x).val
              (TwinPhaseCompletionData.leftDomainEquiv l r x').val) =
            if a x = a x' then θ x * conj (θ x') else 0) →
        ∀ (b : Fin m) (d : ℕ), (∀ u, bitIndexMoment s a θ d u b = 0) ∨
          ∃ (β : Cube e) (c : ℂ), ∀ u, bitIndexMoment s a θ d u b = c * booleanCharacter β u) ∧
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      (EdgeProblem.sorted F B).Lifted → ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
      ∃ G : CrossGrid (EdgeProblem.sorted F B).entry,
        (∀ (n : ℕ) (a : Fin G.classes),
          shoreProfile G.leftLabel G.leftWord G.leftPhase n a = 0 ∨
            ∃ (h : Fin G.bits → Bool) (c : ℂ), ∀ s,
              shoreProfile G.leftLabel G.leftWord G.leftPhase n a s = c * chi h s) ∧
        ∀ (n : ℕ) (b : Fin G.classes),
          shoreProfile G.rightLabel G.rightWord G.rightPhase n b = 0 ∨
            ∃ (h : Fin G.bits → Bool) (c : ℂ), ∀ u,
              shoreProfile G.rightLabel G.rightWord G.rightPhase n b u = c * chi h u) := by
  refine ⟨?_, fun F B lifted notHard => SymPlGH.Paper.exists_crossGrid_moment_character_of_not_hard
      F B lifted notHard⟩
  intro l r F B notHard e m s a θ hθ t fibre ρ hρ E L Y Gr hY hGr readY readGr b d
  rcases Nat.eq_zero_or_pos t with ht | tpos
  · left
    intro u
    have hempty : (Finset.univ.filter fun x => s x = u ∧ a x = b) = ∅ := by
      rw [← Finset.card_eq_zero, fibre u b, ht]
    simp only [bitIndexMoment, hempty, Finset.sum_empty]
  · exact moment_character F B notHard s a θ hθ tpos fibre ρ hρ E L Y Gr hY hGr readY readGr b d

end Character

/-! ### Theorem 25.7 -/

section NoForm

open PlanarCounting.Statement SymPlGH.GHStatement

/-- **Theorem 25.7 (no normal form: a #P-hard problem)**, as printed. If a nonbipartite block (a zero-free
symmetric block) has no normal form, its problem is `#P`-hard; if a bipartite block, with the
zero-free matrix `B` on two nonempty sides, has no bipartite normal form, the problem of the block
`PlGH((0 B; Bᵀ 0))` is `#P`-hard. -/
theorem theorem_25_7_printed :
    (∀ {q : ℕ} (P : Presentation q), 0 < q → (∀ i j, P.interaction.table i j ≠ 0) →
      ¬ HasNormalForm P.denotation.table → IsTuringHard P) ∧
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K), 0 < l → 0 < r →
      (∀ i j, B i j ≠ 0) → ¬ HasBipartiteNormalForm (fun x y => F.intoQbar (B x y)) →
      IsTuringHard (SymPlGH.Paper.bipartiteDouble F B)) :=
  ⟨fun P hq zeroFree h => SymPlGH.Paper.hard_of_not_hasNormalForm P hq zeroFree h,
    fun F B hl hr zeroFree h =>
      SymPlGH.Paper.bipartiteDouble_hard_of_not_hasBipartiteNormalForm F B hl hr zeroFree h⟩

end NoForm

/-! ### Theorem 27.1 -/

section IsingCSP

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube)
open SymPlGH.Paper.Standalone SymPlGH.Paper.Standalone.CSPHard
open scoped ComplexConjugate

/-- **Theorem 27.1 (the Ising #CSP theorem)**, as printed, in the setting of Section 27: a
signature set `atoms` on the bit vectors `𝔽₂ᵉ`, `e ≥ 1`, over a number field closed under complex
conjugation. If, for some partition `grp` of the bits into groups, every nonzero member with at
least one leg is a tied product of transformed matchgates, the problem is in `FP`. If the set is
closed under conjugate mirror images and some gadget value with two legs is an Ising product with
couplings strictly between `0` and `1`, and there is no such partition, the problem is
`#P`-hard; moreover, under these two hypotheses, if the problem is not `#P`-hard then the groups
of Theorem 21.8 (those of the tied Ising family that is the frame of the binary gadget values) are
such a partition, and every nonzero gadget value with at least one leg is a tied product of
transformed matchgates over them. -/
theorem theorem_27_1_printed {e d : ℕ} (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) (he : 0 < e)
    (hconj : ∀ z ∈ coeffField F, conj z ∈ coeffField F) :
    (∀ {G : Type} (grp : Fin e → G), AtomMatchgateProducts grp F cube atoms →
      SymPlGH.Statement.HasPolynomialTimeAlgorithm (cspPresentation F atoms)) ∧
    (MirrorClosed F cube atoms → HasStrictIsingGadget F cube atoms →
      (¬ ∃ (m : ℕ) (grp : Fin e → Fin m), AtomMatchgateProducts grp F cube atoms) →
      SymPlGH.Statement.IsTuringHard (cspPresentation F atoms)) ∧
    (MirrorClosed F cube atoms → HasStrictIsingGadget F cube atoms →
      ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms) →
      ∃ (m : ℕ) (grp : Fin e → Fin m), IsGadgetFrame F cube atoms grp ∧
        AtomMatchgateProducts grp F cube atoms ∧
        MatchgateProducts grp (coeffField F) (atomTensors F cube atoms)) := by
  refine ⟨fun grp h => cspPresentation_hasPolynomialTimeAlgorithm_of_atoms F cube grp atoms h,
    fun hmirror hstrict none => ?_, fun hmirror hstrict nh => ?_⟩
  · rcases cubeCSP_dichotomy_strictIsing_atoms F cube atoms he hconj hmirror hstrict with h | h
    · exact absurd h.1 none
    · exact h.2
  · obtain ⟨m, grp, frame, surj, hframe, h⟩ :=
      strictIsing F cube atoms he hconj hmirror hstrict nh
    exact ⟨m, grp, ⟨surj, frame, hframe⟩,
      atomMatchgateProducts_of_matchgateProducts F cube grp atoms h, h⟩

end IsingCSP

/-! ### Lemma 30.2 -/

section PowerSums

open SymPlGH.UnitEquation SymPlGH.Hardness.Ordinary
open scoped BigOperators ComplexOrder

/-- **Lemma 30.2 (power sums)**, as printed. (a) For positive real algebraic numbers `a_i` and
positive real algebraic weights `d_i`, if the sums `∑ d_i a_i^ν` lie in one finitely generated
group of nonzero algebraic numbers for infinitely many `ν ≥ 1`, all `a_i` are equal. (b) For a
square matrix `N` over a number field and an embedding `φ` with `φ(N)` positive semidefinite with
at least two distinct positive eigenvalues, the trace of `N^ν` is a unit of `ℤ[T]` for only
finitely many `ν ≥ 1`, for every finite subset `T`, and lies in a given finitely generated
subgroup of the multiplicative group for only finitely many `ν ≥ 1`. -/
theorem lemma_30_2_printed :
    (∀ {ι : Type} [Fintype ι] (G : Subgroup ℂˣ), G.FG → (∀ u ∈ G, IsAlgebraic ℚ (u : ℂ)) →
      ∀ (a d : ι → ℝ), (∀ i, IsAlgebraic ℚ (a i : ℂ)) → (∀ i, IsAlgebraic ℚ (d i : ℂ)) →
        (∀ i, 0 < a i) → (∀ i, 0 < d i) →
        {ν : ℕ | 0 < ν ∧ ∃ u ∈ G, (u : ℂ) = ∑ i, (d i : ℂ) * (a i : ℂ) ^ ν}.Infinite →
        ∀ i j, a i = a j) ∧
    (∀ {K : Type} [Field K] [NumberField K] {q : ℕ} (φ : K →+* ℂ)
      (N : Matrix (Fin q) (Fin q) K) (hN : (N.map φ).PosSemidef) (i j : Fin q),
      0 < hN.isHermitian.eigenvalues i → 0 < hN.isHermitian.eigenvalues j →
      hN.isHermitian.eigenvalues i ≠ hN.isHermitian.eigenvalues j →
      (∀ T : Finset K,
        {ν : ℕ | 0 < ν ∧ IsRingUnit (Subring.closure (T : Set K)) (Matrix.trace (N ^ ν))}.Finite) ∧
      ∀ H : Subgroup Kˣ, H.FG →
        {ν : ℕ | 0 < ν ∧ ∃ u ∈ H, (u : K) = Matrix.trace (N ^ ν)}.Finite) :=
  ⟨fun G hG hGalg a d haAlg hdAlg ha hd hinf i j =>
      SymPlGH.Paper.PowerSums.weighted_powerSums_bases_equal G hG hGalg a d haAlg hdAlg ha hd
        hinf i j,
    fun φ N hN i j hi hj hij => SymPlGH.Paper.PowerSums.lemma_30_2_b φ N hN i j hi hj hij⟩

end PowerSums

end SymPlGH.Paper.PrintedFirstD
