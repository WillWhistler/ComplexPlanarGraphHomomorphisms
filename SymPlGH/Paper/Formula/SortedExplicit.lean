module

public import SymPlGH.Paper.Formula.SortedAssembly
public import SymPlGH.Paper.Formula.Purification

/-!
# The evaluation formula for an original sorted block, with explicit local factors

Theorem 4.1, in sorted mode, for the
original zero-free rectangular block `A` of a bipartite component. The prime
purification of Lemma 18.4 gives the specialized block `B` with transfers
both ways, and one multiplicative map `J` back from the purification with
`J(B) = A` entrywise. At any passing data, that is the class tests of Theorem 20.2, a power `k`
meeting the test of Section 20 and a
presentation of the lift `D` (Theorems 22.8 and 23.3), the value of `A` on every bipartite plane input with
specified shores is

  `Z_A(G) = (J(λ)/λ)^{|E|} ∏_v R_{s_v}(deg v) · Z_{D₀}(G) · ∏_ν I(G, S_ν; J(κ_ν))`:

one value of the lift on its zero sheet on the same graph, the local factors
`R_s(d) = ∑_l c_n(l) J(b_l)^d / F_n(k)` of the two shores (`shoreFactor`),
and one signed Ising sum per bit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Structure.SortedLift SymPlGH.Assembly SymPlGH.Problem SymPlGH.Core
open scoped BigOperators

/-- The complex value of a sorted presentation is the two-shore sum of its
complex block. -/
theorem complex_bareValue {l r : ℕ} (F : ExactFieldPresentation) (A : Fin l → Fin r → F.K)
    (input : SymPlGH.TwoSorted.PlaneInput) :
    F.complexEmbedding (SymPlGH.TwoSorted.bareValue (SymPlGH.TwoSorted.unmarkedPresentation F A)
        input) = sortedSum input (fun x y => F.complexEmbedding (A x y)) := by
  rw [bareValue_eq_sortedSum]
  change F.complexEmbedding (sortedSum (K := F.K) input A) = _
  unfold sortedSum
  simp only [_root_.map_sum, _root_.map_prod]

/-- **The evaluation formula on the unchanged graph, sorted mode** (Theorem 4.1), with
the local factors in closed form. For a zero-free rectangular block `A` there are a specialized
block `B`, with transfers both ways, and a multiplicative map `J` from the purification, such that
at every passing data — the class tests, a power `k` meeting the test `LiftPower`, and a
presentation `G` of the lift `D` with scale `λ`, parameters `κ_ν` and characters `b_s(d)` — on every
bipartite plane input the value of `A` is the scalar `J(λ)/λ` per edge, times the local factor
`R_{s_v}(deg v) = ∑_l c_n(l) J(b_l)^d / F_n(k)` of its shore per vertex (`shoreFactor`), times the
value of the lift on the colours of word zero of both shores, times one Ising sum with coupling
`J(κ_ν)` and sign insertions at `S_ν = {v : b_{s_v}(deg v)_ν = 1}` per bit `ν`. -/
theorem sorted_evaluation_formula_explicit {l r : ℕ} (F : ExactFieldPresentation)
    (A : Fin l → Fin r → F.K) (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ x y, A x y ≠ 0) :
    ∃ (B : Fin l → Fin r → F.K) (zf : (EdgeProblem.sorted F B).ZeroFree)
      (sp : (EdgeProblem.sorted F B).Specialized),
      Transfers (.sorted F A) (.sorted F B) ∧
      ∃ (J : Type) (_ : Fintype J) (γ : (J → Multiplicative ℤ) →* ℂˣ),
        ∀ (pass : (EdgeProblem.sorted F B).M1Pass) (k : ℕ)
          (_ : LiftPower (EdgeProblem.sorted F B).entry k)
          (G : GridPresentation
            ((⟨F, B, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r).lift k).entry),
        ∀ input : SymPlGH.TwoSorted.PlaneInput,
          F.complexEmbedding (SymPlGH.TwoSorted.bareValue
              (SymPlGH.TwoSorted.unmarkedPresentation F A) input) =
            (transport (finiteRationalPrimeCharacter J) γ G.scale / G.scale) ^
                input.val.edges.length *
              (∏ v, Sum.elim
                (fun _ => shoreFactor (finiteRationalPrimeCharacter J) γ
                  (⟨F, B, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r).rows k)
                (fun _ => shoreFactor (finiteRationalPrimeCharacter J) γ
                  (⟨F, B, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r).cols k) v
                ((sortedGraph input).degree v)) *
              sortedSum input (fun (i : {i // G.leftWord i = fun _ => false})
                (j : {j // G.rightWord j = fun _ => false}) =>
                  ((⟨F, B, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r).lift k).entry i j) *
              ∏ ν, siteInsertedIsingSum (sortedGraph input)
                (fun _ => transport (finiteRationalPrimeCharacter J) γ (G.axis ν))
                (fun v => Sum.elim (fun _ => leftCharacter G) (fun _ => rightCharacter G) v
                  ((sortedGraph input).degree v) ν) := by
  let P0 := SymPlGH.TwoSorted.unmarkedPresentation F A
  let Asym := P0.symmetricBlockPresentation
  obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation Asym
  let C := primePurifiedCrossPresentation P0 pure
  have same : C.symmetricBlockPresentation = primePurifiedExactPresentation Asym pure :=
    primePurifiedCross_symmetricBlock_eq P0 pure hpure
  let queries := primePurificationPublicQueries Asym pure hpure
  have forward : PublicFiniteQuery Asym C.symmetricBlockPresentation := by
    rw [same]
    exact queries.1
  have reverse : PublicFiniteQuery C.symmetricBlockPresentation Asym := by
    rw [same]
    exact queries.2
  have live : ∀ a b, Asym.interaction.table (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0 := by
    intro a b
    change SymPlGH.TwoSorted.symmetricBlock A (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0
    rw [SymPlGH.TwoSorted.symmetricBlock_left_right]
    exact zeroFree a b
  obtain ⟨J, hJ, γ, coords⟩ := exists_purifiedCoordinates_of_ne Asym pure hpure
  have hcoord : ∀ a b, IsPurified (finiteRationalPrimeCharacter J)
      (F.complexEmbedding (C.block a b)) ∧
      transport (finiteRationalPrimeCharacter J) γ (F.complexEmbedding (C.block a b)) =
        F.complexEmbedding (A a b) := by
    intro a b
    have h := coords _ _ (live a b)
    refine ⟨h.1, h.2.trans ?_⟩
    change F.complexEmbedding (SymPlGH.TwoSorted.symmetricBlock A (Fin.castAdd r a)
      (Fin.natAdd l b)) = _
    rw [SymPlGH.TwoSorted.symmetricBlock_left_right]
  have zf : (EdgeProblem.sorted F C.block).ZeroFree := fun a b =>
    (map_ne_zero _).mpr ((primePurifiedExact_zero_iff Asym pure hpure _ _).not.mp (live a b))
  have sp : (EdgeProblem.sorted F C.block).Specialized := by
    intro a b
    obtain ⟨ζ, hζ, u, hu⟩ := (hcoord a b).1
    exact ⟨ζ, ((finiteRationalPrimeCharacter J u : ℚˣ) : ℚ), hζ,
      finiteRationalPrimeCharacter_pos J u, hu⟩
  refine ⟨C.block, zf, sp,
    Transfers.of_queries (S := .sorted F A) (T := .sorted F C.block) forward reverse,
    J, hJ, γ, fun pass k hk G => ?_⟩
  intro input
  rw [complex_bareValue]
  exact sorted_formula_of_transport
    (⟨F, C.block, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r) k hk G
    (finiteRationalPrimeCharacter_injective J) (finiteRationalPrimeCharacter_pos J)
    (fun x y => F.complexEmbedding (A x y)) hcoord input

end SymPlGH.Paper.Formula
