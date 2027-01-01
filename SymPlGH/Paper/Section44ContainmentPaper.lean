module

public import SymPlGH.Paper.Section42ExactNeutral
public import SymPlGH.Paper.Section44Containment

/-!
# Theorem 44.2, the containment, for the gadgets of `𝒲`

Theorem 44.2: if a valid shape of a certificate of the case of a nonzero weight at an odd degree, completed, has a
true sentence, then `D` has finite type; and the certified space contains the power `pw(f)` of the value `f` of every
connected gadget of `𝒲` with two left terminals whose degrees are multiples of the period `ℓ = 2^t`.

`sortedOdd_theorem_containment` states the second assertion for the neutral tables of the cyclic datum `P.cyclic`;
here it is stated for the values of the connected gadgets of `𝒲` themselves (`paperTwoPortTables P.frame (2^t)`, the
gadgets of the residue palette of the frame with two left terminals without weights whose degrees are multiples of
`2^t`): by `exists_neutral_line`, the reading of such a value is a multiple of a neutral table, and `pw` carries the
multiple to a multiple (`mixedReplica_mul_left`).

* `sortedOdd_theorem_containment_paper`: **Theorem 44.2**, both assertions, the second for every value `f` of a
  connected gadget of `𝒲` with two distinct left terminals of degrees multiples of `2^t` and every table `ft` over
  `ℚ(ζ_h)`, `h = 2^(t+1)`, with `f = ft` in `ℂ`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Bounded
open SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Compile
open SymPlGH.Decision.Replica SymPlGH.Paper.Section42 SymPlGH.Decision.Compile.Bal.OddPal
open SymPlGH.Decision.Arithmetic (cycField sortedLam)
open SymPlGH SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)

/-- A table over `ℚ(ζ_N)` that is a complex multiple of another, nonzero, is a multiple of it over `ℚ(ζ_N)`. -/
theorem exists_cyc_mul_of_complex_mul {N : ℕ} {X : Type} {g ft : X → cycField N} {μ : ℂ}
    (h : ∀ z, (ft z : ℂ) = μ * (g z : ℂ)) {z₀ : X} (hz₀ : g z₀ ≠ 0) :
    ∃ ν : cycField N, ∀ z, ft z = ν * g z := by
  refine ⟨ft z₀ / g z₀, fun z => Subtype.ext ?_⟩
  have hz₀' : (g z₀ : ℂ) ≠ 0 := fun h0 => hz₀ (Subtype.ext h0)
  have hν : ((ft z₀ / g z₀ : cycField N) : ℂ) = μ := by
    simp only [IntermediateField.coe_div, h z₀]
    field_simp
  rw [IntermediateField.coe_mul, hν, h z]

/-- **Theorem 44.2, the containment, for the gadgets of `𝒲`**: at a valid certificate with a true sentence the sheet
has finite type; and the certified space contains the power `pw(ft)` of every table `ft` over `ℚ(ζ_h)` that reads,
in `ℂ`, the value of a connected gadget of `𝒲` with two distinct left terminals whose degrees are multiples of
`2^t`. -/
theorem sortedOdd_theorem_containment_paper (size : SheetCode → ℕ) (hsize : Computable size) (c : SheetCode)
    {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K} (s : Shape) (g : GPart)
    (w : PrimCert) (L : List ℝ) (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet)
    (hv : (oddGSpec oddMoreW oddMoreW_computable size hsize).valid c ((s, g, w) : Shape × GPart × PrimCert) = true)
    (hh : ((oddGSpec oddMoreW oddMoreW_computable size hsize).sent c
      ((s, g, w) : Shape × GPart × PrimCert)).Holds (envOf L)) :
    (EdgeProblem.sorted F B).FRT ∧ ∃ P : PrimaryData F B, CertMatches w P ∧ 0 < P.n ∧
      ∃ (Lz : List ℝ) (A : ℕ → FM) (M : Model s A), s.Lits (Lz ++ L) A ∧ s.Extra A ∧ s.ActionChecks A ∧
        s.SymChecks A ∧
        (∀ v ∈ oddCertSpace M (oddTests c w s g), ∀ q ∈ mixedPairs P.n 3, v q.1.1 q.1.2 = v q.2.1 q.2.2) ∧
        ∀ [NeZero P.n],
          ∀ f ∈ paperTwoPortTables P.frame (2 ^ w.t), ∀ ft : Fin P.n × Fin P.n → cycField (2 ^ (w.t + 1)),
            (∀ z, P.frame.presentation.field.complexEmbedding (f z) = (ft z : ℂ)) →
            ∃ G ∈ Submodule.span ℂ (oddCertSpace M (oddTests c w s g)),
              posReadAt (OrdPal.posRep 4 P.n) G = mixedReplica (2 ^ (w.t + 1)) sortedLam ft := by
  obtain ⟨hfrt, P, hm, hn, Lz, A, M, h1, h2, h3, h4, h5, hcont⟩ :=
    sortedOdd_theorem_containment size hsize c s g w L hd hS hv hh
  refine ⟨hfrt, P, hm, hn, Lz, A, M, h1, h2, h3, h4, h5, ?_⟩
  intro _ f hf ft hft
  obtain ⟨G0, -, bare, deg, rfl⟩ := hf
  have ht : P.t = w.t := hm.2.2.2.1
  have hlo : P.frame.residuePalette.leftOrder ∣ 2 ^ w.t := by
    rw [frameLeft_order, ← ht]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨gN, hgN, κ, hκ⟩ := exists_neutral_line P.cyclic G0
    (fun i => portCurrent_fst_eq_zero G0 bare i (hlo.trans (deg i)))
  obtain ⟨g', κ₀, -, hg', G, hG, hread⟩ := (hcont).2 gN hgN
  have hread' : ∀ z, (ft z : ℂ) = P.cyclic.field.complexEmbedding κ * κ₀ * (g' z : ℂ) := by
    intro z
    rw [← hft z, ← SymPlGH.Decision.ReplicaDatum.complexEmbedding_of_intoQbar P.cyclic.embed P.cyclic.preserve, hκ z, map_mul, mul_assoc]
    congr 1
    exact hg' z
  by_cases h0 : ∀ z, g' z = 0
  · have hz : ∀ z, ft z = 0 := fun z => Subtype.ext (by rw [hread' z, h0 z]; simp)
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    funext x
    rw [mixedReplica_apply, Finset.prod_eq_zero (i := 0) (Finset.mem_univ _) (by rw [hz, map_zero]; rfl)]
    rfl
  · push Not at h0
    obtain ⟨z₀, hz₀⟩ := h0
    obtain ⟨ν, hν⟩ := exists_cyc_mul_of_complex_mul hread' hz₀
    have hft' : ft = fun z => ν * g' z := funext hν
    refine ⟨(∏ i, ((SymPlGH.Decision.Arithmetic.cycTwist (2 ^ (w.t + 1)) (sortedLam i) ν : _) : ℂ)) • G,
      Submodule.smul_mem _ _ hG, ?_⟩
    rw [map_smul, hread, hft', mixedReplica_mul_left]

end SymPlGH.Decision.Compile.Bal.Graded
