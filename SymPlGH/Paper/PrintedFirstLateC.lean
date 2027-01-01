module

public import SymPlGH.Paper.Section50FourFormsGadgets
public import SymPlGH.Paper.OrderEight.Values
public import SymPlGH.Paper.OrderEight.TwoTerminal
public import SymPlGH.Paper.OrderEight.AlgebraSupport
public import SymPlGH.Paper.OrderEight.PlanarStrandsPlane
public import SymPlGH.Paper.TwistedQuadK6
public import SymPlGH.Paper.OrderEightFamily.FamilyFiniteTypeThird
public import SymPlGH.Paper.OrderEightSteps.PhasesE
public import SymPlGH.Paper.OrderEightSteps.ListsE
public import SymPlGH.Paper.OrderEightSteps.ListsZ
public import SymPlGH.Paper.OrderEightSteps.ListsZ4

/-!
# Printed statements of Section 50, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `theorem_50_1_printed`: Theorem 50.1 (the matrix of order eight).
* `lemma_50_3_printed`: Lemma 50.3 (the Gauss sum of the cut form).
* `lemma_50_4_printed`: Lemma 50.4 (the pairing).
* `lemma_50_5_printed`: Lemma 50.5 (the formula).
* `lemma_50_10_printed`: Lemma 50.10 (two parities).
* `theorem_50_12_printed`: Theorem 50.12 (the family on planar graphs).
* `lemma_50_16_printed`: Lemma 50.16 (the family on `K₆`).
* `lemma_50_20_printed`: Lemma 50.20 (the third difference).
* `lemma_50_31_printed`: Lemma 50.31 (the phases of the cores `E_j`).
* `lemma_50_32_printed`: Lemma 50.32 (the lists).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstLate

/-! ### Theorem 50.1 -/

section OrderEightTheorem

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper SymPlGH.Paper.OrderEight
open SymPlGH.Paper.PrintedForms SymPlGH.FiniteType SymPlGH.GHStatement

/-- **Theorem 50.1 (the matrix of order eight).** (a) On every plane multigraph, loops allowed,
`Z_C(G)` is `0` or `u (1 + i)^k` with `u⁴ = 1`. (b) For every gadget with one or two terminals of
`C₈`, of `C₈ ⊗ ε`, and of the two blocks, any two nonzero entries of the value differ by a factor in
`{±1, ±i}`, and the value is torsion. (c) `C₈` and `C₈ ⊗ ε` have finite type, also as bipartite
twinned Hadamard matrices. (d) For each of the four forms the value of a planar multigraph is
computed in polynomial time. -/
theorem theorem_50_1_printed :
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      IsGaussValue (partitionFunction G orderEight)) ∧
    ((∀ f ∈ gadgetValues orderEight 1, UnitRatios f) ∧
      (∀ f ∈ gadgetValues orderEight 2, UnitRatios f) ∧
      (∀ f ∈ gadgetValues orderEightTwin 1, UnitRatios f) ∧
      (∀ f ∈ gadgetValues orderEightTwin 2, UnitRatios f) ∧
      (∀ (word : Fin 1 → Fin 2), ∀ f ∈ blockGadgetValues orderEight word, UnitRatios f) ∧
      (∀ (word : Fin 2 → Fin 2), ∀ f ∈ blockGadgetValues orderEight word, UnitRatios f) ∧
      (∀ (word : Fin 1 → Fin 2), ∀ f ∈ blockGadgetValues orderEightTwin word, UnitRatios f) ∧
      (∀ (word : Fin 2 → Fin 2), ∀ f ∈ blockGadgetValues orderEightTwin word, UnitRatios f)) ∧
    (HasFiniteType orderEightPresentation ∧ HasFiniteType orderEightTwinPresentation ∧
      HasFiniteTypeBlock gaussianField orderEight ∧ HasFiniteTypeBlock gaussianField orderEightTwin) ∧
    (HasPolynomialTimeAlgorithm orderEightPresentation ∧
      HasPolynomialTimeAlgorithm orderEightTwinPresentation ∧
      SymPlGH.TwoSorted.HasBarePolynomialTimeAlgorithm
        (SymPlGH.TwoSorted.unmarkedPresentation gaussianField orderEight) ∧
      SymPlGH.TwoSorted.HasBarePolynomialTimeAlgorithm
        (SymPlGH.TwoSorted.unmarkedPresentation gaussianField orderEightTwin)) :=
  ⟨fun G hG => orderEight_value G hG, theorem_50_1_b_fourForms,
    ⟨orderEight_hasFiniteType, orderEightTwin_hasFiniteType, orderEight_hasFiniteTypeBlock,
      orderEightTwin_hasFiniteTypeBlock⟩, theorem_50_1_d⟩

end OrderEightTheorem

/-! ### Lemmas 50.3, 50.4, 50.5 and 50.10 -/

section Cut

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

/-- **Lemma 50.3 (the Gauss sum of the cut form).** For every multigraph `G`, a vector `w₀` as in
the paper (a cut character, which exists) has: (i) `F(w) = 0` unless `w ∈ w₀ + im L`; (ii)
`F(w₀ + L γ) = i^(-q(γ)) (-1)^⟨γ, w₀⟩ F(w₀)`; (iii) `|F(w₀)|² = 2^|V| |Harm(G)|`, where
`|Harm(G)| = 2^(dim Harm(G))`. -/
theorem lemma_50_3_printed :
    (∃ lam₀ : V → ZMod 2, IsCutCharacter G lam₀) ∧
    ∀ {lam₀ : V → ZMod 2}, IsCutCharacter G lam₀ →
      (∀ {lam : V → ZMod 2}, cutGaussSum G lam ≠ 0 → ∃ g, laplacian G g = lam + lam₀) ∧
      (∀ g : V → ZMod 2, cutGaussSum G (lam₀ + laplacian G g) =
        ipow (-cutForm G g - twice (inner g lam₀)) * cutGaussSum G lam₀) ∧
      cutGaussSum G lam₀ * star (cutGaussSum G lam₀) =
        2 ^ (Fintype.card V + Module.finrank (ZMod 2) (harmonic G)) ∧
      Nat.card (harmonic G) = 2 ^ Module.finrank (ZMod 2) (harmonic G) := by
  refine ⟨exists_cutCharacter G, fun h₀ => ⟨fun hF => exists_laplacian_of_cutGaussSum_ne_zero G h₀ hF,
    fun g => cutGaussSum_add_laplacian G _ g, cutGaussSum_mul_star G h₀, ?_⟩⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- The common cut of two vectors does not depend on their order. -/
theorem cutPairing_comm (a b : V → ZMod 2) : cutPairing G a b = cutPairing G b a := by
  have h : cutCount G ![a, b] = cutCount G ![b, a] := by
    unfold cutCount
    refine congrArg Finset.card (Finset.filter_congr fun e _ => ?_)
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact and_comm
  unfold cutPairing
  rw [h]

/-- **Lemma 50.4 (the pairing).** The pairing `ν` is a symmetric bilinear form on `Harm(G)`, and for
harmonic `r, y`, `ν(r, y) = ½ |δr ∩ δy| mod 2`; in particular `ν(r, r) = ½ q(r) mod 2`. -/
theorem lemma_50_4_printed :
    (∀ {r y y' : V → ZMod 2}, IsHarmonic G r → IsHarmonic G y → IsHarmonic G y' →
      nuPairing G r (y + y') = nuPairing G r y + nuPairing G r y') ∧
    (∀ {r r' y : V → ZMod 2}, IsHarmonic G r → IsHarmonic G r' → IsHarmonic G y →
      nuPairing G (r + r') y = nuPairing G r y + nuPairing G r' y) ∧
    (∀ {r y : V → ZMod 2}, IsHarmonic G r → IsHarmonic G y → nuPairing G r y = nuPairing G y r) ∧
    (∀ {r y : V → ZMod 2}, IsHarmonic G r → IsHarmonic G y → nuPairing G r y = cutPairing G r y) ∧
    (∀ {r : V → ZMod 2}, IsHarmonic G r → nuPairing G r r = halfCut G r) := by
  have hsymm : ∀ {r y : V → ZMod 2}, IsHarmonic G r → IsHarmonic G y →
      nuPairing G r y = nuPairing G y r := fun hr hy => by
    rw [nuPairing_eq_cutPairing G hr hy, nuPairing_eq_cutPairing G hy hr, cutPairing_comm]
  refine ⟨fun hr hy hy' => nuPairing_add_right G hr hy hy', fun hr hr' hy => ?_, hsymm,
    fun hr hy => nuPairing_eq_cutPairing G hr hy, fun hr => nuPairing_self G hr⟩
  rw [hsymm (isHarmonic_add G hr hr') hy, nuPairing_add_right G hy hr hr', hsymm hy hr, hsymm hy hr']

/-- **Lemma 50.5 (the value as a sum over a coset).** For every multigraph `G` and a cut character `w₀`, the phase
`ψ(y) = e(y) + q(g) + 2 ⟨g, w₀⟩`, `L g = ν(y) + w₀`, is well defined on the supported vectors (a
vector `g` exists, and the value does not depend on it); if no vector is supported, `Z_C(G) = 0`;
otherwise the supported vectors form a coset `y₀ + Rad(G)` and
`Z_C(G) = 2^|V| conj F(w₀) ∑_{y ∈ y₀ + Rad(G)} i^ψ(y)`. -/
theorem lemma_50_5_printed {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) :
    (∀ {y : V → ZMod 2}, InSupport G y → ∃ g, laplacian G g = halfLaplacian G y + lam₀) ∧
    (∀ (y : V → ZMod 2) {g g' : V → ZMod 2}, laplacian G g = laplacian G g' →
      phaseAt G lam₀ y g = phaseAt G lam₀ y g') ∧
    ((∀ y, ¬ InSupport G y) → partitionFunction G orderEight = 0) ∧
    (∀ {y₀ : V → ZMod 2}, InSupport G y₀ →
      (∀ s, InSupport G (y₀ + s) ↔ s ∈ radical G) ∧
      partitionFunction G orderEight = (2 : GaussianRat) ^ Fintype.card V *
        star (cutGaussSum G lam₀) * ∑ s : radical G, ipow (phase G lam₀ (y₀ + s))) :=
  ⟨fun hy => exists_phaseVector G h₀ hy, fun y _ _ hgg => phaseAt_eq_of_laplacian_eq G h₀ y hgg,
    fun h => partitionFunction_eq_zero G h₀ h,
    fun hy₀ => ⟨inSupport_add_iff G hy₀, partitionFunction_eq_phaseSum G h₀ hy₀⟩⟩

end Cut

section Parities

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight Finset

/-- **Lemma 50.10 (the two parities).** For a plane multigraph `G`: (i) for every `k ≥ 1` and harmonic
`y_1, …, y_k` the number of edges in all the cuts `δy_j` is even, in particular `t₄` is even for
harmonic `y₀, y₁, y₂, y₃`; (ii) for `y₁, y₂, y₃` in the radical, `t₃` is divisible by four. -/
theorem lemma_50_10_printed :
    ((∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : MultiGraph V E}, G.IsPlane →
        ∀ {ι : Type} [Fintype ι] [Nonempty ι] (y : ι → V → ZMod 2), (∀ j, IsHarmonic G (y j)) →
          Even (univ.filter fun e => ∀ j, cutVec G (y j) e = 1).card) ∧
      FourCutsEven) ∧
    ThreeCutsDivisible := by
  refine ⟨⟨?_, fourCutsEven⟩, threeCutsDivisible⟩
  intro V E _ _ _ G hplane ι _ _ y hy
  exact even_card_cut_all_of_isPlane hplane y hy

end Parities

/-! ### Theorem 50.12 and Lemma 50.16 -/

section Family

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper SymPlGH.Paper.OrderEight

/-- The `r`-tuples of harmonic vectors, counted as vectors of tuples. -/
theorem card_harmonicTuples {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)
    (r : ℕ) :
    Nat.card {k : V → Fin r → ZMod 2 // ∀ i, IsHarmonic G (fun v => k v i)} =
      Nat.card (harmonic G) ^ r := by
  let e : {k : V → Fin r → ZMod 2 // ∀ i, IsHarmonic G (fun v => k v i)} ≃ (Fin r → harmonic G) :=
    { toFun := fun k i => ⟨fun v => k.1 v i, k.2 i⟩
      invFun := fun f => ⟨fun v i => (f i).1 v, fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- **Theorem 50.12 (planar values of `Q_g`).** For every `g` with `g(0) = 0` and every plane
multigraph `G`, loops allowed, `Z_{twq(g)}(G) = Z_{twq(0)}(G) = 2^(r|V|) |Harm(G)|^r`, and the second
equality holds for every multigraph `G`. -/
theorem theorem_50_12_printed {r : ℕ} :
    (∀ {g : (Fin r → ZMod 2) → ZMod 2}, g 0 = 0 →
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
        partitionFunction G (twistedQuad r g) = partitionFunction G (twistedQuad r 0) ∧
        partitionFunction G (twistedQuad r 0) =
          2 ^ (r * Fintype.card V) * (Nat.card (harmonic G) ^ r : ℕ)) ∧
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      partitionFunction G (twistedQuad r 0) =
        2 ^ (r * Fintype.card V) * (Nat.card (harmonic G) ^ r : ℕ)) := by
  have h0 : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      partitionFunction G (twistedQuad r 0) =
        2 ^ (r * Fintype.card V) * (Nat.card (harmonic G) ^ r : ℕ) := fun G => by
    rw [partitionFunction_twistedQuad_zero, card_harmonicTuples]
  exact ⟨fun hg _ _ _ _ _ G hG => ⟨partitionFunction_twistedQuad_eq_of_isPlane hg G hG, h0 G⟩, h0⟩

/-- **Lemma 50.16 (the two matrices at `K₆`).** For `r = 4` and `g(k) = k⁽¹⁾k⁽²⁾k⁽³⁾k⁽⁴⁾`,
`Z_{twq(g)}(K₆) = 2^35 · 197` and `Z_{twq(0)}(K₆) = 2^44`. -/
theorem lemma_50_16_printed :
    partitionFunction completeGraphSix (twistedQuad 4 quarticMonomial) = 2 ^ 35 * 197 ∧
      partitionFunction completeGraphSix (twistedQuad 4 0) = 2 ^ 44 :=
  ⟨partitionFunction_completeGraphSix_quartic, partitionFunction_completeGraphSix_zero⟩

end Family

/-! ### Lemma 50.20 -/

section Third

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight
open SymPlGH.Paper.OrderEightFamily
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

/-- **Lemma 50.20 (the phase, for the family).** Let `L = C^{ε,j,k,l}` and `w₀` a cut character.
(i) The vectors `y` with `L y = l o` form a coset of `Harm(G)`, and the supported ones form a coset
of `Rad_l(G)` or the empty set. (ii) The phase `ψ` is well defined on the supported vectors and
`Z_L(G) = 2^|V| conj F(w₀) ∑_{y supported} i^ψ(y)`. (iii) For every supported `y₀` and
`y₁, y₂, y₃ ∈ Rad_l(G)`, `Δ³ψ(y₀; y₁, y₂, y₃) ≡ t₃ + 2 t₄ (mod 4)`. -/
theorem lemma_50_20_printed {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) (e : ZMod 2) (j : ZMod 4)
    (k l : ZMod 2) :
    ((∃ y₀, IsLapSolution G l y₀ ∧ ∀ s, IsLapSolution G l (y₀ + s) ↔ IsHarmonic G s) ∧
      ((∀ y, ¬ IsSupported G k l y) ∨
        ∃ y₀, ∀ s, IsSupported G k l (y₀ + s) ↔ s ∈ famRadical G l)) ∧
    ((∀ (y : V → ZMod 2) {g g' : V → ZMod 2}, laplacian G g = laplacian G g' →
        famPhaseAt G e j lam₀ y g = famPhaseAt G e j lam₀ y g') ∧
      partitionFunction G (familyMatrix e j k l) = (2 : GaussianRat) ^ Fintype.card V *
        star (cutGaussSum G lam₀) *
          ∑ y ∈ Finset.univ.filter (IsSupported G k l), ipow (famPhase G e j k l lam₀ y)) ∧
    (∀ {x : V → ZMod 2}, IsSupported G k l x → ∀ {y₁ y₂ y₃ : V → ZMod 2},
      y₁ ∈ famRadical G l → y₂ ∈ famRadical G l → y₃ ∈ famRadical G l →
      thirdDiff (famPhase G e j k l lam₀) x y₁ y₂ y₃ =
        (cutCount G ![y₁, y₂, y₃] : ZMod 4) + 2 * (cutCount G ![x, y₁, y₂, y₃] : ZMod 4)) :=
  ⟨family_supported_coset G k l,
    ⟨fun y _ _ hgg => famPhaseAt_eq_of_laplacian_eq G h₀ e j y hgg,
      partitionFunction_family_eq_phaseSum G h₀ e j k l⟩,
    fun hx _ _ _ h₁ h₂ h₃ => thirdDiff_famPhase G h₀ e j hx h₁ h₂ h₃⟩

end Third

/-! ### Lemmas 50.31 and 50.32 -/

section Lists

open SymPlGH SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEight SymPlGH.Paper.OrderEightSteps

/-- **Lemma 50.31 (the cores `E_j`).** Let `M` be a matrix of the lemma with the core
`E_j`, `j ∈ ℤ/4`, whose values of `F₁` and `F₃` are torsion. Then there are bits `α, β, c` and a
function `σ₀` of `x₀, x₁` with `σ₀(0) = 0` such that (PE) holds. Each of the thirty-two matrices
`C^{ε,j',k,l}` is, after the relabelling `(x₀, x₁, x₂) ↦ (x₁, x₀, x₂ + x₀)`, a matrix with the core
`E₁` for `ε = 1` and `E₃` for `ε = -1`. -/
theorem lemma_50_31_printed :
    (∀ {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}, IsQuaternaryTwinnedHadamard M → M o o = 1 →
      ∀ (j : ZMod 4) (σ : Fin 8 ≃ C), σ 0 = o →
        IsLabelledCore M o σ (canonicalCore [j, 1, 2, 2, 0, 0] 8 8) →
        HasTorsionRatios (pendantValue M) → HasTorsionRatios (pathValue M) →
        ∃ α β c : ZMod 2, ∃ σ₀ : ZMod 2 → ZMod 2 → ZMod 2, σ₀ 0 0 = 0 ∧
          FormE (fun x => M (σ x) o) α β c σ₀) ∧
    (∀ (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2),
      familyRelabel 0 = 0 ∧
        IsLabelledCore (family e j k l) 0 familyRelabel
          (canonicalCore [if e = 0 then 1 else 3, 1, 2, 2, 0, 0] 8 8)) := by
  refine ⟨?_, family_cores_E⟩
  intro C _ M o hM h00 j σ hσ hK h1 h3
  exact phases_E hM h00 j σ hσ hK h1 h3

/-- **Lemma 50.32 (the three lists).** (i) A matrix with a core `E_j` and phases as in (PE) is
equivalent to the matrix of its row of the table, which is known. (ii) A matrix with the core `Z`
and phases as in (Za), (Zb) or (Zc) is equivalent to the matrix of its row of the tables. (iii) A
matrix with the core `Z₄` satisfying the conclusions on `μ⁽¹⁾` and `μ⁽²⁾` and the stated exception is
equivalent to one of the table, a rejected matrix. -/
theorem lemma_50_32_printed_core :
    (∀ {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}, IsQuaternaryTwinnedHadamard M → M o o = 1 →
      ∀ (j : ZMod 4) (σ : Fin 8 ≃ C), σ 0 = o →
        IsLabelledCore M o σ (canonicalCore [j, 1, 2, 2, 0, 0] 8 8) →
        ∀ (α β c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
          FormE (fun x => M (σ x) o) α β c σ₀ →
          EquivalentHere M (wordMatrix 8
              (tableRefE j α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).word) ∧
            (tableRefE j α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).IsKnown) ∧
    (∀ {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}, IsQuaternaryTwinnedHadamard M → M o o = 1 →
      ∀ (σ : Fin 8 ≃ C), σ 0 = o → IsLabelledCore M o σ (canonicalCore [1, 0, 2, 2, 0, 0] 8 8) →
      (∀ (α β c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
        FormZa (fun x => M (σ x) o) α β c σ₀ →
        EquivalentHere M (wordMatrix 8
          (tableRefZa α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).word)) ∧
      (∀ (α β γ l c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
        FormZb (fun x => M (σ x) o) α β γ l c σ₀ →
        EquivalentHere M (wordMatrix 8
          (tableRefZb γ l α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).word)) ∧
      (∀ (α β l c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
        FormZc (fun x => M (σ x) o) α β l c σ₀ →
        EquivalentHere M (wordMatrix 8 (tableRefZc α β l c (σ₀ 1 0) (σ₀ 0 1)).word))) ∧
    (∀ {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}, IsQuaternaryTwinnedHadamard M → M o o = 1 →
      ∀ {n : ℕ} [NeZero n], n ≤ 8 → 4 ∣ n → ∀ (σ : Fin n ≃ C), σ 0 = o →
        IsLabelledCore M o σ (canonicalCore [1, 2, 0, 0, 0, 0] 4 n) →
        (KindA (momentZ4 (fun x => M (σ x) o) 1) ∨
          (∃ ε ε', KindB (momentZ4 (fun x => M (σ x) o) 1) ε ε') ∨
          KindC (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)) →
        MuTwoShape (momentZ4 (fun x => M (σ x) o) 2) →
        ExceptionZ4 (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)
          (momentZ4 (fun x => M (σ x) o) 2) →
        ∃ e ∈ tableZ4 n, EquivalentHere M (ofExponents (dkdExponent (coreKx [1, 2, 0, 0, 0, 0] 4 n) e.δ)) ∧
          EquivalentHere (ofExponents (dkdExponent (coreKx [1, 2, 0, 0, 0, 0] 4 n) e.δ))
            (wordMatrix n e.ref.word) ∧ e.ref.IsRejected) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ M o hM h00 j σ hσ hK α β c σ₀ h0 hE
    exact lists_E hM h00 j σ hσ hK α β c σ₀ h0 hE
  · intro C _ M o hM h00 σ hσ hK
    exact lists_Z hM h00 σ hσ hK
  · intro C _ M o hM h00 n _ hn hmn σ hσ hK hkind hmu hexc
    exact lists_Z4 hM h00 hn hmn σ hσ hK hkind hmu hexc

end Lists

end SymPlGH.Paper.PrintedFirstLate
