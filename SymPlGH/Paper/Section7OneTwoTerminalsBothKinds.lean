module

public import SymPlGH.Paper.Section7MomentsAnySides
public import SymPlGH.Paper.OpeningTorsion
public import SymPlGH.Paper.Statement.Gadget
public import SymPlGH.Paper.Statement.LiftTransport
public import SymPlGH.Bridge.PresentationComplexEmbedding
public import SymPlGH.Decision.Even.Sound

/-!
# Corollary 7.4: torsion at one and two terminals, and the moments, in both kinds

Let a twinned Hadamard matrix have finite type.

* `TwinnedHadamard.moments_oneTwoTerminals`: in the nonbipartite kind, for each degree `d ≥ 0` the
  nonzero moments differ by roots of unity (Corollary 7.4(i)), and every gadget with one terminal and
  every gadget with two terminals has a torsion value (Corollary 7.4(ii)).
* `corollary_7_4`: **Corollary 7.4**, both kinds: the nonbipartite clauses (i), (ii), and the bipartite
  clauses (i), (iii) (`TwinnedHadamardBlock.moments_oneTwoTerminals_anySides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open PlanarCounting.Statement

/-- The values of the gadgets of the statement are the marked tensors of the library. -/
theorem gadgetValues_subset_ordinaryMarkedTensors {K C : Type} [Field K] [Fintype C]
    (M : Matrix C C K) (m : ℕ) :
    gadgetValues M m ⊆ SymPlGH.FiniteType.ordinaryMarkedTensors M m := by
  rintro f ⟨V, E, hV, hE, G, ⟨d⟩, rfl⟩
  refine ⟨V, E, hV, hE, toLibGraph G, ⟨TerminalDrawing.toOrdered d⟩, fun _ => M, fun _ => rfl, ?_⟩
  funext x
  simp only [gadgetValue, SymPlGH.boundaryGraphValue, Finset.prod_const_one, one_mul]
  rfl

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar}

/-- The moment of the periodic lift at an embedding is the image of the moment. -/
theorem moment_toOrdinaryLift (T : TwinnedHadamard M) (φ : Qbar →+* ℂ) (a : Fin T.order) (d : ℕ) :
    SymPlGH.Paper.OpeningTorsion.moment (M := Matrix.of M) (ι := φ) (T.toOrdinaryLift φ) a d =
      φ (T.moment a d) := by
  simp only [SymPlGH.Paper.OpeningTorsion.moment, TwinnedHadamard.moment, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  show (if T.twinClass x = a then φ (T.phase x) ^ d else 0) =
    φ (if T.twinClass x = a then T.phase x ^ d else 0)
  split_ifs <;> simp

/-- **Corollary 7.4, nonbipartite kind.** If a twinned Hadamard matrix has finite type, then (i)
for each degree `d ≥ 0` the nonzero moments differ by roots of unity, and (ii) every gadget with
one terminal and every gadget with two terminals has a torsion value. -/
theorem moments_oneTwoTerminals (T : TwinnedHadamard M) (ft : FiniteType (Matrix.of M)) :
    (∀ d : ℕ, HasTorsionRatios fun a => T.moment a d) ∧
      (∀ f ∈ gadgetValues (Matrix.of M) 1, HasTorsionRatios f) ∧
      ∀ f ∈ gadgetValues (Matrix.of M) 2, HasTorsionRatios f := by
  have frt := (finiteType_iff_ordinaryFRT (Matrix.of M)).1 ft
  refine ⟨fun d => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · let φ : Qbar →+* ℂ := SymPlGH.Bridge.qbarComplexEmbedding
    have h := SymPlGH.Paper.OpeningTorsion.ordinary_moments_torsion (T.toOrdinaryLift φ) frt d
    refine SymPlGH.Decision.Even.hasTorsionRatios_of_map φ _ ?_
    have e : (fun a => SymPlGH.Paper.OpeningTorsion.moment (T.toOrdinaryLift φ) a d) =
        fun a => φ (T.moment a d) := funext fun a => moment_toOrdinaryLift T φ a d
    rw [e] at h
    exact h
  · exact SymPlGH.Paper.OpeningTorsion.ordinary_oneTerminal_torsion _ frt f
      (gadgetValues_subset_ordinaryMarkedTensors _ 1 hf)
  · exact SymPlGH.Paper.OpeningTorsion.ordinary_twoTerminal_torsion _ frt f
      (gadgetValues_subset_ordinaryMarkedTensors _ 2 hf)

end TwinnedHadamard

/-- **Corollary 7.4 (torsion at one and two terminals; the moments).** Let a twinned Hadamard
matrix have finite type.
* (i) In either kind, for each degree `d ≥ 0` the nonzero moments of one side differ by roots of
  unity.
* (ii) In the nonbipartite kind, every gadget with one terminal and every gadget with two terminals
  has a torsion value.
* (iii) In the bipartite kind, every gadget with one terminal or with two terminals, on any sides,
  has a torsion value. -/
theorem corollary_7_4 :
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M), FiniteType (Matrix.of M) →
      (∀ d : ℕ, HasTorsionRatios fun a => T.moment a d) ∧
        (∀ f ∈ gadgetValues (Matrix.of M) 1, HasTorsionRatios f) ∧
        ∀ f ∈ gadgetValues (Matrix.of M) 2, HasTorsionRatios f) ∧
    (∀ {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ),
      FiniteTypeBlock (Matrix.of Ψ) →
      (∀ (s : Fin 2) (d : ℕ), HasTorsionRatios fun a => T.sideMoment s a d) ∧
        (∀ (sides : Fin 1 → Fin 2), ∀ f ∈ blockGadgetValues (Matrix.of Ψ) sides,
          HasTorsionRatios f) ∧
        ∀ (sides : Fin 2 → Fin 2), ∀ f ∈ blockGadgetValues (Matrix.of Ψ) sides,
          HasTorsionRatios f) :=
  ⟨fun T ft => T.moments_oneTwoTerminals ft,
    fun T ft => TwinnedHadamardBlock.moments_oneTwoTerminals_anySides T ft⟩

end SymPlGH.Paper
