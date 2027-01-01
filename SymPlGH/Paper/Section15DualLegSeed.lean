module

public import SymPlGH.Paper.Section15StepsSeedTransparent
public import SymPlGH.Paper.Section15StepsLegCupFacts
public import SymPlGH.Paper.Section15DualLegCharts

/-!
# Lemma 15.17(a): the seeds of the strings of legs for the dual leg

At the charts `K′ = dualLegCharts M` the leg is `Vᵛ` and its dual is `V`. The seed of the letter `b` of `K′` is the
seed of the letter `!b` of the shore: `w̃̄` on the leg `Vᵛ`, `w̃` on its dual `V`. The blocks of the passages through
`Vᵛ` are the transposes of those through `V` (the mate), and these blocks are self-adjoint, so `Bᵀ w̃̄` is the
conjugate of `B w̃`: the seeds are again transparent, letter by letter and for the coarse label wires.

* `Corner.legSeedK'`, `Corner.strSeedK'`, `Corner.stringSeedAtK'`: the seed of a letter, of a string, and the seed
  `p_c ⊗ w̃_T` of a string at a place, for the charts `K′`.
* `legSeedK'_transparent`, `strSeedK'_transparent`: the seeds are transparent for the passages through the legs of
  `K′` and through the strings of legs of `K′`.
* `seedCoarse_statementK'`, `seedCoarseK'`: the seed of every string of legs of `K′` is transparent for the coarse
  label wires, `(ξ ⊗ w̃_T) · η = ξ η ⊗ w̃_T`.
* `legSeedK'_ne_of_seed`: a nonzero seed of a string of two letters has a nonzero leg seed and a nonzero place.

Paper: Lemma 15.17(a); Lemma 15.39; Lemma 15.45.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-! ### The seeds -/

/-- **The seed of the letter `b` of the charts `K′`**: `w̃̄` on the leg `Vᵛ` (`b = true`), `w̃` on its dual `V`. -/
def Corner.legSeedK' (M : pair.ShoreMatrices C finite charts) (b : Bool) : Fin q → ℂ :=
  fun x => if b then star (Corner.legSeed M x) else Corner.legSeed M x

/-- **The seed on every letter of a string of legs of `K′`.** -/
def Corner.strSeedK' (M : pair.ShoreMatrices C finite charts) : (T : List Bool) → strType q T → ℂ
  | [] => fun _ => 1
  | b :: T => fun y => Corner.legSeedK' M b y.1 * Corner.strSeedK' M T y.2

/-- **The seed `w̃_T = p_c ⊗ w̃̄ ⊗ ⋯` of a string of legs of `K′`** at a place `p_c` of the lists of both coarse label
wires. -/
def Corner.stringSeedAtK' (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
    (pc : (shoreFamily M).Tup sort → ℂ) (T : List Bool) : (shoreFamily M).Tup sort × strType q T → ℂ :=
  fun z => pc z.1 * Corner.strSeedK' M T z.2

/-- The seed of a letter of `K′` is the seed of the other letter of the shore. -/
theorem Corner.legSeedK'_eq (M : pair.ShoreMatrices C finite charts) (b : Bool) :
    Corner.legSeedK' M b = fun x => if !b then Corner.legSeed M x else star (Corner.legSeed M x) := by
  funext x; cases b <;> rfl

/-! ### Transparency -/

/-- **The seed of a leg of `K′` is transparent**: `w̃̄` for the passages through `Vᵛ`, `w̃` through `V`. -/
theorem legSeedK'_transparent (M : pair.ShoreMatrices C finite charts) (b s : Bool) :
    Transparent (((dualLegCharts M).legCarrier b).pass s) (Corner.legSeedK' M b) := by
  rw [Corner.legSeedK'_eq]
  exact legSeed_transparent M (!b) s

/-- **The seed of a string of legs of `K′` is transparent** for the passages through the string, letter by letter. -/
theorem strSeedK'_transparent (M : pair.ShoreMatrices C finite charts) :
    ∀ (T : List Bool) (s : Bool), Transparent (((dualLegCharts M).strCarrier T).pass s) (Corner.strSeedK' M T)
  | [], s => transparent_of_trivial (fun a b => CodeFamily.Carrier.unitC_block (F := shoreFamily M) s a b) _
  | b :: T, s => transparent_successiveCarrier (c := ((dualLegCharts M).legCarrier b).pass s)
      (c' := ((dualLegCharts M).strCarrier T).pass s)
      (v := Corner.legSeedK' M b) (w := Corner.strSeedK' M T)
      (legSeedK'_transparent M b s) (strSeedK'_transparent M T s)

/-- **The seeds of the strings of legs of `K′` are transparent for the coarse label wires**: the right action of
`η` on `ξ ⊗ w̃_T` is `ξ η ⊗ w̃_T`. -/
def seedCoarse_statementK' (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) : Prop :=
  ∀ (T : List Bool) (ξ η : CodeFamily.Tup (shoreFamily M) sort → ℂ),
    adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T) η *ᵥ
        (fun z => ξ z.1 * Corner.strSeedK' M T z.2) =
      fun z => (shoreFamily M).frameProd sort ξ η z.1 * Corner.strSeedK' M T z.2

/-- **`seedCoarse_statementK'`**: the seed of every string of legs of `K′` is transparent for the coarse label
wires. -/
theorem seedCoarseK' (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) :
    seedCoarse_statementK' M sort := by
  intro T ξ η
  have hh : ∀ (i : Fin N) (a c : (shoreFamily M).X (sort i)),
      (passageBlock (((dualLegCharts M).strCarrier T).pass (sort i)) a c)ᴴ =
        passageBlock (((dualLegCharts M).strCarrier T).pass (sort i)) a c :=
    fun i a c => ((((dualLegCharts M).strCarrier T).magic (sort i)).hermitian a c).eq
  have hc := cableBlocks_adjoint_transparent (Corner.strSeedK' M T)
    (fun i => ((dualLegCharts M).strCarrier T).pass (sort i)) hh
    (fun i => strSeedK'_transparent M T (sort i))
  funext ⟨g, z⟩
  simp only [adjRight, rightActM, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, CodeFamily.frameProd]
  have key : ∀ (s b : CodeFamily.Tup (shoreFamily M) sort),
      ∑ z', star ((shoreFamily M).framePassage ((dualLegCharts M).strCarrier T) sort (z', b) (s, z)) *
        Corner.strSeedK' M T z' = if b = s then Corner.strSeedK' M T z else 0 := by
    intro s b
    have e := congrFun (hc b s) z
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] at e
    refine e.trans ?_
    split_ifs <;> rfl
  calc ∑ x, ∑ z', (∑ s, (shoreFamily M).frameMul sort g (x, s) *
        ∑ b, star ((shoreFamily M).framePassage ((dualLegCharts M).strCarrier T) sort (z', b) (s, z)) * η b) *
          (ξ x * Corner.strSeedK' M T z')
      = ∑ x, ∑ s, ∑ b, (shoreFamily M).frameMul sort g (x, s) * ξ x * η b *
          ∑ z', star ((shoreFamily M).framePassage ((dualLegCharts M).strCarrier T) sort (z', b) (s, z)) *
            Corner.strSeedK' M T z' := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z' _ => by ring
    _ = _ := by
        simp only [key, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]

/-- **The transparency of the seed for the coarse label wires, at the units of the list algebra** (the hypothesis
of the passage of a seed by a lift): `(p_c ⊗ w̃_T) · e_a = p_c e_a ⊗ w̃_T`. -/
theorem seedCoarseK'_single (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
    (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (T : List Bool) (a : CodeFamily.Tup (shoreFamily M) sort) :
    adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T) (Pi.single a 1) *ᵥ
        (fun z => pc z.1 * Corner.strSeedK' M T z.2) =
      fun z => (shoreFamily M).frameProd sort pc (Pi.single a 1) z.1 * Corner.strSeedK' M T z.2 :=
  seedCoarseK' M sort T pc (Pi.single a 1)

/-! ### Nonzero seeds -/

/-- **A nonzero seed of a string of two letters of `K′`** has a nonzero leg seed and a nonzero place. -/
theorem legSeedK'_ne_of_seed (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (b b' : Bool)
    (h : Corner.stringSeedAtK' M sort pc [b, b'] ≠ 0) : Corner.legSeed M ≠ 0 ∧ pc ≠ 0 := by
  refine ⟨fun hl => h ?_, fun hp => h ?_⟩
  · funext z
    cases b <;> simp [Corner.stringSeedAtK', Corner.strSeedK', Corner.legSeedK', hl]
  · funext z
    simp [Corner.stringSeedAtK', hp]

end SymPlGH.Paper.Section15Steps
