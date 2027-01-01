module

public import SymPlGH.Even.Direct.Replay.ReplaySize
public import SymPlGH.Complexity.PolynomialGrowthAlgebra
public import SymPlGH.Util.SharedFacts
public import Mathlib.Data.Nat.Size

/-!
# The replay states have polynomial size

Lemma 14.23 (the program and its wiring record have size polynomial in the
entrance) and Lemma 14.34. A state of the replay of `x` with the counts of Lemma 14.23 at a half
step `h ≤ 2·|trace|` (`ReplayBounds`) and its numbers below its number bound has at most `replaySizeBound x` bits
(`directState_size_le`): its objects are bounded by the measure, its names by the name bound, its word lengths by the
length of its program, and `macroState_size_le` gives the bits. When the measure and the name bits of the seed, the
length of the schedule and the darts of the input are polynomial in the size of the input, so is `replaySizeBound`
(`polynomiallyBounded_replaySizeBound`): the replay states fit a fixed polynomial bound.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The object count is at most the state measure. -/
theorem objectCount_le_measure (s : DirectState MacroState G k) : s.1.objectCount ≤ stateMeasure s :=
  Nat.le_add_right _ _

/-- The decoder node count is at most the object count. -/
theorem decoderNodeCount_le (m : MacroState) : T.decoderNodeCount m.1 ≤ m.objectCount := by
  unfold ReplayTable.decoderNodeCount
  exact (List.length_filter_le _ _).trans (by unfold MacroState.objectCount; omega)

/-- The physical node count is at most the object count. -/
theorem physNodeCount_le (m : MacroState) : T.physNodeCount m.1 ≤ m.objectCount := by
  unfold ReplayTable.physNodeCount
  exact (List.length_filter_le _ _).trans (by unfold MacroState.objectCount; omega)

omit [Field K] [StarRing K] in
/-- The macro size is at most the object count. -/
theorem macroSize_le_objectCount (m : MacroState) : m.1.macroSize ≤ m.objectCount := by
  unfold Macro.macroSize MacroState.objectCount
  omega

/-- The bound on the measure of a state at a half step at most `H`. -/
def ReplayTable.measureMax (c n H : ℕ) (s₀ : DirectState MacroState G k) : ℕ :=
  stateMeasure s₀ + c * H * T.countBase c n H s₀ ^ 3

/-- The bound on the bits of the names of a state at a half step at most `H`. -/
def ReplayTable.nameBitsMax (c n H : ℕ) (s₀ : DirectState MacroState G k) : ℕ :=
  Nat.size s₀.1.nameBound + 3 + c * T.countBase c n H s₀ ^ 2 + 4 * H + 1

/-- **The bound on the bits of a replay state** at a half step at most `H`. -/
def ReplayTable.replaySizeBound (Λ c n H : ℕ) (s₀ : DirectState MacroState G k) : ℕ :=
  2 * (1000 * (T.measureMax c n H s₀ + 1) ^ 2 *
    (T.nameBitsMax c n H s₀ + 2 * T.measureMax c n H s₀ + Nat.size Λ + 4)) + 1 + T.measureMax c n H s₀

variable {T}

/-- The size is monotone. -/
alias replayNatSize_mono := Nat.size_le_size

/-- The size of a sum is at most the sum of the sizes plus one. -/
theorem replayNatSize_add_le (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  have := SymPlGH.natBitEncoding_size_add_le a b
  simpa [natBitEncoding_size_eq_natSize] using this

/-- The size of a product is at most the sum of the sizes. -/
alias replayNatSize_mul_le := SymPlGH.Shared.size_mul_le'

/-- **The bits of a replay state** (for Lemma 14.13): a state with the counts at a half step `h ≤ H`, its
numbers below the bound on the numbers of the run at `h` and at most one entry of its nesting record per port has at
most `replaySizeBound` bits. -/
theorem directState_size_le (Λ c n H : ℕ) (s₀ : DirectState MacroState G k) {h : ℕ} (hh : h ≤ H)
    {s : DirectState MacroState G k} (b : ReplayBounds T c n H s₀ h s)
    (numbers : s.1.NumbersBelow (T.numberMax Λ c n H s₀ h))
    (nested : s.1.nesting.length ≤ (portList s.1.1.2.2).length) :
    (directStateBits macroStateBits G k).size s ≤ T.replaySizeBound Λ c n H s₀ := by
  -- the measure
  have hμ : stateMeasure s ≤ T.measureMax c n H s₀ := by
    unfold ReplayTable.measureMax
    exact b.size.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)) _)
  have hO : s.1.objectCount ≤ T.measureMax c n H s₀ := (objectCount_le_measure s).trans hμ
  -- the bits of the bound on the names
  set X := s₀.1.nameBound + 1 + c * T.countBase c n H s₀ ^ 2
  have hX5 : Nat.size (X * 11 ^ h) ≤ T.nameBitsMax c n H s₀ := by
    have s1 : Nat.size (X * 11 ^ h) ≤ Nat.size (X * 11 ^ H) :=
      replayNatSize_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hh))
    have s2 : Nat.size (X * 11 ^ H) ≤ Nat.size X + (H * Nat.size 11 + 1) :=
      (replayNatSize_mul_le _ _).trans (Nat.add_le_add_left (natSize_pow_le 11 H) _)
    have s3 : Nat.size X ≤ Nat.size (s₀.1.nameBound + 1) + Nat.size (c * T.countBase c n H s₀ ^ 2) + 1 :=
      replayNatSize_add_le _ _
    have s4 : Nat.size (s₀.1.nameBound + 1) ≤ Nat.size s₀.1.nameBound + Nat.size 1 + 1 := replayNatSize_add_le _ _
    have s5 : Nat.size (c * T.countBase c n H s₀ ^ 2) ≤ c * T.countBase c n H s₀ ^ 2 := natSize_le_self _
    have s6 : Nat.size 11 = 4 := by decide
    have s7 : Nat.size 1 = 1 := by decide
    unfold ReplayTable.nameBitsMax
    rw [s6] at s2
    rw [s7] at s4
    omega
  -- the bits of the bound on the numbers
  have hB : Nat.size (T.numberMax Λ c n H s₀ h) ≤
      T.nameBitsMax c n H s₀ + 2 * T.measureMax c n H s₀ + Nat.size Λ + 3 := by
    have hM : stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3 ≤ T.measureMax c n H s₀ := by
      unfold ReplayTable.measureMax
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)) _
    have t1 := replayNatSize_add_le (X * 11 ^ h + 2 ^ (stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3)) Λ
    have t2 := replayNatSize_add_le (X * 11 ^ h) (2 ^ (stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3))
    have t3 : Nat.size (2 ^ (stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3)) ≤
        (stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3) * Nat.size 2 + 1 := natSize_pow_le 2 _
    have t4 : Nat.size 2 = 2 := by decide
    rw [t4] at t3
    show Nat.size (X * 11 ^ h + 2 ^ (stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3) + Λ) ≤ _
    omega
  -- assemble
  have hm := macroState_size_le s.1 numbers nested
  have hsize : (directStateBits macroStateBits G k).size s =
      2 * macroStateBits.size s.1 + 1 + (scalarLedgerBits G k).size s.2 := by
    simp only [directStateBits, prodBitEncoding_size]
  have hled : (scalarLedgerBits G k).size s.2 ≤ T.measureMax c n H s₀ := by
    refine le_trans ?_ hμ
    unfold stateMeasure; omega
  rw [hsize]
  unfold ReplayTable.replaySizeBound
  have hm' : macroStateBits.size s.1 ≤ 1000 * (T.measureMax c n H s₀ + 1) ^ 2 *
      (T.nameBitsMax c n H s₀ + 2 * T.measureMax c n H s₀ + Nat.size Λ + 4) := by
    refine hm.trans ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  omega

/-- **The bound on the bits of the replay states is polynomial** in the size of the input
(Lemma 14.23), when the measure
and the name bits of the seed, the length of the schedule and the second component of the input measure are. -/
theorem polynomiallyBounded_replaySizeBound {α : Type} (size : α → ℕ) (Λ c : ℕ) (n H : α → ℕ)
    (s₀ : α → DirectState MacroState G k)
    (hn : PolynomiallyBoundedBy n size) (hH : PolynomiallyBoundedBy H size)
    (hS : PolynomiallyBoundedBy (fun a => stateMeasure (s₀ a)) size)
    (hN : PolynomiallyBoundedBy (fun a => Nat.size (s₀ a).1.nameBound) size) :
    PolynomiallyBoundedBy (fun a => T.replaySizeBound Λ c (n a) (H a) (s₀ a)) size := by
  have hD : PolynomiallyBoundedBy (fun a => T.decoderNodeCount (s₀ a).1.1) size :=
    hS.mono_output fun a => (decoderNodeCount_le T (s₀ a).1).trans (objectCount_le_measure (s₀ a))
  have hP : PolynomiallyBoundedBy (fun a => T.physNodeCount (s₀ a).1.1) size :=
    hS.mono_output fun a => (physNodeCount_le T (s₀ a).1).trans (objectCount_le_measure (s₀ a))
  have hc := PolynomiallyBoundedBy.const (source := size) c
  have h1 := PolynomiallyBoundedBy.const (source := size) 1
  have h2 := PolynomiallyBoundedBy.const (source := size) 2
  have hLM : PolynomiallyBoundedBy (fun a => T.leafMax (s₀ a) (H a)) size := hD.add (h2.mul hH)
  have hPM : PolynomiallyBoundedBy (fun a => T.physMax c (n a) (s₀ a) (H a)) size :=
    hP.add ((hc.mul hH).mul (((hn.add hD).add (h2.mul hH)).add h1))
  have hA : PolynomiallyBoundedBy (fun a => (s₀ a).1.1.macroSize) size :=
    hS.mono_output fun a => (macroSize_le_objectCount (s₀ a).1).trans (objectCount_le_measure (s₀ a))
  have hMM : PolynomiallyBoundedBy (fun a => T.macroMax c (n a) (s₀ a) (H a)) size :=
    hA.add ((hc.mul hH).mul ((((hn.add hPM).add hLM).add h1).pow 2))
  have hQ : PolynomiallyBoundedBy (fun a => T.countBase c (n a) (H a) (s₀ a)) size :=
    (((hn.add hPM).add hLM).add hMM).add h1
  have hM : PolynomiallyBoundedBy (fun a => T.measureMax c (n a) (H a) (s₀ a)) size :=
    hS.add ((hc.mul hH).mul (hQ.pow 3))
  have hNB : PolynomiallyBoundedBy (fun a => T.nameBitsMax c (n a) (H a) (s₀ a)) size :=
    (((hN.add (PolynomiallyBoundedBy.const 3)).add (hc.mul (hQ.pow 2))).add
      ((PolynomiallyBoundedBy.const 4).mul hH)).add h1
  exact ((h2.mul (((PolynomiallyBoundedBy.const 1000).mul ((hM.add h1).pow 2)).mul
    (((hNB.add (h2.mul hM)).add (PolynomiallyBoundedBy.const (Nat.size Λ))).add
      (PolynomiallyBoundedBy.const 4)))).add h1).add hM

end SymPlGH.Record.Direct
