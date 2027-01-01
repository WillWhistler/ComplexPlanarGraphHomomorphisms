module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixProductFiberMomentCorrect
public import SymPlGH.Problem.GraphMatrix.GraphMatrixOutputSize
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Recovering a fibre in two axes of a three-variable moment system

A sample has one positive power of each of three product markers.
The physical list order is third exponent, second exponent, first
exponent. The standard one-variable inverse is applied to an inner
row and its selected coefficient is retained. Then it is applied to
each middle row, retaining its selected coefficient, and finally to
the third row. All arithmetic uses the supplied exact field.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

noncomputable section

/-- A nonzero candidate row and the position of the selected value. -/
abbrev MomentAxisSelection (K : Type) := List K × ℕ

/-- The selected first and second rows, third row, and nested samples. -/
abbrev ThreeMomentRecoveryInput (K : Type) :=
  (MomentAxisSelection K × MomentAxisSelection K) × (List K × List (List (List K)))

abbrev GraphMatrixBGThreeMomentRecovery.V {d : ℕ} (P : Presentation d) := listBitEncoding P.bitEncoding
open GraphMatrixBGThreeMomentRecovery
abbrev GraphMatrixBGThreeMomentRecovery.VV {d : ℕ} (P : Presentation d) := listBitEncoding (V P)
abbrev VVV {d : ℕ} (P : Presentation d) := listBitEncoding (VV P)
abbrev GraphMatrixBGThreeMomentRecovery.Axis {d : ℕ} (P : Presentation d) := prodBitEncoding (V P) natBitEncoding
abbrev TwoAxes {d : ℕ} (P : Presentation d) := prodBitEncoding (Axis P) (Axis P)

/-- The proof-erased word for a complete three-variable inverse problem. -/
def Presentation.threeMomentRecoveryInputEncoding {d : ℕ} (P : Presentation d) :
    BitEncoding (ThreeMomentRecoveryInput P.K) :=
  prodBitEncoding (TwoAxes P) (prodBitEncoding (V P) (VVV P))

def selectedMomentCoefficientProgram {d : ℕ} (P : Presentation d) :
    Program (MomentAxisSelection P.K × List P.K) P.K
      (prodBitEncoding (Axis P) (V P)) P.bitEncoding := by
  let axis := projectFirst (Axis P) (V P)
  let nodes := (projectFirst (V P) natBitEncoding).comp axis
  let index := (projectSecond (V P) natBitEncoding).comp axis
  let moments := projectSecond (Axis P) (V P)
  let weights := P.positiveMomentCountRecoveryProgram.comp (nodes.fanout moments)
  exact (selectFramedListGetD P.bitEncoding 0).comp (index.fanout weights)

private theorem selectedMomentCoefficientProgram_run
    {d : ℕ} (P : Presentation d) (nodes : List P.K) (index : ℕ) (moments : List P.K) :
    (selectedMomentCoefficientProgram P).run ((nodes, index), moments) =
      ((P.positiveMomentCountRecoveryProgram.run (nodes, moments))[index]?).getD 0 := by
  simp [selectedMomentCoefficientProgram]

private theorem selectedMomentCoefficientProgram_correct
    {d : ℕ} (P : Presentation d) {Ω : Type*} [Fintype Ω]
    (node weight : Ω → P.K) (nodes : List P.K) (selected : Fin nodes.length)
    (hnodup : nodes.Nodup) (hcover : ∀ a, node a ∈ nodes)
    (hnonzero : ∀ v ∈ nodes, v ≠ 0) :
    (selectedMomentCoefficientProgram P).run
      ((nodes, selected.val), List.ofFn fun j : Fin nodes.length =>
        ∑ a, weight a * node a ^ (j.val + 1)) =
      momentFiberWeight node weight (nodes.get selected) := by
  rw [selectedMomentCoefficientProgram_run,
    P.positiveMomentCountRecoveryProgram_correct node weight nodes hnodup
      (fun a _ => hcover a) hnonzero]
  simp [selected.isLt]

def twoSelectedMomentCoefficientsProgram {d : ℕ} (P : Presentation d) :
    Program ((MomentAxisSelection P.K × MomentAxisSelection P.K) × List (List P.K)) P.K
      (prodBitEncoding (TwoAxes P) (VV P)) P.bitEncoding := by
  let axes := projectFirst (TwoAxes P) (VV P)
  let first := (projectFirst (Axis P) (Axis P)).comp axes
  let second := (projectSecond (Axis P) (Axis P)).comp axes
  let moments := projectSecond (TwoAxes P) (VV P)
  let sliced := (retainedWordRow (selectedMomentCoefficientProgram P)).comp (first.fanout moments)
  exact (selectedMomentCoefficientProgram P).comp (second.fanout sliced)

private theorem twoSelectedMomentCoefficientsProgram_run
    {d : ℕ} (P : Presentation d)
    (first second : MomentAxisSelection P.K) (moments : List (List P.K)) :
    (twoSelectedMomentCoefficientsProgram P).run ((first, second), moments) =
      (selectedMomentCoefficientProgram P).run
        (second, moments.map (fun row => (selectedMomentCoefficientProgram P).run (first, row))) := by
  simp [twoSelectedMomentCoefficientsProgram, retainedWordRow_run]

/-- Select two known marker values, then recover all exact coefficients
of the third marker. Each subprogram handles its own candidate row. -/
def Presentation.threeMomentRecoveryProgram {d : ℕ} (P : Presentation d) :
    Program (ThreeMomentRecoveryInput P.K) (List P.K)
      P.threeMomentRecoveryInputEncoding (V P) := by
  let axes := projectFirst (TwoAxes P) (prodBitEncoding (V P) (VVV P))
  let tail := projectSecond (TwoAxes P) (prodBitEncoding (V P) (VVV P))
  let nodes := (projectFirst (V P) (VVV P)).comp tail
  let rows := (projectSecond (V P) (VVV P)).comp tail
  let sliced := (retainedWordRow (twoSelectedMomentCoefficientsProgram P)).comp (axes.fanout rows)
  exact P.positiveMomentCountRecoveryProgram.comp (nodes.fanout sliced)

private theorem threeMomentRecoveryProgram_run
    {d : ℕ} (P : Presentation d) (first second : MomentAxisSelection P.K)
    (third : List P.K) (rows : List (List (List P.K))) :
    P.threeMomentRecoveryProgram.run ((first, second), (third, rows)) =
      P.positiveMomentCountRecoveryProgram.run
        (third, rows.map (fun slab => (twoSelectedMomentCoefficientsProgram P).run ((first, second), slab))) := by
  change P.positiveMomentCountRecoveryProgram.run
    (third, (retainedWordRow (twoSelectedMomentCoefficientsProgram P)).run ((first, second), rows)) = _
  rw [retainedWordRow_run]

/-- The sample order is third exponent, second exponent, first exponent.
The first sample of every row uses exponent one. -/
def threeMomentSamples {K Ω : Type*} [Field K] [Fintype Ω]
    (node₁ node₂ node₃ weight : Ω → K) (length₁ length₂ length₃ : ℕ) :
    List (List (List K)) :=
  List.ofFn fun k : Fin length₃ =>
    List.ofFn fun j : Fin length₂ =>
      List.ofFn fun i : Fin length₁ =>
        ∑ a, weight a * node₁ a ^ (i.val + 1) * node₂ a ^ (j.val + 1) * node₃ a ^ (k.val + 1)

/-- Joint fibre coefficients for the two selected marker values and
every value in the third displayed candidate row. -/
def threeMomentSelectedWeights {K Ω : Type*} [Field K] [Fintype Ω]
    (node₁ node₂ node₃ weight : Ω → K) (a₁ a₂ : K) (nodes₃ : List K) :
    List K :=
  List.ofFn fun i : Fin nodes₃.length =>
    momentFiberWeight node₃
      (fun a => if node₁ a = a₁ ∧ node₂ a = a₂ then weight a else 0) (nodes₃.get i)

/-- The paid inverse returns the joint coefficients even when different
configurations have identical marker triples or some candidates are
unattained. -/
theorem Presentation.threeMomentRecoveryProgram_correct
    {d : ℕ} (P : Presentation d) {Ω : Type*} [Fintype Ω]
    (node₁ node₂ node₃ weight : Ω → P.K)
    (nodes₁ nodes₂ nodes₃ : List P.K)
    (selected₁ : Fin nodes₁.length) (selected₂ : Fin nodes₂.length)
    (unique₁ : nodes₁.Nodup) (unique₂ : nodes₂.Nodup) (unique₃ : nodes₃.Nodup)
    (cover₁ : ∀ a, node₁ a ∈ nodes₁) (cover₂ : ∀ a, node₂ a ∈ nodes₂) (cover₃ : ∀ a, node₃ a ∈ nodes₃)
    (nonzero₁ : ∀ v ∈ nodes₁, v ≠ 0) (nonzero₂ : ∀ v ∈ nodes₂, v ≠ 0) (nonzero₃ : ∀ v ∈ nodes₃, v ≠ 0) :
    P.threeMomentRecoveryProgram.run
      (((nodes₁, selected₁.val), (nodes₂, selected₂.val)),
        (nodes₃, threeMomentSamples node₁ node₂ node₃ weight nodes₁.length nodes₂.length nodes₃.length)) =
      threeMomentSelectedWeights node₁ node₂ node₃ weight
        (nodes₁.get selected₁) (nodes₂.get selected₂) nodes₃ := by
  let a₁ := nodes₁.get selected₁
  let a₂ := nodes₂.get selected₂
  let w₁ (a : Ω) := if node₁ a = a₁ then weight a else 0
  let w₁₂ (a : Ω) := if node₁ a = a₁ ∧ node₂ a = a₂ then weight a else 0
  have hfirst (j : Fin nodes₂.length) (k : Fin nodes₃.length) :
      (selectedMomentCoefficientProgram P).run
        ((nodes₁, selected₁.val), List.ofFn fun i : Fin nodes₁.length =>
          ∑ a, weight a * node₁ a ^ (i.val + 1) * node₂ a ^ (j.val + 1) * node₃ a ^ (k.val + 1)) =
      ∑ a, (w₁ a * node₃ a ^ (k.val + 1)) * node₂ a ^ (j.val + 1) := by
    let base (a : Ω) := weight a * node₃ a ^ (k.val + 1) * node₂ a ^ (j.val + 1)
    have hrows :
        (List.ofFn fun i : Fin nodes₁.length =>
          ∑ a, weight a * node₁ a ^ (i.val + 1) * node₂ a ^ (j.val + 1) * node₃ a ^ (k.val + 1)) =
        List.ofFn fun i : Fin nodes₁.length => ∑ a, base a * node₁ a ^ (i.val + 1) := by
      apply List.ofFn_inj.mpr
      funext i
      apply Finset.sum_congr rfl
      intro a _
      dsimp [base]
      ring
    rw [hrows, selectedMomentCoefficientProgram_correct P node₁ base nodes₁ selected₁
      unique₁ cover₁ nonzero₁]
    unfold momentFiberWeight
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    change (if node₁ a = a₁ then base a else 0) =
      (w₁ a * node₃ a ^ (k.val + 1)) * node₂ a ^ (j.val + 1)
    by_cases h : node₁ a = a₁ <;> simp [w₁, base, h]
  have hsecond (k : Fin nodes₃.length) :
      (twoSelectedMomentCoefficientsProgram P).run
        (((nodes₁, selected₁.val), (nodes₂, selected₂.val)),
          List.ofFn fun j : Fin nodes₂.length =>
            List.ofFn fun i : Fin nodes₁.length =>
              ∑ a, weight a * node₁ a ^ (i.val + 1) * node₂ a ^ (j.val + 1) * node₃ a ^ (k.val + 1)) =
      ∑ a, w₁₂ a * node₃ a ^ (k.val + 1) := by
    rw [twoSelectedMomentCoefficientsProgram_run, List.map_ofFn]
    simp only [Function.comp_def]
    have hrow :
        (List.ofFn fun j : Fin nodes₂.length =>
          (selectedMomentCoefficientProgram P).run
            ((nodes₁, selected₁.val), List.ofFn fun i : Fin nodes₁.length =>
              ∑ a, weight a * node₁ a ^ (i.val + 1) * node₂ a ^ (j.val + 1) * node₃ a ^ (k.val + 1))) =
        List.ofFn fun j : Fin nodes₂.length => ∑ a,
          (w₁ a * node₃ a ^ (k.val + 1)) * node₂ a ^ (j.val + 1) :=
      List.ofFn_inj.mpr (funext (fun j => hfirst j k))
    change (selectedMomentCoefficientProgram P).run ((nodes₂, selected₂.val), _) = _
    rw [hrow, selectedMomentCoefficientProgram_correct P node₂
      (fun a => w₁ a * node₃ a ^ (k.val + 1)) nodes₂ selected₂ unique₂ cover₂ nonzero₂]
    unfold momentFiberWeight
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h₁ : node₁ a = a₁ <;> by_cases h₂ : node₂ a = a₂ <;>
      simp [w₁, w₁₂, a₁, a₂] at h₁ h₂ ⊢ <;> simp [h₁, h₂]
  rw [threeMomentRecoveryProgram_run, threeMomentSamples, List.map_ofFn]
  simp only [Function.comp_def]
  have hrow :
      (List.ofFn fun k : Fin nodes₃.length =>
        (twoSelectedMomentCoefficientsProgram P).run
          (((nodes₁, selected₁.val), (nodes₂, selected₂.val)),
            List.ofFn fun j : Fin nodes₂.length =>
              List.ofFn fun i : Fin nodes₁.length =>
                ∑ a, weight a * node₁ a ^ (i.val + 1) * node₂ a ^ (j.val + 1) * node₃ a ^ (k.val + 1))) =
      List.ofFn fun k : Fin nodes₃.length => ∑ a, w₁₂ a * node₃ a ^ (k.val + 1) :=
    List.ofFn_inj.mpr (funext hsecond)
  change P.positiveMomentCountRecoveryProgram.run (nodes₃, _) = _
  rw [hrow]
  exact P.positiveMomentCountRecoveryProgram_correct node₃ w₁₂ nodes₃ unique₃
    (fun a _ => cover₃ a) nonzero₃

end
end SymPlGH.Statement
