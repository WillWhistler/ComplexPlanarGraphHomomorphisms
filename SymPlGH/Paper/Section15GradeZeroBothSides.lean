module

public import SymPlGH.Paper.Section15GradeZeroSortedStrings
public import SymPlGH.Paper.Section15GradeZeroRealisableActual
public import SymPlGH.Paper.Section15StepsLiftsMapRule

/-!
# Lemma 15.31 (Step 6) for strings with letters of both sides, and Lemma 15.41 (Step 8)

Let the passages of the two sides through a wire `T` have Hermitian entries and satisfy the Yang–Baxter relation with
the passage of Step 1. Carrying the letters of `F_R` to the left of the letters of `F_L`, one exchange of adjacent
letters at a time, carries the passage of a string through `T` and its part of grade zero to those of the exchanged
string (`letterSwapAt_natural`, `swap_gradeZeroProj`), and a string whose letters of `F_R` come first passes `v` as its two
parts of one side do (`neutral_sorted`). So (15.neutral) for the strings of one side gives (15.neutral) for every
string (`neutral_of_sides`). With (15.keeps) from the transparent vector this is the second half of Lemma 15.31
(`fineNeutral_bothSides`); with the first half (`fineNeutral_oneSide`) it is the printed statement of Lemma 15.31
(`fineNeutralPrinted`), and the map rule (15.maprule) of Lemma 15.41 follows (`mapRule`). The first half holds for
a wire that the fine classes of one side pass (`FineSidesWire.fineNeutral_oneSide`); with the second half this is
Lemma 15.31 as printed (`lemma_15_31_printed`).

* `neutral_of_sides`: (15.neutral) for every string from (15.neutral) for the strings of one side.
* `fineNeutral_bothSides`, `fineNeutralPrinted`, `lemma_15_31_printed`, `mapRule`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

/-- **(15.neutral) for every string**: if the passages `c` of the two sides through `T` have Hermitian entries and
satisfy the Yang–Baxter relation with the passage of Step 1, and the part of grade zero of every string of one side
passes `v` up to a unitary, then so does the part of grade zero of every string. -/
theorem neutral_of_sides {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
    (herm : ∀ b a a', (passageBlock (c b) a a').IsHermitian)
    (yb : ProbeHalfBraid (finePass d false true) (c false) (c true)) (v : Tw → ℂ)
    (one : ∀ (b : Bool) (L : List FineLetter), (∀ l ∈ L, l.1 = b) →
      NeutralRelation (gradeZeroProj d L) (stringPass d c L) v) :
    ∀ L : List FineLetter, NeutralRelation (gradeZeroProj d L) (stringPass d c L) v :=
  induction_of_swap (Pr := fun L => NeutralRelation (gradeZeroProj d L) (stringPass d c L) v)
    (fun A B hA hB => neutral_sorted c v one A B hA hB)
    (fun A du₁ du₂ B h => neutral_of_intertwine (letterSwapAt_unitary d du₁ du₂ B A).1 (letterSwapAt_unitary d du₁ du₂ B A).2
      (letterSwapAt_natural du₁ du₂ B c herm yb A) (by rw [swap_gradeZeroProj]; exact h))

/-- **Lemma 15.31 for strings with letters of both sides** (the second half of `FineNeutralPrinted`): if a nonzero
vector of `T` is transparent for the passages of both sides, the two passages satisfy the Yang–Baxter relation with
the passage of Step 1, and `v` is a realisable nonzero vector of `T`, then for every string of fine classes of both
sides and their duals, (15.keeps) and (15.neutral) hold for its part of grade zero. -/
theorem fineNeutral_bothSides (W : FinePassedWire d) (v : W.Tw → ℂ)
    (real : (Matrix.of fun t (_ : Unit) => v t) ∈
      X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart)
    (hv : v ≠ 0) (yb : ∀ i j : Bool, i ≠ j → ProbeHalfBraid (finePass d i j) (W.pass i) (W.pass j))
    (ht : ∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass false) t₀ ∧ Transparent (W.pass true) t₀)
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v := by
  obtain ⟨t₀, h0, hf, htr⟩ := ht
  have hside : ∀ b : Bool, Transparent (W.pass b) t₀ := fun b => by cases b; exacts [hf, htr]
  refine ⟨keeps_gradeZero W L Pz h0 fun l _ => hside l.1, ?_⟩
  rw [Pz.eq]
  exact neutral_of_sides W.pass (fun b => (W.pass_blocks b).hermitian) (yb false true (by decide)) v
    (fun b L' hL' => (fineNeutral_oneSide W v real hv b ⟨t₀, h0, hside b⟩ L' hL'
      (GradeZeroString.ofActual d L' (gradeZeroProj_actual d L'))).2) L

/-- **Lemma 15.31 (Step 6), the printed statement**, for every wire that the fine classes pass and every vector. -/
theorem fineNeutralPrinted (W : FinePassedWire d) (v : W.Tw → ℂ) : FineNeutralPrinted d W v :=
  fun real hv => ⟨fun b ht L hL Pz => fineNeutral_oneSide W v real hv b ht L hL Pz,
    fun yb ht L Pz => fineNeutral_bothSides W v real hv yb ht L Pz⟩

/-- **Lemma 15.31 (Step 6), as printed.** (i) Let `T` be a wire that the fine classes of a side `b` pass by a
realisable passage which carries `𝟙` across, respects the product and has a realisable mate for which the pair
passes the cup of `T` (`FineSideWire d b`; nothing is asked of the other side); let `T` have a nonzero vector
transparent for this passage, and let `v` be a realisable nonzero vector of `T`. Then for every string `X` of fine
classes of that side and their duals, the passage `c_X` of `X` through `T` commutes with the projection `P_X` onto
the part of grade zero, and on that part `c_X (x ⊗ v) = v ⊗ U_v x` with a unitary `U_v` of the part. (ii) The same
holds for strings with letters of both sides when `T` is passed by the fine classes of both sides, the vector is
transparent for the passages of both sides and the two passages satisfy the Yang–Baxter relation with the passage
of Step 1. -/
theorem lemma_15_31_printed :
    (∀ (b : Bool) (W : FineSideWire d b) (v : W.Tw → ℂ),
      (Matrix.of fun t (_ : Unit) => v t) ∈
        X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart →
      v ≠ 0 → (∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass b) t₀) →
      ∀ (L : List FineLetter), (∀ l ∈ L, l.1 = b) → ∀ Pz : GradeZeroString d L,
        KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v) ∧
    (∀ (W : FinePassedWire d) (v : W.Tw → ℂ),
      (Matrix.of fun t (_ : Unit) => v t) ∈
        X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart →
      v ≠ 0 → (∀ i j : Bool, i ≠ j → ProbeHalfBraid (finePass d i j) (W.pass i) (W.pass j)) →
      (∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass false) t₀ ∧ Transparent (W.pass true) t₀) →
      ∀ (L : List FineLetter) (Pz : GradeZeroString d L),
        KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v) :=
  ⟨fun b W v real hv ht L hL Pz => W.fineNeutral_oneSide v real hv b rfl ht L hL Pz,
    fun W v real hv yb ht L Pz => fineNeutral_bothSides W v real hv yb ht L Pz⟩

/-- **Lemma 15.41 (Step 8), the map rule (15.maprule).** -/
theorem mapRule : mapRule_statement d :=
  mapRule_of_neutral fineNeutralPrinted

end SymPlGH.Paper.Section15Steps
