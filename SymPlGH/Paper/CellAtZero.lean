module

public import SymPlGH.Paper.NormalForm.CriterionRun

/-!
# The cell at zero is a Hadamard part of the normal form

Let `A` be a nonbipartite block whose problem is not `#P`-hard. The proof of
Theorem B runs the structural reduction: a purification, its lift at an
admissible power (the block without magnitudes, each colour repeated by its
multiplicity), and a reduced ordinary presentation of the lift (the
factorisation with the sign law and no coupling `±i`). The normal form of `A`
is read off this presentation, and the submatrix of the lift on the colours
of bit vector zero is the *cell at zero*.

This file states that the cell at zero is a Hadamard part of that normal form,
in the sense of `NormalForm.IsHadamardPartOf`: a twinned expansion of the
Hadamard factor whose power sums at each degree are one constant times the
multipliers of the profile law, the constant nonzero off the vanishing
degrees. More generally the sheet of any run witness of a normal form is a
Hadamard part of the image of the form (`NormalForm.RunWitness.is_hadamard_part`).

Read over the algebraic numbers, the cell at zero is the matrix of a
presentation with the two transfers to the block. So Theorem B (3) holds with
a twinned Hadamard matrix that is itself a Hadamard part of the normal form
(`blockForm_three_cellAtZero`); its type is then that of every Hadamard part of
the form (`blockForm_three_cellAtZero_finiteType_iff`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators

/-! ### Hadamard parts under relabelling and under a field embedding -/

section Transport

variable {K C C' I : Type} [Field K] [Fintype C'] [Fintype I] [DecidableEq I]

/-- A twinned expansion carried along a relabelling of the colours. -/
def TwinnedExpansion.relabel [Fintype C] {H : Matrix I I K} {D : Matrix C C K} (T : TwinnedExpansion H D)
    (e : C' ≃ C) : TwinnedExpansion H (fun x y => D (e x) (e y)) where
  index x := T.index (e x)
  index_surjective b := by
    obtain ⟨x, hx⟩ := T.index_surjective b
    exact ⟨e.symm x, by simp [hx]⟩
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  phase x := T.phase (e x)
  phase_finOrder x := T.phase_finOrder (e x)
  entry x y := T.entry (e x) (e y)

omit [Fintype I] in
theorem TwinnedExpansion.powerSum_relabel {_ : Fintype C} {H : Matrix I I K} {D : Matrix C C K}
    (T : TwinnedExpansion H D) (e : C' ≃ C) (b : I) (d : ℕ) :
    (T.relabel e).powerSum b d = T.powerSum b d := by
  unfold TwinnedExpansion.powerSum
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv e _ _ fun x => rfl

omit [Fintype I] in
/-- **A Hadamard part stays one under a relabelling of its colours.** -/
theorem IsHadamardPart.relabel {_ : Fintype C} {H : Matrix I I K} {ε : I → ℕ → K} {Z : Set ℕ} {D : Matrix C C K}
    (h : IsHadamardPart H ε Z D) (e : C' ≃ C) :
    IsHadamardPart H ε Z (fun x y => D (e x) (e y)) := by
  obtain ⟨T, c, hc, hZ, hμ⟩ := h
  refine ⟨T.relabel e, c, hc, fun d hd b => ?_, fun b d => ?_⟩
  · rw [T.powerSum_relabel]
    exact hZ d hd b
  · rw [T.powerSum_relabel]
    exact hμ b d

end Transport

section Pull

variable {K L C I : Type} [Field K] [Field L] [Fintype C] [Fintype I] [DecidableEq I]
  {f : K →+* L} (hf : Function.Injective f)
  (hroots : ∀ z : L, IsOfFinOrder z → ∃ w, f w = z)

include hf hroots in
/-- **A Hadamard part read back along a field embedding.** If the image of `D`
under an embedding `f` that reaches every root of unity is a Hadamard part for
the image of a Hadamard factor `H` without zero entry and the image of the
multipliers `ε`, then `D` is a Hadamard part for `H` and `ε`, with the same
vanishing degrees. -/
theorem IsHadamardPart.of_map {H : Matrix I I K} (hH : ∀ a b, H a b ≠ 0) {ε : I → ℕ → K}
    {Z : Set ℕ} {D : Matrix C C K}
    (h : IsHadamardPart (H.map f) (fun b d => f (ε b d)) Z (D.map f)) :
    IsHadamardPart H ε Z D := by
  classical
  obtain ⟨T, c, hc, hZ, hμ⟩ := h
  -- the phases pulled back
  let φ : C → K := fun x => pre f (T.phase x)
  have hφ : ∀ x, f (φ x) = T.phase x := fun x =>
    map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (T.phase_finOrder x))
  have hφ0 : ∀ x, φ x ≠ 0 := fun x h0 => by
    have := hφ x
    rw [h0, map_zero] at this
    exact (T.phase_finOrder x).isUnit.ne_zero this.symm
  -- the scale pulled back, read at one colour
  let σ : K := if hC : Nonempty C then
      D hC.some hC.some / (φ hC.some * φ hC.some * H (T.index hC.some) (T.index hC.some))
    else 1
  have hσ : ∀ x : C, f σ = T.scale := by
    intro x
    have hC : Nonempty C := ⟨x⟩
    have e := T.entry hC.some hC.some
    simp only [Matrix.map_apply] at e
    have hq : f (φ hC.some * φ hC.some * H (T.index hC.some) (T.index hC.some)) ≠ 0 :=
      (map_ne_zero f).2 (mul_ne_zero (mul_ne_zero (hφ0 _) (hφ0 _)) (hH _ _))
    simp only [σ, hC, ↓reduceDIte, map_div₀]
    rw [div_eq_iff hq, e]
    simp only [map_mul, hφ]
    ring
  have hσ0 : σ ≠ 0 := by
    by_cases hC : Nonempty C
    · intro h0
      have := hσ hC.some
      rw [h0, map_zero] at this
      exact T.scale_ne_zero this.symm
    · simp only [σ, hC, ↓reduceDIte]
      exact one_ne_zero
  let T' : TwinnedExpansion H D :=
    { index := T.index
      index_surjective := T.index_surjective
      scale := σ
      scale_ne_zero := hσ0
      phase := φ
      phase_finOrder := fun x => (isOfFinOrder_map_iff f hf _).1 ((hφ x).symm ▸ T.phase_finOrder x)
      entry := fun x y => hf (by
        have e := T.entry x y
        simp only [Matrix.map_apply] at e
        rw [e, map_mul, map_mul, map_mul, hσ x, hφ, hφ]) }
  have hpow : ∀ b d, f (T'.powerSum b d) = T.powerSum b d := fun b d => by
    unfold TwinnedExpansion.powerSum
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_pow, hφ]
  -- the constants: a quotient at an index with a nonzero multiplier, else one
  let c' : ℕ → K := fun d => if hb : ∃ b, ε b d ≠ 0 then T'.powerSum hb.choose d / ε hb.choose d
    else 1
  have hc' : ∀ d, (∃ b, ε b d ≠ 0) → f (c' d) = c d := by
    intro d hb
    simp only [c', hb, ↓reduceDIte, map_div₀, hpow, hμ]
    exact mul_div_cancel_right₀ _ ((map_ne_zero f).2 hb.choose_spec)
  refine ⟨T', c', fun d hd => ?_, fun d hd b => hf ?_, fun b d => hf ?_⟩
  · by_cases hb : ∃ b, ε b d ≠ 0
    · intro h0
      have := hc' d hb
      rw [h0, map_zero] at this
      exact hc d hd this.symm
    · simp only [c', hb, ↓reduceDIte]
      exact one_ne_zero
  · rw [hpow, hZ d hd b, map_zero]
  · rw [hpow, hμ, map_mul]
    dsimp only
    by_cases hb : ∃ b, ε b d ≠ 0
    · rw [hc' d hb]
    · have h0 : ε b d = 0 := by
        by_contra h
        exact hb ⟨b, h⟩
      rw [h0, map_zero, mul_zero, mul_zero]

end Pull

/-! ### The sheet of a run witness -/

namespace NormalForm

variable {q : ℕ} {A : Fin q → Fin q → Qbar}

/-- **The sheet of a run witness is a Hadamard part of the image of the
form.** For a normal form `F` of `A` and a run witness of it for an embedding
`ι` into `ℂ`, the sheet of the presentation at the word of the witness is a
twinned expansion of the image of the Hadamard factor whose power sums are,
degree by degree, one constant times the images of the multipliers of the
profile law of `F`, nonzero off the vanishing degrees and zero on them. -/
theorem RunWitness.is_hadamard_part {ι : Qbar →+* ℂ} {F : NormalForm A} (W : F.RunWitness ι) :
    IsHadamardPart (F.hadamard.map ι) (fun a d => ι (F.profileLaw.multiplier a d))
      (vanishingDegrees F.phase F.magnitude) (W.presentation.ordinarySheet W.word) := by
  obtain ⟨c, hc, hZ, hμ⟩ := cell_moments F.phase F.magnitude F.profileLaw F.signLaw W.mult
    W.admissible.2.1 W.admissible.2.2 0
  choose κ hκ0 hκ using W.moments
  refine ⟨W.expansion, fun d => κ d * ι (c d), fun d hd => ?_, fun d hd a => ?_, fun a d => ?_⟩
  · exact mul_ne_zero (hκ0 d) ((map_ne_zero ι).2 (hc d hd))
  · rw [hκ d a, hZ d hd a, map_zero, mul_zero]
  · rw [hκ d a, hμ a d, map_mul, mul_assoc]

end NormalForm

/-! ### The cell at zero of a passing run -/

section Run

variable {q : ℕ} {A : Fin q → Fin q → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  (R : OrdinaryRun fun x y => ι (A x y)) (pass : M1Pass R.B) (hq : 0 < q)
  (G : GridPresentation R.lift.table) (ord : G.IsOrdinary) (red : G.Reduced)

/-- **The cell at zero of a passing run is a Hadamard part of the normal form
of the run.** The sheet of the reduced ordinary presentation of the lift at the
word zero (the colours of bit vector zero of the block without magnitudes) is
a Hadamard part of the image of the normal form `ordinaryRunForm`. -/
theorem ordinaryZeroSheet_isHadamardPart :
    IsHadamardPart ((ordinaryRunForm hA R pass.2 hq G ord red).hadamard.map ι)
      (fun a d => ι ((ordinaryRunForm hA R pass.2 hq G ord red).profileLaw.multiplier a d))
      (vanishingDegrees (ordinaryRunForm hA R pass.2 hq G ord red).phase
        (ordinaryRunForm hA R pass.2 hq G ord red).magnitude)
      (G.ordinarySheet fun _ => false) :=
  (ordinaryRunWitness hA R pass hq G ord red).is_hadamard_part

end Run

/-! ### Theorem B (3) with the cell at zero -/

/-- A presentation of a table carries over to an equal table, with its mode,
its reduction and the Hadamard parts among its sheets at the word zero. -/
theorem exists_ordinary_reduced_hadamardPart_of_eq {m : ℕ} {D D' : Fin m → Fin m → ℂ}
    (h : D = D') (G : GridPresentation D) (ord : G.IsOrdinary) (red : G.Reduced) {I : Type}
    [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {ε : I → ℕ → ℂ} {Z : Set ℕ}
    (hG : IsHadamardPart H ε Z (G.ordinarySheet fun _ => false)) :
    ∃ G' : GridPresentation D', G'.IsOrdinary ∧ G'.Reduced ∧
      IsHadamardPart H ε Z (G'.ordinarySheet fun _ => false) := by
  subst h
  exact ⟨G, ord, red, hG⟩

/-- **Theorem B (3), nonbipartite blocks, with the cell at zero.** If the
problem of a zero-free symmetric block on at least one colour is not
`#P`-hard, the block has a normal form `F`, and the cell at zero of the
structural reduction is the matrix of a presentation `D` that is a twinned
Hadamard matrix and a Hadamard part of `F`, such that the problem of the block
is in FP if that of `D` is and `#P`-hard if that of `D` is. -/
theorem blockForm_three_cellAtZero {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) (notHard : ¬ IsTuringHard P) :
    ∃ F : NormalForm P.denotation.table, ∃ (m : ℕ) (D : Presentation m),
      SymPlGH.Paper.IsTwinnedHadamard D ∧ F.IsHadamardPartOf (Matrix.of D.denotation.table) ∧
      (HasPolynomialTimeAlgorithm D → HasPolynomialTimeAlgorithm P) ∧
      (IsTuringHard D → IsTuringHard P) := by
  -- the passing run, as in `exists_passing_run_of_not_hard`
  obtain ⟨P', zf, sp, toSpecial, hpur⟩ := exists_ordinaryPurification P zeroFree
  have notHard' : ¬ IsTuringHard (EdgeProblem.ordinary P').member.2 := toSpecial.not_hard notHard
  have pass := m1Pass_of_notHard rectangularRank SymPlGH.Structure.Rectangular.profileNecessity
    (.ordinary P') ⟨hq, hq⟩ zf sp notHard'
  obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.ordinary P').entry hq hq zf sp
  let I : OrdinaryLift.Input q := ⟨P', hq, zf, sp, pass.2, k, power⟩
  have toLift : Transfers (.ordinary P') (.ordinary I.lift) :=
    ⟨I.fp_of_lift, ordinaryLiftReverse I⟩
  obtain ⟨G0, mode⟩ := EdgeProblem.hasPresentation_of_hasGrid
    (gridStructure _ (I.lifted pass.1) (toLift.not_hard notHard'))
  let R : OrdinaryRun (EdgeProblem.ordinary P).entry :=
    ⟨(EdgeProblem.ordinary P').entry, hpur, Choices.OrdinaryLift.liftData I⟩
  obtain ⟨G, ord, red⟩ := exists_ordinary_reduced_of_eq (Choices.OrdinaryLift.liftData_table I).symm
    G0.absorb (G0.absorb_isOrdinary mode) G0.absorb_reduced
  have hA : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (P.denotation.table x y) ≠ 0 := fun x y =>
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (zeroFree x y))
  -- the normal form of the run, and its cell at zero
  let F := ordinaryRunForm (A := P.denotation.table) hA R pass.2 hq G ord red
  have hHP := ordinaryZeroSheet_isHadamardPart (A := P.denotation.table) hA R pass hq G ord red
  obtain ⟨G', ord', red', hHP'⟩ :=
    exists_ordinary_reduced_hadamardPart_of_eq (Choices.OrdinaryLift.liftData_table I) G ord red hHP
  -- the cell at zero as a presentation, with its transfers
  have sheet := EdgeProblem.zeroSheet_isSheet (.ordinary I.lift) G' (I.lifted pass.1) ord'
  have toSheet : Transfers (.ordinary I.lift) (EdgeProblem.zeroSheet (.ordinary I.lift) G') :=
    ⟨zeroSheetForward _ G' (I.lifted pass.1) ord' red', zeroSheetReverse _ G' (I.lifted pass.1) ord' red'⟩
  have tr := (toSpecial.trans toLift).trans toSheet
  refine ⟨F, _, Formula.ordinaryZeroSheet I.lift G',
    (SymPlGH.Paper.isTwinnedHadamard_iff_isSheet _).2 sheet, ?_, tr.1, tr.2⟩
  -- the cell at zero over the algebraic numbers
  let e : Fin (EdgeProblem.zeroRowCount (S := .ordinary I.lift) G') ≃
      {x : Fin (EdgeProblem.ordinary I.lift).rows // G'.leftWord x = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨EdgeProblem.zeroRow (S := .ordinary I.lift) G' i,
      EdgeProblem.zeroRow_word (S := .ordinary I.lift) G' i⟩)
      ⟨fun i j h => EdgeProblem.zeroRow_injective (S := .ordinary I.lift) G' (congrArg Subtype.val h),
        fun x => by
          obtain ⟨i, hi⟩ := EdgeProblem.zeroRow_onto (S := .ordinary I.lift) G' x.1 x.2
          exact ⟨i, Subtype.ext hi⟩⟩
  have hrel := hHP'.relabel e
  exact IsHadamardPart.of_map SymPlGH.Bridge.qbarComplexEmbedding.injective
    (exists_preimage_of_isOfFinOrder _) (NormalForm.hadamard_ne_zero F) hrel

/-- **The type of the cell at zero.** In Theorem B (3) with the cell at zero,
the twinned Hadamard matrix has finite type exactly when any Hadamard part of
the normal form has. -/
theorem blockForm_three_cellAtZero_finiteType_iff {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) (notHard : ¬ IsTuringHard P) :
    ∃ F : NormalForm P.denotation.table, ∃ (m : ℕ) (D : Presentation m),
      SymPlGH.Paper.IsTwinnedHadamard D ∧ F.IsHadamardPartOf (Matrix.of D.denotation.table) ∧
      (∀ (C : Type) [Fintype C] (D' : Matrix C C Qbar), F.IsHadamardPartOf D' →
        (SymPlGH.Paper.FiniteType D' ↔ SymPlGH.Paper.FiniteType (Matrix.of D.denotation.table))) ∧
      (HasPolynomialTimeAlgorithm D → HasPolynomialTimeAlgorithm P) ∧
      (IsTuringHard D → IsTuringHard P) := by
  obtain ⟨F, m, D, tw, hD, fp, hd⟩ := blockForm_three_cellAtZero P hq zeroFree notHard
  exact ⟨F, m, D, tw, hD, fun C _ D' hD' => F.finiteType_iff_of_isHadamardPartOf hD' hD, fp, hd⟩

end SymPlGH.Paper
