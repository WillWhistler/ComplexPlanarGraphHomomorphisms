module

public import SymPlGH.Paper.Classification.TheoremsBasic
public import SymPlGH.Paper.NormalForm.CriterionProof
public import SymPlGH.Paper.AutomorphismUnconditional
public import SymPlGH.Assembly.CollapseCorollaries
public import SymPlGH.Paper.Classification.B3Assembly
public import SymPlGH.Paper.Classification.B3FromFormPass
public import SymPlGH.Paper.Classification.B3FromFormGridSorted
public import SymPlGH.Assembly.Final

/-!
# Theorems A and B

Theorem A is the classification by the criterion, with the three decision
procedures on matrix codes: for the criterion, for membership in FP and for
`#P`-hardness. Theorem B is the form of a block: a block with no normal form
is `#P`-hard (1), the value formula with any Hadamard part (2), and the
problems of a block and of every Hadamard part of every normal form of it
reduce to each other (3), with Lemma 25.8 for a block that is not `#P`-hard.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision

/-- A presentation whose matrix has no zero entry has no zero entry over its
own field. -/
theorem interaction_ne_zero {q : ℕ} {P : Presentation q} (hz : ∀ x y, P.denotation.table x y ≠ 0)
    (i j : Fin q) : P.interaction.table i j ≠ 0 := fun h0 =>
  hz i j (by
    change P.field.intoQbar (P.interaction.table i j) = 0
    rw [h0, map_zero])

/-- The matrix of a bipartite double is the symmetric matrix of its block. -/
theorem denotation_bipartiteDouble {l r : ℕ} (F : ExactFieldPresentation)
    (B₀ : Fin l → Fin r → F.K) :
    (SymPlGH.Paper.bipartiteDouble F B₀).denotation.table = double fun x y =>
      F.intoQbar (B₀ x y) := by
  funext i j
  change F.intoQbar (SymPlGH.Paper.blockTable (Matrix.of B₀) (finSumFinEquiv.symm i)
    (finSumFinEquiv.symm j)) = sumTable _ (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  generalize finSumFinEquiv.symm i = u
  generalize finSumFinEquiv.symm j = w
  cases u <;> cases w <;> simp [SymPlGH.Paper.blockTable, sumTable]

/-- **Theorem A.** -/
theorem theoremA : TheoremA := by
  refine ⟨fun q P => ?_, ?_, SymPlGH.Assembly.Final.statements.2.exists_fast_decider,
    SymPlGH.Assembly.Final.statements.2.exists_hard_decider⟩
  · rw [criterion_iff_criterionHolds]
    exact SymPlGH.Paper.criterionStatement q P
  · obtain ⟨t, ht, hc⟩ := SymPlGH.Paper.exists_criterionTest
    exact ⟨t, ht, fun q P => (hc q P).trans (criterion_iff_criterionHolds P).symm⟩

/-- **Theorem B (1).** -/
theorem theorem_b1 : TheoremB1 := by
  refine ⟨fun q P hq hz h => ?_, fun l r B P hl hr hz h hno => ?_⟩
  · exact SymPlGH.Paper.hard_of_not_hasNormalForm P hq (interaction_ne_zero hz)
      fun h' => h ((hasNormalForm_iff _).2 h')
  · have hP := eq_bipartiteDouble h
    obtain rfl := intoQbar_blockOfDouble h
    have zf : ∀ i j, blockOfDouble P i j ≠ 0 := fun i j h0 => hz i j (by
      change P.field.intoQbar (blockOfDouble P i j) = 0
      rw [h0, map_zero])
    exact (congrArg (fun Q => SymPlGH.GHStatement.IsTuringHard Q) hP).mpr
      (SymPlGH.Paper.bipartiteDouble_hard_of_not_hasBipartiteNormalForm P.field (blockOfDouble P)
        hl hr zf fun h' => hno ((hasBipartiteNormalForm_iff _).2 h'))

open SymPlGH.Structure SymPlGH.Assembly in
/-- **Theorem B (3).** For a given normal form `F` of the block, the chain of
the proof is built from `F`: the prime purification passes the class tests
and has a normal form with positive rational magnitudes, the block without
magnitudes has the presentation read off that form, and the cell at zero `D₀`
is a Hadamard part of a normal form of the block whose problem and that of the
block reduce to each other. By Lemma 3.2(ii) `D₀` is a Hadamard part of `F`,
and every Hadamard part of `F` reduces to `D₀` and back. -/
theorem theorem_b3 : TheoremB3 := by
  refine ⟨fun q P hq hz F n Q hS => ?_, fun l r B P hl hr hz h F l' r' D Q hQ hS => ?_⟩
  · obtain ⟨S⟩ := hS
    have zeroFree := interaction_ne_zero hz
    obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation P
    obtain ⟨pass, F', hmag⟩ := SymPlGH.Paper.m1Pass_of_normalForm P hq zeroFree pure hpure F.toPaper
    have hP := SymPlGH.Paper.Choices.isPurification_primePurifiedExact P pure hpure zeroFree
    obtain ⟨k, power⟩ := exists_liftPower
      (EdgeProblem.ordinary (primePurifiedExactPresentation P pure)).entry hq hq hP.1 hP.2.1
    obtain ⟨G, mode⟩ := SymPlGH.Paper.exists_grid_of_normalForm
      ⟨primePurifiedExactPresentation P pure, hq, hP.1, hP.2.1, pass.2, k, power⟩ F' hmag
    obtain ⟨Fr, m, D₀, -, hD, toD, fromD⟩ :=
      SymPlGH.Paper.cellAtZero_queries_of_grid P hq zeroFree pure hpure pass k power G mode
    exact reduces_of_hadamardPart
      (SymPlGH.Paper.NormalForm.isHadamardPartOf_of_isHadamardPartOf Fr F.toPaper hD) toD fromD S
  · obtain ⟨S⟩ := hS
    have hP := eq_bipartiteDouble h
    obtain rfl := intoQbar_blockOfDouble h
    have zf : ∀ i j, blockOfDouble P i j ≠ 0 := fun i j h0 => hz i j (by
      change P.field.intoQbar (blockOfDouble P i j) = 0
      rw [h0, map_zero])
    let A := (SymPlGH.TwoSorted.unmarkedPresentation P.field (blockOfDouble P)).symmetricBlockPresentation
    obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation A
    obtain ⟨pass, F', hmag⟩ := SymPlGH.Paper.m1Pass_of_bipartiteNormalForm P.field (blockOfDouble P)
      hl hr zf pure hpure F.toPaper
    have hpur := SymPlGH.Paper.Choices.isPurification_primePurifiedCross P.field (blockOfDouble P) zf pure hpure
    obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.sorted P.field (primePurifiedCrossPresentation
      (SymPlGH.TwoSorted.unmarkedPresentation P.field (blockOfDouble P)) pure).block).entry
      hl hr hpur.1 hpur.2.1
    obtain ⟨G⟩ := SymPlGH.Paper.nonempty_grid_of_bipartiteNormalForm
      ⟨P.field, (primePurifiedCrossPresentation (SymPlGH.TwoSorted.unmarkedPresentation P.field
        (blockOfDouble P)) pure).block, hl, hr, hpur.1, hpur.2.1, pass.2⟩ k F' hmag
    obtain ⟨Fr, l₀, r₀, B₀, -, hD, toD, fromD⟩ :=
      SymPlGH.Paper.cellAtZero_queries_of_grid_bipartite P.field (blockOfDouble P) hl hr zf pure hpure
        pass k power G
    rw [← hP] at toD fromD
    exact reduces_of_bipartiteHadamardPart
      (SymPlGH.Paper.BipartiteNormalForm.isHadamardPartOf_of_isHadamardPartOf Fr F.toPaper hD)
      toD fromD hQ S

/-- A Hadamard part of a normal form is symmetric. -/
theorem HadamardPart.table_symm {X : Type} {A : X → X → Qbar} {F : NormalForm A} {C : Type}
    {D : C → C → Qbar} (S : HadamardPart F D) (x y : C) : D x y = D y x := by
  have h := S.twinned.entry (S.twinned.colour x).1 (S.twinned.colour x).2
    (S.twinned.colour y).1 (S.twinned.colour y).2
  have h' := S.twinned.entry (S.twinned.colour y).1 (S.twinned.colour y).2
    (S.twinned.colour x).1 (S.twinned.colour x).2
  simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h h'
  rw [h, h', F.hadamard_symm]
  ring

theorem double_symm {l r : ℕ} (B : Fin l → Fin r → Qbar) (i j : Fin (l + r)) :
    double B i j = double B j i := by
  unfold double
  generalize finSumFinEquiv.symm i = u
  generalize finSumFinEquiv.symm j = w
  cases u <;> cases w <;> rfl

/-- **Lemma 25.8.** The problem of a nonbipartite block is `#P`-hard, or the
block has a normal form and a Hadamard part `D` of it whose problem and that
of the block reduce to each other, with the value formula on every finite
multigraph and couplings other than `0`, `±1`, `±i`. The same holds for a
bipartite block, with the formula on every bipartite multigraph with its sides
named. -/
theorem blockValueForm :
    (∀ (q : ℕ) (P : Presentation q), 0 < q → (∀ x y, P.denotation.table x y ≠ 0) →
      IsTuringHard P ∨ ∃ (F : NormalForm P.denotation.table) (n : ℕ) (Q : Presentation n)
        (S : HadamardPart F Q.denotation.table), Reduces P Q ∧ Reduces Q P ∧
        (∀ j, F.coupling j ≠ 0 ∧ F.coupling j ^ 4 ≠ 1) ∧
        ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph V E),
          graphValue G P.denotation.table =
            F.scale ^ Fintype.card E *
              (∏ v, F.twins.localFactor S.factor (degree G v)) *
              (∏ j, signedIsingSum G
                (fun v => F.twins.signVector (degree G v) j) (F.coupling j)) *
              graphValue G Q.denotation.table) ∧
    (∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (P : Presentation (l + r)),
      0 < l → 0 < r → (∀ x y, B x y ≠ 0) → P.denotation.table = double B →
      IsTuringHard P ∨ ∃ (F : BipartiteNormalForm B) (l' r' : ℕ) (D : Fin l' → Fin r' → Qbar)
        (Q : Presentation (l' + r')) (S : BipartiteHadamardPart F D),
        Q.denotation.table = double D ∧ Reduces P Q ∧ Reduces Q P ∧
        (∀ j, F.coupling j ≠ 0 ∧ F.coupling j ^ 4 ≠ 1) ∧
        ∀ (VL VR E : Type) [Fintype VL] [Fintype VR] [Fintype E]
          (left : E → VL) (right : E → VR),
          sidedValue left right B =
            F.scale ^ Fintype.card E *
              (∏ u, F.rows.localFactor S.rowFactor
                (degree (sidedGraph left right) (.inl u))) *
              (∏ w, F.cols.localFactor S.colFactor
                (degree (sidedGraph left right) (.inr w))) *
              (∏ j, signedIsingSum (sidedGraph left right)
                (fun v => Sum.elim
                  (fun _ => F.rows.signVector (degree (sidedGraph left right) v) j)
                  (fun _ => F.cols.signVector (degree (sidedGraph left right) v) j)
                  v)
                (F.coupling j)) *
              sidedValue left right D) := by
  refine ⟨fun q P hq hz => ?_, fun l r B P hl hr hz h => ?_⟩
  · by_cases hard : IsTuringHard P
    · exact .inl hard
    obtain ⟨F⟩ : HasNormalForm P.denotation.table := by
      by_contra hno
      exact hard (theorem_b1.1 q P hq hz hno)
    obtain ⟨m, D, ⟨S⟩⟩ := F.exists_hadamardPart
    obtain ⟨Q, hQ⟩ := SymPlGH.GHStatement.presentationCoverage m ⟨D, S.table_symm⟩
    have hT : Q.denotation.table = D := congrArg SymmetricInteraction.table hQ
    let S' : HadamardPart F Q.denotation.table := hT ▸ S
    obtain ⟨h1, h2⟩ := theorem_b3.1 q P hq hz F m Q ⟨S'⟩
    exact .inr ⟨F, m, Q, S', h1, h2,
      fun j => ⟨F.coupling_ne_zero j, F.coupling_pow_four_ne_one j⟩,
      fun V E _ _ G => value_formula F S' G⟩
  · by_cases hard : IsTuringHard P
    · exact .inl hard
    obtain ⟨F⟩ : HasBipartiteNormalForm B := by
      by_contra hno
      exact hard (theorem_b1.2 l r B P hl hr hz h hno)
    obtain ⟨l', r', D, ⟨S⟩⟩ := F.exists_hadamardPart
    obtain ⟨Q, hQ⟩ := SymPlGH.GHStatement.presentationCoverage (l' + r') ⟨double D, double_symm D⟩
    have hT : Q.denotation.table = double D := congrArg SymmetricInteraction.table hQ
    obtain ⟨h1, h2⟩ := theorem_b3.2 l r B P hl hr hz h F l' r' D Q hT ⟨S⟩
    exact .inr ⟨F, l', r', D, Q, S, hT, h1, h2,
      fun j => ⟨F.coupling_ne_zero j, F.coupling_pow_four_ne_one j⟩,
      fun VL VR E _ _ _ left right => value_formula_bipartite F S left right⟩

/-- **Theorem B (the form of a block).** -/
theorem theoremB : TheoremB := ⟨theorem_b1, theorem_b2, theorem_b3⟩

end SymPlGH.Classification
