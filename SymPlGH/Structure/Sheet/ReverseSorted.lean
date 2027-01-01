module

public import SymPlGH.Structure.Sheet.CrossProbe
public import SymPlGH.Structure.Sheet.CrossMask
public import SymPlGH.Structure.Sheet.CrossComponent
public import SymPlGH.Structure.Sheet.TranslationHardness
public import SymPlGH.Structure.Sheet.WordProbeTheorem

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reverse zero-sheet transfer, sorted mode

Corollary 4.6 and Theorem 25.5, sorted mode. At a lifted sorted edge with a reduced
presentation, hardness of the zero sheet gives hardness of the edge:

1. the closure of the actual cross cone contains `2^{-dist}` with
   `dist(x, y) = 0` exactly when the column word is the row word translated
   by a fixed word `b` (`exists_crossProbe`, Lemma 25.3);
2. the masked block `B ⊙ [u = s + b]` has an exact query to the edge
   (`exists_paidCrossMask`, Lemma 25.4);
3. its support component through a row of word `0` is the block on the rows
   of word `0` and the columns of word `b` (`nonempty_matchedBlockQuery`,
   Section 18);
4. by the translation formula, hardness of the zero sheet passes to that
   block (`isTuringHard_translatedBlock`).

With no word axes the zero sheet is the edge itself up to the order of its
colours (`isTuringHard_of_zeroSheet_sorted_noAxis`). With an axis the row
shore has at least two colours, which the cross cone needs.
-/

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.Assembly (EdgeProblem)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (leftDomainEquiv)
open scoped Classical

variable {l r : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- With no word axes the zero sheet of a sorted edge is the edge up to the
order of its colours. -/
theorem isTuringHard_of_zeroSheet_sorted_noAxis (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (empty : IsEmpty G.Axis)
    (hard : IsTuringHard (EdgeProblem.zeroSheet (.sorted F B) G).member.2) :
    IsTuringHard (EdgeProblem.sorted F B).member.2 := by
  let S : EdgeProblem := .sorted F B
  have leftAll (x : Fin l) : G.leftWord x = fun _ => false := funext fun j => empty.elim j
  have rightAll (y : Fin r) : G.rightWord y = fun _ => false := funext fun j => empty.elim j
  let rows : Fin (EdgeProblem.zeroRowCount (S := S) G) ≃ Fin l :=
    (Fintype.equivFin _).symm.trans (Equiv.subtypeUnivEquiv leftAll)
  let cols : Fin (EdgeProblem.zeroColCount (S := S) G) ≃ Fin r :=
    (Fintype.equivFin _).symm.trans (Equiv.subtypeUnivEquiv rightAll)
  let Q := (unmarkedPresentation F fun i j =>
    B (EdgeProblem.zeroRow (S := S) G i) (EdgeProblem.zeroCol (S := S) G j)).symmetricBlockPresentation
  let P := (unmarkedPresentation F B).symmetricBlockPresentation
  let rename := finSumFinEquiv.symm.trans ((rows.sumCongr cols).trans finSumFinEquiv)
  have table (i j : Fin (EdgeProblem.zeroRowCount (S := S) G + EdgeProblem.zeroColCount (S := S) G)) :
      Q.field.intoQbar (Q.interaction.table i j) =
        P.field.intoQbar (P.interaction.table (rename i) (rename j)) := by
    obtain ⟨u, rfl⟩ := (finSumFinEquiv : _ ≃ _).surjective i
    obtain ⟨v, rfl⟩ := (finSumFinEquiv : _ ≃ _).surjective j
    change F.intoQbar (symmetricBlock _ (finSumFinEquiv u) (finSumFinEquiv v)) =
      F.intoQbar (symmetricBlock B (rename (finSumFinEquiv u)) (rename (finSumFinEquiv v)))
    simp only [rename, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, symmetricBlock,
        Equiv.symm_apply_apply, map_zero] <;> rfl
  obtain ⟨query⟩ := Presentation.nonempty_fieldRelabelFiniteQuery Q P rename table
  exact isTuringHard_of_publicFiniteQuery Q P query hard

set_option backward.isDefEq.respectTransparency false in
/-- **(Theorem 25.5), reverse reduction, sorted mode.** -/
theorem sortedZeroSheetReverse : SymPlGH.Assembly.SortedZeroSheetReverse := by
  intro l r F B G lifted reduced hard
  let S : EdgeProblem := .sorted F B
  by_cases empty : IsEmpty G.Axis
  · exact isTuringHard_of_zeroSheet_sorted_noAxis F B G empty hard
  obtain ⟨j0⟩ := not_isEmpty_iff.mp empty
  obtain ⟨hl, hr, live, rowUniform, colUniform, -⟩ := lifted
  let x0 : Fin l := ⟨0, hl⟩
  let y0 : Fin r := ⟨0, hr⟩
  have zeroFree (i : Fin l) (j : Fin r) : B i j ≠ 0 := fun h =>
    live i j (by simp [EdgeProblem.entry, h])
  have left_fibre := leftFibre_card G rowUniform x0
  have rightFibre := rightFibre_card G colUniform y0
  have tLpos : rowClassSize (EdgeProblem.entry S) x0 ≠ 0 := by
    rw [← left_fibre (G.leftCore x0) (G.leftWord x0)]
    exact (Finset.card_pos.mpr ⟨x0, by simp⟩).ne'
  have tRpos : rowClassSize (transposeTable (EdgeProblem.entry S)) y0 ≠ 0 := by
    rw [← rightFibre (G.rightCore y0) (G.rightWord y0)]
    exact (Finset.card_pos.mpr ⟨y0, by simp⟩).ne'
  have large : 1 < Fintype.card (crossDomains l r 0) := by
    rw [Fintype.card_congr (leftDomainEquiv l r).symm, Fintype.card_fin]
    obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore x0) (fun _ => false)
    obtain ⟨x', -, hx'⟩ := G.left_onto (G.leftCore x0) (fun _ => true)
    have ne : x ≠ x' := by
      intro e
      have := congrFun (hx.symm.trans ((congrArg G.leftWord e).trans hx')) j0
      exact Bool.false_ne_true this
    have hxl : (x : ℕ) < l := x.isLt
    have hxl' : (x' : ℕ) < l := x'.isLt
    by_contra small
    exact ne (Fin.ext (by omega))
  obtain ⟨b, dist, hdist, member⟩ := exists_crossProbe F B G (fun _ _ => rfl) reduced hl _ _
    left_fibre rightFibre tLpos tRpos
  obtain ⟨E, block, read, ⟨masked⟩⟩ := exists_paidCrossMask F B large dist member
  let rows : Fin (EdgeProblem.zeroRowCount (S := S) G) ≃ {x // G.leftWord x = fun _ => false} :=
    (Fintype.equivFin _).symm
  let cols0 : Fin (EdgeProblem.zeroColCount (S := S) G) ≃ {y // G.rightWord y = fun _ => false} :=
    (Fintype.equivFin _).symm
  let colsb : Fin (Fintype.card {y // G.rightWord y = b}) ≃ {y // G.rightWord y = b} :=
    (Fintype.equivFin _).symm
  obtain ⟨component⟩ := nonempty_matchedBlockQuery F B G x0 zeroFree b dist hdist E block read
    rows colsb
  have hardb := isTuringHard_translatedBlock F B G (fun _ _ => rfl) x0 b rows cols0 colsb hard
  have hardMasked := isTuringHard_of_publicFiniteQuery _ _ component hardb
  exact isTuringHard_of_publicFiniteQuery _ _ masked hardMasked

end SymPlGH.Structure

namespace SymPlGH.Assembly

/-- Theorem 25.5: the reverse zero-sheet transfer in both modes. -/
theorem zeroSheetReverse : ZeroSheetReverse :=
  zeroSheetReverse_of_sorted SymPlGH.Structure.sortedZeroSheetReverse

end SymPlGH.Assembly
