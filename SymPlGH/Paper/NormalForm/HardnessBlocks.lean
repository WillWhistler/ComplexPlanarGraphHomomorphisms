module

public import SymPlGH.Paper.BlocksHard
public import SymPlGH.Paper.NormalForm.Hardness
public import SymPlGH.Paper.NormalForm.HardnessBipartite

/-!
# Blocks with no normal form are `#P`-hard, as stated for the blocks of the support

The two statements `NoNormalFormIsHard` and `NoBipartiteNormalFormIsHard` used
for the blocks of the support. The first is `hard_of_not_hasNormalForm`. For the
second, a presentation whose entries vanish exactly inside the two sides of a
splitting of its colours is, after renumbering the colours with the first side
first, the bipartite double of the rectangular block between the sides, and
renumbering the colours changes neither the problem nor the normal forms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement

/-- **Zero-free blocks with no normal form are `#P`-hard.** -/
theorem no_normal_form_is_hard : NoNormalFormIsHard :=
  fun _ Q hn zeroFree h => hard_of_not_hasNormalForm Q hn zeroFree h

/-- **Complete bipartite blocks with no bipartite normal form are `#P`-hard.** -/
theorem noBipartiteNormalFormIsHard : NoBipartiteNormalFormIsHard := by
  intro n Q side onto hside h
  let L := {i : Fin n // side i = false}
  let R := {i : Fin n // side i = true}
  let eL : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let eR : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let B : Fin (Fintype.card L) → Fin (Fintype.card R) → Q.field.K := fun x y =>
    Q.interaction.table (eL x) (eR y)
  have hl : 0 < Fintype.card L := by
    obtain ⟨i, hi⟩ := onto false
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  have hr : 0 < Fintype.card R := by
    obtain ⟨i, hi⟩ := onto true
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  have zeroFree : ∀ x y, B x y ≠ 0 := by
    intro x y h0
    have := (hside (eL x) (eR y)).mp h0
    rw [(eL x).2, (eR y).2] at this
    exact Bool.false_ne_true this
  have noForm : ¬ HasBipartiteNormalForm fun x y => Q.field.intoQbar (B x y) := fun hF =>
    h (hasBipartiteNormalForm_of_reindex
      (B := fun (i : L) (j : R) => Q.denotation.table i j) eL eR hF)
  have hard := bipartiteDouble_hard_of_not_hasBipartiteNormalForm Q.field B hl hr zeroFree noForm
  let eR' : R ≃ {i : Fin n // ¬ side i = false} :=
    Equiv.subtypeEquivRight fun i => by simp
  let e : Fin (Fintype.card L + Fintype.card R) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr eL (eR.trans eR')).trans
      (Equiv.sumCompl fun i => side i = false))
  have table : ∀ i j, (SymPlGH.Paper.bipartiteDouble Q.field B).interaction.table i j =
      Q.interaction.table (e i) (e j) := by
    intro i j
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
    change SymPlGH.Paper.blockTable (Matrix.of B) (finSumFinEquiv.symm (finSumFinEquiv u))
      (finSumFinEquiv.symm (finSumFinEquiv v)) = _
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases u with x | y <;> rcases v with x' | y'
    · change (0 : Q.field.K) = Q.interaction.table (eL x) (eL x')
      exact ((hside _ _).mpr (by rw [(eL x).2, (eL x').2])).symm
    · rfl
    · change B x' y = Q.interaction.table (eR y) (eL x')
      exact Q.interaction.symmetric _ _
    · change (0 : Q.field.K) = Q.interaction.table (eR y) (eR y')
      exact ((hside _ _).mpr (by rw [(eR y).2, (eR y').2])).symm
  exact ((SymPlGH.Decision.Run.complexity_relabel (SymPlGH.Paper.bipartiteDouble Q.field B)
    Q.interaction e table).1).mp hard

end SymPlGH.Paper
