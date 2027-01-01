module

public import SymPlGH.Evaluation.Odd.Record.TermTables
public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefs

/-!
# The facts of the fold at the definitions of the tables of the input terms

Lemma 14.36, with Lemma 12.4.

Placed inside the definitions of a fold at the index `B`, the definitions of the tables of the input terms have the
facts of the fold (`termDefs_preFacts`): they denote the relations of the fold (`termDefs_denotesAt_pre`), their
relations are preserved when the tables of the entries are, at the entries with line nodes below
(`termDefs_rel_preserved`), and none of them is a fibre
(`termDefs_fibre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

section Facts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (L0 B : ℕ) (ok : H → Fin M.blocks → Bool) {r : ℕ}
  (rds : List (ℕ × List (Fin r))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)
  (es : List (TermEntry R H)) (nP : ℕ) {N q : ℕ} (D : (Fin N → Fin q) → Prop)
  (W : ℕ → (Fin N → Fin q) → SelWord R) (lab : ℕ → (Fin N → Fin q) → Fin r) (lineN : ℕ → Prop)

open SymPlGH in
/-- **The definitions of the tables of the input terms have the facts of the fold** (Section 12) at
their place `B` in the definitions `pre`: `PreFacts.of_denotesAt` at their denotation, their preserved relations, and
no fibres. -/
theorem termDefs_preFacts (hB : (fibreDefs id rds).length ≤ B) (hL0 : L0 + nP * tabWidth VC nH nG ≤ B)
    (hshape : TermShape rds es nP) {pre : FoldDefs r}
    (hpre : ∀ j (hj : j < (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es).length),
      ∃ h' : B + j < pre.length, pre[B + j] = (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es)[j])
    {op : Fin q → Fin q → Fin q → Fin q}
    (hrel : ∀ u < es.length, ∀ c K,
      FoldRel D (fun _ _ => False) lab pre (termIdx VC B u c K) = termTab VC ok es D W lineN u c K)
    (hpres : ∀ u < es.length, ∀ c K, ok (termEntry es u).2.1 c = true → TermLine es lineN u →
      PreservesRelation op fun z => D z ∧ (M.leftOf (W u z) c).bind (VC.classOf (termEntry es u).2.2) = some K) :
    PreFacts op D lab pre B (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es) :=
  PreFacts.of_denotesAt
    (termDefs_denotesAt_pre VC eH eG L0 B ok rds gs slotVal pairVal es nP D lab hB hL0 hshape hpre)
    (fun j h _ => termDefs_rel_preserved VC eH eG L0 B ok rds gs slotVal pairVal es D W lab lineN hrel hpres j h)
    (fun j h ref href => by
      rw [termDefs_fibre VC eH eG L0 B ok rds gs slotVal pairVal es j h] at href
      simp at href)

/-- **The definitions of a part placed after a prefix of length `B`** are the definitions of the whole list at
`B + j` (the hypothesis `hpre` of `termDefs_preFacts` for a part between a prefix and a rest). -/
theorem exists_getElem_append_mid {α : Type} (A Mid Rest : List α) {B : ℕ} (hB : A.length = B) :
    ∀ j (hj : j < Mid.length), ∃ h' : B + j < (A ++ (Mid ++ Rest)).length, (A ++ (Mid ++ Rest))[B + j] = Mid[j] := by
  intro j hj
  subst hB
  have h1 : A.length + j < (A ++ (Mid ++ Rest)).length := by
    simp only [List.length_append]
    omega
  refine ⟨h1, ?_⟩
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact List.getElem_append_left hj

end Facts

end SymPlGH.Evaluation.Odd.Record
