module

public import SymPlGH.Paper.Section14RecordPlusCloseNode

/-!
# The expansion of a well-typed covered record closes

By induction over the expressions (`typed_plusFrom`): every node of the expressions whose items are given has its
expansion, with the words of the ports of its items. The content of the plane, a box on the empty string, has a
closed expansion (`Record.plusWith_closes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

theorem legsFrom_prefix (K : RecordKit) (ws : WordProgram) :
    ∀ (acc : List (Option (List Item × List Item))) (es : List ENode) (j : ℕ), j < acc.length →
      (legsFrom K ws acc es).getD j none = acc.getD j none
  | acc, [], j, _ => rfl
  | acc, e :: rest, j, hj => by
      simp only [legsFrom]
      rw [legsFrom_prefix K ws _ rest j (by simp; omega)]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj, List.getElem_append_left hj]

theorem plusFrom_length {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (Cat.plusFrom ws leg K legs i acc es).length = acc.length + es.length
  | _, acc, [] => by simp [PlusCatalogue.plusFrom]
  | i, acc, e :: rest => by
      simp only [PlusCatalogue.plusFrom]
      rw [plusFrom_length Cat ws leg K legs (i + 1) _ rest]
      simp; omega

theorem plusFrom_prefix {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode) (j : ℕ), j < acc.length →
      (Cat.plusFrom ws leg K legs i acc es).getD j none = acc.getD j none
  | _, acc, [], j, _ => rfl
  | i, acc, e :: rest, j, hj => by
      simp only [PlusCatalogue.plusFrom]
      rw [plusFrom_prefix Cat ws leg K legs (i + 1) _ rest j (by simp; omega)]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj, List.getElem_append_left hj]

namespace PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} (r : Record) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ i j o a, a ∈ Cat.letters →
    CExpr.Typed P.X (Cat.plusProgram r.program) (leg i j o a) [P.X.letterOf a] [P.X.letterOf a])
  (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K)
include hleg hl hold hwt

theorem typed_fold :
    ∀ (es : List ENode) (accL : List (Option (List Item × List Item))) (accP : List (Option (CExpr P.R.signature)))
      (i : ℕ), accL.length = i → accP.length = i → legsFrom K r.program accL es = legsFrom K r.program [] r.exprs →
      (∀ e ∈ es, Cat.NodeCovered r.program K e) →
      (∀ j la, accL.getD j none = some la → ∃ c, accP.getD j none = some c ∧
        CExpr.Typed P.X (Cat.plusProgram r.program) c (Cat.IW r.program la.1) (Cat.IW r.program la.2)) →
      ∀ j la, (legsFrom K r.program accL es).getD j none = some la →
        ∃ c, (Cat.plusFrom r.program leg K (r.exprLegs K) i accP es).getD j none = some c ∧
          CExpr.Typed P.X (Cat.plusProgram r.program) c (Cat.IW r.program la.1) (Cat.IW r.program la.2)
  | [], accL, accP, i, _, _, _, _, hinv => hinv
  | e :: rest, accL, accP, i, hLl, hPl, hG, hcov, hinv => by
      simp only [legsFrom, plusFrom] at hG ⊢
      have hin := Record.exprLegs_inProgram K r hwt
      have hlegsEq : ∀ j la, accL.getD j none = some la → r.exprLegs K j = some la := by
        intro j la hj
        rcases Nat.lt_or_ge j accL.length with hjl | hjl
        · simp only [Record.exprLegs]
          rw [← hG, legsFrom_prefix K r.program _ rest j (by simp; omega),
            List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hjl, ← List.getD_eq_getElem _ none hjl]
          exact hj
        · rw [List.getD_eq_default _ _ hjl] at hj; cases hj
      refine typed_fold rest _ _ (i + 1) (by simp [hLl]) (by simp [hPl]) hG
        (fun e' he' => hcov e' (List.mem_cons_of_mem _ he')) ?_
      intro j la hj
      rcases Nat.lt_or_ge j i with hji | hji
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ none (by omega)] at hj
        obtain ⟨c, hc, tc⟩ := hinv j la hj
        refine ⟨c, ?_, tc⟩
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ none (by omega)]
        exact hc
      · rcases Nat.lt_or_ge j (i + 1) with hji' | hji'
        · have hji2 : j = i := by omega
          subst hji2
          rw [List.getD_eq_getElem _ _ (by simp; omega)] at hj
          simp only [List.getElem_append_right (show accL.length ≤ j by omega), hLl, Nat.sub_self,
            List.getElem_cons_zero] at hj
          have hgl : r.exprLegs K j = some la := by
            simp only [Record.exprLegs]
            rw [← hG, legsFrom_prefix K r.program _ rest j (by simp; omega),
              List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_append_right (show accL.length ≤ j by omega), hLl, Nat.sub_self,
              List.getElem_cons_zero]
            exact hj
          have hsrc : ∀ it ∈ la.1, it.InProgram r.program := fun it hit =>
            hin _ _ hgl it (List.mem_append_left _ hit)
          have htgt : ∀ it ∈ la.2, it.InProgram r.program := fun it hit =>
            hin _ _ hgl it (List.mem_append_right _ hit)
          obtain ⟨c, hc, tc⟩ := typed_nodePlus leg hleg hl hold K (r.exprLegs K) (fun j => accL.getD j none)
            (fun j => accP.getD j none) hlegsEq hinv hin j e (hcov e (List.mem_cons_self ..)) la.1 la.2
            (by simpa using hj) hsrc htgt
          refine ⟨c, ?_, tc⟩
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_append_right (show accP.length ≤ j by omega), hPl, Nat.sub_self,
            List.getElem_cons_zero]
          exact hc
        · rw [List.getD_eq_default _ _ (by simp; omega)] at hj; cases hj

end PlusCatalogue

/-- **The expansion of a well-typed covered record closes**: when the content of the plane is a box on the empty
string, the expansion `D⁺`, with any legs of the right words, is a closed expression over the datum. -/
theorem Record.plusWithG_closes {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hleg : ∀ i j o a, a ∈ Cat.letters →
      CExpr.Typed P.X (Cat.plusProgram r.program) (leg i j o a) [P.X.letterOf a] [P.X.letterOf a])
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K)
    (hcov : r.Covered Cat K) (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = []) :
    ∃ E ps, CExpr.expandVars P.X (Record.plusWithG Cat leg K r).1 (Record.plusWithG Cat leg K r).2 =
      some (⟨[], [], E⟩, ps) := by
  obtain ⟨src, tgt, hlg, hws, hwt', hinp⟩ := hwt r.rootNode hroot
  have hfold := PlusCatalogue.typed_fold r K leg hleg hl hold hwt r.exprs [] [] 0 rfl rfl rfl hcov
    (fun j la h => by simp at h) r.rootNode (src, tgt) hlg
  obtain ⟨c, hc, tc⟩ := hfold
  have hsrc : Cat.IW r.program src = [] := by
    rw [PlusCatalogue.iw_of_words _ (fun it hit => hinp it (List.mem_append_left _ hit)), hws, hwords.1]; rfl
  have htgt : Cat.IW r.program tgt = [] := by
    rw [PlusCatalogue.iw_of_words _ (fun it hit => hinp it (List.mem_append_right _ hit)), hwt', hwords.2]; rfl
  rw [hsrc, htgt] at tc
  obtain ⟨E, ps, hE⟩ := tc
  refine ⟨E, ps, ?_⟩
  simp only [Record.plusWithG, hc, Option.getD_some]
  exact hE

/-- **The expansion with readers at the starts of the runs closes.** -/
theorem Record.plusWith_closes {P : PlusData} (Cat : PlusCatalogue P) (starts : ℕ → ℕ → ℕ → Bool) (K : RecordKit)
    (r : Record) (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K)
    (hcov : r.Covered Cat K) (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = []) :
    ∃ E ps, CExpr.expandVars P.X (Record.plusWith Cat starts K r).1 (Record.plusWith Cat starts K r).2 =
      some (⟨[], [], E⟩, ps) :=
  Record.plusWithG_closes Cat K r _ (fun i j o a ha => PlusCatalogue.typed_stdLegS _ starts i j o a ha) hl hold
    hwt hcov hroot hwords

end SymPlGH.Paper.Section14Record
