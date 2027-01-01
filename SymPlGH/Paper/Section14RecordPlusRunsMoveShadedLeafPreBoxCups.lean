module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBox
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvCupTyped
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsCups

/-!
# The runs of the shaded doubled leaf: the expressions of the cups (Lemma 14.39(d))

The cups of the content of `W` in the record before the box are written as placed cups after the expressions of the
move (`slNestCups`). A placed cup at an item boundary of a typed content is typed, with the target items of the
content with the two items of the cup inserted (`placeCup_typed`); so the nested cups of the pieces of a string keep
the record typed, and the last of them has the target items with the pieces and their duals inserted
(`slNestCups_typed`). In a typed record that holds them, the last cup expands to the old expansion with the cups
placed one after the other (`slNestCups_expAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## Typing -/

/-- **A placed cup at an item boundary of a typed content is typed.** -/
theorem placeCup_typed {s : Record} (hO : OldExprs K s) {c p : ℕ} (hc : c < s.exprs.length)
    (hp : p < s.program.length) {A B : List Item} (hlc : s.exprLegs K c = some ([], A ++ B))
    (hne : ∀ it ∈ A, it.word s.program ≠ []) :
    OldExprs K (s.pushExprs [.placeCup p c (itemsWord s.program A).length]) ∧
      (s.pushExprs [.placeCup p c (itemsWord s.program A).length]).exprLegs K s.exprs.length =
        some ([], A ++ [Item.node p false, Item.node p true] ++ B) := by
  set e₂ : ENode := .placeCup p c (itemsWord s.program A).length with he₂
  set s₁ := s.pushExprs [e₂] with hs₁
  have hp₁ : s₁.program = s.program := Record.pushExprs_program s _
  have hex₁ : s₁.exprs = s.exprs ++ [e₂] := Record.pushExprs_exprs s _
  have hext : s.Extends s₁ := ⟨⟨[], by rw [hp₁, List.append_nil]⟩, ⟨_, hex₁⟩⟩
  have hon := itemsOn_of_wellTyped hO.typed
  have hold : ∀ i < s.exprs.length, s₁.exprLegs K i = s.exprLegs K i := fun i hi =>
    exprLegs_extend hO.detached hext hO.backward hO.below hon i hi
  have hlen₁ : s₁.exprs.length = s.exprs.length + 1 := by rw [hex₁]; simp
  have hcut : splitItems s.program (itemsWord s.program A).length (A ++ B) = some (A, B) :=
    splitItems_of_append _ _ _ hne
  have l₂ : s₁.exprLegs K s.exprs.length = some ([], A ++ [Item.node p false, Item.node p true] ++ B) := by
    have := exprLegs_pushExprs_at K s [e₂] 0 (by simp)
    rw [Nat.add_zero] at this
    rw [this]
    simp only [List.getElem_cons_zero, he₂, ENode.legs]
    rw [if_pos hc, hold _ hc, hlc]
    simp [hcut]
  obtain ⟨cs, ct, hce, hcs, hct, hcon⟩ := hO.typed c hc
  rw [hlc] at hce; cases hce
  have v₂ : nodeValue K s₁ s.exprs.length = e₂.value K s.program (nodeValue K s) := by
    have := nodeValue_pushExprs_mid K s [] e₂ []
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    exact this
  have hcup : itemsWord s.program [Item.node p false, Item.node p true] =
      s.program.word p ++ WordNode.dualWord (s.program.word p) := by simp [itemsWord, Item.word]
  have hins : ∀ W : Word, W = itemsWord s.program (A ++ B) → W.take (itemsWord s.program A).length ++
      (s.program.word p ++ WordNode.dualWord (s.program.word p)) ++
        W.drop (itemsWord s.program A).length =
      itemsWord s.program (A ++ [Item.node p false, Item.node p true] ++ B) := by
    intro W hW
    subst hW
    rw [itemsWord_app, itemsWord_app, itemsWord_app, hcup, List.take_left, List.drop_left]
  have hin : ∀ it ∈ A ++ [Item.node p false, Item.node p true] ++ B, it.InProgram s.program := by
    intro it hit
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (h | h | h) | h
    · exact hcon it (List.mem_append_right _ (List.mem_append_left _ h))
    · subst h; exact hp
    · subst h; exact hp
    · exact hcon it (List.mem_append_right _ (List.mem_append_right _ h))
  have hW₁ : s₁.WellTyped K := by
    refine wellTyped_extend hO hext fun i h₁ h₂ => ?_
    rw [hlen₁] at h₂
    rw [hp₁]
    have hi : i = s.exprs.length := by omega
    subst hi
    refine ⟨_, _, l₂, ?_, ?_, ?_⟩
    · rw [v₂, he₂]; simp only [ENode.value, NVal.insertOut]; exact hcs
    · rw [v₂, he₂]; simp only [ENode.value, NVal.insertOut, NVal.cupOf]
      exact (hins _ hct.symm).symm
    · intro it hit
      rcases List.mem_append.mp hit with h | h
      · simp at h
      · exact hin it h
  refine ⟨⟨by rw [hp₁]; exact hO.backward, fun e he => ?_, hW₁, hO.detached⟩, l₂⟩
  rw [hex₁] at he
  rw [hp₁]
  rcases List.mem_append.mp he with he | he
  · exact hO.below e he
  · rw [List.mem_singleton.mp he]; exact hp

theorem slNestCups_cons (ws : WordProgram) (p : ℕ) (ps : List ℕ) (n c pos : ℕ) :
    slNestCups ws (p :: ps) n c pos = .placeCup p c pos :: slNestCups ws ps (n + 1) n (pos + (ws.word p).length) := rfl

theorem itemsWord_fwdItems_snoc (ws : WordProgram) (A : List Item) (p : ℕ) :
    (itemsWord ws (A ++ [Item.node p false])).length = (itemsWord ws A).length + (ws.word p).length := by
  rw [itemsWord_app]; simp [itemsWord, Item.word]

/-- **The nested cups of the pieces of a string keep the record typed**, and the last of them has the target items of
the content with the pieces and their duals inserted at the cut. -/
theorem slNestCups_typed : ∀ (ps : List ℕ) (s : Record) (c : ℕ) (A B : List Item),
    OldExprs K s → c < s.exprs.length → s.exprLegs K c = some ([], A ++ B) →
    (∀ it ∈ A, it.word s.program ≠ []) → (∀ q ∈ ps, q < s.program.length ∧ s.program.word q ≠ []) →
    OldExprs K (s.pushExprs (slNestCups s.program ps s.exprs.length c (itemsWord s.program A).length)) ∧
      (s.pushExprs (slNestCups s.program ps s.exprs.length c (itemsWord s.program A).length)).exprLegs K
        (if ps = [] then c else s.exprs.length + ps.length - 1) =
        some ([], A ++ fwdItems ps ++ dualRevItems ps ++ B)
  | [], s, c, A, B, hO, _, hlc, _, _ => by
    refine ⟨hO, ?_⟩
    simp only [slNestCups, Record.pushExprs, if_true]
    rw [hlc]; simp [fwdItems, dualRevItems]
  | p :: ps, s, c, A, B, hO, hc, hlc, hne, hps => by
    have hp := hps p List.mem_cons_self
    obtain ⟨hO₁, hl₁⟩ := placeCup_typed hO hc hp.1 hlc hne
    set s₁ := s.pushExprs [.placeCup p c (itemsWord s.program A).length] with hs₁
    have hp₁ : s₁.program = s.program := Record.pushExprs_program s _
    have hlen₁ : s₁.exprs.length = s.exprs.length + 1 := by rw [Record.pushExprs_exprs]; simp
    have hne₁ : ∀ it ∈ A ++ [Item.node p false], it.word s₁.program ≠ [] := by
      intro it hit
      rw [hp₁]
      rcases List.mem_append.mp hit with h | h
      · exact hne it h
      · rw [List.mem_singleton.mp h]; exact hp.2
    have hl₁' : s₁.exprLegs K s.exprs.length =
        some ([], (A ++ [Item.node p false]) ++ ([Item.node p true] ++ B)) := by
      rw [hl₁]; simp
    have ih := slNestCups_typed ps s₁ s.exprs.length (A ++ [Item.node p false]) ([Item.node p true] ++ B) hO₁
      (by omega) hl₁' hne₁ (fun q hq => by rw [hp₁]; exact hps q (List.mem_cons_of_mem _ hq))
    have hpos : (itemsWord s₁.program (A ++ [Item.node p false])).length =
        (itemsWord s.program A).length + (s.program.word p).length := by
      rw [hp₁, itemsWord_fwdItems_snoc]
    rw [hpos, hp₁, hlen₁] at ih
    have hrw : s.pushExprs (slNestCups s.program (p :: ps) s.exprs.length c (itemsWord s.program A).length) =
        s₁.pushExprs (slNestCups s.program ps (s.exprs.length + 1) s.exprs.length
          ((itemsWord s.program A).length + (s.program.word p).length)) := by
      rw [slNestCups_cons]; rfl
    rw [hrw]
    refine ⟨ih.1, ?_⟩
    have e : (if p :: ps = [] then c else s.exprs.length + (p :: ps).length - 1) =
        (if ps = [] then s.exprs.length else s.exprs.length + 1 + ps.length - 1) := by
      cases ps <;> simp; omega
    rw [e, ih.2]
    simp [fwdItems, dualRevItems, List.append_assoc]

/-! ## Expansion -/

section Exp

variable {R : Record} (hT : R.WellTyped K)
include hT

/-- **The expansion of the nested cups, from a prefix of the pieces on.** -/
theorem slNestCups_expAt_from {x₀ : CExpr P.R.signature} (s : List Item × List Item) (pn : List ℕ)
    (hne : ∀ it ∈ s.1, it.word R.program ≠ []) :
    ∀ (l Pr : List ℕ) (n c pos : ℕ), pn = Pr ++ l → c < n →
    (∀ j (hj : j < l.length), R.exprs[n + j]? =
      some ((slNestCups R.program l n c pos)[j]'(by rw [length_slNestCups]; exact hj))) →
    (∀ y ∈ l, R.program.word y ≠ []) → (∀ q ∈ Pr, (Item.node q false).word R.program ≠ []) →
    pos = (itemsWord R.program (s.1 ++ fwdItems Pr)).length →
    Record.ExpAt Cat K R c (Cat.chainE R.program x₀ (Cat.cupDatas R.program s pn Pr.length))
      (s.1 ++ fwdItems Pr ++ dualRevItems Pr ++ s.2) →
    Record.ExpAt Cat K R (if l = [] then c else n + l.length - 1)
      (Cat.chainE R.program x₀ (Cat.cupDatas R.program s pn pn.length))
      (s.1 ++ fwdItems pn ++ dualRevItems pn ++ s.2)
  | [], Pr, n, c, pos, hpn, _, _, _, _, _, hx => by
    simp only [List.append_nil] at hpn
    subst hpn
    simpa using hx
  | p :: l, Pr, n, c, pos, hpn, hcn, hex, hw, hPr, hpos, hx => by
    have he₀ := hex 0 (by simp)
    simp only [Nat.add_zero, slNestCups_cons, List.getElem_cons_zero] at he₀
    obtain ⟨c₁, c₂, hsp, hlg, hpl⟩ := plusAt_placeCup (Cat := Cat) (K := K) hT he₀ hcn hx.1 hx.2
    have hyw := hw p List.mem_cons_self
    have hne' : ∀ it ∈ s.1 ++ fwdItems Pr, it.word R.program ≠ [] := by
      intro it hit
      rcases List.mem_append.mp hit with h | h
      · exact hne it h
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        exact hPr q hq
    have hsp' : splitItems R.program pos (s.1 ++ fwdItems Pr ++ dualRevItems Pr ++ s.2) =
        some (s.1 ++ fwdItems Pr, dualRevItems Pr ++ s.2) := by
      rw [hpos, List.append_assoc (s.1 ++ fwdItems Pr)]
      exact splitItems_of_append _ _ _ hne'
    rw [hsp'] at hsp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
    have hpn' : pn = (Pr ++ [p]) ++ l := by rw [hpn]; simp
    have hwp : (Item.node p false).word R.program = R.program.word p := rfl
    have ih := slNestCups_expAt_from s pn hne l (Pr ++ [p]) (n + 1) n (pos + (R.program.word p).length) hpn'
      (by omega)
      (fun j hj => by
        have := hex (j + 1) (by simp; omega)
        rw [show n + (j + 1) = n + 1 + j by omega] at this
        rw [this]
        simp [slNestCups_cons])
      (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      (fun q hq => by
        rcases List.mem_append.mp hq with hq | hq
        · exact hPr q hq
        · rw [List.mem_singleton.mp hq, hwp]; exact hyw)
      (by
        rw [hpos]
        simp only [fwdItems, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, itemsWord,
          List.flatMap_append, List.length_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hwp])
      (by
        refine ⟨?_, ?_⟩
        · rw [hpl, List.length_append, List.length_singleton, cupDatas_take_snoc (Cat := Cat) R.program s
            (pn := pn) (Q := Pr) (p := p) (l := l) hpn, PlusCatalogue.chainE_snoc]
        · rw [hlg]
          simp [fwdItems, dualRevItems, List.append_assoc])
    have e : (if p :: l = [] then c else n + (p :: l).length - 1) =
        (if l = [] then n else n + 1 + l.length - 1) := by
      cases l <;> simp; omega
    rw [e]; exact ih

/-- **The expansion of the nested cups of the pieces of a string**: the old expansion with the placed cups one after
the other, on the target items cut at the letter where the cups go. -/
theorem slNestCups_expAt {x₀ : CExpr P.R.signature} (s : List Item × List Item) (pn : List ℕ) (n c : ℕ)
    (hne : ∀ it ∈ s.1, it.word R.program ≠ []) (hcn : c < n)
    (hex : ∀ j (hj : j < pn.length), R.exprs[n + j]? =
      some ((slNestCups R.program pn n c (itemsWord R.program s.1).length)[j]'(by
        rw [length_slNestCups]; exact hj)))
    (hw : ∀ y ∈ pn, R.program.word y ≠ [])
    (hx : Record.ExpAt Cat K R c x₀ (s.1 ++ s.2)) :
    Record.ExpAt Cat K R (if pn = [] then c else n + pn.length - 1)
      (Cat.chainE R.program x₀ (Cat.cupDatas R.program s pn pn.length))
      (s.1 ++ fwdItems pn ++ dualRevItems pn ++ s.2) :=
  slNestCups_expAt_from hT s pn hne pn [] n c _ (by simp) hcn hex hw (by simp) (by simp [fwdItems])
    (by simpa [PlusCatalogue.cupDatas, PlusCatalogue.chainE, fwdItems, dualRevItems] using hx)

end Exp

end SymPlGH.Paper.Section14Record
