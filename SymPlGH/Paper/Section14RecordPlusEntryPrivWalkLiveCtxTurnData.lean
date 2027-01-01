module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurns
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagAlign
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareSorts
public import SymPlGH.Paper.Section14RecordPlusRunsTaggedTransfer

/-!
# The data of the turn slots along the context of the sites (Section 14.10, Lemma 14.47; Lemma 14.37)

When the word nodes of the common subterms of a context have related data of their turn slots in the two fillings,
word node by word node at the same places (`SiteCtx.NodesRel`), a common subterm has related data of its turn slots,
datum by datum (`turnDataL_rel_same`); so the datum of the first filling at a turn coordinate carried by a letter of a
common subterm is related to the datum of the second filling at the mapped coordinate (`turnDataL_ctx`), when every
word node has one datum per turn slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TurnData

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo lo' : Letter → Fin R₀.letters) (tl tl' : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (turns turns' : List (ℕ × DecoSel R₀ ℕ)) (lifts lifts' : List (List H)) (P P' : DecoProgram)
  (Rel : SlotDatum RT → SlotDatum RT → Prop)

/-- **The word nodes of the common subterms have related data of their turn slots**, word node by word node at the
same places of the two fillings, numbered from the word nodes `offL`, `offR` and the leaves `oL`, `oR`. -/
def SiteCtx.NodesRel : SiteCtx R₀.signature → ℕ → ℕ → ℕ → ℕ → Prop
  | .leaf c, offL, offR, oL, oR => ∀ (j p : ℕ) (N : CExpr R₀.signature), (j, p, N) ∈ wordNodesFrom c 0 0 →
      List.Forall₂ Rel (nodeData T lo tl hreaders₀ turns lifts P (offL + j, oL + p, N))
        (nodeData T lo' tl' hreaders₀ turns' lifts' P' (offR + j, oR + p, N))
  | .hole _ _, _, _, _, _ => True
  | .comp f g, offL, offR, oL, oR => f.NodesRel offL offR oL oR ∧
      g.NodesRel (offL + nWord f.fillL) (offR + nWord f.fillR) (oL + leafCount f.fillL) (oR + leafCount f.fillR)
  | .tensor f g, offL, offR, oL, oR => f.NodesRel offL offR oL oR ∧
      g.NodesRel (offL + nWord f.fillL) (offR + nWord f.fillR) (oL + leafCount f.fillL) (oR + leafCount f.fillR)

/-- **A common subterm with related data at its word nodes has related data of its turn slots.** -/
theorem turnDataL_rel_same : ∀ (c : CExpr R₀.signature) (offL offR oL oR : ℕ),
    (∀ (j p : ℕ) (N : CExpr R₀.signature), (j, p, N) ∈ wordNodesFrom c 0 0 →
      List.Forall₂ Rel (nodeData T lo tl hreaders₀ turns lifts P (offL + j, oL + p, N))
        (nodeData T lo' tl' hreaders₀ turns' lifts' P' (offR + j, oR + p, N))) →
    List.Forall₂ Rel (turnDataL T lo tl hreaders₀ turns lifts P c offL)
      (turnDataL T lo' tl' hreaders₀ turns' lifts' P' c offR)
  | .comp f g, offL, offR, oL, oR, h => by
      simp only [turnDataL]
      refine List.rel_append (turnDataL_rel_same f offL offR oL oR fun j p N hj => h j p N ?_)
        (turnDataL_rel_same g (offL + nWord f) (offR + nWord f) (oL + leafCount f) (oR + leafCount f)
          fun j p N hj => ?_)
      · exact List.mem_append_left _ hj
      · have := h (nWord f + j) (leafCount f + p) N (List.mem_append_right _ (by
          rw [wordNodesFrom_shift g (0 + nWord f) (0 + leafCount f)]
          exact List.mem_map.mpr ⟨_, hj, by simp [Nat.add_comm]⟩))
        rw [show offL + (nWord f + j) = offL + nWord f + j by omega,
          show oL + (leafCount f + p) = oL + leafCount f + p by omega,
          show offR + (nWord f + j) = offR + nWord f + j by omega,
          show oR + (leafCount f + p) = oR + leafCount f + p by omega] at this
        exact this
  | .tensor f g, offL, offR, oL, oR, h => by
      simp only [turnDataL]
      refine List.rel_append (turnDataL_rel_same f offL offR oL oR fun j p N hj => h j p N ?_)
        (turnDataL_rel_same g (offL + nWord f) (offR + nWord f) (oL + leafCount f) (oR + leafCount f)
          fun j p N hj => ?_)
      · exact List.mem_append_left _ hj
      · have := h (nWord f + j) (leafCount f + p) N (List.mem_append_right _ (by
          rw [wordNodesFrom_shift g (0 + nWord f) (0 + leafCount f)]
          exact List.mem_map.mpr ⟨_, hj, by simp [Nat.add_comm]⟩))
        rw [show offL + (nWord f + j) = offL + nWord f + j by omega,
          show oL + (leafCount f + p) = oL + leafCount f + p by omega,
          show offR + (nWord f + j) = offR + nWord f + j by omega,
          show oR + (leafCount f + p) = oR + leafCount f + p by omega] at this
        exact this
  | .table l s t, offL, offR, oL, oR, h => by
      have := h 0 0 (.table l s t) (by simp [wordNodesFrom])
      simpa [nodeData, turnDataL] using this
  | .identity q, offL, offR, oL, oR, h => by
      have := h 0 0 (.identity q) (by simp [wordNodesFrom])
      simpa [nodeData, turnDataL] using this
  | .cup q, offL, offR, oL, oR, h => by
      have := h 0 0 (.cup q) (by simp [wordNodesFrom])
      simpa [nodeData, turnDataL] using this
  | .cap q, offL, offR, oL, oR, h => by
      have := h 0 0 (.cap q) (by simp [wordNodesFrom])
      simpa [nodeData, turnDataL] using this
  | .occ _, _, _, _, _, _ | .read _, _, _, _, _, _ | .select _, _, _, _, _, _ => by simp [turnDataL]

variable (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

theorem turnMap_ge_of_mem : ∀ (K : SiteCtx R₀.signature) (tb tb' o : ℕ) (x : ℕ × ℕ) (m : ℕ), K.OffAt o x.1 →
    (x, m) ∈ turnLetters X ws letterCup tabTurns K.fillL tb o →
    tb' ≤ K.turnMap X X' ws ws' letterCup letterCup' tb tb' o x.1 m
  | .leaf _, tb, tb', o, x, m, _, h => by
      have := le_of_mem_turnLetters X ws letterCup tabTurns _ tb o x m h
      simp only [SiteCtx.turnMap]; omega
  | .hole _ _, _, _, _, _, _, hp, _ => hp.elim
  | .comp f g, tb, tb', o, x, m, hp, h => by
      simp only [SiteCtx.fillL, turnLetters] at h
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.turnMap, if_pos hr.2]
        rcases List.mem_append.mp h with h | h
        · exact turnMap_ge_of_mem f tb tb' o x m hp h
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m h; omega
      · have hr := hp.range
        simp only [SiteCtx.turnMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]
        rcases List.mem_append.mp h with h | h
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m h; omega
        · have := turnMap_ge_of_mem g _ (tb' + nTurns X' ws' letterCup' f.fillR) _ x m hp h; omega
  | .tensor f g, tb, tb', o, x, m, hp, h => by
      simp only [SiteCtx.fillL, turnLetters] at h
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.turnMap, if_pos hr.2]
        rcases List.mem_append.mp h with h | h
        · exact turnMap_ge_of_mem f tb tb' o x m hp h
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m h; omega
      · have hr := hp.range
        simp only [SiteCtx.turnMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]
        rcases List.mem_append.mp h with h | h
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m h; omega
        · have := turnMap_ge_of_mem g _ (tb' + nTurns X' ws' letterCup' f.fillR) _ x m hp h; omega

/-- **The datum at a turn coordinate carried by a letter of a common subterm is related to the datum at the mapped
coordinate of the second filling**, when the common subterms have related data at their word nodes, every word node
of the two fillings has one datum per turn slot, and the turn coordinates of the first filling are numbered leaf by
leaf. -/
theorem turnDataL_ctx : ∀ (K : SiteCtx R₀.signature) (tb tb' offL offR oL oR : ℕ),
    K.NodesRel T lo lo' tl tl' hreaders₀ turns turns' lifts lifts' P P' Rel offL offR oL oR →
    (∀ e ∈ wordNodesFrom K.fillL offL oL, (nodeData T lo tl hreaders₀ turns lifts P e).length =
      nTurns X ws letterCup e.2.2) →
    (∀ e ∈ wordNodesFrom K.fillR offR oR, (nodeData T lo' tl' hreaders₀ turns' lifts' P' e).length =
      nTurns X' ws' letterCup' e.2.2) →
    TurnsIn X ws letterCup tabTurns (fun _ => True) K.fillL tb oL →
    ∀ (x : ℕ × ℕ) (m : ℕ) (a : SlotDatum RT), K.OffAt oL x.1 →
      (x, m) ∈ turnLetters X ws letterCup tabTurns K.fillL tb oL →
      (turnDataL T lo tl hreaders₀ turns lifts P K.fillL offL)[m - tb]? = some a →
      ∃ b, (turnDataL T lo' tl' hreaders₀ turns' lifts' P' K.fillR offR)[
          K.turnMap X X' ws ws' letterCup letterCup' tb tb' oL x.1 m - tb']? = some b ∧ Rel a b
  | .leaf c, tb, tb', offL, offR, oL, oR, hN, _, _, _, x, m, a, _, _, ha => by
      have hF := turnDataL_rel_same T lo lo' tl tl' hreaders₀ turns turns' lifts lifts' P P' Rel c offL offR oL oR hN
      have e1 : SiteCtx.turnMap X X' ws ws' letterCup letterCup' (.leaf c) tb tb' oL x.1 m - tb' = m - tb := by
        simp only [SiteCtx.turnMap]; omega
      rw [e1]
      exact forall₂_getElem? hF ha
  | .hole _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, _, _ => hp.elim
  | .comp f g, tb, tb', offL, offR, oL, oR, hN, hfL, hfR, hT, x, m, a, hp, hm, ha => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, turnDataL, turnLetters, wordNodesFrom] at hm ha hfL hfR ⊢
      have hlL := length_turnDataL T lo tl hreaders₀ X ws letterCup turns lifts P f.fillL offL oL
        (fun e he => hfL e (List.mem_append_left _ he))
      have hlR := length_turnDataL T lo' tl' hreaders₀ X' ws' letterCup' turns' lifts' P' f.fillR offR oR
        (fun e he => hfR e (List.mem_append_left _ he))
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.turnMap, if_pos hr.2]
        rcases List.mem_append.mp hm with hm | hm
        · have hlt := lt_of_turnsIn f.fillL tb oL hT.1 x m hm trivial
          have hge := le_of_mem_turnLetters X ws letterCup tabTurns _ tb oL x m hm
          rw [List.getElem?_append_left (by rw [hlL]; omega)] at ha
          obtain ⟨b, hb, hab⟩ := turnDataL_ctx f tb tb' offL offR oL oR hN.1
            (fun e he => hfL e (List.mem_append_left _ he)) (fun e he => hfR e (List.mem_append_left _ he)) hT.1
            x m a hp hm ha
          refine ⟨b, ?_, hab⟩
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]
          exact hb
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m hm; omega
      · have hr := hp.range
        simp only [SiteCtx.turnMap, if_neg (show ¬ x.1 < oL + leafCount f.fillL by omega)]
        rcases List.mem_append.mp hm with hm | hm
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m hm; omega
        · have hge := le_of_mem_turnLetters X ws letterCup tabTurns _ _ _ x m hm
          rw [List.getElem?_append_right (by rw [hlL]; omega), hlL,
            show m - tb - nTurns X ws letterCup f.fillL = m - (tb + nTurns X ws letterCup f.fillL) by omega] at ha
          obtain ⟨b, hb, hab⟩ := turnDataL_ctx g _ (tb' + nTurns X' ws' letterCup' f.fillR) _ _ _ _ hN.2
            (fun e he => hfL e (List.mem_append_right _ he)) (fun e he => hfR e (List.mem_append_right _ he)) hT.2
            x m a hp hm ha
          have hge' := turnMap_ge_of_mem X X' ws ws' letterCup letterCup' tabTurns g _
            (tb' + nTurns X' ws' letterCup' f.fillR) _ x m hp hm
          refine ⟨b, ?_, hab⟩
          rw [List.getElem?_append_right (by rw [hlR]; omega), hlR, Nat.sub_sub]
          exact hb
  | .tensor f g, tb, tb', offL, offR, oL, oR, hN, hfL, hfR, hT, x, m, a, hp, hm, ha => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, turnDataL, turnLetters, wordNodesFrom] at hm ha hfL hfR ⊢
      have hlL := length_turnDataL T lo tl hreaders₀ X ws letterCup turns lifts P f.fillL offL oL
        (fun e he => hfL e (List.mem_append_left _ he))
      have hlR := length_turnDataL T lo' tl' hreaders₀ X' ws' letterCup' turns' lifts' P' f.fillR offR oR
        (fun e he => hfR e (List.mem_append_left _ he))
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.turnMap, if_pos hr.2]
        rcases List.mem_append.mp hm with hm | hm
        · have hlt := lt_of_turnsIn f.fillL tb oL hT.1 x m hm trivial
          have hge := le_of_mem_turnLetters X ws letterCup tabTurns _ tb oL x m hm
          rw [List.getElem?_append_left (by rw [hlL]; omega)] at ha
          obtain ⟨b, hb, hab⟩ := turnDataL_ctx f tb tb' offL offR oL oR hN.1
            (fun e he => hfL e (List.mem_append_left _ he)) (fun e he => hfR e (List.mem_append_left _ he)) hT.1
            x m a hp hm ha
          refine ⟨b, ?_, hab⟩
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]
          exact hb
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m hm; omega
      · have hr := hp.range
        simp only [SiteCtx.turnMap, if_neg (show ¬ x.1 < oL + leafCount f.fillL by omega)]
        rcases List.mem_append.mp hm with hm | hm
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m hm; omega
        · have hge := le_of_mem_turnLetters X ws letterCup tabTurns _ _ _ x m hm
          rw [List.getElem?_append_right (by rw [hlL]; omega), hlL,
            show m - tb - nTurns X ws letterCup f.fillL = m - (tb + nTurns X ws letterCup f.fillL) by omega] at ha
          obtain ⟨b, hb, hab⟩ := turnDataL_ctx g _ (tb' + nTurns X' ws' letterCup' f.fillR) _ _ _ _ hN.2
            (fun e he => hfL e (List.mem_append_right _ he)) (fun e he => hfR e (List.mem_append_right _ he)) hT.2
            x m a hp hm ha
          have hge' := turnMap_ge_of_mem X X' ws ws' letterCup letterCup' tabTurns g _
            (tb' + nTurns X' ws' letterCup' f.fillR) _ x m hp hm
          refine ⟨b, ?_, hab⟩
          rw [List.getElem?_append_right (by rw [hlR]; omega), hlR, Nat.sub_sub]
          exact hb

end TurnData

end SymPlGH.Paper.Section14Record
