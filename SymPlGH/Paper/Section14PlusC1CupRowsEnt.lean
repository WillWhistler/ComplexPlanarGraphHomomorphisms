module

public import SymPlGH.Paper.Section14PlusC1CupRows

/-!
# Every row of the cups of the local tensors in the ports is a letter entry (Lemma 14.36)

An induction over the nodes, the rows (`Record.cupRows`) taken in parallel with the letter entries
(`Record.letterEs'`, with the entries of the nodes read at their own given by `Record.c1Ext`): `Record.cupRows_ent`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 1600000 in
/-- **Every row of a node is an entry of the node**, at its path with its leaf and kind. -/
theorem Record.cupRows_ent : ∀ i o, Record.CupEntAt Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  by_cases hi : i < r.exprs.length
  swap
  · unfold Record.CupEntAt
    rw [Record.cupRows, dif_neg hi]
    exact ⟨rowsIn_nil _, rowsIn_nil _, portRowsIn_nil _⟩
  have hS : ∀ (a : ℕ) (p : List Step),
      RowsIn (if h : a < i then Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [], [])).1
        (if h : a < i then Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
          (Record.childOff Cat K r i p o) else ([], [], [])).1 ∧
      RowsIn (if h : a < i then Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [], [])).2.1
        (if h : a < i then Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
          (Record.childOff Cat K r i p o) else ([], [], [])).2.1 ∧
      PortRowsIn (if h : a < i then Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [], [])).2.2
        (if h : a < i then Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
          (Record.childOff Cat K r i p o) else ([], [], [])).2.2 := by
    intro a p
    by_cases ha : a < i
    · simp only [dif_pos ha]; exact ih a ha _
    · simp only [dif_neg ha]; exact ⟨rowsIn_nil _, rowsIn_nil _, portRowsIn_nil _⟩
  have hsome : ∀ E, r.exprs[i] = E → r.exprs[i]? = some E := fun E h => by rw [List.getElem?_eq_getElem hi, h]
  unfold Record.CupEntAt
  rw [Record.cupRows, dif_pos hi, Record.letterEs', dif_pos hi]
  cases heq : r.exprs[i] with
  | cup p =>
      simp only
      refine ⟨rowsIn_nil _, rowsIn_nil _, ?_⟩
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨rfl, _, List.mem_singleton_self _, rfl, rfl, rfl⟩
  | juxt a b =>
      simp only
      obtain ⟨a1, a2, -⟩ := hS a [Step.tens_l]
      obtain ⟨b1, b2, -⟩ := hS b [Step.tens_r]
      exact ⟨rowsIn_append (rowsIn_pref _ a1) (rowsIn_pref _ b1), rowsIn_append a2 (rowsIn_pref _ b2),
        portRowsIn_nil _⟩
  | mtensor a b =>
      simp only
      obtain ⟨a1, a2, a3⟩ := hS a [Step.tens_l]
      obtain ⟨b1, b2, b3⟩ := hS b [Step.tens_r]
      exact ⟨rowsIn_append (rowsIn_pref _ a1) (rowsIn_pref _ b1), rowsIn_append a2 (rowsIn_pref _ b2),
        portRowsIn_append (portRowsIn_pref _ a3) (portRowsIn_loff _ (portRowsIn_pref _ b3))⟩
  | placeCup p a n =>
      simp only
      obtain ⟨a1, -, -⟩ := hS a [Step.compL]
      generalize (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = oc
      generalize (Record.envParts' Cat leg cands K r i a).disc = od
      generalize (Record.envParts' Cat leg cands K r i a).port = op
      refine ⟨?_, ?_, ?_⟩
      · split
        · exact rowsIn_cons_right _ (rowsIn_cons_right _ (rowsIn_ins _ _ _ _ _ a1))
        · exact rowsIn_nil _
      · split
        · exact rowsIn_pref _ (rowsIn_cons_right _ (rowsIn_cons_right _ (rowsIn_ins _ _ _ _ _ a1)))
        · exact rowsIn_nil _
      · split
        · intro c hc
          simp only [List.mem_singleton] at hc
          subst hc
          refine ⟨rfl, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_self))), ?_, ?_, ?_⟩ <;> rfl
        · exact portRowsIn_nil _
  | bend a k =>
      simp only
      obtain ⟨a1, -, -⟩ := hS a [Step.compR, Step.tens_r]
      generalize Record.xAt Cat K r i = X
      cases X <;> (try (dsimp only; exact ⟨rowsIn_pref _ a1, rowsIn_pref _ (rowsIn_pref _ a1), portRowsIn_nil _⟩))
      rename_i f g
      cases f <;> cases g <;>
        (try (dsimp only; exact ⟨rowsIn_pref _ a1, rowsIn_pref _ (rowsIn_pref _ a1), portRowsIn_nil _⟩))
      dsimp only
      refine ⟨?_, ?_, portRowsIn_nil _⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · refine ⟨rfl, _, List.mem_cons_self, ?_, ?_⟩ <;> rfl
        · exact rowsIn_cons_right _ (rowsIn_cons_right _ (rowsIn_cons_right _ (rowsIn_pref _ a1))) c hc
      · intro c hc
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_cons.mp hc0 with rfl | hc0
        · refine ⟨rfl, _, List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩, ?_, ?_⟩ <;> rfl
        · exact rowsIn_pref _ (rowsIn_cons_right _ (rowsIn_cons_right _ (rowsIn_cons_right _ (rowsIn_pref _ a1))))
            _ (List.mem_map.mpr ⟨c0, hc0, rfl⟩)
  | apply m a =>
      simp only
      obtain ⟨-, -, a3⟩ := hS a [Step.compL]
      obtain ⟨-, m2, -⟩ := hS m [Step.compR]
      have h := rowsIn_append (rowsIn_lam a3) (rowsIn_pref [Step.compR] m2)
      exact ⟨h, rowsIn_pref _ h, portRowsIn_nil _⟩
  | mcomp a b =>
      simp only
      obtain ⟨a1, -, a3⟩ := hS a [Step.compL]
      obtain ⟨-, b2, -⟩ := hS b [Step.compR]
      have h := rowsIn_append (rowsIn_lam a3) (rowsIn_pref [Step.compR] b2)
      generalize (Record.envParts' Cat leg cands K r i a).disc = od
      generalize (Record.envParts' Cat leg cands K r i b).port = op
      generalize (r.exprLegs K b).map Prod.snd = oT
      rcases od with _ | Δ <;> rcases op with _ | t <;> rcases oT with _ | T <;> dsimp only <;>
        (try exact ⟨h, rowsIn_pref _ h, portRowsIn_nil _⟩)
      by_cases hc : t.atoms = 0 ∧ GapsOK Cat r.program Δ T
      · rw [if_pos hc, if_pos hc]; exact ⟨rowsIn_cons_right _ a1, rowsIn_pref _ (rowsIn_cons_right _ a1), portRowsIn_nil _⟩
      · rw [if_neg hc, if_neg hc]; exact ⟨h, rowsIn_pref _ h, portRowsIn_nil _⟩
  | scalar c a =>
      simp only
      exact hS a []
  | rotate a k =>
      simp only [Record.c1Ext, Record.rotExtLetterEs, hsome _ heq, Record.rotateLetterEs]
      obtain ⟨a1, -, -⟩ := hS a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]
      generalize (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = oc
      rcases oc with _ | c <;> dsimp only
      · exact ⟨rowsIn_nil _, rowsIn_nil _, portRowsIn_nil _⟩
      · exact ⟨rowsIn_append_left _ (rowsIn_pref _ a1), rowsIn_pref _ (rowsIn_append_left _ (rowsIn_pref _ a1)),
          portRowsIn_nil _⟩
  | close a n p =>
      simp only [Record.c1Ext, Record.rotExtLetterEs, hsome _ heq, Record.closeLetterEs]
      obtain ⟨a1, -, -⟩ := hS a [Step.compL]
      generalize (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
          (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = oc
      rcases oc with _ | cd <;> dsimp only
      · exact ⟨rowsIn_nil _, rowsIn_nil _, portRowsIn_nil _⟩
      · have h' : RowsIn (cupPrefR [Step.compL] (if h : a < i then Record.cupRows Cat K r leg cands a
            (Record.childOff Cat K r i [Step.compL] o) else ([], [], [])).1)
            (prefL [Step.compL] (if h : a < i then Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
              (Record.childOff Cat K r i [Step.compL] o) else ([], [], [])).1 ++
            closePortEntries Cat r.program cd.1.1 cd.2.2 p (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
              (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o)
              (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o)) := fun c hc => by
          obtain ⟨h1, e, he, h2⟩ := rowsIn_pref [Step.compL] a1 c hc
          exact ⟨h1, e, List.mem_append_left _ he, h2⟩
        exact ⟨h', rowsIn_pref _ h', portRowsIn_nil _⟩
  | rotMap tR tL j k =>
      simp only [Record.c1Ext, Record.rotExtLetterEs, hsome _ heq]
      obtain ⟨j1, -, -⟩ := hS j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]
      rw [Record.rotMapLetterEs, dif_pos hi]
      simp only [heq]
      rcases r.exprLegs K tR with _ | lR <;> rcases r.exprLegs K tL with _ | lL <;>
        rcases r.exprLegs K j with _ | lJ <;> dsimp only <;> try exact ⟨rowsIn_nil _, rowsIn_nil _, portRowsIn_nil _⟩
      rcases splitItems r.program k lJ.2 with _ | cJ <;>
        rcases splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR <;>
        rcases splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL <;>
        rcases splitItems r.program k lL.2 with _ | cLt <;> rcases splitItems r.program k lR.2 with _ | cRt <;>
        dsimp only <;> try exact ⟨rowsIn_nil _, rowsIn_nil _, portRowsIn_nil _⟩
      rcases rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR <;>
        rcases rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL <;>
        dsimp only <;> try exact ⟨rowsIn_nil _, rowsIn_nil _, portRowsIn_nil _⟩
      rcases seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
          ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss <;> dsimp only
      · exact ⟨rowsIn_nil _, rowsIn_nil _, portRowsIn_nil _⟩
      · exact ⟨rowsIn_append_left _ (rowsIn_pref _ j1), rowsIn_pref _ (rowsIn_append_left _ (rowsIn_pref _ j1)),
          portRowsIn_nil _⟩
  | _ =>
      simp only
      exact ⟨rowsIn_nil _, rowsIn_nil _, portRowsIn_nil _⟩

end SymPlGH.Paper.Section14Composite
