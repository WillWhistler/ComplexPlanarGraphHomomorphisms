module

public import SymPlGH.Paper.Section14RecordPlusEntryLegWalk
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLegs

/-!
# The legs read backwards are auxiliary (Section 14.10, Lemma 14.46; Lemma 14.37)

A target leg read backwards of a local tensor that carries no wire across is a target leg of a fixed tensor, whose
target is the string of a list of nodes of the program, or of a listed readout, whose target is the string of the wire
of the readout. When these strings are words of old letters and the colours are no old letters, the leg is auxiliary
(`Record.legAux_of_bwdOut`), and the start of its run is found (`Record.bwdLegWalk_found`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- The word of a node off the program is empty. -/
theorem word_eq_nil_of_le (ws : WordProgram) {n : ℕ} (hn : ws.length ≤ n) : ws.word n = [] := by
  unfold WordProgram.word WordProgram.reads
  rw [List.getD_eq_default]
  rw [WordProgram.length_readsFrom]
  simpa using hn

/-- **The targets of the local tensors that carry no wire across are old** at a leg read backwards. -/
theorem Record.bwdOut_target (hold : Cat.OldWords r.program)
    (hwire : ∀ s k, ∀ a ∈ Cat.wl (Cat.readoutWire s k), a.1 ∈ Cat.oldNames) {i j o : ℕ}
    (h : Record.bwdOut Cat K r i j o = true) :
    ∃ u v, Record.legWords Cat K r i j = some (u, v) ∧ u.length ≤ o ∧ o < u.length + v.length ∧
      ∀ a ∈ v, a.1 ∈ Cat.oldNames := by
  unfold Record.bwdOut at h
  rcases hw : Record.legWords Cat K r i j with _ | ⟨u, v⟩
  · simp [hw] at h
  simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hfw, ⟨hu, hov⟩, -⟩ := h
  refine ⟨u, v, rfl, hu, hov, ?_⟩
  have hfix : ∀ g : List ℕ, ∀ a ∈ Cat.flatW (legWord r.program g), a.1 ∈ Cat.oldNames := by
    intro g a ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
    obtain ⟨n, hn, hbn⟩ := List.mem_flatMap.mp hb
    by_cases hlt : n < r.program.length
    · exact hold n hlt a (List.mem_flatMap.mpr ⟨b, hbn, hab⟩)
    · rw [word_eq_nil_of_le r.program (by omega)] at hbn
      simp at hbn
  unfold Record.legWords at hw
  unfold Record.fwdNode at hfw
  cases hn : r.exprs.getD i (.cup 0) with
  | fixed t s g =>
      rw [hn] at hw
      dsimp only at hw
      by_cases hc : j = 0 ∧ (Cat.fixed t (legWord r.program s) (legWord r.program g)).isSome = true
      · rw [if_pos hc] at hw
        cases hw
        exact hfix g
      · rw [if_neg hc] at hw
        cases hw
  | fixedMap t s g =>
      rw [hn] at hw
      dsimp only at hw
      by_cases hc : j = 0 ∧ (Cat.fixed t (legWord r.program s) (legWord r.program g)).isSome = true
      · rw [if_pos hc] at hw
        cases hw
        exact hfix g
      · rw [if_neg hc] at hw
        cases hw
  | detached t w =>
      rw [hn] at hfw
      obtain ⟨jp, hjp, hj⟩ := List.any_eq_true.mp hfw
      have hj' : jp.1 = j := by simpa using hj
      cases hs : (K.detached t r.program w).src with
      | nil => rw [hn] at hw; simp [hs] at hw
      | cons m rest =>
          cases rest with
          | cons _ _ => rw [hn] at hw; simp [hs] at hw
          | nil =>
              obtain ⟨k, hk⟩ := mem_localWords_of_readoutLegs Cat [] (Cat.side m) t 2 jp hjp
              have := legWords_of_mem_localWords Cat K r hn hs hk
              rw [hj'] at this
              have e := (Option.some.inj (hw.symm.trans this))
              simp only [Prod.mk.injEq] at e
              rw [e.2]
              exact hwire _ _
  | _ => rw [hn] at hw; simp at hw

/-- **A leg read backwards is auxiliary**, when the strings of the nodes and of the wires of the readouts are words
of old letters and the colours are no old letters. -/
theorem Record.legAux_of_bwdOut (hold : Cat.OldWords r.program) (hcol : ∀ s, (Cat.colour s).1 ∉ Cat.oldNames)
    (hwire : ∀ s k, ∀ a ∈ Cat.wl (Cat.readoutWire s k), a.1 ∈ Cat.oldNames) {i j o : ℕ}
    (h : Record.bwdOut Cat K r i j o = true) : Record.legAux Cat K r i j o = true := by
  obtain ⟨u, v, hw, hu, hov, hv⟩ := Record.bwdOut_target hold hwire h
  have hov' : o - u.length < v.length := by omega
  unfold Record.legAux Record.legLetter
  rw [hw, Option.bind_some, List.getElem?_append_right hu, List.getElem?_eq_getElem hov']
  have ha := hv _ (List.getElem_mem hov')
  simp only [Bool.not_eq_true', PlusCatalogue.isColour, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨fun e => hcol false (e ▸ ha), fun e => hcol true (e ▸ ha)⟩

variable {wl : ℕ → Word}
  (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
  (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r)
  {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
  (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The start of the run of every leg read backwards is found** (Lemma 14.37, Lemma 14.46),
when the strings of the nodes and of the wires of the readouts are words of old letters and the colours are no old
letters. -/
theorem Record.bwdLegWalk_found (hcol : ∀ s, (Cat.colour s).1 ∉ Cat.oldNames)
    (hwire : ∀ s k, ∀ a ∈ Cat.wl (Cat.readoutWire s k), a.1 ∈ Cat.oldNames) {k : ℕ}
    (hk : k < (Record.bwdLegs Cat K r).length) : (Record.bwdLegWalk Cat K r k).isSome := by
  refine Record.bwdLegWalk_isSome_of_aux hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha hk ?_
  have hb := (List.mem_filter.mp (List.getElem_mem hk : (Record.bwdLegs Cat K r)[k] ∈ Record.bwdLegs Cat K r)).2
  exact Record.legAux_of_bwdOut hold hcol hwire hb

end SymPlGH.Paper.Section14Record
