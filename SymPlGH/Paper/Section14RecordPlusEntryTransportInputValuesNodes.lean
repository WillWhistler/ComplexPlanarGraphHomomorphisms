module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesShapes
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesPlus

/-!
# The source nodes of the tables of `D⁺` (Section 14.10, 'the expansion'; proof of Lemma 14.23)

Every table of `D⁺` at the leaf `o` has its source read forwards, the concatenation of a port `(q, b)` with a leaf
(`plusD_tabSrc`). A node between the flattened nodes and the duals is the empty node or the leaf of a letter, of at
most one letter (`length_word_le_one`); the dual of a node is a dual node (`getD_dualAddr`). So when the travelling
word of the port has at least two letters, `q` is a flattened node, the port is `q` itself or its dual node, and the
occurrence `⟨o, 0, 0, b⟩` of `q` at the source is a root of its ribbon (`plusD_table_src`); the decorated program of
`D⁺` reads the word of the port as the decorated port `(q, !b)` (`decoWord_portNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P}

namespace PlusCatalogue

variable (ws : WordProgram)

/-- **The dual of a node is a dual node.** -/
theorem getD_dualAddr (q : ℕ) (hq : q < Cat.n1 ws) :
    (Cat.plusProgram ws).getD (Cat.dualAddr ws q) .empty = .dual q := by
  set A := Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map (fun a : Letter => WordNode.letter a.1 a.2) with hA
  have hAl : A.length = Cat.n1 ws := (Cat.n1_eq ws).symm
  have he : Cat.plusProgram ws = (A ++ (List.range (Cat.n1 ws)).map WordNode.dual) ++
      ((List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws) ++ (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws)) := by
    simp [plusProgram_eq0, plusProgram0, hA]
  have hd : Cat.dualAddr ws q = A.length + q := by rw [hAl]; rfl
  rw [he, hd, List.getD_append _ _ _ _ (by simp [hAl]; omega), List.getD_append_right _ _ _ _ (by omega)]
  simp [hq]

/-- **A node between the flattened nodes and the duals has at most one letter**: the empty node or a leaf. -/
theorem length_word_le_one (q : ℕ) (h0 : Cat.n0 ws ≤ q) (h1 : q < Cat.n1 ws) :
    ((Cat.plusProgram ws).word q).length ≤ 1 := by
  have hn1 := Cat.n1_eq ws
  rw [Cat.word_plus ws q (by omega), Cat.word0_lt_n1 ws q h1]
  by_cases hq : q = Cat.n0 ws
  · subst hq
    rw [show Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map (fun a : Letter => WordNode.letter a.1 a.2) =
        Cat.flat ws ++ ([WordNode.empty] ++ Cat.letters.map (fun a : Letter => WordNode.letter a.1 a.2)) by simp,
      show Cat.n0 ws = (Cat.flat ws).length + 0 from rfl, word_at _ _ 0 (by simp)]
    simp [WordNode.read]
  · have hj : q - (Cat.flat ws ++ [WordNode.empty]).length < Cat.letters.length := by
      simp only [List.length_append, List.length_map, List.length_singleton] at hn1 ⊢
      simp only [n0] at h0 hq; omega
    rw [show q = (Cat.flat ws ++ [WordNode.empty]).length + (q - (Cat.flat ws ++ [WordNode.empty]).length) by
      simp only [List.length_append, List.length_singleton]; simp only [n0] at h0 hq; omega,
      word_at _ _ _ (by simpa using hj)]
    simp [WordNode.read]

end PlusCatalogue

variable (Cat) (K : RecordKit) (r : Record)

/-- **Every table of `D⁺` has a source of the expansion.** -/
theorem plusD_tabSrc (hwt : r.WellTyped K) (hcov : r.Covered Cat K) :
    Cat.TabSrc r.program (Record.plusD Cat K r) :=
  Record.plusWith_tabSrc Cat _ K r hwt hcov

/-- **The source of a table of `D⁺`**: read forwards, the concatenation of the node of a port `(q, b)` with the leaf
of a letter; when the word of the port has at least two letters, `q` is a flattened node, the port is `q` or its dual
node, and the occurrence `⟨o, 0, 0, b⟩` of `q` is a direct root. -/
theorem plusD_table_src (htr : Cat.TransColour) (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {o l : ℕ}
    {s t : ℕ × Bool} (he : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0) :
    s.2 = false ∧ ∃ q b a, q < Cat.n1 r.program ∧ a ∈ Cat.letters ∧
      (Record.tws Cat K r).getD s.1 .empty = .cat (Cat.portNode r.program q b) (Cat.leafAddr r.program a) ∧
      (2 ≤ ((Record.tws Cat K r).word (Cat.portNode r.program q b)).length →
        q < Cat.n0 r.program ∧ (⟨o, 0, 0, b⟩ : OccBlock) ∈ Record.directRoots Cat K r q ∧
        ((b = false ∧ Cat.portNode r.program q b = q) ∨ (b = true ∧
          (Record.tws Cat K r).getD (Cat.portNode r.program q b) .empty = .dual q ∧
          q < Cat.portNode r.program q b ∧ Cat.n0 r.program ≤ Cat.portNode r.program q b))) := by
  have hS := PlusCatalogue.TabSrc.mem 0 (plusD_tabSrc Cat K r hwt hcov) he
  obtain ⟨hs2, q, b, a, hq, ha, hnode⟩ := PlusCatalogue.SrcOK.node hS
  obtain ⟨-, q', b', a', hq', ha', haddr⟩ := hS
  refine ⟨hs2, q, b, a, hq, ha, hnode, fun h2 => ?_⟩
  have hn0 := PlusCatalogue.n0_lt_n1 (Cat := Cat) (ws := r.program)
  have hn1 := Cat.le_length_plusProgram r.program
  -- the port has at most one letter when its node is not flattened
  have hqn0 : q < Cat.n0 r.program := by
    by_contra hc
    have hle := PlusCatalogue.length_word_le_one (Cat := Cat) r.program q (by omega) hq
    have hw : ((Record.tws Cat K r).word (Cat.portNode r.program q b)).length =
        ((Cat.plusProgram r.program).word q).length := by
      show ((Cat.plusProgram r.program).word (Cat.portNode r.program q b)).length = _
      unfold PlusCatalogue.portNode
      split
      · rw [Cat.word_dualAddr r.program q hq, length_dualWord]
      · rfl
    omega
  -- the source address is past the duals
  have hsrc : 2 * Cat.n1 r.program ≤ s.1 := by
    rcases haddr with h | ⟨sc, cc, -, h⟩
    · rw [h]; simp only [PlusCatalogue.transAddr]; omega
    · rw [h]; simp only [PlusCatalogue.catAddr]; omega
  have hpn := Cat.portNode_lt r.program q hq b
  have hport : (b = false ∧ Cat.portNode r.program q b = q) ∨ (b = true ∧
      (Record.tws Cat K r).getD (Cat.portNode r.program q b) .empty = .dual q ∧
      q < Cat.portNode r.program q b ∧ Cat.n0 r.program ≤ Cat.portNode r.program q b) := by
    cases b
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨rfl, PlusCatalogue.getD_dualAddr r.program q hq, ?_, ?_⟩ <;>
        simp only [PlusCatalogue.portNode, PlusCatalogue.dualAddr, ↓reduceIte] <;> omega
  refine ⟨hqn0, ?_, hport⟩
  refine mem_directRoots_transport Cat K r (mem_plusTagged_of_table Cat K htr r hcov he) hs2 hnode (by omega)
    (by omega) hqn0 ?_
  rcases hport with ⟨rfl, h⟩ | ⟨rfl, h1, h2, h3⟩
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h1, h2, h3⟩

variable (wl : ℕ → Word)

/-- **The decorated program of `D⁺` reads the word of a port as the decorated port**: at the node `q` itself
(`b = false`) or at its dual node (`b = true`), the decorated word is the decorated port `(q, !b)`; and it carries
the word of the program. -/
theorem decoWord_portNode (hflat : Cat.flat r.program = flatD wl r.program) (Pe : DecoProgram) {q : ℕ} {b : Bool}
    (hq : q < Cat.n0 r.program)
    (hport : (b = false ∧ Cat.portNode r.program q b = q) ∨ (b = true ∧
      (Record.tws Cat K r).getD (Cat.portNode r.program q b) .empty = .dual q ∧
      q < Cat.portNode r.program q b ∧ Cat.n0 r.program ≤ Cat.portNode r.program q b)) :
    Cat.portNode r.program q b < (Record.plusDecoProgram Cat wl K r ++ Pe).length ∧
    ((Record.plusDecoProgram Cat wl K r ++ Pe).word (Cat.portNode r.program q b)).map Prod.fst =
      (Record.tws Cat K r).word (Cat.portNode r.program q b) ∧
    (Record.plusDecoProgram Cat wl K r ++ Pe).word (Cat.portNode r.program q b) =
      decoWordAt (Record.plusDecoProgram Cat wl K r ++ Pe) q (!b) := by
  set Pd := Record.plusDecoProgram Cat wl K r with hPd
  have hE : eraseDecorated Pd = Cat.plusProgram r.program := eraseDecorated_recordPlusDeco Cat wl K r hflat
  have hlen : Pd.length = (Cat.plusProgram r.program).length := by
    rw [← hE]; simp [eraseDecorated]
  have hn0 := PlusCatalogue.n0_lt_n1 (Cat := Cat) (ws := r.program)
  have hn1 := Cat.le_length_plusProgram r.program
  have hql : q < Cat.n1 r.program := by omega
  have hpn := Cat.portNode_lt r.program q hql b
  have hxl : Cat.portNode r.program q b < Pd.length := by rw [hlen]; omega
  have hwx : (Pd ++ Pe).word (Cat.portNode r.program q b) = Pd.word (Cat.portNode r.program q b) :=
    DecoProgram.word_append Pd Pe hxl
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [hwx, word_eraseDecorated, hE]
    rfl
  · rw [hwx]
    rcases hport with ⟨rfl, h⟩ | ⟨rfl, hd, hqx, -⟩
    · rw [h, decoWordAt_append_of_lt Pd Pe (by omega)]
      rfl
    · have hnode : Pd.node (Cat.portNode r.program q true) = .dual q := by
        have h1 := getD_eraseDecorated Pd (Cat.portNode r.program q true)
        rw [hE] at h1
        have h2 : (Record.tws Cat K r).getD (Cat.portNode r.program q true) .empty =
            (Cat.plusProgram r.program).getD (Cat.portNode r.program q true) .empty := rfl
        rw [← h2, hd] at h1
        cases hn : Pd.node (Cat.portNode r.program q true) <;> rw [hn] at h1 <;>
          simp [DecoNode.eraseAt] at h1
        · subst h1; rfl
      rw [decoWordAt_append_of_lt Pd Pe (by omega)]
      exact decoWordAt_dual hnode hqx true

end SymPlGH.Paper.Section14Record
