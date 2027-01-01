module

public import SymPlGH.Paper.Section14RecordMoveM2FacesCupValue
public import SymPlGH.Paper.Section14RecordMoveM2InvRunTyped

/-!
# The string of the content of the face of `ra` after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

A chain of nested cups placed at the letter `i` of a node `a` has the target string of `a` with the strings of its
nodes and their dual inserted after `i` letters (`cupChain_tgt`). After the contraction with its cups (`m2Core`) the content of the
face of `ra` has the target string of the old content with the string `U` of the nodes of the pieces and its dual
inserted at the letter `m2Pos` (`m2Core_cupTgt`); every old node keeps its target string (`m2Core_tgt_old`). The string `U` is the
string of the pieces of the moved interval (`m2Pn_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit}

theorem dualWord_append_m2c (U V : Word) :
    WordNode.dualWord (U ++ V) = WordNode.dualWord V ++ WordNode.dualWord U := by
  simp [WordNode.dualWord]

/-- **The target string of a chain of nested cups**: after `k` cups placed at `i` (plus the letters before), the
target of `a` with the strings of the first `k` nodes and their dual inserted after `i` letters. -/
theorem cupChain_tgt (r : Record) (ps : List ℕ) (a n i : ℕ) (ha : a < n)
    (hchain : ∀ k (hk : k < ps.length), ∃ hi : n + k < r.exprs.length, r.exprs[n + k] =
      .placeCup ps[k] (chainBase a n k) (i + nodesLetters r.program (ps.take k)))
    (hi : i ≤ (nodeValue K r a).tgt.length) :
    ∀ k ≤ ps.length, (nodeValue K r (chainBase a n k)).tgt =
      (nodeValue K r a).tgt.take i ++ ((ps.take k).flatMap r.program.word ++
        WordNode.dualWord ((ps.take k).flatMap r.program.word)) ++ (nodeValue K r a).tgt.drop i := by
  intro k
  induction k with
  | zero => intro _; simp [chainBase, WordNode.dualWord]
  | succ k ih =>
    intro hk
    have hk' : k < ps.length := hk
    obtain ⟨hi', he⟩ := hchain k hk'
    have hbelow : chainBase a n k < n + k := by unfold chainBase; split <;> omega
    have hnode : chainBase a n (k + 1) = n + k := by simp [chainBase]
    rw [hnode, nodeValue_placeCup_at hi' he hbelow]
    show (nodeValue K r (chainBase a n k)).tgt.take (i + nodesLetters r.program (ps.take k)) ++
        (r.program.word ps[k] ++ WordNode.dualWord (r.program.word ps[k])) ++
        (nodeValue K r (chainBase a n k)).tgt.drop (i + nodesLetters r.program (ps.take k)) = _
    rw [ih (by omega)]
    set T := (nodeValue K r a).tgt
    set U := (ps.take k).flatMap r.program.word
    have hU : (T.take i ++ U).length = i + nodesLetters r.program (ps.take k) := by
      simp only [List.length_append, List.length_take, U, List.length_flatMap, nodesLetters]
      omega
    have e : T.take i ++ (U ++ WordNode.dualWord U) ++ T.drop i =
        (T.take i ++ U) ++ (WordNode.dualWord U ++ T.drop i) := by simp only [List.append_assoc]
    rw [e, ← hU, List.take_left, List.drop_left, List.take_succ_eq_append_getElem hk', List.flatMap_append,
      dualWord_append_m2c]
    simp [U]

variable {r r' : Record} {d : ℕ}

/-- **An old node keeps its target string after the contraction.** -/
theorem m2Core_tgt_old (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r') {i : ℕ}
    (hi : i < r.exprs.length) : (nodeValue K r' i).tgt = (nodeValue K r i).tgt := by
  rw [nodeValue_extend hK (m2Core_extends h) hI.backward hI.exprsBelow i hi]

/-- **The target string of the content of the face of `ra` after the contraction**: the old target with the
string `U` of the nodes of the pieces and its dual inserted at the letter `m2Pos`. -/
theorem m2Core_cupTgt (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1) (hpos : r.m2Pos d ≤ (nodeValue K r (r.m2CupFace d).2.2).tgt.length) :
    (nodeValue K r' (cupChainTop (r.m2Pn d) (r.m2CupFace d).2.2 r.exprs.length)).tgt =
      (nodeValue K r (r.m2CupFace d).2.2).tgt.take (r.m2Pos d) ++
        ((r.m2Pn d).flatMap r'.program.word ++ WordNode.dualWord ((r.m2Pn d).flatMap r'.program.word)) ++
        (nodeValue K r (r.m2CupFace d).2.2).tgt.drop (r.m2Pos d) := by
  have hc := (m2_content_facts hI hface).1
  have hchain : ∀ k (hk : k < (r.m2Pn d).length), ∃ hi : r.exprs.length + k < r'.exprs.length,
      r'.exprs[r.exprs.length + k] = .placeCup (r.m2Pn d)[k] (chainBase (r.m2CupFace d).2.2 r.exprs.length k)
        (r.m2Pos d + nodesLetters r'.program ((r.m2Pn d).take k)) := by
    intro k hk
    obtain ⟨hi, he⟩ := m2Core_getElem_first h k hk
    exact ⟨hi, by rw [he]; rfl⟩
  have hold := m2Core_tgt_old hK hI h hc
  have hv := cupChain_tgt (K := K) r' (r.m2Pn d) _ _ _ hc hchain (by rw [hold]; exact hpos)
    (r.m2Pn d).length le_rfl
  rw [cupChainTop_eq_chainBase, hv, List.take_length, hold]

/-- **The letter of the cut lies within the content of the face of `ra`**, when the items of the content are cut
there. -/
theorem m2Pos_le (hI : RunInvCore K r) (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1)
    (hcut : ∀ tgt, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems r.program (r.m2Pos d) tgt = some s) :
    r.m2Pos d ≤ (nodeValue K r (r.m2CupFace d).2.2).tgt.length := by
  obtain ⟨hm, -⟩ := m2CupFace_mem hface
  obtain ⟨its, hl⟩ := hI.contentLegs _ hm
  have hc := lt_of_exprLegs_some hl
  obtain ⟨src, tgt, he, -, ht, -⟩ := hI.typed _ hc
  rw [hl] at he
  cases he
  obtain ⟨s, hs⟩ := hcut _ hl
  obtain ⟨hsplit, hlen⟩ := splitItems_spec' r.program _ _ s hs
  rw [← ht, hsplit, ← hlen]
  simp [itemsWord]

/-- **The string of the nodes of the pieces** after the contraction is the string of the pieces of the moved
interval. -/
theorem m2Pn_word (hI : RunInvCore K r) (h : m2Core r d = some r') :
    (r.m2Pn d).flatMap r'.program.word = piecesWord r.program (intervalPieces (r.m2Fz d)) := by
  have hb := m2Pieces_below (d := d) hI
  have hw := pieceNodes_word hI.backward (intervalPieces (r.m2Fz d)) hb
  obtain ⟨more, hm⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d))
    ((r.m2Wy d).1, 2 * r.keyBound + 1)
  have hprog : r'.program = (r.m2Wy d).1 ++ more := by rw [m2Core_program_eq h]; exact hm
  have hlen := length_pieceNodes r.program (intervalPieces (r.m2Fz d))
  unfold piecesWord Record.m2Pn
  have key : ∀ (ns : List ℕ) (ps : List (ℕ × Bool)), ns.length = ps.length →
      (∀ y ∈ ns.zip ps, y.1 < (r.m2Wy d).1.length ∧ (r.m2Wy d).1.word y.1 = pieceWord r.program y.2) →
      ns.flatMap r'.program.word = ps.flatMap (pieceWord r.program) := by
    intro ns
    induction ns with
    | nil => intro ps hl _; cases ps with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons n ns ih =>
      intro ps hl hy
      cases ps with
      | nil => simp at hl
      | cons x ps =>
        simp only [List.flatMap_cons]
        have h₀ := hy (n, x) List.mem_cons_self
        rw [hprog, WordProgram.word_append _ _ h₀.1, h₀.2,
          ← hprog, ih ps (by simpa using hl) fun y hy' => hy y (List.mem_cons_of_mem _ hy')]
  by_cases hps : intervalPieces (r.m2Fz d) = []
  · rw [hps]; rfl
  · have hwy : r.m2Wy d = writePieces r.program (intervalPieces (r.m2Fz d)) := by
      unfold Record.m2Wy m2Write; simp [hps]
    exact key _ _ hlen (by rw [hwy]; exact hw)

end SymPlGH.Paper.Section14Record
