module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoInputs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupInputs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopiesRecord
public import SymPlGH.Paper.Section14RecordPlusRunsFlowBalance
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordPlusPorts
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeNodes

/-!
# The decorated program of the walk of the evaluation expression of a record (Section 14.10, Lemma 14.47;
Lemma 14.37)

The decorated program of the walk of the evaluation expression of a record with the input references
(`Record.privP0I`) is a decorated program of the evaluation program (`privDecoPrefix` of the decorated program of `D⁺`
and the words of the island cores, `eraseDecorated_privPd`), followed by the leaves of their own of the word nodes of
the expression and further nodes, the copies and the input nodes (`privP0I_split`). The island entries read their
copies there (`islNodes_privP0I`), and when every transport of the expression reads its source at the address of a
transport of `D⁺` from a port, the source node is the concatenation of the port node and the leaf of the current
(`transNode_privP0C`, the hypothesis of `inputs_htrI`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL dlL : ℕ → Bool) (varOf : ℕ → ℕ) (r : Record)

/-- The input nodes of the walk of the evaluation expression of a record. -/
abbrev Record.privInNodes : DecoProgram :=
  inSuffix (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r))
    Cat.transLabel (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length
    (Record.privInLab Cat Ev wl K starts varOf r) (Record.evalWith Cat Ev K starts r).2

/-- **The decorated program of the walk with the input references** is the decorated prefix, the leaves of their own
of the word nodes of the evaluation expression, then the copies of the leaves, the strip nodes and the input nodes. -/
theorem privP0I_split :
    Record.privP0I Cat Ev wl K starts slL dlL varOf r =
      privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r) ++
        wordExtras (Record.evalProgram Cat Ev K r) (Record.privExtraLab Cat Ev K starts varOf r)
          (Record.evalWith Cat Ev K starts r).2 ++
        (Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r ++
          stripsFrom (Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
            (Record.privStripCores Cat Ev K starts slL r) ++
          Record.privInNodes Cat Ev wl K starts slL dlL varOf r) := by
  show Record.privP0C Cat Ev wl K starts slL dlL varOf r ++ Record.privInNodes Cat Ev wl K starts slL dlL varOf r = _
  unfold Record.privP0C Record.privP0 privDecoProgram
  simp only [List.append_assoc]

/-- **The decorated prefix is a decorated program of the evaluation program**, at a record with its flattened words. -/
theorem eraseDecorated_privPd (hflat : Cat.flat r.program = flatD wl r.program) :
    eraseDecorated (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)) =
      Record.evalProgram Cat Ev K r := by
  rw [eraseDecorated_privDecoPrefix, eraseDecorated_privPlusDeco Cat wl K varOf r hflat,
    plusProgram_append_privIsl]

/-- **The strip node of a strip** in the decorated program with the input references, as in `privP0C`. -/
theorem word_privP0I_strip {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0) (hs : islStripE Cat.transLabel slL e.2.2 = true)
    {hh o : ℕ} {q : ℕ × Bool} (hsite : Record.privStripSite Cat Ev K starts slL r e.1 = some (hh, o, .cup q))
    (hq : q.1 < (Record.plusDecoProgram Cat wl K r).length) :
    (Record.privP0I Cat Ev wl K starts slL dlL varOf r).word (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r e.1) =
      stripRefWord ((Record.privPlusDeco Cat wl K varOf r).word q.1)
        (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r e.1) q.2 := by
  have hm := mem_privStripCores Cat Ev K starts slL r he hs
  rw [hsite] at hm
  simp only [sitePort] at hm
  have hmem : e.1 ∈ (Record.privStripCores Cat Ev K starts slL r).map Prod.fst := List.mem_map.mpr ⟨_, hm, rfl⟩
  have hbase : Record.privCopyBase Cat Ev wl K starts slL dlL varOf r e.1 =
      stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r) (Record.privStripCores Cat Ev K starts slL r)
        e.1 := by
    unfold Record.privCopyBase; rw [if_pos hmem]
  have hlenPd := length_privPlusDeco Cat wl K varOf r
  have hle := length_privPlusDeco_le Cat Ev wl K starts varOf r
  have hqP : q.1 < (Record.privP0 Cat Ev wl K starts varOf r ++
      Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r).length := by
    rw [List.length_append]; omega
  have hw := word_stripsFrom (Record.privP0 Cat Ev wl K starts varOf r ++
    Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r) (Record.privInNodes Cat Ev wl K starts slL dlL varOf r) _
    (nodup_privStripCores Cat Ev K starts slL r) hm hqP
  have hP0 : (Record.privP0 Cat Ev wl K starts varOf r).word q.1 = (Record.privPlusDeco Cat wl K varOf r).word q.1 := by
    unfold Record.privP0 privDecoProgram privDecoPrefix
    rw [List.append_assoc, DecoProgram.word_append _ _ (by omega)]
  have hpre : (Record.privP0 Cat Ev wl K starts varOf r ++
      Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r).word q.1 =
      (Record.privPlusDeco Cat wl K varOf r).word q.1 := by
    rw [DecoProgram.word_append _ _ (by omega), hP0]
  rw [hbase]
  show (Record.privP0 Cat Ev wl K starts varOf r ++ Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r ++
    stripsFrom (Record.privP0 Cat Ev wl K starts varOf r ++
      Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r).length (Record.privStripCores Cat Ev K starts slL r) ++
    Record.privInNodes Cat Ev wl K starts slL dlL varOf r).word _ = _
  rw [hw, hpre]

/-- **The letter `k` of the copy of a leaf** in the decorated program with the input references, as in `privP0C`. -/
theorem word_privP0I_letter {off : ℕ} {W : Word} (h : (off, W) ∈ Record.privCores Cat Ev K starts slL dlL r) {k : ℕ}
    (hk : k < W.length) :
    (Record.privP0I Cat Ev wl K starts slL dlL varOf r).word
        (copyLetter (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off) k) =
      [copyDL (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r off)
        (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off) W k] := by
  rw [privCopyBase_leaf Cat Ev wl K starts slL dlL varOf r h]
  have := word_copiesFrom_letter (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r)
    (Record.privP0 Cat Ev wl K starts varOf r)
    (stripsFrom (Record.privStripBase Cat Ev wl K starts slL dlL varOf r) (Record.privStripCores Cat Ev K starts slL r) ++
      Record.privInNodes Cat Ev wl K starts slL dlL varOf r) _ (nodup_islandCores slL dlL _ _ _) h hk
  rw [← List.append_assoc] at this
  exact this

/-- **The island entries read their copies and their strip nodes** in the decorated program with the input
references (`IslNodes`), when every strip stands for a cup of `D⁺` on a port whose word is the word `Y` of the strip. -/
theorem islNodes_privP0I
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ Cat.transLabel → slL l = true → ∃ hh o q, Record.privStripSite Cat Ev K starts slL r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram Cat wl K r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram Cat wl K r)) q =
          stripWord (portWordAt (Record.evalProgram Cat Ev K r) t))
    {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0) {l : ℕ} {s t : ℕ × Bool}
    (hJ : e.2.2 = .table l s t) (hl : l ≠ Cat.transLabel) :
    IslNodes (Record.evalProgram Cat Ev K r) slL dlL (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r)
      (Record.privP0I Cat Ev wl K starts slL dlL varOf r) e.1 l t := by
  constructor
  · intro hs
    obtain ⟨hh, o, q, hsite, hq, hw⟩ := hY e he l s t hJ hl hs
    have hst : islStripE Cat.transLabel slL e.2.2 = true := by rw [hJ]; simp [islStripE, hl, hs]
    rw [word_privP0I_strip Cat Ev wl K starts slL dlL varOf r he hst hsite hq, map_fst_stripRefWord,
      word_privPlusDeco, List.map_map, ← hw]
    have hfst : (Prod.fst ∘ relabelLetterD fun p => (varOf p.1, p.2)) = (Prod.fst : DecoLetter → Letter) := rfl
    rw [hfst, word_eraseDecorated]
    unfold portWordAt
    rfl
  · intro hs hd k hk
    have hW : islWord (Record.evalProgram Cat Ev K r) Cat.transLabel slL dlL e.2.2 =
        some (portWordAt (Record.evalProgram Cat Ev K r) t) := by
      rw [hJ]; simp [islWord, hl, hs, hd]
    rw [word_privP0I_letter Cat Ev wl K starts slL dlL varOf r (mem_privCores Cat Ev K starts slL dlL r he hW) hk]
    rfl

/-- **The source node of a transport read from a port of `D⁺`** in the erased decorated program with the copies: the
concatenation of the port node and the leaf of the current, the leaf of one letter, the source read forwards. -/
theorem transNode_privP0C (hflat : Cat.flat r.program = flatD wl r.program) {s : ℕ × Bool}
    (hs : ∃ (a : ℕ × Bool) (M : ℕ), a.1 < Cat.n1 r.program ∧ (M, false) ∈ Cat.letters ∧
      s = (Cat.transAddr r.program a.1 a.2 (M, false) true, false)) :
    s.2 = false ∧ s.1 < (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).length ∧
      ∃ x y, (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).getD s.1 .empty = .cat x y ∧
        x < (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length ∧
        (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).word y =
          [((eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).word y).headD (0, false)] ∧
        (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).word s.1 =
          (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).word x ++
            (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).word y := by
  obtain ⟨a, M, ha, hM, rfl⟩ := hs
  obtain ⟨m, hm⟩ := eraseDecorated_privP0C Cat Ev wl K starts slL dlL varOf r hflat
  obtain ⟨m', hm'⟩ := evalProgram_eq_append Cat Ev K r
  set E := eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r) with hE
  have hEq : E = Cat.plusProgram r.program ++ (m' ++ m) := by rw [hm, hm', List.append_assoc]
  have hlenE : (Cat.plusProgram r.program).length ≤ E.length := by rw [hEq, List.length_append]; omega
  have hlenP : E.length = (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length := by
    rw [hE]; simp [eraseDecorated]
  have htr := PlusCatalogue.transAddr_lt ha a.2 hM true
  have hpn : Cat.portNode r.program a.1 a.2 < (Cat.plusProgram r.program).length :=
    lt_of_lt_of_le (Cat.portNode_lt r.program a.1 ha a.2)
      (le_trans (by omega) (Cat.le_length_plusProgram r.program))
  have hlf : Cat.leafAddr r.program (M, false) < (Cat.plusProgram r.program).length :=
    lt_of_lt_of_le (Cat.leafAddr_lt r.program _ hM) (le_trans (by omega) (Cat.le_length_plusProgram r.program))
  have hw : ∀ i, i < (Cat.plusProgram r.program).length → E.word i = (Cat.plusProgram r.program).word i := by
    intro i hi
    rw [hEq]
    exact WordProgram.word_append _ _ hi
  refine ⟨rfl, by omega, Cat.portNode r.program a.1 a.2, Cat.leafAddr r.program (M, false), ?_, by omega, ?_, ?_⟩
  · rw [hEq, List.getD_append _ _ _ _ htr]
    exact PlusCatalogue.node_transAddr r.program a.1 ha a.2 (M, false) hM
  · rw [hw _ hlf, Cat.word_leafAddr r.program _ hM]
    rfl
  · rw [hw _ htr, hw _ hpn, hw _ hlf, Cat.word_transAddr r.program a.1 ha a.2 _ hM true, Cat.word_leafAddr r.program _ hM]
    rfl

end SymPlGH.Paper.Section14Record
