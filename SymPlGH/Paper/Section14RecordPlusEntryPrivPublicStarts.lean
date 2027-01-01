module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesNodes
public import SymPlGH.Paper.Section14RecordPlusRunsChainNormStarts
public import SymPlGH.Paper.Section14DecorationsRecordStarts
public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoords
public import SymPlGH.Paper.Section14RibbonEndsDegree
public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsNames
public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsKit

/-!
# The starts of the runs through the source letters of the transports of `D⁺` (Section 14.10,
Lemma 14.46; proof of Lemma 14.37)

At a closed record, the search for the normalised start of the run through a source letter `(o, k)` of a table of
`D⁺` succeeds (`Record.srcWalk_isSome_of`) when the letter is no colour letter and no occurrence letter of a letter
node of the flattened prefix: the run has an auxiliary end. This holds at the current `k = |Y|` of a table that is
no leaf of its own on a colour run (`Record.srcWalk_current_isSome`), and at the letter `k = 0` of a travelling word
`Y` of one letter that reads no node of the flattened prefix and is no colour letter (`Record.srcWalk_single_isSome`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {wl : ℕ → Word}
  (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
  (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r)
  {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
  (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The start of the run through a source letter of a table is found**: at a source letter `(o, k)` of a table of
`D⁺` that is no colour letter and no occurrence letter of a letter node of the flattened prefix. -/
theorem Record.srcWalk_isSome_of {o l : ℕ} {s t : ℕ × Bool}
    (hD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0) {k : ℕ}
    (hk : k < (portWordAt (Record.tws Cat K r) s).length)
    (hcolk : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) (o, k) = false)
    (hres : ∀ L B, L < Cat.n0 r.program → Record.isLetterNode Cat K r L = true →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B → (o, k) ≠ blockLetter (Record.tws Cat K r) L B 0) :
    (Record.srcWalk Cat K r o k).isSome := by
  have hT := (table_plusD_tagged htr hcov hD).1
  have hsrc : ((o, k) : ℕ × ℕ) ∈ (runSrc (Record.tws Cat K r) (CExpr.table (S := P.R.signature) l s t) o).map
      Prod.fst := by
    simp only [runSrc, lettersAt, List.map_map]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have hrlT : RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (o, k) :=
    ⟨(o, .table l s t), hT, rfl, Or.inl hsrc⟩
  have hrlD : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) (o, k) :=
    ⟨(o, .table l s t), hD, rfl, Or.inl hsrc⟩
  obtain ⟨a₁, -, -, haE, -, hxa, -, -⟩ := (plusRunInvW_closed hc hinv).1.2.1 _ hrlT
  have hA₁ : Record.AuxEnd Cat K r a₁ := by
    refine auxEnd_of_colAt htr hcov hinj haE ?_
    rw [← Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords hxa]
    exact hcolk
  have hsel : ∀ o' ls, (o', CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      ((o, k) : ℕ × ℕ) ≠ (o', 0) ∧ ((¬ ∃ k', (((o, k) : ℕ × ℕ).1, CExpr.occ k') ∈
        leavesFrom (Record.plusD Cat K r) 0) ∨
        ∀ φ, ¬ RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 (o, k) (o', 0) φ) := by
    intro o' ls hs
    refine ⟨fun h => ?_, Or.inl fun ⟨k', hk'⟩ => ?_⟩
    · simp only [Prod.mk.injEq] at h
      rw [← h.1] at hs
      have := leaf_unique_of hs hD rfl
      simp at this
    · have := leaf_unique_of hk' hD rfl
      simp at this
  obtain ⟨⟨x₁, steps⟩, hw⟩ := Option.isSome_iff_exists.mp
    (Record.letterWalk_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha hrlD
      ⟨a₁, hA₁, hxa⟩ hsel hres)
  obtain ⟨hseed, hchain⟩ := Record.letterWalk_sound hw
  have hlk := Record.startChain_linked htr hcov hLC hR hc hinv hflatT hf ha
    (Record.letterWalk_letterRibbons hw) hchain
  have hcol : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) x₁ = false := by
    rw [Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords (Relation.EqvGen.trans _ _ _ hlk hxa)]
    exact colAt_auxEnd htr hcov hinj hA₁
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (Record.normStart_isSome htr hcov hinj (w := (x₁, steps)) hseed hcol)
  unfold Record.srcWalk
  rw [hw, Option.bind_some, hb]
  rfl

/-! ## The source letters of the tables -/

namespace PlusCatalogue

variable (ws : WordProgram)

/-- **A node between the flattened nodes and the duals is the empty node or the leaf of a letter.** -/
theorem getD_srcMid {q : ℕ} (h0 : Cat.n0 ws ≤ q) (h1 : q < Cat.n1 ws) :
    (Cat.plusProgram ws).getD q .empty = .empty ∨ ∃ c d, (Cat.plusProgram ws).getD q .empty = .letter c d := by
  set A := Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map (fun a : Letter => WordNode.letter a.1 a.2) with hA
  have hAl : A.length = Cat.n1 ws := (Cat.n1_eq ws).symm
  have he : Cat.plusProgram ws = A ++ ((List.range (Cat.n1 ws)).map WordNode.dual ++
      ((List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws) ++ (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws))) := by
    simp [plusProgram_eq0, plusProgram0, hA]
  rw [he, List.getD_append _ _ _ _ (by omega)]
  have hn0 : Cat.n0 ws = (Cat.flat ws).length := rfl
  rw [hA, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
  rcases Nat.eq_zero_or_pos (q - (Cat.flat ws).length) with hz | hz
  · left; rw [hz]; rfl
  · right
    have hlt : q - (Cat.flat ws).length - 1 < Cat.letters.length := by
      simp only [hA, List.length_append, List.length_map, List.length_singleton] at hAl; omega
    rw [show q - (Cat.flat ws).length = (q - (Cat.flat ws).length - 1) + 1 by omega]
    simp only [List.singleton_append, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map]
    exact ⟨_, _, rfl⟩

/-- **No node of the flattened prefix occurs in a node between the flattened nodes and the duals.** -/
theorem subOcc_srcMid {L q : ℕ} (hL : L < Cat.n0 ws) (h0 : Cat.n0 ws ≤ q) (h1 : q < Cat.n1 ws) (f : ℕ) :
    subOcc (Cat.plusProgram ws) L (f + 1) q = [] := by
  have hqL : q ≠ L := by omega
  rcases getD_srcMid ws h0 h1 with h | ⟨c, d, h⟩
  · rw [subOcc]
    simp only [h, hqL, if_false, List.nil_append]
  · rw [subOcc_letter _ h, if_neg hqL]

/-- **No node of the flattened prefix occurs in a port of a node between the flattened nodes and the duals.** -/
theorem subOcc_portNode_srcMid {L q : ℕ} (hL : L < Cat.n0 ws) (h0 : Cat.n0 ws ≤ q) (h1 : q < Cat.n1 ws) (b : Bool) :
    subOcc (Cat.plusProgram ws) L (Cat.portNode ws q b + 1) (Cat.portNode ws q b) = [] := by
  cases b
  · exact subOcc_srcMid ws hL h0 h1 _
  · have hd := getD_dualAddr (Cat := Cat) ws q h1
    have hpd : Cat.portNode ws q true = Cat.dualAddr ws q := rfl
    rw [hpd]
    have hne : Cat.dualAddr ws q ≠ L := by unfold dualAddr; omega
    have hlt : q < Cat.dualAddr ws q := by unfold dualAddr; omega
    simp only [subOcc, hd, hne, hlt, ite_false, ite_true, List.nil_append]
    obtain ⟨f, hf⟩ : ∃ f, Cat.dualAddr ws q = f + 1 := ⟨Cat.dualAddr ws q - 1, by omega⟩
    rw [hf, subOcc_srcMid ws hL h0 h1 f]
    rfl

end PlusCatalogue

variable (Cat K r) in
/-- **The source of a table of `D⁺` stands past the duals.** -/
theorem plusD_table_srcAddr (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {o l : ℕ} {s t : ℕ × Bool}
    (he : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0) : 2 * Cat.n1 r.program ≤ s.1 := by
  obtain ⟨-, q', b', a', hq', ha', haddr⟩ := PlusCatalogue.TabSrc.mem 0 (plusD_tabSrc Cat K r hwt hcov) he
  rcases haddr with h | ⟨sc, cc, -, h⟩
  · rw [h]; simp only [PlusCatalogue.transAddr]; omega
  · rw [h]; simp only [PlusCatalogue.catAddr]; omega

/-- **An occurrence letter of a letter node at a table** stands at its target, or inside the travelling word `x` of
the source `.cat x x'`, for `x'` a letter past the flattened prefix. -/
theorem occ_table_letter {o l : ℕ} {s t : ℕ × Bool}
    (hT : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0) (hs2 : s.2 = false) {x x' : ℕ}
    (hs : (Record.tws Cat K r).getD s.1 .empty = .cat x x') (hx' : ∃ c d, (Record.tws Cat K r).getD x' .empty = .letter c d)
    (hx'n : Cat.n0 r.program ≤ x') {L : ℕ} (hLn : L < Cat.n0 r.program) (hlet : Record.isLetterNode Cat K r L = true)
    {B : OccBlock} (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B) (hBl : B.leaf = o) :
    (portWordAt (Record.tws Cat K r) s).length ≤ (blockLetter (Record.tws Cat K r) L B 0).2 ∨
      ∃ kd ∈ subOcc (Record.tws Cat K r) L (x + 1) x, (blockLetter (Record.tws Cat K r) L B 0).2 = kd.1 := by
  obtain ⟨e, he, hel, bp, hbp, hbpp, hocc⟩ := hB
  have hee : e = (o, CExpr.table l s t) := leavesFrom_eq_of_fst he hT (by rw [hel, hBl])
  subst hee
  have hfl : Record.flen Cat K r L = 1 := Record.flen_letter hlet
  simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
  rcases hbp with rfl | rfl
  · right
    simp only at hbpp hocc
    have hocc' : (B.off, B.rev) ∈ subOcc (Record.tws Cat K r) L (s.1 + 1) s.1 := by
      unfold portOccs at hocc
      simp only [hs2, Bool.false_eq_true, ↓reduceIte, List.map_id_fun', id_eq] at hocc
      simpa using hocc
    have hsL : s.1 ≠ L := by
      intro h
      unfold Record.isLetterNode at hlet
      rw [← h, hs] at hlet
      cases hlet
    rw [subOcc_unfold, if_neg hsL, List.nil_append] at hocc'
    unfold armsW at hocc'
    rw [hs] at hocc'
    dsimp only at hocc'
    have hx'L : x' ≠ L := by omega
    obtain ⟨c, d, hg⟩ := hx'
    rw [subOcc_letter _ hg, if_neg hx'L] at hocc'
    simp only [List.map_nil, ite_self, List.append_nil] at hocc'
    by_cases hxs : x < s.1
    · rw [if_pos hxs] at hocc'
      refine ⟨_, hocc', ?_⟩
      unfold blockLetter
      simp only [Record.flen] at hfl
      rw [← hbpp, hfl]
      cases B.rev <;> simp
    · rw [if_neg hxs] at hocc'
      cases hocc'
  · left
    simp only at hbpp
    unfold blockLetter
    simp only [← hbpp]
    omega

/-- **The source word of a table of `D⁺`**: the word of the port followed by the letter of the leaf. -/
theorem plusD_table_word (htr : Cat.TransColour) (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {o l : ℕ}
    {s t : ℕ × Bool} (hD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0) {x x' : ℕ}
    (hs : (Record.tws Cat K r).getD s.1 .empty = .cat x x') :
    s.2 = false ∧ ∃ a, a ∈ Cat.letters ∧ x' = Cat.leafAddr r.program a ∧ Cat.n0 r.program ≤ x' ∧
      (Record.tws Cat K r).getD x' .empty = .letter a.1 a.2 ∧
      portWordAt (Record.tws Cat K r) s = (Record.tws Cat K r).word x ++ [a] := by
  obtain ⟨hs2, q, b, a, hq, ha', hnode, -⟩ := plusD_table_src Cat K r htr hwt hcov hD
  have hsA := plusD_table_srcAddr Cat K r hwt hcov hD
  have hpn := Cat.portNode_lt r.program q hq b
  have hla := Cat.leafAddr_lt r.program a ha'
  have hn0 := PlusCatalogue.n0_lt_n1 (Cat := Cat) (ws := r.program)
  have hwa : (Record.tws Cat K r).word (Cat.leafAddr r.program a) = [a] := Cat.word_leafAddr r.program a ha'
  have hgx' : (Record.tws Cat K r).getD (Cat.leafAddr r.program a) .empty = .letter a.1 a.2 := by
    show (Cat.plusProgram r.program).getD _ .empty = _
    rw [List.getD_eq_getElem?_getD, Cat.getElem?_leafAddr r.program a ha']; rfl
  have hws := word_cat_read hnode (by omega) (by omega)
  rw [hnode] at hs
  simp only [WordNode.cat.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  refine ⟨hs2, a, ha', rfl, ?_, hgx', ?_⟩
  · unfold PlusCatalogue.leafAddr; omega
  · unfold portWordAt
    rw [hs2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hws, hwa]

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The start of the run through the current of a transport is found** (Lemma 14.46): at a
table of `D⁺` with the source `.cat x x'` that is no leaf of its own on a colour run, the source letter `|x|` of the
current. -/
theorem Record.srcWalk_current_isSome {u o l : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hnce : ¬ Record.ColourHead Cat K r (u, o, CExpr.table l s t)) {x x' : ℕ}
    (hs : (Record.tws Cat K r).getD s.1 .empty = .cat x x') :
    (Record.srcWalk Cat K r o ((Record.tws Cat K r).word x).length).isSome := by
  have hD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0 := mem_leaves_of_wordNodes _ 0 0 _ he
  obtain ⟨hs2, a, ha', hx', hx'n, hgx', hpw⟩ := plusD_table_word htr hwt hcov hD hs
  have hT := (table_plusD_tagged htr hcov hD).1
  set Y := (Record.tws Cat K r).word x with hY
  have hls : (portWordAt (Record.tws Cat K r) s).length = Y.length + 1 := by rw [hpw]; simp
  have hlt := goodTable_len (tagged_table_good htr hcov hT hs2)
  have hwa : (Record.tws Cat K r).word x' = [a] := by rw [hx']; exact Cat.word_leafAddr r.program a ha'
  have hcont : tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length 0 = Y.length := by
    unfold tableCont
    rw [hs2]
    simp only [Bool.false_eq_true, ↓reduceIte, hs, hwa, List.length_singleton]
    rw [hls]
    simp
  have hj : RunJoins (Record.tws Cat K r) (CExpr.table (S := P.R.signature) l s t) o
      (o, (portWordAt (Record.tws Cat K r) s).length + 0) (o, Y.length) false := by
    refine ⟨0, ?_, rfl, by rw [hcont], rfl⟩
    have : (portWordAt (Record.tws Cat K r) t).length = (portWordAt (Record.tws Cat K r) s).length := hlt.symm
    omega
  have hlink : RunLinked (Record.tws Cat K r) (Record.plusTagged Cat K r).2
      (o, (portWordAt (Record.tws Cat K r) s).length + 0) (o, Y.length) :=
    Relation.EqvGen.rel _ _ ⟨false, runJoins_of_leaf (Record.tws Cat K r) _ 0 hT hj⟩
  have hcolT : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0)
      (o, (portWordAt (Record.tws Cat K r) s).length + 0) = false := by
    cases h : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0)
        (o, (portWordAt (Record.tws Cat K r) s).length + 0)
    · rfl
    · refine absurd ⟨fun q h' => ?_, ?_⟩ hnce
      · rcases h' with h' | h' <;> cases h'
      · simpa [Record.extraTarget] using h
  have hcolk : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) (o, Y.length) = false := by
    rw [← Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords hlink]
    exact hcolT
  refine Record.srcWalk_isSome_of hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha hD
    (by omega) hcolk ?_
  intro L B hL hlet hB hEq
  have hBl : B.leaf = o := (congrArg Prod.fst hEq).symm
  rcases occ_table_letter hT hs2 hs ⟨_, _, hgx'⟩ hx'n hL hlet hB hBl with h | ⟨kd, hkd, hkd'⟩
  · rw [← hEq] at h
    simp only at h
    omega
  · have hin := subOcc_inside L _ _ kd hkd
    have hfl : ((Record.tws Cat K r).word L).length = 1 := Record.flen_letter hlet
    have hk2 : ((Record.tws Cat K r).word x).length = kd.1 := by rw [← hkd', ← hEq]
    rw [hfl] at hin
    omega

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The start of the run through a travelling letter of a transport is found** (Lemma 14.46):
at a table of `D⁺` with the source `.cat x x'`, where `x` is the port `(q, b)` of a node `q` between the flattened
nodes and the duals (no node of the flattened prefix), of one letter and no colour letter, the source letter `0`. -/
theorem Record.srcWalk_single_isSome {u o l : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) {x x' : ℕ}
    (hs : (Record.tws Cat K r).getD s.1 .empty = .cat x x') {q : ℕ} {b : Bool} (hq0 : Cat.n0 r.program ≤ q)
    (hq1 : q < Cat.n1 r.program) (hxq : x = Cat.portNode r.program q b)
    (h1 : ((Record.tws Cat K r).word x).length = 1)
    (hcol : ∀ A ∈ (Record.tws Cat K r).word x, Cat.isColour A = false) :
    (Record.srcWalk Cat K r o 0).isSome := by
  have hD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0 := mem_leaves_of_wordNodes _ 0 0 _ he
  obtain ⟨hs2, a, ha', hx', hx'n, hgx', hpw⟩ := plusD_table_word htr hwt hcov hD hs
  have hT := (table_plusD_tagged htr hcov hD).1
  obtain ⟨A, hA0⟩ : ∃ A, ((Record.tws Cat K r).word x)[0]? = some A :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hAx : A ∈ (Record.tws Cat K r).word x := List.mem_of_getElem? hA0
  have hAs : (portWordAt (Cat.plusProgram r.program) s)[0]? = some A := by
    show (portWordAt (Record.tws Cat K r) s)[0]? = some A
    rw [hpw, List.getElem?_append_left (by omega)]
    exact hA0
  have hpos : 0 < (portWordAt (Cat.plusProgram r.program) s).length := by
    show 0 < (portWordAt (Record.tws Cat K r) s).length
    rw [hpw]; simp
  have hAl := port_listed (Cat := Cat) (L := leavesFrom (Record.plusTagged Cat K r).2 0) hinj hl
    (leavesFrom_nodup _ 0) s A (List.mem_of_getElem? hAs)
  have hcolk : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) (o, 0) = false := by
    rw [colAt_of_leaf (leavesFrom_nodup _ 0) hT 0]
    have hAg : (portWordAt (Cat.plusProgram r.program) s)[0]'hpos = A := by
      rw [List.getElem?_eq_getElem hpos] at hAs
      exact Option.some.inj hAs
    simp [leafLetterF, hpos]
    rw [hAg, colF_letter hinj hAl, hcol A hAx]
  refine Record.srcWalk_isSome_of hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha hD
    (by rw [hpw]; simp) hcolk ?_
  intro L B hL hlet hB hEq
  have hBl : B.leaf = o := (congrArg Prod.fst hEq).symm
  rcases occ_table_letter hT hs2 hs ⟨_, _, hgx'⟩ hx'n hL hlet hB hBl with h | ⟨kd, hkd, -⟩
  · rw [← hEq] at h
    simp only at h
    rw [hpw] at h
    simp at h
  · have hnil : subOcc (Record.tws Cat K r) L (x + 1) x = [] := by
      rw [hxq]
      exact PlusCatalogue.subOcc_portNode_srcMid r.program hL hq0 hq1 b
    rw [hnil] at hkd
    cases hkd

/-! ## The names at a travelling word on a flattened node -/

section Names

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

include htr hwt hcov in
/-- **A flattened node at the source of a table occurs there**: at a table of `D⁺` with the source `.cat x x'` where
`x` is the port `(q, b)` of a node `q` of the flattened prefix, the occurrence `⟨o, 0, 0, b⟩` of `q`, a direct root,
with the port `q` itself or its dual node. -/
theorem plusD_table_flatPort {o l : ℕ} {s t : ℕ × Bool}
    (hD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0) {x x' : ℕ}
    (hs : (Record.tws Cat K r).getD s.1 .empty = .cat x x') {q : ℕ} {b : Bool} (hqn0 : q < Cat.n0 r.program)
    (hxq : x = Cat.portNode r.program q b) :
    OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 q ⟨o, 0, 0, b⟩ ∧
      (⟨o, 0, 0, b⟩ : OccBlock) ∈ Record.directRoots Cat K r q ∧
      ((b = false ∧ Cat.portNode r.program q b = q) ∨ (b = true ∧
        (Record.tws Cat K r).getD (Cat.portNode r.program q b) .empty = .dual q ∧
        q < Cat.portNode r.program q b ∧ Cat.n0 r.program ≤ Cat.portNode r.program q b)) := by
  have hT := mem_plusTagged_of_table Cat K htr r hcov hD
  have hs2 := (table_plusD_tagged htr hcov hD).2
  have hsA := plusD_table_srcAddr Cat K r hwt hcov hD
  have hn0 := PlusCatalogue.n0_lt_n1 (Cat := Cat) (ws := r.program)
  have hq : q < Cat.n1 r.program := by omega
  have hpn := Cat.portNode_lt r.program q hq b
  have hport : (b = false ∧ Cat.portNode r.program q b = q) ∨ (b = true ∧
      (Record.tws Cat K r).getD (Cat.portNode r.program q b) .empty = .dual q ∧
      q < Cat.portNode r.program q b ∧ Cat.n0 r.program ≤ Cat.portNode r.program q b) := by
    cases b
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨rfl, PlusCatalogue.getD_dualAddr r.program q hq, ?_, ?_⟩ <;>
        simp only [PlusCatalogue.portNode, PlusCatalogue.dualAddr, ↓reduceIte] <;> omega
  subst hxq
  refine ⟨?_, ?_, hport⟩
  · refine ⟨(o, .table l s t), hT, rfl, (0, s), by simp [leafPorts], rfl, ?_⟩
    show (0, b) ∈ portOccs (Record.tws Cat K r) q s
    unfold portOccs
    rw [hs2]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_id_fun', id_eq]
    have hsq : s.1 ≠ q := by omega
    rw [subOcc_unfold, if_neg hsq, List.nil_append]
    unfold armsW
    rw [hs]
    dsimp only
    rw [if_pos (by omega)]
    refine List.mem_append_left _ ?_
    rcases hport with ⟨rfl, h⟩ | ⟨rfl, hd, hqx, -⟩
    · rw [h, subOcc_unfold, if_pos rfl]
      simp
    · have hne : Cat.portNode r.program q true ≠ q := by omega
      rw [subOcc_unfold, if_neg hne, List.nil_append]
      unfold armsW
      rw [hd]
      dsimp only
      rw [if_pos hqx]
      refine List.mem_map.mpr ⟨(0, false), ?_, by simp⟩
      rw [subOcc_unfold, if_pos rfl]
      simp
  · refine mem_directRoots_transport Cat K r hT hs2 hs (by omega) (by omega) hqn0 ?_
    rcases hport with ⟨rfl, h⟩ | ⟨rfl, h1, h2, h3⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, h1, h2, h3⟩

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The names at the travelling word of a transport on a flattened node** (Lemma 14.47): at a table of `D⁺`
with the source `.cat x x'`, where `x` is a nonempty port `(q, b)` of a node `q` of the flattened prefix, `q` has a
ribbon and its names (`NamesAt`, with the values of the chains from the starts of the ribbons of the letter nodes),
its occurrence `⟨o, 0, 0, b⟩` is a direct root, and the decorated program of `D⁺` reads the word of `x` as the
decorated port `(q, !b)`. -/
theorem Record.transport_names [RT.PrincipalReaders]
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hlc : ∀ ℓ, ℓ < Cat.n0 r.program → ∀ c o, (Record.tws Cat K r).getD ℓ .empty = .letter c o →
      Cat.isColour (c, o) = false)
    (y : List (Fin d)) (Pe : DecoProgram) {u o l : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) {x x' : ℕ}
    (hs : (Record.tws Cat K r).getD s.1 .empty = .cat x x') {q : ℕ} {b : Bool} (hqn0 : q < Cat.n0 r.program)
    (hxq : x = Cat.portNode r.program q b) (hpos : 0 < ((Record.tws Cat K r).word x).length) :
    ∃ C : Chain, Record.chainOfF Cat K r q = some C ∧
      NamesAt Cat wl K r TL hτ code (plusPasses (Record.tws Cat K r)) y (Record.startValR Cat K TL hτ code r y) q ∧
      (⟨o, 0, 0, b⟩ : OccBlock) ∈ Record.directRoots Cat K r q ∧
      x < (Record.plusDecoProgram Cat wl K r ++ Pe).length ∧
      ((Record.plusDecoProgram Cat wl K r ++ Pe).word x).map Prod.fst = (Record.tws Cat K r).word x ∧
      (Record.plusDecoProgram Cat wl K r ++ Pe).word x =
        decoWordAt (Record.plusDecoProgram Cat wl K r ++ Pe) q (!b) := by
  have hD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0 := mem_leaves_of_wordNodes _ 0 0 _ he
  obtain ⟨hocc, hdr, hport⟩ := plusD_table_flatPort htr hwt hcov hD hs hqn0 hxq
  have hL0 : 0 < Record.flen Cat K r q := by
    rcases hport with ⟨rfl, h⟩ | ⟨rfl, hd, -, -⟩
    · rw [hxq, h] at hpos; exact hpos
    · rw [hxq, word_eq_readBefore _ (Cat.portNode r.program q true), hd] at hpos
      unfold Record.flen
      have hlt : q < Cat.portNode r.program q true := by
        simp only [PlusCatalogue.portNode, PlusCatalogue.dualAddr, ↓reduceIte]
        have := PlusCatalogue.n0_lt_n1 (Cat := Cat) (ws := r.program); omega
      simpa [WordNode.read, hlt, length_dualWord] using hpos
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
    ((Record.chainOfF_spec htr hcov hc hinv hflatT hqn0 hL0).2.mp ⟨_, hocc⟩)
  have hlet : Record.isLetterNode Cat K r q = false := by
    have htop : ∃ i, Cat.flatAddr r.program i = q := by
      by_contra hn
      simp only [not_exists] at hn
      rw [Record.directRoots_nonTop hcov hflatT.1 hn] at hdr
      cases hdr
    obtain ⟨i, hi⟩ := htop
    unfold Record.isLetterNode
    rw [tws_getD_flat Cat K r hqn0, hf, ← hi, ha]
    split
    · rename_i c e h
      exact absurd h (flatD_flatAddrD_not_letter wl r.program i)
    · rfl
  have hN := Record.publicNamesAt TL hτ code hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha
    htyp hσ hdualL hds hlc y q hqn0 hlet C hC
  obtain ⟨h1, h2, h3⟩ := decoWord_portNode Cat K r wl (hf r.program) Pe hqn0 hport
  subst hxq
  exact ⟨C, hC, hN, hdr, h1, h2, h3⟩

end Names

/-! ## At the matrix of the datum -/

section Concrete

open SymPlGH.TwoSorted SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
/-- The catalogue of the datum. -/
local notation "𝐂𝐤" => concreteCat X
set_option hygiene false in
/-- The record kit of the datum. -/
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod

/-- **The facts of a closed record of the run at the matrix of the datum** used by the searches for the starts of
the runs of `D⁺`. -/
theorem publicStarts_facts (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    (𝐂𝐤).LettersApart ∧ (𝐂𝐤).TransColour ∧ (𝐂𝐤).WordsListed r.program ∧ (𝐂𝐤).OldWords r.program ∧
      r.WellTyped 𝐫𝐤 ∧ r.Covered 𝐂𝐤 𝐫𝐤 ∧ r.rootNode < r.exprs.length ∧
      ((nodeValue 𝐫𝐤 r r.rootNode).src = [] ∧ (nodeValue 𝐫𝐤 r r.rootNode).tgt = []) ∧
      Record.LeafWires 𝐂𝐤 𝐫𝐤 r ∧ Record.LegWiresC 𝐂𝐤 𝐫𝐤 r ∧ Record.Ribbons 𝐂𝐤 𝐫𝐤 r ∧ r.IsClosed root ∧
      PlusRunInvW 𝐂𝐤 𝐫𝐤 r ∧ (𝐂𝐤).FlatTops r.program ∧ (∀ ws, (𝐂𝐤).flat ws = flatD (routeBlocks X).wl ws) ∧
      (∀ ws, (𝐂𝐤).flatAddr ws = flatAddrD (routeBlocks X).wl ws) ∧
      LetTyped (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂𝐤 𝐫𝐤 r) (Record.plusD 𝐂𝐤 𝐫𝐤 r) ∧
      (CExpr.expandVars (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂𝐤 𝐫𝐤 r)
        (Record.plusD 𝐂𝐤 𝐫𝐤 r)).isSome ∧
      (∀ ℓ, ℓ < (𝐂𝐤).n0 r.program → ∀ c o, (Record.tws 𝐂𝐤 𝐫𝐤 r).getD ℓ .empty = .letter c o →
        (𝐂𝐤).isColour (c, o) = false) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  obtain ⟨-, hR, hLW⟩ := plusRunInvW_closed hcl hplus.runs
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hf : ∀ ws, (𝐂𝐤).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (𝐂𝐤).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  obtain ⟨E, ps, hE⟩ := Record.plusWith_closes (𝐂𝐤) (Record.runStarts (𝐂𝐤) 𝐫𝐤 r) 𝐫𝐤 r hl hold hinv.typed
    hplus.covered hlt ⟨hs, ht⟩
  have htyp : LetTyped (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂𝐤 𝐫𝐤 r)
      (Record.plusD 𝐂𝐤 𝐫𝐤 r) := letTyped_of_expandVars _ _ _ hE
  have hflatT := flatTops_flatD (𝐂𝐤) (routeBlocks X).wl hf ha r.program
  have hlc : ∀ ℓ, ℓ < (𝐂𝐤).n0 r.program → ∀ c o, (Record.tws 𝐂𝐤 𝐫𝐤 r).getD ℓ .empty = .letter c o →
      (𝐂𝐤).isColour (c, o) = false := by
    intro ℓ hℓ c o hg
    rw [tws_getD_flatD hf hℓ] at hg
    have hℓ' : ℓ < (flatD (routeBlocks X).wl r.program).length := by rw [← n0_eq_flatD hf]; exact hℓ
    rw [List.getD_eq_getElem _ _ hℓ'] at hg
    have hm : WordNode.letter c o ∈ flatD (routeBlocks X).wl r.program := hg ▸ List.getElem_mem hℓ'
    obtain ⟨c', o', -, hmem⟩ := flatD_letters (routeBlocks X).wl r.program c o hm
    exact plusCatalogue_wl_isColour X (routeBlocks X) (routeBanks X) (c', o') (c, o) hmem
  exact ⟨hinj, htr, hl, hold, hinv.typed, hplus.covered, hlt, ⟨hs, ht⟩, hLW, legWiresC_closed hcl hplus.runs, hR,
    hcl, hplus.runs, hflatT, hf, ha, htyp, Option.isSome_iff_exists.mpr ⟨_, hE⟩, hlc⟩

/-- **The hypotheses of the chains from the starts of the runs at the matrix of the datum** (`srcStart_chain`,
`namesAt_transport`): the flattened prefix is not empty, the expansion `D⁺` is typed, the crossings of the ribbons
pass their letters, and the chains of the descending pass are the ribbons. -/
theorem publicStartHyps_concrete (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    0 < (𝐂𝐤).n0 r.program ∧
      LetTyped (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂𝐤 𝐫𝐤 r) (Record.plusD 𝐂𝐤 𝐫𝐤 r) ∧
      (∀ {Q : ℕ}, Q < (𝐂𝐤).n0 r.program → ∀ {B B' : OccBlock},
        OccAt (Record.tws 𝐂𝐤 𝐫𝐤 r) (Record.plusTagged 𝐂𝐤 𝐫𝐤 r).2 Q B →
        OccAt (Record.tws 𝐂𝐤 𝐫𝐤 r) (Record.plusTagged 𝐂𝐤 𝐫𝐤 r).2 Q B' → ∀ {o : ℕ},
        CrossStep (Record.tws 𝐂𝐤 𝐫𝐤 r) (Record.plusTagged 𝐂𝐤 𝐫𝐤 r).2 Q o B B' →
        ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged 𝐂𝐤 𝐫𝐤 r).2 0 ∧
          ∀ p < Record.flen 𝐂𝐤 𝐫𝐤 r Q, ∃ j, j < (portWordAt (Record.tws 𝐂𝐤 𝐫𝐤 r) t).length ∧
            plusPasses (Record.tws 𝐂𝐤 𝐫𝐤 r) l s t j ∧
            blockLetter (Record.tws 𝐂𝐤 𝐫𝐤 r) Q B' p = (o, (portWordAt (Record.tws 𝐂𝐤 𝐫𝐤 r) s).length + j) ∧
            blockLetter (Record.tws 𝐂𝐤 𝐫𝐤 r) Q B p =
              (o, tableCont (Record.tws 𝐂𝐤 𝐫𝐤 r) s (portWordAt (Record.tws 𝐂𝐤 𝐫𝐤 r) s).length j)) ∧
      (∀ Q C, Q < (𝐂𝐤).n0 r.program → 0 < Record.flen 𝐂𝐤 𝐫𝐤 r Q → Record.chainOfF 𝐂𝐤 𝐫𝐤 r Q = some C →
        Record.ChainSpec 𝐂𝐤 𝐫𝐤 r Q C) := by
  obtain ⟨-, htr, -, -, -, hcov, -, -, -, -, -, hc, hinv, hflatT, hf, -, htyp, -, -⟩ := publicStarts_facts X S h
  have hn0 : 0 < (𝐂𝐤).n0 r.program := by
    unfold PlusCatalogue.n0; rw [hf]
    unfold flatD; simp [eraseDecorated, decoFlat]
  exact ⟨hn0, htyp, fun hX _ _ hB hB' _ hst => crossStep_passes (𝐂𝐤) 𝐫𝐤 htr r hcov hX hB hB' hst,
    fun Q C hQ hL => (Record.chainOfF_spec htr hcov hc hinv hflatT hQ hL).1 C⟩

/-- **The start of the run through the current of a transport of `D⁺` is found at the matrix of the datum**: at a
table with the source `.cat x x'` that is no leaf of its own on a colour run, the search at the source letter `|x|`
succeeds. -/
theorem srcWalk_current_concrete (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) {u o l : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD 𝐂𝐤 𝐫𝐤 r) 0 0)
    (hnce : ¬ Record.ColourHead 𝐂𝐤 𝐫𝐤 r (u, o, CExpr.table l s t)) {y y' : ℕ}
    (hs : (Record.tws 𝐂𝐤 𝐫𝐤 r).getD s.1 .empty = .cat y y') :
    (Record.srcWalk 𝐂𝐤 𝐫𝐤 r o ((Record.tws 𝐂𝐤 𝐫𝐤 r).word y).length).isSome := by
  obtain ⟨hinj, htr, hl, hold, hwt, hcov, hroot, hwords, hLW, hLC, hR, hc, hinv, hflatT, hf, ha, -, -, -⟩ :=
    publicStarts_facts X S h
  exact Record.srcWalk_current_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha he
    hnce hs

/-- **The travelling word of a transport of `D⁺` reads old letters at the matrix of the datum**: no letter of the
word of `x`, for a table with the source `.cat x x'`, is a colour letter. -/
theorem travelling_not_colour (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) {u o l : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD 𝐂𝐤 𝐫𝐤 r) 0 0) {y y' : ℕ}
    (hs : (Record.tws 𝐂𝐤 𝐫𝐤 r).getD s.1 .empty = .cat y y') :
    ∀ A ∈ (Record.tws 𝐂𝐤 𝐫𝐤 r).word y, (𝐂𝐤).isColour A = false := by
  obtain ⟨-, htr, -, -, hwt, hcov, -, -, -, -, -, -, -, -, -, -, -, hEs, -⟩ := publicStarts_facts X S h
  have hD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD 𝐂𝐤 𝐫𝐤 r) 0 := mem_leaves_of_wordNodes _ 0 0 _ he
  obtain ⟨-, a, -, -, -, -, hpw⟩ := plusD_table_word htr hwt hcov hD hs
  have hEe := expands_of_mem_wordNodes _ _ _ 0 0 hEs _ he
  simp only [CExpr.expandVars, Option.isSome_map] at hEe
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hEe
  have he'' : plusTableT X (routeTyping X) (concExtra X) l
      (portWordAt (Record.tws 𝐂𝐤 𝐫𝐤 r) s) (portWordAt (Record.tws 𝐂𝐤 𝐫𝐤 r) t) = some e' := he'
  obtain ⟨-, hcase⟩ := plusTableT_cases X (routeTyping X) (concExtra X) he''
  have hold : ∀ A ∈ (Record.tws 𝐂𝐤 𝐫𝐤 r).word y, A.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    rcases hcase with hcr | ⟨-, htt⟩
    · obtain ⟨_, Y, hYs⟩ := crossTable_shape X (routeTyping X) (concExtra X) hcr
      have hY := hYs.2.2.1
      have hu := hYs.1
      rw [hpw] at hu
      obtain ⟨hYe, -⟩ := List.append_inj' hu rfl
      rw [hYe]; exact hY
    · obtain ⟨Y, N, hYs⟩ := transportTableAt_guard _ _ _ _ _ _ _ htt
      have hg := hYs.2.2.1
      have hu := hYs.1
      rw [hpw] at hu
      obtain ⟨hYe, -⟩ := List.append_inj' hu rfl
      rw [hYe]; exact hg.1
  intro A hA
  exact plusCatalogue_isColour_old X (routeBlocks X) (routeBanks X) (hold A hA) A.2

/-- **The source letters of the travelling word of a transport of `D⁺` at the matrix of the datum** (Lemmas 14.46 and
14.47): at a table with the source `.cat x x'`, `x` is the port `(q, b)` of a node
`q` before the duals; when `q` is a node of the flattened prefix and `x` is not empty, `q` has a ribbon and its names
at the values of the starts of the ribbons of the letter nodes, `⟨o, 0, 0, b⟩` is a direct root, and the decorated
program reads `x` as the decorated port `(q, !b)` (the travelling word, of one letter or more, is a word of names);
otherwise, when `x` has one letter, the start of the run through the source letter `0` is found. -/
theorem transport_src_concrete (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) (Pe : DecoProgram)
    {u o l : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD 𝐂𝐤 𝐫𝐤 r) 0 0) {w w' : ℕ}
    (hs : (Record.tws 𝐂𝐤 𝐫𝐤 r).getD s.1 .empty = .cat w w') :
    ∃ (q : ℕ) (b : Bool), q < (𝐂𝐤).n1 r.program ∧ w = (𝐂𝐤).portNode r.program q b ∧
      (q < (𝐂𝐤).n0 r.program → 0 < ((Record.tws 𝐂𝐤 𝐫𝐤 r).word w).length →
        ∃ C : Chain, Record.chainOfF 𝐂𝐤 𝐫𝐤 r q = some C ∧
          NamesAt 𝐂𝐤 (routeBlocks X).wl 𝐫𝐤 r (concTL X) (concHτ X)
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (plusPasses (Record.tws 𝐂𝐤 𝐫𝐤 r)) y
            (Record.startValR 𝐂𝐤 𝐫𝐤 (concTL X) (concHτ X)
              (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r y) q ∧
          (⟨o, 0, 0, b⟩ : OccBlock) ∈ Record.directRoots 𝐂𝐤 𝐫𝐤 r q ∧
          w < (Record.plusDecoProgram 𝐂𝐤 (routeBlocks X).wl 𝐫𝐤 r ++ Pe).length ∧
          ((Record.plusDecoProgram 𝐂𝐤 (routeBlocks X).wl 𝐫𝐤 r ++ Pe).word w).map Prod.fst =
            (Record.tws 𝐂𝐤 𝐫𝐤 r).word w ∧
          (Record.plusDecoProgram 𝐂𝐤 (routeBlocks X).wl 𝐫𝐤 r ++ Pe).word w =
            decoWordAt (Record.plusDecoProgram 𝐂𝐤 (routeBlocks X).wl 𝐫𝐤 r ++ Pe) q (!b)) ∧
      ((𝐂𝐤).n0 r.program ≤ q → ((Record.tws 𝐂𝐤 𝐫𝐤 r).word w).length = 1 →
        (Record.srcWalk 𝐂𝐤 𝐫𝐤 r o 0).isSome) := by
  obtain ⟨hinj, htr, hl, hold, hwt, hcov, hroot, hwords, hLW, hLC, hR, hc, hinv, hflatT, hf, ha, htyp, -, hlc⟩ :=
    publicStarts_facts X S h
  have hD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD 𝐂𝐤 𝐫𝐤 r) 0 := mem_leaves_of_wordNodes _ 0 0 _ he
  obtain ⟨-, q, b, a, hq, -, hnode, -⟩ := plusD_table_src (𝐂𝐤) 𝐫𝐤 r htr hwt hcov hD
  have hw : w = (𝐂𝐤).portNode r.program q b := by
    rw [hnode] at hs
    simp only [WordNode.cat.injEq] at hs
    exact hs.1.symm
  refine ⟨q, b, hq, hw, fun hqn0 hpos => ?_, fun hq0 h1 => ?_⟩
  · exact Record.transport_names hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha (concTL X)
      (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) htyp
      (plusLifts_mate X (routeTyping X) (concExtra X)) (fun l x => plusLifts_dual X (routeTyping X) (concExtra X) l x)
      (plusTDatum_sort_dual X (routeTyping X) (concExtra X)) hlc y Pe he hs hqn0 hw hpos
  · exact Record.srcWalk_single_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha he hs
      hq0 hq hw h1 (travelling_not_colour X S h he hs)

end Concrete

end SymPlGH.Paper.Section14Record
