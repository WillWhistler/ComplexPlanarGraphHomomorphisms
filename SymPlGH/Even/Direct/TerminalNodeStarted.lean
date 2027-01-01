module

public import SymPlGH.Even.Direct.TerminalCutFresh

/-!
# The labels the nodes of a terminal state start leave by no passage

Lemma 14.23 (a strand is a path through the nodes with one start; it ends at a
leg of a bounded coupon that is not a continuation), Lemma 14.34 (of several starts one is chosen, every
further start equals its transported slot), Lemma 14.35 (the rank counts the passages of a strand) and Lemma 14.24 (a
transport terminates the strands of its currents).

A strand of a recipe starts at a free end (`Expr.FreeEnd`): the end inside its coupon of a leaving output letter whose
coupon continues no letter into it, or of an input letter of a table leaving the table that the table continues into
no output.

At a terminal state, a label that a node starts (`ReplayDeco.NodeStarted`) and that a letter of the drawing carries is
carried by a letter of the drawing that no passage leaves (`noPassageOut_terminal`), the obligation `hstart` of
`passagesAcyclic_of_started` at the decorated replay of the terminal datum. A coupon node starts its strands at its
leaving letters, and no passage leaves a coupon node. At an owner, the strand of a start meets the drawing at the first
place of the target it meets, a leaving place joined by no other strand of the recipe (`freeEnd_portPlace`), and no
passage leaves such a place (`noBehind_of_leaving`); a start whose strand meets no place carries a fresh label. The
read source of a table is the current of a transport, which the transport continues into no output (`TableShapes`).
The strands of the cuts lie on circles inside the recipe and carry fresh labels. So the passages of the terminal datum,
which step onto a read start only at a label a node starts (`behind_terminal`), have no cycle (`acyclic_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The start letters of a node -/

namespace ReplayDeco

variable {Dd : ReplayDeco} {NT : NodeTables R.signature} {p : MacroState} {t : DecoLetter}

/-- A start letter of an occurrence is a letter of a leaving output segment. -/
theorem mem_occReadLetters {c : ℕ × ℕ × ℕ} (h : t ∈ Dd.occReadLetters NT p c) :
    ∃ s ∈ Dd.segsAt p (Dd.raOf p c.2.2), s.2.2.1 = true ∧ t ∈ decoWordAt (Dd.prog p) s.1 s.2.1 := by
  unfold occReadLetters at h
  split at h
  · simp only [List.mem_map, List.mem_filter] at h
    obtain ⟨⟨t', b⟩, ⟨hmem, hb⟩, rfl⟩ := h
    have hmem' : (t', b) ∈ (Dd.segsAt p (Dd.raOf p c.2.2)).flatMap fun s =>
        (decoWordAt (Dd.prog p) s.1 s.2.1).map fun t => (t, s.2.2.1) := by
      split_ifs at hmem
      · exact List.dropLast_subset _ hmem
      · exact hmem
    obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp hmem'
    obtain ⟨t'', ht'', e⟩ := List.mem_map.mp hts
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨s, hs, hb, ht''⟩
  · simp at h

/-- A start letter of a table is a letter of a read source segment leaving it or of a fresh output segment leaving
it. -/
theorem mem_tableReadLetters {c : ℕ × ℕ × ℕ} (h : t ∈ Dd.tableReadLetters NT p c) :
    (∃ j < (Dd.segsAt p (Dd.raOf p c.2.1)).length,
        segInFresh NT (Dd.segsAt p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j = true ∧
        ((Dd.segsAt p (Dd.raOf p c.2.1)).getD j (0, false, false, 0)).2.2.1 = false ∧
        t ∈ decoWordAt (Dd.prog p) ((Dd.segsAt p (Dd.raOf p c.2.1)).getD j (0, false, false, 0)).1
          ((Dd.segsAt p (Dd.raOf p c.2.1)).getD j (0, false, false, 0)).2.1) ∨
      ∃ j < (Dd.segsAt p (Dd.raOf p c.2.2)).length,
        segFresh NT (Dd.segsAt p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j = true ∧ (Dd.outSeg p c j).2.2.1 = true ∧
        t ∈ decoWordAt (Dd.prog p) (Dd.outSeg p c j).1 (Dd.outSeg p c j).2.1 := by
  unfold tableReadLetters at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨j, hj, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨hjr, hjf⟩ := List.mem_filter.mp hj
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hjf
    exact Or.inl ⟨j, List.mem_range.mp hjr, hjf.1, hjf.2, ht⟩
  · obtain ⟨j, hj, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨hjr, hjf⟩ := List.mem_filter.mp hj
    simp only [Bool.and_eq_true] at hjf
    exact Or.inr ⟨j, List.mem_range.mp hjr, hjf.1, hjf.2, ht⟩

/-- A start letter of a node is a letter of a leaving segment of a coupon node not of list `1`, a start letter of a
table or an occurrence of its recipe, or a letter of a cut of a word of its recipe. -/
theorem mem_startLetters {v : MacroVertex} (h : t ∈ Dd.startLetters NT p v) :
    (∃ l, v.1 = .inl l ∧ NT.listOne l = false ∧ ∃ q ∈ v.2, ∃ s ∈ Dd.portSegs p q, s.2.2.1 = true ∧
        t ∈ decoWordAt (Dd.prog p) s.1 s.2.1) ∨
      ∃ r, v.1 = .inr r ∧ ((∃ c ∈ recipeTriples r, (NT.listOne c.1 = true ∧ t ∈ Dd.tableReadLetters NT p c) ∨
        (NT.listOne c.1 = false ∧ t ∈ Dd.occReadLetters NT p c)) ∨ ∃ w ∈ r.addresses, t ∈ Dd.cutLetters p w) := by
  unfold startLetters at h
  split at h
  · rename_i l hl
    split_ifs at h with hl1
    · simp at h
    · left
      obtain ⟨q, hq, hqt⟩ := List.mem_flatMap.mp h
      obtain ⟨s, hs, hst⟩ := List.mem_flatMap.mp hqt
      obtain ⟨hs1, hs2⟩ := List.mem_filter.mp hs
      exact ⟨l, hl, by simpa using hl1, q, hq, s, hs1, by simpa using hs2, hst⟩
  · rename_i r hr
    right
    refine ⟨r, hr, ?_⟩
    rcases List.mem_append.mp h with h | h
    · left
      obtain ⟨c, hc, hct⟩ := List.mem_flatMap.mp h
      refine ⟨c, hc, ?_⟩
      split_ifs at hct with hl1
      · exact Or.inl ⟨hl1, hct⟩
      · exact Or.inr ⟨by simpa using hl1, hct⟩
    · right
      exact List.mem_flatMap.mp h

end ReplayDeco

section Terminal

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

omit hF in
/-- At the `true` end of a ribbon its labelled segments are the genuine dual of those at the `false` end. -/
theorem portLabels_true (e : ℕ) : portLabels p (e, true) = dualLabels (portLabels p (e, false)) := by
  unfold portLabels
  simp

omit hF in
/-- **The two ends of a ribbon carry its letters in opposite directions**, read in opposite orders. -/
theorem portLabels_dir_dual (e : ℕ) (b : Bool) {i : ℕ} (hi : i < (portLabels p (e, b)).length) :
    ((portLabels p (e, !b))[(portLabels p (e, b)).length - 1 - i]?.map fun z => z.2.2) =
      ((portLabels p (e, b))[i]?.map fun z => !z.2.2) := by
  cases b
  · simp only [Bool.not_false]
    rw [portLabels_true, dualLabels, List.getElem?_reverse (by simp; omega), List.getElem?_map]
    simp only [List.length_map, show (portLabels p (e, false)).length - 1 - ((portLabels p (e, false)).length - 1 - i)
      = i by omega, Option.map_map]
    cases (portLabels p (e, false))[i]? <;> rfl
  · simp only [Bool.not_true]
    rw [portLabels_true, dualLabels, List.length_reverse, List.length_map] at hi ⊢
    rw [List.getElem?_reverse (by simpa using hi), List.getElem?_map]
    simp only [List.length_map, Option.map_map]
    cases (portLabels p (e, false))[(portLabels p (e, false)).length - 1 - i]? with
    | none => rfl
    | some z => simp [LabelSeg.dual]

omit hF in
/-- **The two ends of a ribbon read its places in opposite orders.** -/
theorem portPlaces_dual (e : ℕ) (b : Bool) {i : ℕ} (hi : i < (portPlaces p (e, b)).length) :
    (portPlaces p (e, !b))[(portPlaces p (e, b)).length - 1 - i]? = (portPlaces p (e, b))[i]? := by
  have hlen : ∀ b', (portPlaces p (e, b')).length = (macroWord p.1 e).length := fun b' => by
    unfold portPlaces
    cases b' <;> simp
  rw [hlen] at hi ⊢
  unfold portPlaces
  cases b
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [List.getElem?_reverse (by simp; omega)]
    simp only [List.length_map, List.length_range]
    congr 1
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.getElem?_reverse (by simpa using hi)]
    simp only [List.length_map, List.length_range]

/-- **The label at a place of the ports of a node is the label of the letter at its port.** -/
theorem portLabels_place {v : MacroVertex} (hv : v ∈ p.1.2.2) {k i : ℕ} {q : ℕ × Bool} (hk : v.2[k]? = some q)
    (hi : i < (portPlaces p q).length) :
    (v.2.flatMap (portLabels p))[((v.2.take k).map fun a => (portPlaces p a).length).sum + i]? =
      (portLabels p q)[i]? := by
  have hlen : ∀ a ∈ v.2, (portLabels p a).length = (portPlaces p a).length :=
    fun a ha => portLabels_length_eq hF (hF.wf.ports v hv a ha)
  have hsum : ((v.2.take k).map fun a => (portPlaces p a).length).sum =
      ((v.2.take k).map fun a => (portLabels p a).length).sum := by
    congr 1
    exact List.map_congr_left fun a ha => (hlen a (List.mem_of_mem_take ha)).symm
  have hi' : i < (portLabels p q).length := by rw [hlen q (List.mem_of_getElem? hk)]; exact hi
  rw [hsum, getElem?_flatMap_runIndex _ v.2 k i q hk (List.getElem?_eq_getElem hi'), List.getElem?_eq_getElem hi']

/-- **Two leaving places of a letter are one place**: the two ends of its ribbon carry it in opposite directions. -/
theorem leaving_place_eq (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {c : ℕ × ℕ} {v v' : MacroVertex}
    (hv : v ∈ p.1.2.2) (hv' : v' ∈ p.1.2.2) {j j' : ℕ} (hj : (v.2.flatMap (portPlaces p))[j]? = some c)
    (hj' : (v'.2.flatMap (portPlaces p))[j']? = some c)
    (hd : ((v.2.flatMap (portLabels p))[j]?.map fun z => z.2.2) = some true)
    (hd' : ((v'.2.flatMap (portLabels p))[j']?.map fun z => z.2.2) = some true) : v = v' ∧ j = j' := by
  obtain ⟨k, i, q, hk, hi, rfl⟩ := exists_of_getElem?_flatMap _ _ _ _ hj
  obtain ⟨k', i', q', hk', hi', rfl⟩ := exists_of_getElem?_flatMap _ _ _ _ hj'
  by_cases hb : q.2 = q'.2
  · exact place_eq_of_end hports hv hv' hk hi hk' hi' hb
  · exfalso
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    have hil' := (List.getElem?_eq_some_iff.mp hi').1
    rw [portLabels_place hF hv hk hil] at hd
    rw [portLabels_place hF hv' hk' hil'] at hd'
    have hq1 : q.1 = c.1 := (mem_portPlaces (List.mem_of_getElem? hi)).1.symm
    have hq1' : q'.1 = c.1 := (mem_portPlaces (List.mem_of_getElem? hi')).1.symm
    have hqq : q' = (q.1, !q.2) := Prod.ext (hq1'.trans hq1.symm) (by
      cases h1 : q.2 <;> cases h2 : q'.2 <;> simp_all)
    subst hqq
    have hlenL : (portLabels p q).length = (portPlaces p q).length :=
      portLabels_length_eq hF (hF.wf.ports v hv q (List.mem_of_getElem? hk))
    have hrev : (portPlaces p (q.1, !q.2))[(portPlaces p q).length - 1 - i]? = some c := by
      rw [← hi]
      exact portPlaces_dual (p := p) q.1 q.2 hil
    have hii := idx_eq_of_nodup (nodup_portPlaces p _) hi' hrev
    subst hii
    have hflip := portLabels_dir_dual (p := p) q.1 q.2 (i := i) (by rw [hlenL]; exact hil)
    rw [hlenL] at hflip
    rw [hflip] at hd'
    cases h : (portLabels p q)[i]? with
    | none => simp [h] at hd
    | some z =>
        simp only [h, Option.map_some, Option.some.injEq] at hd hd'
        rw [hd] at hd'
        exact Bool.noConfusion hd'

omit hF in
/-- **The sources of the letters of the tables of the route are the sources of their segments**: the transports, the
strips of the island cores and the other island core coupons alike. -/
theorem letterSrcAt_eq_tableSrcAt_fun (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) :
    letterSrcAt transportLabel coreOf = tableSrcAt transportLabel coreOf := by
  funext l n m j
  unfold letterSrcAt tableSrcAt
  by_cases hl : l = transportLabel
  · simp [hl]
  · simp only [hl, ↓reduceIte]
    rcases coreOf l with _ | k
    · rfl
    · cases k <;> rfl

omit hF in
/-- **The tables of a terminal state of given shapes take the sources of the segments of the route tables.** -/
theorem TableShapes.tsrc_eq_tableSrcAt {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {stripL : ℕ → Bool}
    (hS : TableShapes listOne tsrc transportLabel coreOf stripL p) : tsrc = tableSrcAt transportLabel coreOf :=
  hS.tsrcEq.trans (letterSrcAt_eq_tableSrcAt_fun transportLabel coreOf)

omit hF in
/-- **A label of the drawing is no fresh label.** -/
theorem positionLabel_ne_fresh {x l : StrandStart} (h : positionLabel p x = some l) : l.1 ≠ freshRibbon p :=
  Nat.ne_of_lt (lt_freshRibbon (positionLabel_mem_strands h))

/-- **The segment of a letter of a recipe word at a terminal state** is the key of the letter, and its letter carries
the label of the strand of the letter (Lemma 14.34). -/
theorem terminalSeg_letter (rk : ℕ → ℕ → ℕ) (m : MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm) (cuts : List (ℕ × ℕ))
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) {j : ℕ}
    (hj : j < (p.1.1.word a).length) :
    ((derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩).segsAt p
        ((derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩).raOf p a))[j]? =
      some ((letterKey listOne tsrc p v r (a, j)).1, (letterKey listOne tsrc p v r (a, j)).2.1,
        (letterKey listOne tsrc p v r (a, j)).2.2, rk a j) ∧
    ((decoWordAt ((derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩).prog p)
        (letterKey listOne tsrc p v r (a, j)).1 (letterKey listOne tsrc p v r (a, j)).2.1).map fun t => t.2.1) =
      [startLabel listOne tsrc p v r (a, j)] := by
  set d : RecipeDatum := ⟨terminalSegs listOne tsrc rk p, m, cuts⟩ with hd
  have hseg : (derivedDeco NT fun _ => d).segsAt p ((derivedDeco NT fun _ => d).raOf p a) =
      (Expr.posWord p.1.1 a).map fun x => ((letterKey listOne tsrc p v r x).1,
        (letterKey listOne tsrc p v r x).2.1, (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) :=
    derivedSegs_terminal hF rk m cuts NT hv hr ha
  refine ⟨?_, ?_⟩
  · rw [hseg, List.getElem?_map, Expr.getElem?_posWord p.1.1 hj]
    rfl
  · have hF2 := segLetter_terminalSegs hF rk m cuts hv hr ha
    have hsegs : terminalSegs listOne tsrc rk p a = (Expr.posWord p.1.1 a).map fun x =>
        ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
          (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) := by
      simp only [terminalSegs, addrOwner_eq hF.nodup hv hr ha, hr]
    rw [hsegs] at hF2
    have hj1 : j < ((Expr.posWord p.1.1 a).map fun x => ((letterKey listOne tsrc p v r x).1,
        (letterKey listOne tsrc p v r x).2.1, (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2)).length := by
      simpa [Expr.length_posWord] using hj
    have e := hF2.get hj1 (by rw [← hF2.length_eq]; exact hj1)
    simp only [List.get_eq_getElem, List.getElem_map, Expr.posWord, List.getElem_range] at e
    show ((decoWordAt (compressDeco (derivedProg fun _ => d) wrapperAddr p) _ _).map fun t => t.2.1) = _
    rw [e]
    rfl

omit hF in
/-- **A segment of a port reads one letter, with the label of its node.** -/
theorem label_portSeg (dd : MacroState → RecipeDatum) {q : ℕ × Bool} {s : ℕ × Bool × Bool × ℕ}
    (hs : s ∈ (derivedDeco NT dd).portSegs p q) {t : DecoLetter}
    (ht : t ∈ decoWordAt ((derivedDeco NT dd).prog p) s.1 s.2.1) : t.2.1 = nodeLabel p s.1 := by
  obtain ⟨extra, hext⟩ := derivedProg_eq dd p
  -- the letter of an occurrence of the ribbon carries the label of its node, in both orientations
  have hletter : ∀ x ∈ (ribbonProgram p).occs (wrapperAddr p q.1), ∀ (b : Bool) (t' : DecoLetter),
      t' ∈ decoWordAt ((derivedDeco NT dd).prog p) x.1 b → t'.2.1 = nodeLabel p x.1 := by
    intro x hx b t' ht'
    have hrib := forall₂_segLetter_ribbon p extra q.1
    have hocc : occSegs (ribbonProgram p) (wrapperAddr p q.1) (fun _ => 0) =
        ((ribbonProgram p).occs (wrapperAddr p q.1)).map fun x => (x.1, x.2, x.2, 0) := by
      unfold occSegs
      exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp
    rw [hocc, List.forall₂_map_left_iff] at hrib
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi₂ : i < (((ribbonProgram p).word (wrapperAddr p q.1)).map Prod.fst).length := by
      rw [← hrib.length_eq]
      exact hi
    have hseg := hrib.get hi hi₂
    simp only [List.get_eq_getElem] at hseg
    have hlt : ((ribbonProgram p).occs (wrapperAddr p q.1))[i].1 < (derivedProg dd p).length := by
      have h1 := (node_realProgram_of_occ p (List.getElem_mem hi)).1
      have h2 : (realProgram p).length ≤ (ribbonProgram p).length := by
        rw [length_ribbonProgram]
        omega
      rw [hext, List.length_append]
      omega
    have hdeco : ∀ b', decoWordAt ((derivedDeco NT dd).prog p) ((ribbonProgram p).occs (wrapperAddr p q.1))[i].1 b' =
        decoWordAt (ribbonProgram p ++ extra) ((ribbonProgram p).occs (wrapperAddr p q.1))[i].1 b' := by
      intro b'
      have hw : (compressDeco (derivedProg dd) wrapperAddr p).word ((ribbonProgram p).occs (wrapperAddr p q.1))[i].1 =
          (ribbonProgram p ++ extra).word ((ribbonProgram p).occs (wrapperAddr p q.1))[i].1 := by
        rw [word_compressDeco_derived dd p hlt, hext]
      show decoWordAt (compressDeco (derivedProg dd) wrapperAddr p) _ b' = _
      unfold decoWordAt
      rw [hw]
    rw [hdeco] at ht'
    by_cases hb : b = ((ribbonProgram p).occs (wrapperAddr p q.1))[i].2
    · subst hb
      rw [show decoWordAt (ribbonProgram p ++ extra) ((ribbonProgram p).occs (wrapperAddr p q.1))[i].1
          ((ribbonProgram p).occs (wrapperAddr p q.1))[i].2 = _ from hseg] at ht'
      rw [List.mem_singleton.mp ht']
    · have hb' : b = !((ribbonProgram p).occs (wrapperAddr p q.1))[i].2 := by
        cases b <;> cases h : ((ribbonProgram p).occs (wrapperAddr p q.1))[i].2 <;> simp_all
      rw [hb', show decoWordAt (ribbonProgram p ++ extra) ((ribbonProgram p).occs (wrapperAddr p q.1))[i].1
          (!((ribbonProgram p).occs (wrapperAddr p q.1))[i].2) = _ from segLetter_dual hseg] at ht'
      rw [List.mem_singleton.mp ht']
  -- the segments of the port are those of the occurrences of its ribbon, dual at the `true` end
  have hsegs : (derivedDeco NT dd).segsAt p ((derivedDeco NT dd).addrOf p q.1) =
      ((ribbonProgram p).occs (wrapperAddr p q.1)).mapIdx fun i x =>
        (x.1, x.2, x.2, ribbonRank NT dd p (ribbonOf p (wrapperAddr p q.1), i)) := by
    show derivedSegs NT dd p (wrapperAddr p q.1) = _
    rw [derivedSegs_wrapperAddr, occSegs, occs_compressDeco_wrapperAddr]
  have hmem : ∀ s' ∈ (derivedDeco NT dd).segsAt p ((derivedDeco NT dd).addrOf p q.1),
      ∃ x ∈ (ribbonProgram p).occs (wrapperAddr p q.1), s'.1 = x.1 := by
    intro s' hs'
    rw [hsegs] at hs'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs'
    simp only [List.getElem_mapIdx]
    exact ⟨_, List.getElem_mem (by simpa using hi), rfl⟩
  have hs' : ∃ x ∈ (ribbonProgram p).occs (wrapperAddr p q.1), s.1 = x.1 := by
    change s ∈ portSegsAt ((derivedDeco NT dd).segsAt p) ((derivedDeco NT dd).addrOf p) q at hs
    unfold portSegsAt at hs
    split_ifs at hs
    · unfold dualSegs at hs
      obtain ⟨s'', hs'', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      exact hmem s'' hs''
    · exact hmem s hs
  obtain ⟨x, hx, hsx⟩ := hs'
  rw [hsx] at ht ⊢
  exact hletter x hx s.2.1 t ht

/-- **No passage leaves a leaving place that its node joins to no other place**: at an owner, a leaving place joined
by no strand of its recipe to another place; at a coupon node, every leaving place (Lemma 14.35: a passage steps
through an
owner). -/
theorem noBehind_of_leaving {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (hT : TerminalState T p)
    (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ}
    {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {c : ℕ × ℕ} {v : MacroVertex} (hv : v ∈ p.1.2.2) {j : ℕ}
    (hj : (v.2.flatMap (portPlaces p))[j]? = some c)
    (hd : ((v.2.flatMap (portLabels p))[j]?.map fun z => z.2.2) = some true)
    (hjoin : ∀ r, v.1 = .inr r → ∀ j' < (v.2.flatMap (portPlaces p)).length, j' ≠ j →
      ¬ r.Conn p.1.1 listOne tsrc (true, j) (true, j')) :
    ∀ z, ¬ Behind NT (fun _ => terminalDatum listOne tsrc rail NT p) p c z := by
  intro z hB
  obtain ⟨⟨v', hv', r', hr', j₁, j₁', hj₁, hj₁', hconn, hd₁, hd₁'⟩, -⟩ := behind_terminal hF T X carries hC hOnce
    hports (oldPlace_terminal T hT) (positionLabel_isSome hF) c z hB
  obtain ⟨rfl, rfl⟩ := leaving_place_eq hF hports hv' hv hj₁ hj hd₁ hd
  have hlt : j₁' < (v'.2.flatMap (portPlaces p)).length := (List.getElem?_eq_some_iff.mp hj₁').1
  have hne : j₁' ≠ j₁ := fun e => by
    rw [e, hd₁] at hd₁'
    exact Bool.noConfusion (Option.some.inj hd₁')
  exact hjoin r' hr' j₁' hlt hne hconn

/-- **A leaving place of a node joined by no strand of the node to another place is a letter of the drawing that no
passage leaves.** -/
theorem noPassageOut_of_place {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (hT : TerminalState T p)
    (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ}
    {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {v : MacroVertex} (hv : v ∈ p.1.2.2) {c : ℕ × ℕ} {j : ℕ}
    {l : StrandStart} (hj : (v.2.flatMap (portPlaces p))[j]? = some c)
    (hd : ((v.2.flatMap (portLabels p))[j]?.map fun z => z.2.2) = some true)
    (hjoin : ∀ r, v.1 = .inr r → ∀ j' < (v.2.flatMap (portPlaces p)).length, j' ≠ j →
      ¬ r.Conn p.1.1 listOne tsrc (true, j) (true, j'))
    (hlab : positionLabel p c = some l) :
    ∃ x₀ ∈ drawingPositions p.1, OldPlace T p x₀ ∧ positionLabel p x₀ = some l ∧
      ∀ z, ¬ Behind NT (fun _ => terminalDatum listOne tsrc rail NT p) p x₀ z := by
  obtain ⟨q, hq, hcq⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hj)
  have hcD := mem_drawingPositions_of_portPlaces hF hv hq hcq
  exact ⟨c, hcD, oldPlace_terminal T hT c hcD, hlab,
    noBehind_of_leaving hF T hT X carries hC hOnce hports hv hj hd hjoin⟩

/-- **The label of a free end of a recipe that a letter of the drawing carries is carried by a letter of the drawing
that no passage leaves**: the first place of the target its strand meets. -/
theorem noPassageOut_of_freeEnd {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (hT : TerminalState T p)
    (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ}
    {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {e₀ : (ℕ × ℕ) × Bool} (he : Expr.FreeEnd p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r e₀)
    {l x : StrandStart} (hl : l = startLabel listOne tsrc p v r e₀.1) (hxl : positionLabel p x = some l) :
    ∃ x₀ ∈ drawingPositions p.1, OldPlace T p x₀ ∧ positionLabel p x₀ = some l ∧
      ∀ z, ¬ Behind NT (fun _ => terminalDatum listOne tsrc rail NT p) p x₀ z := by
  cases hk : portIndex listOne tsrc p.1.1 r e₀.1 with
  | none =>
      exfalso
      obtain ⟨-, hfr⟩ := start_fresh hv hr he.1 hk
      exact positionLabel_ne_fresh hxl (by rw [hl, hfr])
  | some k =>
      obtain ⟨hki, π, hπ, hπl⟩ := freeEnd_portPlace hF hv hr (hOnce v hv r hr) he hk
      unfold ownerStartIdx at hki
      obtain ⟨-, hki'⟩ := List.mem_filter.mp hki
      simp only [decide_eq_true_eq] at hki'
      refine noPassageOut_of_place hF T hT X carries hC hOnce hports hv hπ hki'.1
        (fun r' hr' j' hj' hne => ?_) (by rw [hπl, hl])
      rw [hr] at hr'
      obtain rfl := Sum.inr.inj hr'
      exact hki'.2 j' hj' hne

/-- **The segments of a recipe word at a terminal state are one per letter.** -/
theorem length_terminalSegs {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) :
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p a)).length = (p.1.1.word a).length := by
  have h := derivedSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
    (circleCuts listOne tsrc rail p) NT hv hr ha
  show (derivedSegs NT (fun _ => ⟨terminalSegs listOne tsrc (rkTerminal listOne tsrc p) p,
    terminalMem listOne tsrc rail NT p, circleCuts listOne tsrc rail p⟩) p
      (derivedRa (fun _ => ⟨terminalSegs listOne tsrc (rkTerminal listOne tsrc p) p,
        terminalMem listOne tsrc rail NT p, circleCuts listOne tsrc rail p⟩) p a)).length = _
  rw [h, List.length_map, Expr.length_posWord]

/-- **The segment of a letter of a recipe word at a terminal state is the key of the letter, and its letter carries
the label of the strand of the letter.** -/
theorem terminal_segAt {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) {j : ℕ} (hj : j < (p.1.1.word a).length) :
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p a)).getD j (0, false, false, 0) =
      ((letterKey listOne tsrc p v r (a, j)).1, (letterKey listOne tsrc p v r (a, j)).2.1,
        (letterKey listOne tsrc p v r (a, j)).2.2, rkTerminal listOne tsrc p a j) ∧
    ∀ t ∈ decoWordAt ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p)
        (letterKey listOne tsrc p v r (a, j)).1 (letterKey listOne tsrc p v r (a, j)).2.1,
      t.2.1 = startLabel listOne tsrc p v r (a, j) := by
  obtain ⟨h1, h2⟩ := terminalSeg_letter (NT := NT) hF (rkTerminal listOne tsrc p)
    (terminalMem listOne tsrc rail NT p) (circleCuts listOne tsrc rail p) hv hr ha hj
  refine ⟨?_, fun t ht => ?_⟩
  · show ((derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc (rkTerminal listOne tsrc p) p,
      terminalMem listOne tsrc rail NT p, circleCuts listOne tsrc rail p⟩).segsAt p
        ((derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc (rkTerminal listOne tsrc p) p,
          terminalMem listOne tsrc rail NT p, circleCuts listOne tsrc rail p⟩).raOf p a)).getD j _ = _
    rw [List.getD_eq_getElem?_getD, h1]
    rfl
  · have hm := List.mem_map_of_mem (f := fun t : DecoLetter => t.2.1) ht
    change _ ∈ ((decoWordAt ((derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc (rkTerminal listOne tsrc p) p,
      terminalMem listOne tsrc rail NT p, circleCuts listOne tsrc rail p⟩).prog p) _ _).map fun t => t.2.1) at hm
    rw [h2] at hm
    exact List.mem_singleton.mp hm

/-- **A source segment of a table read at its input and leaving it is a free end** at a terminal state: the current
of a transport, which the transport continues into no output (Lemma 14.24). -/
theorem freeEnd_readIn_terminal {X : CompressedExpansion R.signature} {carries : Fin R.signature.coupons → Bool}
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL stripL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hS : TableShapes listOne tsrc transportLabel coreOf stripL p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (hl1 : NT.listOne c.1 = true)
    {j : ℕ} (hj : j < ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.1)).length)
    (hjf : segInFresh NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) c.1
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.1)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.2) j = true)
    (hjd : (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.1)).getD j
        (0, false, false, 0)).2.2.1 = false) :
    j < (p.1.1.word c.2.1).length ∧
      Expr.FreeEnd p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r ((c.2.1, j), true) := by
  have hnd := owner_nodup hF hv hr
  have hca := recipeTriples_addresses r c hc
  have hl1' : listOne c.1 = true := hC.listOneEq ▸ hl1
  have hsrc : tsrc = tableSrcAt transportLabel coreOf := hS.tsrc_eq_tableSrcAt
  have hlen := length_terminalSegs (rail := rail) (NT := NT) hF hv hr hca.1
  have hflag : (NT.inFlags c.1 ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.1)).length
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.2)).length).getD j false =
      true := by
    have h := hjf
    unfold segInFresh segInFlags at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some] at h
    exact h
  rw [hC.inFlagsEq] at hflag
  obtain ⟨htr, hjn⟩ := routeInFlags_spec hflag
  rw [hlen] at hjn hj
  have hshape := (hS.transport v hv r hr c hc htr).2.1
  obtain ⟨hg, -⟩ := terminal_segAt (rail := rail) (NT := NT) hF hv hr hca.1 hj
  have hdir : (Expr.labOf (ownerLab listOne tsrc p v) (c.2.1, j)).2.2 = false := by
    rw [← letterKey_dir, ← hjd, hg]
  refine ⟨hj, List.mem_flatMap.mpr ⟨c.2.1, hca.1, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hj⟩⟩, ?_,
    (Expr.insideEnd_not_boundary p.1.1 r hnd c hc _ (Or.inr ⟨rfl, rfl⟩)).2, by simp [Expr.endOut, hdir]⟩
  rw [Expr.joinPartner_insideEnd p.1.1 listOne tsrc r hnd c hc _ (Or.inr ⟨rfl, rfl⟩)]
  simp only [Expr.joinPartner, hl1', ↓reduceIte, Bool.true_eq_false, and_false, false_and, true_and, hj]
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro j' hj' hsj
  have hj'r := List.mem_range.mp hj'
  simp only [decide_eq_true_eq] at hsj
  rw [hsrc, htr] at hsj
  unfold tableSrcAt at hsj
  by_cases h0 : j' = 0
  · simp [h0] at hsj
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hsj
    omega

/-- **An output segment of a table read at its start and leaving it starts its strand** at a terminal state: the first
output of a transport or a chart, which continues no letter. -/
theorem freeStart_freshOut_terminal {X : CompressedExpansion R.signature} {carries : Fin R.signature.coupons → Bool}
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL stripL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hS : TableShapes listOne tsrc transportLabel coreOf stripL p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (hl1 : NT.listOne c.1 = true)
    {j : ℕ} (hj : j < ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.2)).length)
    (hjf : segFresh NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) c.1
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.1)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.2) j = true)
    (hjd : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).outSeg p c j).2.2.1 = true) :
    j < (p.1.1.word c.2.2).length ∧ Expr.FreeStart p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r (c.2.2, j) := by
  have hca := recipeTriples_addresses r c hc
  have hl1' : listOne c.1 = true := hC.listOneEq ▸ hl1
  have hsrc : tsrc = tableSrcAt transportLabel coreOf := hS.tsrc_eq_tableSrcAt
  rw [length_terminalSegs (rail := rail) (NT := NT) hF hv hr hca.2] at hj
  have hflag : (NT.freshFlags c.1 ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.1)).length
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.2)).length).getD j false =
      true := hjf
  rw [hC.fresh, getD_routeFreshFlags] at hflag
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hflag
  obtain ⟨⟨hj0, -⟩, hhead⟩ := hflag
  subst hj0
  obtain ⟨hg, -⟩ := terminal_segAt (rail := rail) (NT := NT) hF hv hr hca.2 hj
  have hdir : (Expr.labOf (ownerLab listOne tsrc p v) (c.2.2, 0)).2.2 = true := by
    rw [← letterKey_dir, ← hjd]
    exact (congrArg (fun s => s.2.2.1) hg).symm
  have hnone : tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length 0 = none := by
    rw [hsrc]
    have h := tableSrcAt_zero_isNone transportLabel coreOf c.1 (p.1.1.word c.2.1).length
      (p.1.1.word c.2.2).length hj
    unfold headFresh at hhead
    simp only [Bool.and_eq_true] at hhead
    rw [← h] at hhead
    exact Option.isNone_iff_eq_none.mp hhead.1
  refine ⟨hj, c, hc, rfl, hj, hdir, ?_⟩
  simp [Expr.joinPartner, hl1', hj, hnone]

omit hF in
/-- The cuts of the words of the terminal datum are the cuts of the circles inside the owners. -/
theorem mem_circleCuts_of_cutsAt {w : ℕ} {c : ℕ × ℕ × ℕ × ℕ}
    (hc : c ∈ (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p w) :
    (w, c.1) ∈ circleCuts listOne tsrc rail p :=
  derivedCuts_of_mem_cutsAt (dd := fun _ => terminalDatum listOne tsrc rail NT p) hc

/-- **A cut of a word of an owner lies on a circle inside its recipe.** -/
theorem inner_of_circleCut {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {w i : ℕ}
    (hw : w ∈ r.addresses) (hcut : (w, i) ∈ circleCuts listOne tsrc rail p) :
    i < (p.1.1.word w).length ∧ Expr.InnerLetter p.1.1 listOne tsrc r (w, i) := by
  obtain ⟨v', hv', hcv'⟩ := List.mem_flatMap.mp hcut
  obtain ⟨r', hr', hwr'⟩ := address_of_mem_nodeCircleCuts listOne tsrc rail hcv'
  have hvv : v' = v := by
    have e1 := addrOwner_eq hF.nodup hv' hr' hwr'
    have e2 := addrOwner_eq hF.nodup hv hr hw
    exact Option.some.inj (e1.symm.trans e2)
  subst hvv
  rw [hr] at hr'
  obtain rfl := Sum.inr.inj hr'
  unfold nodeCircleCuts at hcv'
  rw [hr] at hcv'
  obtain ⟨hcap, hinner, -⟩ := (Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hcv'
  exact ⟨((Expr.mem_capLetters p.1.1 rail).mp hcap).2.1, hinner⟩

/-- **The strand of a letter on a circle inside a recipe meets no place of the target.** -/
theorem portIndex_inner {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {x : ℕ × ℕ}
    (hx : Expr.InnerLetter p.1.1 listOne tsrc r x) : portIndex listOne tsrc p.1.1 r x = none := by
  have hnd := owner_nodup hF hv hr
  cases hk : portIndex listOne tsrc p.1.1 r x with
  | none => rfl
  | some k =>
      obtain ⟨y, b, hy, hxy⟩ := portIndex_some hk
      have hmem : (y, !b) ∈ Expr.tgtEnds p.1.1 r := List.mem_of_getElem? (Expr.tgtEnds_of_tgtPos p.1.1 hy)
      exact absurd (Expr.joinPartner_boundary p.1.1 listOne tsrc r hnd _ (Or.inr hmem)) (hx y hxy (!b))

/-- **The letters of the cuts of a recipe at a terminal state carry fresh labels**: a cut lies on a circle inside the
recipe, whose strand meets no place of the target. -/
theorem cutLetters_fresh_terminal {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {w : ℕ}
    (hw : w ∈ r.addresses) {t : DecoLetter}
    (ht : t ∈ (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutLetters p w) :
    t.2.1.1 = freshRibbon p := by
  obtain ⟨c, hc, htc⟩ := List.mem_flatMap.mp ht
  obtain ⟨hcl, hinner⟩ := inner_of_circleCut hF hv hr hw (mem_circleCuts_of_cutsAt hc)
  obtain ⟨hg, hlabj⟩ := terminal_segAt (rail := rail) (NT := NT) hF hv hr hw hcl
  obtain ⟨-, hfr⟩ := start_fresh hv hr (List.mem_flatMap.mpr ⟨w, hw, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hcl⟩⟩)
    (portIndex_inner hF hv hr hinner)
  rw [hg] at htc
  rw [hlabj t htc, hfr]

/-- **A label that a node of a terminal state starts and that a letter of the drawing carries is carried by a letter
of the drawing that no passage leaves** (Lemmas 14.23, 14.24, 14.34 and 14.35), the obligation `hstart` of
`passagesAcyclic_of_started`: a coupon node starts its strands at its leaving letters; at an owner, the strand of a
start meets the drawing at most at one place, a leaving place joined by no other strand of the recipe, which carries
its label; the letters of the cuts carry fresh labels. -/
theorem noPassageOut_terminal {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (hT : TerminalState T p)
    (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ}
    {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {stripL : ℕ → Bool}
    (hS : TableShapes listOne tsrc transportLabel coreOf stripL p) :
    ∀ l, (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).NodeStarted NT p l →
      ∀ x ∈ drawingPositions p.1, OldPlace T p x → positionLabel p x = some l →
        ∃ x₀ ∈ drawingPositions p.1, OldPlace T p x₀ ∧ positionLabel p x₀ = some l ∧
          ∀ z, ¬ Behind NT (fun _ => terminalDatum listOne tsrc rail NT p) p x₀ z := by
  intro l hst x _ _ hxl
  obtain ⟨v, hv, hl⟩ := hst
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
  rcases ReplayDeco.mem_startLetters ht with ⟨lc, hlc, -, q, hq, s, hs, hsd, hts⟩ | ⟨r, hr, hcases⟩
  · -- a coupon node: the place of the letter of a leaving segment
    have htl : t.2.1 = nodeLabel p s.1 := label_portSeg (NT := NT) _ hs hts
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hq
    have hqr := (portSegs_getElem? NT (fun _ => terminalDatum listOne tsrc rail NT p) p q hi).1
    have hil : i < (portPlaces p q).length := by
      have h1 := (portSegs_getElem? NT (fun _ => terminalDatum listOne tsrc rail NT p) p q hi).2.1
      rw [ribbonLen_terminal hF _ hqr] at h1
      unfold portPlaces
      split <;> simpa using h1
    obtain ⟨c, hc⟩ : ∃ c, (portPlaces p q)[i]? = some c := ⟨_, List.getElem?_eq_getElem hil⟩
    have hj := getElem?_flatMap_runIndex (portPlaces p) v.2 k i q hk hc
    have hlab : (portLabels p q)[i]? = some ((some (nodeLabel p s.1), s.2.1, s.2.2.1) : LabelSeg) := by
      rw [portLabels_eq_portSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p hqr, List.getElem?_map, hi]
      rfl
    refine noPassageOut_of_place hF T hT X carries hC hOnce hports hv hj ?_
      (fun r hr => by rw [hlc] at hr; exact absurd hr (by simp)) ?_
    · rw [portLabels_place hF hv hk hil, hlab]
      simp [hsd]
    · have e1 := congrArg (fun L => L[((v.2.take k).map fun a => (portPlaces p a).length).sum + i]?)
        (positionLabel_portPlaces hF hv)
      simp only [List.getElem?_map, hj, Option.map_some] at e1
      rw [portLabels_place hF hv hk hil, hlab] at e1
      simp only [Option.map_some, Option.some.injEq] at e1
      rw [e1, htl]
  · -- an owner
    have hnd := owner_nodup hF hv hr
    rcases hcases with ⟨c, hc, ⟨hl1, htc⟩ | ⟨hl1, htc⟩⟩ | ⟨w, hw, htw⟩
    · -- a table of the recipe
      have hca := recipeTriples_addresses r c hc
      rcases ReplayDeco.mem_tableReadLetters htc with ⟨j, hj, hjf, hjd, htj⟩ | ⟨j, hj, hjf, hjd, htj⟩
      · -- a source segment read at its input and leaving it
        obtain ⟨hjl, he⟩ := freeEnd_readIn_terminal hF hC hS hv hr hc hl1 hj hjf hjd
        obtain ⟨hg, hlabj⟩ := terminal_segAt (rail := rail) (NT := NT) hF hv hr hca.1 hjl
        rw [hg] at htj
        exact noPassageOut_of_freeEnd hF T hT X carries hC hOnce hports hv hr he (hlabj t htj) hxl
      · -- an output segment read at its start and leaving it
        obtain ⟨hjl, hfs⟩ := freeStart_freshOut_terminal hF hC hS hv hr hc hl1 hj hjf hjd
        obtain ⟨hg, hlabj⟩ := terminal_segAt (rail := rail) (NT := NT) hF hv hr hca.2 hjl
        have hout : (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).outSeg p c j =
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
              ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.2)).getD j
                (0, false, false, 0) := rfl
        rw [hout, hg] at htj
        exact noPassageOut_of_freeEnd hF T hT X carries hC hOnce hports hv hr
          (Expr.freeEnd_of_freeStart p.1.1 listOne tsrc _ hnd hfs) (hlabj t htj) hxl
    · -- an occurrence of the recipe: a leaving output letter
      have hca := recipeTriples_addresses r c hc
      have hl1' : listOne c.1 = false := hC.listOneEq ▸ hl1
      obtain ⟨s, hs, hsd, hts⟩ := ReplayDeco.mem_occReadLetters htc
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
      have hjl : j < (p.1.1.word c.2.2).length := by
        rw [← length_terminalSegs (rail := rail) (NT := NT) hF hv hr hca.2]
        exact (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨hg, hlabj⟩ := terminal_segAt (rail := rail) (NT := NT) hF hv hr hca.2 hjl
      have hsj : s = ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.2)).getD j
            (0, false, false, 0) := by
        rw [List.getD_eq_getElem?_getD, hj]
        rfl
      rw [hsj, hg] at hts hsd
      have hdir : (Expr.labOf (ownerLab listOne tsrc p v) (c.2.2, j)).2.2 = true := by
        rw [← letterKey_dir]
        exact hsd
      refine noPassageOut_of_freeEnd hF T hT X carries hC hOnce hports hv hr
        (Expr.freeEnd_of_freeStart p.1.1 listOne tsrc _ hnd ⟨c, hc, rfl, hjl, hdir, ?_⟩) (hlabj t hts) hxl
      simp [Expr.joinPartner, hl1']
    · -- a cut of a word of the recipe: a fresh label, which no letter of the drawing carries
      exact absurd (cutLetters_fresh_terminal hF hv hr hw htw) (positionLabel_ne_fresh hxl)

/-- **The passages of the decorated replay of the terminal datum have no cycle** (`PassagesAcyclic`,
Lemmas 14.23, 14.34 and 14.35), at a terminal state of given table shapes whose old letters of one
label form one passage
component
and whose read starts are old letters: a passage steps onto a read start only at a label a node starts
(`behind_terminal`), and such a label is carried by a letter of the drawing that no passage leaves
(`noPassageOut_terminal`). -/
theorem acyclic_terminal {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL stripL : ℕ → Bool} (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hS : TableShapes listOne tsrc transportLabel coreOf stripL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) (hT : TerminalState T p) (hLC : LabelComponents T listOne tsrc p)
    (hread : ∀ r ∈ labelStarts p, OldPlace T p r) :
    PassagesAcyclic NT (fun _ => terminalDatum listOne tsrc rail NT p) p :=
  passagesAcyclic_of_started T listOne tsrc NT _ hLC hports hOnce hread
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).NodeStarted NT p)
    (behind_terminal hF T X carries hC hOnce hports (oldPlace_terminal T hT) (positionLabel_isSome hF))
    (noPassageOut_terminal hF T hT X carries hC hOnce hports hS)

end Terminal

end SymPlGH.Record.Direct
