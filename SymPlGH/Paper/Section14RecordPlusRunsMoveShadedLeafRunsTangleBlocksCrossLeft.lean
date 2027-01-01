module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTreeTarget

/-!
# Occurrences through the crossing of a colour letter with a string from its right (Lemma 14.40, (R3); Lemma 14.22)

**The occurrences at the source of an expression read by ports** (`SrcTied`): every occurrence of a port of the
source stands, letter by letter, at its places of the source. Then an occurrence at the target of a first arm passes
by a band into the second arm wherever the ports carry it down (`hdown_of_srcTied`).

At the crossing of a colour letter with a port `w` from its right (`PlusCatalogue.crossProgram`, `w Y → Y w`) every
occurrence at its source passes the crossing to the same occurrence one place further at its target
(`crossO_crossP`); so every occurrence is chained to its target, read as the colour and `w` (`freshRepX_crossP`), and
its source is read as `w` and the colour (`srcTied_crossP`). Along the crossing with a list of ports
(`PlusCatalogue.crossLeft`, `A Y → Y A`) the same holds, with the target read as the colour and `A`
(`freshRepX_crossLeft`) and the source as `A` and the colour (`srcTied_crossLeft`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **The occurrences at the source read by ports** (see the head of the file). -/
def SrcTied (g : CExpr P.R.signature) (Wg : List (ℕ × Bool)) (Q : ℕ) : Prop :=
  ∀ L w R kd, Wg = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
    ∃ B, OccAtO Cat ws g 0 Q B ∧ ∀ p < Cat.qLen ws Q,
      (srcLs (Cat.plusProgram ws) g 0)[Cat.pLen ws L + Cat.occPos ws Q kd p]? =
        some (blockLetter (Cat.plusProgram ws) Q B p)

/-- **The bands into a second arm whose source is read by ports** (see the head of the file). -/
theorem hdown_of_srcTied {f g : CExpr P.R.signature} {Wf Wg : List (ℕ × Bool)} {Q : ℕ}
    (hS : SrcTied Cat ws g Wg Q) (hM : PortMap Cat ws Q Wf Wg) :
    ∀ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) f Wf Q TB L w R kd →
      ∃ B', OccAtO Cat ws g 0 Q B' ∧ StepO Cat ws (.comp f g) 0 Q TB (shiftB (leafCount f) B') := by
  intro L w R kd TB ht
  obtain ⟨hW, hk, -, hlet⟩ := ht
  obtain ⟨L', w', R', kd', hW', hk', hpos⟩ := hM L w R kd hW hk
  obtain ⟨B', hB', hx⟩ := hS L' w' R' kd' hW' hk'
  refine ⟨B', hB', _, _, List.mem_cons_self, fun p hp' => ⟨Cat.pLen ws L + Cat.occPos ws Q kd p, ?_, ?_⟩⟩
  · have := hlet p hp'
    simp only [tgtL] at this
    exact this
  · have hx' := hx p hp'
    rw [hpos p hp'] at hx'
    have e : (runSrc (Cat.plusProgram ws) g (0 + leafCount f)).map Prod.fst =
        srcLs (Cat.plusProgram ws) g (leafCount f) := by rw [Nat.zero_add]; rfl
    rw [e, srcLs_offset', List.getElem?_map, hx']
    rfl

/-- The source read by the ports of leaves with one port. -/
theorem srcTied_runs {g : CExpr P.R.signature} {Wg : List (ℕ × Bool)} {Q : ℕ} {Rs : List PRun}
    (hS : srcLs (Cat.plusProgram ws) g 0 = Cat.runsLetters ws Rs) (hp : Rs.map (·.2.1) = Wg)
    (hocc : ∀ R ∈ Rs, RunLeaf Cat ws g 0 R) : SrcTied Cat ws g Wg Q := by
  intro L' w' R' kd' hW' hk'
  obtain ⟨Ri, hRi, hRw⟩ := run_at_port hp hW'
  have hk'' : kd' ∈ portOccs (Cat.plusProgram ws) Q Ri.2.1 := by rw [hRw]; exact hk'
  refine ⟨Cat.runBlock ws Q Ri kd', (hocc Ri (List.mem_of_getElem? hRi)).occ Cat ws hk'', fun p hp' => ?_⟩
  have hL' : (Rs.map (·.2.1)).take L'.length = L' := by rw [hp, hW']; simp
  have hx := runsLetters_at hRi hk'' hp'
  rw [hL'] at hx
  rw [hS]; exact hx

theorem srcTied_idPorts (W : List (ℕ × Bool)) {Q : ℕ} : SrcTied Cat ws (Cat.idPorts ws W) W Q :=
  srcTied_runs (by rw [srcLs_idPorts]; exact tgtL_idPorts_runs Cat ws W 0) (idRuns_ports W 0)
    (fun R h => runLeaf_idRuns Cat ws W 0 h)

theorem SrcTied.comp_left {f g : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} (h : SrcTied Cat ws f W Q) :
    SrcTied Cat ws (.comp f g) W Q := by
  intro L w R kd hW hk
  obtain ⟨B, hB, hx⟩ := h L w R kd hW hk
  exact ⟨B, hB.comp_left, fun p hp => by have := hx p hp; simpa [srcLs, runSrc] using this⟩

theorem SrcTied.tensor {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ}
    (hl : (srcLs (Cat.plusProgram ws) f 0).length = Cat.pLen ws W₁)
    (h₁ : SrcTied Cat ws f W₁ Q) (h₂ : SrcTied Cat ws g W₂ Q) : SrcTied Cat ws (.tensor f g) (W₁ ++ W₂) Q := by
  intro L w R kd hW hk
  rcases List.append_eq_append_iff.mp hW with ⟨a', hL, hW₂⟩ | ⟨c', hW₁, hR⟩
  · obtain ⟨B, hB, hx⟩ := h₂ a' w R kd hW₂ hk
    refine ⟨shiftB (leafCount f) B,
      OccAtO.tensor_right (by rw [Nat.zero_add]; exact (OccAtO.offset_iff g _ Q B).mpr hB), fun p hp => ?_⟩
    rw [hL, srcLs_tensor, pLen_append, Nat.add_assoc, List.getElem?_append_right (by omega), hl,
      Nat.add_sub_cancel_left, Nat.zero_add, srcLs_offset' g, List.getElem?_map, hx p hp]
    rfl
  · cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hW₁ hR
      obtain ⟨B, hB, hx⟩ := h₂ [] w R kd hR.symm hk
      refine ⟨shiftB (leafCount f) B,
        OccAtO.tensor_right (by rw [Nat.zero_add]; exact (OccAtO.offset_iff g _ Q B).mpr hB), fun p hp => ?_⟩
      have hx' := hx p hp
      simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add] at hx'
      rw [srcLs_tensor, ← hW₁, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
        Nat.zero_add, srcLs_offset' g, List.getElem?_map, hx']
      rfl
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, -⟩ := hR
      obtain ⟨B, hB, hx⟩ := h₁ L _ c'' kd hW₁ hk
      refine ⟨B, hB.tensor_left, fun p hp => ?_⟩
      have hx' := hx p hp
      rw [srcLs_tensor, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx').1]
      exact hx'

/-! ## The crossing of a colour letter with one port -/

variable {Q : ℕ} (hQ : Q < Cat.n0 ws)
include hQ

/-- **An occurrence at the source of the crossing passes it**, one place further at its target. -/
theorem crossO_crossP {w : ℕ × Bool} (hw : w.1 < Cat.n1 ws) (sc cc : Bool) {c : CExpr P.R.signature} {o o' : ℕ}
    (hm : (o', Cat.crossProgram ws sc cc w) ∈ leavesFrom c o) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q w) :
    CrossO Cat ws c o Q ⟨o', 0, kd.1, kd.2⟩
      ⟨o', (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws w.1 w.2 sc cc true, false)).length, kd.1 + 1, kd.2⟩ := by
  obtain ⟨-, -, hls, -⟩ := crossP_occs hw hQ sc cc
  have hcol := Cat.colourLetter_mem sc cc
  have hle := occ_le Cat ws hk
  refine ⟨_, _, _, hm, rfl, rfl, rfl, fun p hp => ?_⟩
  have htc : ∀ j, tableCont (Cat.plusProgram ws) (Cat.catAddr ws w.1 w.2 sc cc true, false)
      (Cat.plen ws w + 1) j = (j + (Cat.plen ws w + 1) - 1) % (Cat.plen ws w + 1) := by
    intro j
    unfold tableCont
    simp only [Bool.false_eq_true, ↓reduceIte, PlusCatalogue.node_catAddr ws w.1 hw, Cat.word_leafAddr ws _ hcol,
      List.length_singleton]
  simp only [PlusCatalogue.qLen] at hle
  have hlt : (if kd.2 then kd.1 + ((Cat.plusProgram ws).word Q).length - 1 - p else kd.1 + p) + 1 <
      Cat.plen ws w + 1 := by split <;> omega
  refine ⟨(if kd.2 then kd.1 + ((Cat.plusProgram ws).word Q).length - 1 - p else kd.1 + p) + 1, ?_, ?_, ?_, rfl⟩
  · have hl2 : (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws w.1 w.2 sc cc false, false)).length =
        Cat.plen ws w + 1 := by
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws w.1 hw, List.length_cons,
        PlusCatalogue.plen]
      rw [PlusCatalogue.word_portNode Cat ws w.1 hw w.2]
      rfl
    rw [hl2]; exact hlt
  · simp only [blockLetter]; congr 1; split <;> omega
  · simp only [blockLetter, Prod.mk.injEq, true_and]
    rw [hls, htc]
    rw [show (if kd.2 then kd.1 + ((Cat.plusProgram ws).word Q).length - 1 - p else kd.1 + p) + 1 +
      (Cat.plen ws w + 1) - 1 = (if kd.2 then kd.1 + ((Cat.plusProgram ws).word Q).length - 1 - p else kd.1 + p) +
        (Cat.plen ws w + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    split <;> omega

/-- **Every occurrence of the crossing of a colour letter with a port is chained to its target**, read as the colour
and the port. -/
theorem freshRepX_crossP {w : ℕ × Bool} (hw : w.1 < Cat.n1 ws) (sc cc : Bool) :
    FreshRepX Cat ws (Cat.crossProgram ws sc cc w) [Cat.colourPort ws sc cc, w] Q := by
  obtain ⟨hs, ht, hls, -⟩ := crossP_occs hw hQ sc cc
  have hcol := Cat.colourLetter_mem sc cc
  have hm : (0, Cat.crossProgram ws sc cc w) ∈ leavesFrom (Cat.crossProgram ws sc cc w) 0 := by
    simp [PlusCatalogue.crossProgram, leavesFrom]
  have hl2 : (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws w.1 w.2 sc cc false, false)).length =
      Cat.plen ws w + 1 := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws w.1 hw, List.length_cons,
      PlusCatalogue.plen]
    rw [PlusCatalogue.word_portNode Cat ws w.1 hw w.2]
    rfl
  have hcp : Cat.plen ws (Cat.colourPort ws sc cc) = 1 := colourPort_length hcol
  intro B hB
  have hl : B.leaf = 0 := by
    have := occ_leaf_range hB; simp [PlusCatalogue.crossProgram, leafCount] at this; omega
  obtain ⟨kd, hk, hBe⟩ := table_occ hm hs ht hls hB hl
  have hTB := table_occ_tgt hm hs ht hk
  have hle := occ_le Cat ws hk
  have htb : TgtBlockAt (Cat := Cat) (ws := ws) (Cat.crossProgram ws sc cc w) [Cat.colourPort ws sc cc, w] Q
      ⟨0, (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws w.1 w.2 sc cc true, false)).length, kd.1 + 1, kd.2⟩
      [Cat.colourPort ws sc cc] w [] kd := by
    refine ⟨rfl, hk, hTB, fun p hp => ?_⟩
    have hpl : Cat.pLen ws [Cat.colourPort ws sc cc] = 1 := by simp [PlusCatalogue.pLen, hcp]
    simp only [PlusCatalogue.qLen] at hp hle
    have hlt : 1 + Cat.occPos ws Q kd p < Cat.plen ws w + 1 := by
      unfold PlusCatalogue.occPos PlusCatalogue.qLen; split <;> omega
    simp only [PlusCatalogue.crossProgram, tgtL, runTgt, List.map_map, hpl]
    rw [List.getElem?_map, List.getElem?_range (by rw [hl2]; exact hlt)]
    simp only [Option.map_some, Function.comp_apply, blockLetter, Option.some.injEq, Prod.mk.injEq, true_and]
    unfold PlusCatalogue.occPos PlusCatalogue.qLen
    split <;> omega
  rcases hBe with rfl | rfl
  · exact ⟨_, _, _, _, _, htb, Relation.EqvGen.rel _ _ ⟨hB, hTB, .inr (crossO_crossP hQ hw sc cc hm hk)⟩⟩
  · exact ⟨_, _, _, _, _, htb, Relation.EqvGen.refl _⟩

/-- **The source of the crossing of a colour letter with a port**, read as the port and the colour. -/
theorem srcTied_crossP {w : ℕ × Bool} (hw : w.1 < Cat.n1 ws) (sc cc : Bool) :
    SrcTied Cat ws (Cat.crossProgram ws sc cc w) [w, Cat.colourPort ws sc cc] Q := by
  obtain ⟨hs, ht, hls, -⟩ := crossP_occs hw hQ sc cc
  have hcol := Cat.colourLetter_mem sc cc
  have hm : (0, Cat.crossProgram ws sc cc w) ∈ leavesFrom (Cat.crossProgram ws sc cc w) 0 := by
    simp [PlusCatalogue.crossProgram, leavesFrom]
  intro L w' R kd hW hk
  match L, hW with
  | [], hW =>
    simp only [List.nil_append, List.cons.injEq] at hW
    obtain ⟨rfl, -⟩ := hW
    refine ⟨⟨0, 0, kd.1, kd.2⟩, table_occ_src hm hs ht hk, fun p hp => ?_⟩
    have hle := occ_le Cat ws hk
    simp only [PlusCatalogue.qLen] at hp hle
    have hlt : Cat.occPos ws Q kd p < Cat.plen ws w + 1 := by
      unfold PlusCatalogue.occPos PlusCatalogue.qLen; split <;> omega
    simp only [PlusCatalogue.crossProgram, srcLs, runSrc, lettersAt, List.map_map, PlusCatalogue.pLen, List.map_nil,
      List.sum_nil, Nat.zero_add]
    rw [List.getElem?_map, List.getElem?_range (by rw [hls]; exact hlt)]
    simp only [Option.map_some, Function.comp_apply, blockLetter, Option.some.injEq, Prod.mk.injEq, true_and]
    unfold PlusCatalogue.occPos PlusCatalogue.qLen
    split <;> omega
  | [a], hW =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hW
    obtain ⟨-, rfl, -⟩ := hW
    rw [PlusCatalogue.colourPort, portOccs_leaf_plus hcol hQ] at hk
    simp at hk
  | a :: b :: L', hW =>
    simp only [List.cons_append, List.cons.injEq] at hW
    obtain ⟨-, -, hW⟩ := hW
    simp at hW

omit hQ in
theorem length_tgtL_zero_offset (c : CExpr P.R.signature) (o : ℕ) :
    (tgtL (Cat.plusProgram ws) c o).length = (tgtL (Cat.plusProgram ws) c 0).length := by
  rw [tgtL_offset Cat ws c o, List.length_map]

omit hQ in
theorem length_srcLs_zero_offset (c : CExpr P.R.signature) (o : ℕ) :
    (srcLs (Cat.plusProgram ws) c o).length = (srcLs (Cat.plusProgram ws) c 0).length := by
  rw [srcLs_offset' c o, List.length_map]

omit hQ in
theorem lengths_crossLeftRev (sc cc : Bool) (hcol : Cat.colourLetter sc cc ∈ Cat.letters) :
    ∀ l : List (ℕ × Bool), (∀ q ∈ l, q.1 < Cat.n1 ws) →
      (tgtL (Cat.plusProgram ws) (Cat.crossLeftRev ws sc cc l) 0).length =
        Cat.pLen ws (Cat.colourPort ws sc cc :: l.reverse) ∧
      (srcLs (Cat.plusProgram ws) (Cat.crossLeftRev ws sc cc l) 0).length =
        Cat.pLen ws (l.reverse ++ [Cat.colourPort ws sc cc])
  | [], _ => by
    have hcp : Cat.plen ws (Cat.colourPort ws sc cc) = 1 := colourPort_length hcol
    refine ⟨?_, ?_⟩
    · show (tgtL _ (CExpr.identity _) 0).length = _
      rw [tgtL_identity', length_lts]; simp [PlusCatalogue.pLen]
    · show (srcLs _ (CExpr.identity _) 0).length = _
      rw [srcLs_identity', length_lts]; simp [PlusCatalogue.pLen]
  | q :: rest, hl => by
    obtain ⟨ih₁, -⟩ := lengths_crossLeftRev sc cc hcol rest (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hq : q.1 < Cat.n1 ws := hl q List.mem_cons_self
    have hls : (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 sc cc true, false)).length =
        Cat.plen ws q + 1 := by
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws q.1 hq, List.length_append,
        List.length_singleton, PlusCatalogue.plen]
      rw [PlusCatalogue.word_portNode Cat ws q.1 hq q.2]
      rfl
    have hcp : Cat.plen ws (Cat.colourPort ws sc cc) = 1 := colourPort_length hcol
    refine ⟨?_, ?_⟩
    · show (tgtL _ (CExpr.tensor (Cat.crossLeftRev ws sc cc rest) (.identity q)) _).length = _
      rw [length_tgtL_zero_offset, tgtL_tensor, List.length_append, ih₁, length_tgtL_zero_offset, tgtL_identity',
        length_lts]
      simp [PlusCatalogue.pLen, List.reverse_cons]; omega
    · show (srcLs _ (CExpr.tensor (Cat.idPorts ws rest.reverse) (Cat.crossLeft1 ws sc cc q)) 0).length = _
      rw [srcLs_tensor, List.length_append, srcLs_idPorts, length_tgtL_idPorts', length_srcLs_zero_offset]
      simp only [PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, srcLs, runSrc, lettersAt, List.map_map,
        List.length_map, List.length_range]
      rw [hls]
      simp [PlusCatalogue.pLen, List.reverse_cons, hcp]

/-- **The source of the crossing of a colour letter with a list of ports given backwards.** -/
theorem srcTied_crossLeftRev (sc cc : Bool) :
    ∀ l : List (ℕ × Bool), (∀ q ∈ l, q.1 < Cat.n1 ws) →
      SrcTied Cat ws (Cat.crossLeftRev ws sc cc l) (l.reverse ++ [Cat.colourPort ws sc cc]) Q
  | [], _ => srcTied_idPorts [Cat.colourPort ws sc cc]
  | q :: rest, hl => by
    have hq : q.1 < Cat.n1 ws := hl q List.mem_cons_self
    have e : (q :: rest).reverse ++ [Cat.colourPort ws sc cc] =
        rest.reverse ++ [q, Cat.colourPort ws sc cc] := by simp
    rw [e]
    exact SrcTied.comp_left (SrcTied.tensor (by rw [srcLs_idPorts, length_tgtL_idPorts'])
      (srcTied_idPorts rest.reverse) (srcTied_crossP hQ hq sc cc))

/-- **Every occurrence of the crossing of a colour letter with a list of ports given backwards is chained to its
target**, read as the colour and the ports. -/
theorem freshRepX_crossLeftRev (hQl : 0 < Cat.qLen ws Q) (sc cc : Bool) (hcol : Cat.colourLetter sc cc ∈ Cat.letters) :
    ∀ l : List (ℕ × Bool), (∀ q ∈ l, q.1 < Cat.n1 ws) →
      FreshRepX Cat ws (Cat.crossLeftRev ws sc cc l) (Cat.colourPort ws sc cc :: l.reverse) Q
  | [], _ => FreshRepX.idPorts hQl [Cat.colourPort ws sc cc]
  | q :: rest, hl => by
    have hr : ∀ x ∈ rest, x.1 < Cat.n1 ws := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hq : q.1 < Cat.n1 ws := hl q List.mem_cons_self
    have ih := freshRepX_crossLeftRev hQl sc cc hcol rest hr
    have hlen := lengths_crossLeftRev sc cc hcol rest hr
    have hf : FreshRepX Cat ws (.tensor (Cat.idPorts ws rest.reverse) (Cat.crossLeft1 ws sc cc q))
        (rest.reverse ++ [Cat.colourPort ws sc cc, q]) Q :=
      FreshRepX.tensor (length_tgtL_idPorts' Cat ws _ 0) (FreshRepX.idPorts hQl _) (freshRepX_crossP hQ hq sc cc)
    have hg : FreshRepX Cat ws (.tensor (Cat.crossLeftRev ws sc cc rest) (.identity q))
        ((Cat.colourPort ws sc cc :: rest.reverse) ++ [q]) Q :=
      FreshRepX.tensor hlen.1 ih (FreshRepX.idPorts hQl [q])
    have hS : SrcTied Cat ws (.tensor (Cat.crossLeftRev ws sc cc rest) (.identity q))
        ((rest.reverse ++ [Cat.colourPort ws sc cc]) ++ [q]) Q :=
      SrcTied.tensor hlen.2 (srcTied_crossLeftRev hQ sc cc rest hr) (srcTied_idPorts [q])
    have e₁ : (rest.reverse ++ [Cat.colourPort ws sc cc]) ++ [q] = rest.reverse ++ [Cat.colourPort ws sc cc, q] := by
      simp
    have e₂ : Cat.colourPort ws sc cc :: (q :: rest).reverse = (Cat.colourPort ws sc cc :: rest.reverse) ++ [q] := by
      simp
    rw [e₁] at hS
    rw [e₂]
    exact FreshRepX.compDown hf hg (hdown_of_srcTied hS (PortMap.refl Q _))

/-- **Every occurrence of the crossing of a colour letter with a list of ports from its right is chained to its
target**, read as the colour and the ports. -/
theorem freshRepX_crossLeft (hQl : 0 < Cat.qLen ws Q) (sc cc : Bool) (hcol : Cat.colourLetter sc cc ∈ Cat.letters)
    {Y : List (ℕ × Bool)} (hY : ∀ q ∈ Y, q.1 < Cat.n1 ws) :
    FreshRepX Cat ws (Cat.crossLeft ws sc cc Y) (Cat.colourPort ws sc cc :: Y) Q := by
  have h := freshRepX_crossLeftRev hQ hQl sc cc hcol Y.reverse (fun q hq => hY q (List.mem_reverse.mp hq))
  rw [List.reverse_reverse] at h
  exact h

/-- **The source of the crossing of a colour letter with a list of ports from its right**, read as the ports and the
colour. -/
theorem srcTied_crossLeft (sc cc : Bool) {Y : List (ℕ × Bool)} (hY : ∀ q ∈ Y, q.1 < Cat.n1 ws) :
    SrcTied Cat ws (Cat.crossLeft ws sc cc Y) (Y ++ [Cat.colourPort ws sc cc]) Q := by
  have h := srcTied_crossLeftRev hQ sc cc Y.reverse (fun q hq => hY q (List.mem_reverse.mp hq))
  rw [List.reverse_reverse] at h
  exact h

omit hQ in
theorem lengths_crossLeft (sc cc : Bool) (hcol : Cat.colourLetter sc cc ∈ Cat.letters)
    {Y : List (ℕ × Bool)} (hY : ∀ q ∈ Y, q.1 < Cat.n1 ws) :
    (tgtL (Cat.plusProgram ws) (Cat.crossLeft ws sc cc Y) 0).length = Cat.pLen ws (Cat.colourPort ws sc cc :: Y) ∧
    (srcLs (Cat.plusProgram ws) (Cat.crossLeft ws sc cc Y) 0).length = Cat.pLen ws (Y ++ [Cat.colourPort ws sc cc]) := by
  have h := lengths_crossLeftRev (ws := ws) sc cc hcol Y.reverse (fun q hq => hY q (List.mem_reverse.mp hq))
  rw [List.reverse_reverse] at h
  exact h

end SymPlGH.Paper.Section14Record
