module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRoot

/-!
# The chain from the target of a detached node to its tree, at every letter (Section 14.10, Lemma 14.47;
Lemma 14.37)

The crossing of the colour wire with a string from its right, `Y A → A Y`, joins the letter `j + 1` of its target to
the letter `j` of its source by a chain of move `1`, for every letter `j` of the string (`crossLeftRev_chain_all`):
along the bands of the identities of the ports, and through the passage of the table crossing the port of the letter.
So the letter `q` of the target of a detached node of `D⁺` is joined to the letter `q` of the target of its tree by a
chain of move `1`, whatever the tree (`detachedTree_chain`). On the side of the evaluation, the letter `q` of the
target of the island core of the node is the letter `q` of the target of its enlarged recursion (`islandBody_tgt`),
which sits after the identity of the empty word, the legs of the bank wire, the closure and the unit of the enlarged
COPY (`islandBody_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Rail

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature)

theorem runSrc_idPorts_flag : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    ∀ e ∈ runSrc (Cat.plusProgram ws) (Cat.idPorts ws ps) o, e.2 = false
  | [], o, e, he => by
      simp only [PlusCatalogue.idPorts, runSrc, lettersAt, List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he; rfl
  | [p], o, e, he => by
      simp only [PlusCatalogue.idPorts, runSrc, lettersAt, List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he; rfl
  | p :: q :: ps, o, e, he => by
      have e1 : Cat.idPorts ws (p :: q :: ps) = .tensor (.identity p) (Cat.idPorts ws (q :: ps)) := rfl
      rw [e1] at he
      simp only [runSrc, List.mem_append] at he
      rcases he with he | he
      · simp only [lettersAt, List.mem_map] at he
        obtain ⟨_, _, rfl⟩ := he; rfl
      · exact runSrc_idPorts_flag (q :: ps) _ e he

/-- The letter `j` of the identity of a string, read forwards. -/
theorem idPorts_letter_at (ps : List (ℕ × Bool)) (o : ℕ) {j : ℕ} (hj : j < railPortsLen Cat ws ps) :
    ∃ x, (runSrc (Cat.plusProgram ws) (Cat.idPorts ws ps) o)[j]? = some (x, false) ∧
      (runTgt (Cat.plusProgram ws) (Cat.idPorts ws ps) o)[j]? = some (x, false) := by
  have hl : j < (runSrc (Cat.plusProgram ws) (Cat.idPorts ws ps) o).length := by
    rw [PlusCatalogue.runSrc_idPorts Cat ws (Cat.plusProgram ws), length_runTgt_idPortsR]; exact hj
  obtain ⟨e, he⟩ : ∃ e, (runSrc (Cat.plusProgram ws) (Cat.idPorts ws ps) o)[j]? = some e :=
    ⟨_, List.getElem?_eq_getElem hl⟩
  have hf := runSrc_idPorts_flag Cat ws ps o e (List.mem_of_getElem? he)
  refine ⟨e.1, by rw [he, ← hf], ?_⟩
  rw [← PlusCatalogue.runSrc_idPorts Cat ws (Cat.plusProgram ws), he, ← hf]

theorem length_runTgt_crossLeftRev (s c : Bool)
    (hcol : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s c)).length = 1) :
    ∀ (qs : List (ℕ × Bool)) (o : ℕ),
      (runTgt (Cat.plusProgram ws) (Cat.crossLeftRev ws s c qs) o).length = railPortsLen Cat ws qs + 1
  | [], o => by simp [PlusCatalogue.crossLeftRev, runTgt, lettersAt, railPortsLen, hcol]
  | q :: rest, o => by
      simp only [PlusCatalogue.crossLeftRev, runTgt, List.length_append,
        length_runTgt_crossLeftRev s c hcol rest, lettersAt, List.length_map, List.length_range]
      simp [railPortsLen]; omega

theorem catAddr_after_length (s c : Bool) (p : ℕ × Bool) (hp : p.1 < Cat.n1 ws) :
    (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false)).length =
      (portWordAt (Cat.plusProgram ws) p).length + 1 := by
  have hpw : (Cat.plusProgram ws).word (Cat.portNode ws p.1 p.2) = portWordAt (Cat.plusProgram ws) p :=
    PlusCatalogue.word_portNode Cat ws p.1 hp p.2
  simp [portWordAt, Cat.word_catAddr ws p.1 hp, hpw]

/-- **The chain through the crossing of the colour wire with a string from its right, at every letter**: from the
letter `j + 1` of its target back to the letter `j` of its source, with move `1`. -/
theorem crossLeftRev_chain_all (hactOne : ∀ t, act t 1 = 1) (s : Bool) (y : List (Fin d)) :
    ∀ (qs : List (ℕ × Bool)), (∀ q ∈ qs, q.1 < Cat.n1 ws) → ∀ {j : ℕ}, j < railPortsLen Cat ws qs →
      ∀ {ρ : H} {c : CExpr P.R.signature} {o i vb : ℕ} {ρd : H},
      PosAtL outP ρ c (Cat.crossLeftRev ws s false qs) o i vb ρd →
      ∃ (x x' : ℕ × ℕ) (sC : List (FlowStep × Bool)),
        (runTgt (Cat.plusProgram ws) (Cat.crossLeftRev ws s false qs) o)[j + 1]? = some (x, false) ∧
        (runSrc (Cat.plusProgram ws) (Cat.crossLeftRev ws s false qs) o)[j]? = some (x', false) ∧
        LetterChainOK (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) c x sC x' ∧
        chainTransport T code act inProgram outP X (Cat.plusProgram ws) ρ c y sC = 1
  | [], _, j, hj, _, _, _, _, _, _, _ => by simp [railPortsLen] at hj
  | q :: rest, hqs, j, hj, ρ, c, o, i, vb, ρd, hpos => by
      have hcol := colourPort_length (Cat := Cat) (ws := ws) (Cat.colourLetter_mem s false)
      have hq := hqs q List.mem_cons_self
      have hrest : ∀ q' ∈ rest, q'.1 < Cat.n1 ws := fun q' h => hqs q' (List.mem_cons_of_mem _ h)
      have hsplit : railPortsLen Cat ws (q :: rest) =
          railPortsLen Cat ws rest + (portWordAt (Cat.plusProgram ws) q).length := by
        simp [railPortsLen]; omega
      simp only [PlusCatalogue.crossLeftRev] at hpos ⊢
      set Fx : CExpr P.R.signature := .tensor (Cat.idPorts ws rest.reverse) (Cat.crossLeft1 ws s false q) with hFx
      set Gx : CExpr P.R.signature := .tensor (Cat.crossLeftRev ws s false rest) (.identity q) with hGx
      have hlI : (runTgt (Cat.plusProgram ws) (Cat.idPorts ws rest.reverse) o).length = railPortsLen Cat ws rest := by
        rw [length_runTgt_idPortsR, railPortsLen_reverse]
      have hlIs : (runSrc (Cat.plusProgram ws) (Cat.idPorts ws rest.reverse) o).length = railPortsLen Cat ws rest := by
        rw [PlusCatalogue.runSrc_idPorts Cat ws (Cat.plusProgram ws), hlI]
      have hlC : ∀ o', (runTgt (Cat.plusProgram ws) (Cat.crossLeftRev ws s false rest) o').length =
          railPortsLen Cat ws rest + 1 := length_runTgt_crossLeftRev Cat ws s false hcol rest
      have hlCs : ∀ o', (runSrc (Cat.plusProgram ws) (Cat.crossLeftRev ws s false rest) o').length =
          railPortsLen Cat ws rest + 1 := by
        intro o'
        rw [length_runSrc, inLen_crossLeftRev Cat ws s false hcol rest
          (fun q' h => catAddr_after_length Cat ws s false q' (hrest q' h))]
      by_cases hjr : j < railPortsLen Cat ws rest
      · -- a letter of an earlier port: along the identity, then the rest
        obtain ⟨x, x', sC, hx, hx', hch, htr⟩ := crossLeftRev_chain_all hactOne s y rest hrest hjr hpos.compR.tens_l
        obtain ⟨w, hws, hwt⟩ := idPorts_letter_at Cat ws rest.reverse o (j := j) (by rw [railPortsLen_reverse]; exact hjr)
        have hB := compBandBack T code act inProgram outP X (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) hpos y
          (p := j) (x := w) (x' := x') (a := false) (a' := false)
          (by simp only [hFx, hGx, runTgt]; rw [List.getElem?_append_left (by rw [hlI]; exact hjr)]; exact hwt)
          (by simp only [hFx, hGx, runSrc]; rw [List.getElem?_append_left (by rw [hlCs]; omega)]; exact hx')
          (movesPerm_srcMoves_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _
            (by simp [hGx, OccFree, occFree_crossLeftRev]) _ _ y _)
        refine ⟨x, w, sC ++ [(.band i j, false)], ?_, ?_, letterChainOK_append _ _ _ _ _ _ _ hch hB.1, ?_⟩
        · simp only [hFx, hGx, runTgt]; rw [List.getElem?_append_left (by rw [hlC]; omega)]; exact hx
        · simp only [hFx, hGx, runSrc]; rw [List.getElem?_append_left (by rw [hlIs]; exact hjr)]; exact hws
        · rw [chainTransport_append, hB.2, htr, one_mul]
      · -- a letter of the port crossed here: the band, then the passage
        obtain ⟨m, rfl⟩ : ∃ m, j = railPortsLen Cat ws rest + m := ⟨j - railPortsLen Cat ws rest, by omega⟩
        have hmq : m < (portWordAt (Cat.plusProgram ws) q).length := by omega
        obtain ⟨hS, hT, hC, hP⟩ := plusPasses_crossLeft1 Cat ws s false q hq hmq
        have hX : PosAtL outP ρ c (Cat.crossLeft1 ws s false q)
            (o + leafCount (Cat.idPorts ws rest.reverse)) _ _ _ := hpos.compL.tens_r
        obtain ⟨cc, ct⟩ := tableCrossBack T code act inProgram outP X (Cat.plusProgram ws)
          (plusPasses (Cat.plusProgram ws)) hX y (j := m + 1) (by rw [hT]; omega) hP
        rw [hC] at cc
        have hB := compBandBack T code act inProgram outP X (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) hpos y
          (p := railPortsLen Cat ws rest + m + 1) (x := (o + leafCount (Cat.idPorts ws rest.reverse),
            (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s false true, false)).length + (m + 1)))
          (x' := (o + leafCount Fx + leafCount (Cat.crossLeftRev ws s false rest), m)) (a := false) (a' := false)
          (by
            simp only [hFx, runTgt]
            rw [List.getElem?_append_right (by rw [hlI]; omega), hlI,
              show railPortsLen Cat ws rest + m + 1 - railPortsLen Cat ws rest = m + 1 by omega]
            simp [PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, runTgt, List.getElem?_range,
              show m + 1 < (portWordAt (Cat.plusProgram ws) q).length + 1 by omega, hT])
          (by
            simp only [hGx, runSrc]
            rw [List.getElem?_append_right (by rw [hlCs]; omega), hlCs,
              show railPortsLen Cat ws rest + m + 1 - (railPortsLen Cat ws rest + 1) = m by omega]
            simp [runSrc, lettersAt, List.getElem?_range, hmq])
          (movesPerm_srcMoves_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _
            (by simp [hGx, OccFree, occFree_crossLeftRev]) _ _ y _)
        refine ⟨(o + leafCount Fx + leafCount (Cat.crossLeftRev ws s false rest), m),
          (o + leafCount (Cat.idPorts ws rest.reverse), m),
          [(.band i (railPortsLen Cat ws rest + m + 1), false),
            (.cross (o + leafCount (Cat.idPorts ws rest.reverse)) (m + 1), false)], ?_, ?_,
          letterChainOK_append _ _ [_] [_] _ _ _ hB.1 cc, ?_⟩
        · simp only [hGx, runTgt]
          rw [List.getElem?_append_right (by rw [hlC]; omega), hlC,
            show railPortsLen Cat ws rest + m + 1 - (railPortsLen Cat ws rest + 1) = m by omega]
          simp [runTgt, lettersAt, List.getElem?_range, hmq]
        · simp only [hFx, runSrc]
          rw [List.getElem?_append_right (by rw [hlIs]; omega), hlIs,
            show railPortsLen Cat ws rest + m - railPortsLen Cat ws rest = m by omega]
          simp [PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, runSrc, lettersAt, List.getElem?_range,
            show m < (portWordAt (Cat.plusProgram ws) q).length + 1 by omega, hS]
        · rw [show [(FlowStep.band i (railPortsLen Cat ws rest + m + 1), false),
              (FlowStep.cross (o + leafCount (Cat.idPorts ws rest.reverse)) (m + 1), false)] =
            [(FlowStep.band i (railPortsLen Cat ws rest + m + 1), false)] ++
              [(FlowStep.cross (o + leafCount (Cat.idPorts ws rest.reverse)) (m + 1), false)] from rfl,
            chainTransport_append, hB.2, ct, one_mul]

end Rail

/-! ## The target of a detached node and of its tree -/

section Root

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature)

/-- **The chain from the target of a detached node to the target of its tree, at every letter** (Lemma
14.47): when the equality tensor of two legs reads two letters and writes none, the letter `q` of the target of
the node, for `q` within the string `Ys` of the target, is joined to the letter `q` of the target of the tree `tm` by
a chain of move `1`. -/
theorem detachedTree_chain (hactOne : ∀ t, act t 1 = 1) (s : Bool) (incl one tm two : CExpr P.R.signature)
    (Ys : List (ℕ × Bool)) (hYs : ∀ p ∈ Ys, p.1 < Cat.n1 ws)
    (htwoS : inLen (Cat.plusProgram ws) two = 2) (htwoT : ∀ o, runTgt (Cat.plusProgram ws) two o = [])
    {ρ : H} {c : CExpr P.R.signature} {oE iE vbE : ℕ} {ρE : H}
    (hE : PosAtL outP ρ c (detachedPlusE Cat ws s incl one tm two Ys) oE iE vbE ρE)
    (y : List (Fin d)) {q : ℕ} (hq : q < railPortsLen Cat ws Ys) {z : ℕ × ℕ} {a : Bool}
    (hz : (runTgt (Cat.plusProgram ws) tm (oE + leafCount incl + 1 + leafCount one))[q]? = some (z, a)) :
    ∃ (b : ℕ × ℕ) (sT : List (FlowStep × Bool)),
      holeBnd (Cat.plusProgram ws) (detachedPlusE Cat ws s incl one tm two Ys) oE false q = some b ∧
      LetterChainOK (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) c b sT z ∧
      chainTransport T code act inProgram outP X (Cat.plusProgram ws) ρ c y sT = 1 := by
  have hcol := colourPort_length (Cat := Cat) (ws := ws) (Cat.colourLetter_mem s true)
  have hl1 : leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)) = 1 := rfl
  unfold detachedPlusE at hE ⊢
  set A : CExpr P.R.signature := .tensor (.identity (Cat.colourPort ws s true))
    (.tensor (.comp one tm) (.identity (Cat.colourPort ws s false))) with hA
  set CL := Cat.crossLeft ws s false Ys with hCL
  set B : CExpr P.R.signature := .tensor (.identity (Cat.colourPort ws s true)) CL with hB
  set C : CExpr P.R.signature := .tensor two (Cat.idPorts ws Ys) with hC
  have hR1 := hE.compR
  have hR2 := hR1.compR
  have hCLp := hR2.compL.tens_r
  have hCLe : CL = Cat.crossLeftRev ws s false Ys.reverse := by rw [hCL, PlusCatalogue.crossLeft]
  rw [hCLe] at hCLp
  obtain ⟨x, x', sC, hx, hx', hch, htr⟩ := crossLeftRev_chain_all Cat ws T code act inProgram outP X hactOne s y Ys.reverse
    (fun p hp => hYs p (List.mem_reverse.mp hp)) (by rw [railPortsLen_reverse]; exact hq) hCLp
  rw [← hCLe] at hx hx'
  obtain ⟨w, hws, hwt⟩ := idPorts_letter_at Cat ws Ys (oE + leafCount incl + leafCount A + leafCount B + leafCount two) hq
  have hzl : q < (runTgt (Cat.plusProgram ws) tm (oE + leafCount incl + 1 + leafCount one)).length :=
    (List.getElem?_eq_some_iff.mp hz).1
  -- the band from the target of the node into the crossing of the colour wire
  have hb2 := compBandBack T code act inProgram outP X (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) hR2 y
    (p := q + 2) (x := x) (x' := w) (a := false) (a' := false)
    (by
      simp only [hB, runTgt]
      rw [List.getElem?_append_right (by simp [lettersAt, hcol])]
      simpa [lettersAt, hcol] using hx)
    (by
      simp only [hC, runSrc]
      rw [List.getElem?_append_right (by rw [length_runSrc, htwoS]; omega), length_runSrc, htwoS,
        show q + 2 - 2 = q by omega]
      exact hws)
    (by
      simp only [hC, srcMoves, htwoS, show ¬ (q + 2 < 2) by omega, ↓reduceIte]
      exact movesPerm_srcMoves_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _
        (occFree_idPorts Cat ws _) _ _ y _)
  -- the band from the crossing of the colour wire up to the target of the tree
  have hb1 := compBandBack T code act inProgram outP X (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) hR1 y
    (p := q + 1) (x := z) (x' := x') (a := a) (a' := false)
    (by
      simp only [hA, runTgt]
      rw [List.getElem?_append_right (by simp [lettersAt, hcol])]
      simp only [lettersAt, hcol, List.length_map, List.length_range, show q + 1 - 1 = q by omega]
      rw [hl1, List.getElem?_append_left hzl]
      exact hz)
    (by
      simp only [hB, runSrc]
      rw [List.getElem?_append_right (by simp [lettersAt, hcol])]
      simpa [lettersAt, hcol, leafCount] using hx')
    (by
      simp only [srcMoves]
      exact movesPerm_srcMoves_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _
        (by simp [hB, OccFree, hCL, PlusCatalogue.crossLeft, occFree_crossLeftRev]) _ _ y _)
  refine ⟨w, [(.band (iE + 1 + nComp incl + 1 + nComp A) (q + 2), false)] ++ sC ++
      [(.band (iE + 1 + nComp incl) (q + 1), false)], ?_, ?_, ?_⟩
  · simp only [holeBnd, runTgt, hC]
    rw [htwoT, List.nil_append, hwt]
    rfl
  · exact letterChainOK_append _ _ _ _ _ _ _ (letterChainOK_append _ _ _ _ _ _ _ hb2.1 hch) hb1.1
  · rw [chainTransport_append, chainTransport_append, hb2.2, htr, hb1.2, one_mul, one_mul]

end Root

/-! ## The target of an island core -/

section Island

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The target letter `q` of the island core of a detached node is the target letter `q` of its enlarged
recursion**, when the empty word is empty in the evaluation program. -/
theorem islandBody_tgt {ws' : WordProgram} (hemp : portWordAt ws' (Cat.emptyAddr ws, false) = [])
    (I : IslandPorts P.R.signature) (rd : CExpr P.R.signature) (pN : ℕ × Bool) (body : CExpr P.R.signature)
    (oE' q : ℕ) :
    holeBnd ws' (.tensor (.identity (Cat.emptyAddr ws, false)) (.comp rd (.comp (.table I.labCl pN I.root)
        (.comp (.table I.labCu I.root I.leg) body)))) oE' false q =
      ((runTgt ws' body (oE' + (1 + leafCount rd + 1 + 1)))[q]?).map Prod.fst := by
  simp only [holeBnd, runTgt, lettersAt, hemp, List.length_nil, List.range_zero, List.map_nil, List.nil_append]
  congr 3
  simp only [leafCount]
  omega

/-- **The enlarged recursion of an island core sits after the identity of the empty word, the legs of the bank wire,
the closure and the unit of the enlarged COPY.** -/
theorem islandBody_pos {H : Type} [Group H] (outP : CExpr P.R.signature → H) (ρ : H)
    (I : IslandPorts P.R.signature) (rd : CExpr P.R.signature) (pN : ℕ × Bool) (body : CExpr P.R.signature) :
    ∃ (ib vbb : ℕ) (ρb : H), PosAtL outP ρ (.tensor (.identity (Cat.emptyAddr ws, false)) (.comp rd
        (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
      body (1 + leafCount rd + 1 + 1) ib vbb ρb := by
  have h := ((((PosAtL.refl (outP := outP) (ρ := ρ) (c := (.tensor (.identity (Cat.emptyAddr ws, false)) (.comp rd
        (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body)))
        : CExpr P.R.signature))).tens_r).compR).compR).compR
  exact ⟨_, _, _, h.congr_o (by simp [leafCount] <;> omega)⟩

end Island

end SymPlGH.Paper.Section14Record
