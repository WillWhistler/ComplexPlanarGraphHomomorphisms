module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripEnd
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigPub
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleCross

/-!
# The chain from the target of a detached node to the crossing node at the root of its tree (Section 14.10,
Lemma 14.47; Lemma 14.37)

After its inclusion a detached node of `D⁺` is its tree between the identities of the two colour wires, then the
crossing of the colour wire with its string from the right and the equality tensor of two legs. When the root of the
tree is a crossing node on the port `Y`, the letter `k` of the target of the node is joined to the letter `k` of the
identity of `Y` beside the subtree of the crossing node by a chain of move `1` (`detachedRoot_chain`): one band from
the target into the crossing of the colour wire, the bands along the identities of `Y` and the passage of the table
crossing `Y` inside it (`crossLeftRev_chain`), and one band up to the target of the tree. Every arm entered on the way
carries no occurrence, so no step moves the letter.

On the side of the evaluation, the letter `k` of the target of the island core of the node, when the root of its
enlarged recursion is a strip, is the letter `k` of the identity of `Y` of the strip (`islandRoot_tgt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Single steps backwards -/

section Steps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **A band of a composite at a position, backwards**: from the letter at the place `p` of the source of the second
arm to the letter at the place `p` of the target of the first, with the move of the letter entering the second arm. -/
theorem compBandBack {ρ : H} {c f g : CExpr R₀.signature} {o i vb : ℕ} {ρd : H}
    (hpos : PosAtL outP ρ c (.comp f g) o i vb ρd) (y : List (Fin d)) {p : ℕ} {x x' : ℕ × ℕ} {a a' : Bool}
    (ht : (runTgt ws f o)[p]? = some (x, a)) (hs : (runSrc ws g (o + leafCount f))[p]? = some (x', a'))
    (hmv : movesPerm (srcMoves T code act inProgram outP X ws ρd g (vb + nVars f) y p) = 1) :
    LetterChainOK ws passes c x' [(.band i p, false)] x ∧
      chainTransport T code act inProgram outP X ws ρ c y [(.band i p, false)] = 1 := by
  have hc0 : (compPairs ws (CExpr.comp f g) o)[0]? =
      some ((runTgt ws f o).map Prod.fst, (runSrc ws g (o + leafCount f)).map Prod.fst) := by
    simp [compPairs]
  have hcp := compPairs_posAt hpos.posAt 0 _ hc0
  rw [Nat.add_zero] at hcp
  refine ⟨⟨x, ⟨_, _, hcp, by simp [List.getElem?_map, ht], by simp [List.getElem?_map, hs]⟩, rfl⟩, ?_⟩
  have hm : (compMoves T code act inProgram outP X ws ρd (CExpr.comp f g) vb y)[0]? =
      some (fun k => srcMoves T code act inProgram outP X ws ρd g (vb + nVars f) y k) := by
    simp [compMoves]
  have hb := bandMoves_posAtL hpos y hm p
  rw [Nat.add_zero] at hb
  simp only [chainTransport, stepPerm, stepMoves, Bool.false_eq_true, ↓reduceIte, hb, hmv, inv_one, one_mul]

/-- **A crossing of a table at a position, backwards**: from the letter `j` of its target to the letter of its source
it continues, with no move. -/
theorem tableCrossBack {ρ : H} {c : CExpr R₀.signature} {l : ℕ} {s t : ℕ × Bool} {o i vb : ℕ} {ρd : H}
    (hpos : PosAtL outP ρ c (.table l s t) o i vb ρd) (y : List (Fin d)) {j : ℕ}
    (hj : j < (portWordAt ws t).length) (hp : passes l s t j) :
    LetterChainOK ws passes c (o, (portWordAt ws s).length + j) [(.cross o j, false)]
        (o, tableCont ws s (portWordAt ws s).length j) ∧
      chainTransport T code act inProgram outP X ws ρ c y [(.cross o j, false)] = 1 := by
  refine ⟨⟨_, ⟨l, s, t, leavesFrom_posAt hpos.posAt _ (by simp [leavesFrom]), hj, hp, rfl, rfl⟩, rfl⟩, ?_⟩
  simp [chainTransport, stepPerm, stepMoves, movesPerm]

end Steps

theorem PosAtL.congr_o {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
    {outP : CExpr R₀.signature → H} {ρ : H} {c e : CExpr R₀.signature} {o o' i vb : ℕ} {ρe : H}
    (h : PosAtL outP ρ c e o i vb ρe) (ho : o = o') : PosAtL outP ρ c e o' i vb ρe := ho ▸ h

/-! ## The crossing of the colour wire with a string from its right -/

section Rail

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature)

theorem runSrc_idPorts_head (p : ℕ × Bool) (R : List (ℕ × Bool)) (o : ℕ) {k : ℕ}
    (hk : k < (portWordAt (Cat.plusProgram ws) p).length) :
    (runSrc (Cat.plusProgram ws) (Cat.idPorts ws (p :: R)) o)[k]? = some ((o, k), false) := by
  cases R with
  | nil => simp [PlusCatalogue.idPorts, runSrc, lettersAt, hk]
  | cons q R =>
      show (runSrc _ (.tensor (.identity p) (Cat.idPorts ws (q :: R))) o)[k]? = _
      simp only [runSrc]
      rw [List.getElem?_append_left (by simp [lettersAt, hk])]
      simp [lettersAt, hk]

theorem runTgt_idPorts_head (p : ℕ × Bool) (R : List (ℕ × Bool)) (o : ℕ) {k : ℕ}
    (hk : k < (portWordAt (Cat.plusProgram ws) p).length) :
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws (p :: R)) o)[k]? = some ((o, k), false) := by
  rw [← PlusCatalogue.runSrc_idPorts Cat ws (Cat.plusProgram ws)]
  exact runSrc_idPorts_head Cat ws p R o hk

theorem occFree_crossLeftRev (s c : Bool) (ps : List (ℕ × Bool)) : OccFree (Cat.crossLeftRev ws s c ps) = true :=
  occFree_of_cexprNoVars _ (cexprNoVars_crossLeftRev Cat ws s c ps)

theorem occFree_idPorts (ps : List (ℕ × Bool)) : OccFree (Cat.idPorts ws ps) = true :=
  occFree_of_cexprNoVars _ (cexprNoVars_idPorts Cat ws ps)

/-- **The crossing of a colour letter with one port passes the letters of the port**: the letter `k + 1` of the
target of the table crossing the port `p` from its right continues the letter `k` of its source. -/
theorem plusPasses_crossLeft1 (s c : Bool) (p : ℕ × Bool) (hp : p.1 < Cat.n1 ws) {k : ℕ}
    (hk : k < (portWordAt (Cat.plusProgram ws) p).length) :
    (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false)).length =
        (portWordAt (Cat.plusProgram ws) p).length + 1 ∧
      (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c false, false)).length =
        (portWordAt (Cat.plusProgram ws) p).length + 1 ∧
      tableCont (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false)
        (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false)).length (k + 1) = k ∧
      plusPasses (Cat.plusProgram ws) Cat.crossLabel (Cat.catAddr ws p.1 p.2 s c true, false)
        (Cat.catAddr ws p.1 p.2 s c false, false) (k + 1) := by
  have hpw : (Cat.plusProgram ws).word (Cat.portNode ws p.1 p.2) = portWordAt (Cat.plusProgram ws) p :=
    PlusCatalogue.word_portNode Cat ws p.1 hp p.2
  have h1 : (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false)).length =
      (portWordAt (Cat.plusProgram ws) p).length + 1 := by
    simp [portWordAt, Cat.word_catAddr ws p.1 hp, hpw]
  have h2 : (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c false, false)).length =
      (portWordAt (Cat.plusProgram ws) p).length + 1 := by
    simp [portWordAt, Cat.word_catAddr ws p.1 hp, hpw]
  have h3 : tableCont (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false)
      (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false)).length (k + 1) = k := by
    rw [h1]
    unfold tableCont
    simp only [Bool.false_eq_true, ↓reduceIte, PlusCatalogue.node_catAddr ws p.1 hp,
      Cat.word_leafAddr ws _ (Cat.colourLetter_mem s c), List.length_singleton]
    rw [show k + 1 + ((portWordAt (Cat.plusProgram ws) p).length + 1) - 1 =
      k + ((portWordAt (Cat.plusProgram ws) p).length + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, h2, h3, by unfold plusPasses; exact ⟨by omega, by rw [h3]; omega⟩⟩

/-- **The chain through the crossing of the colour wire with a string from its right** (the ports given in reverse
order, the port `p` last): from the letter `k + 1` of its target back to the letter `k` of its source, along the bands
of the identities of `p` and the passage of the table crossing `p`, with move `1`. -/
theorem crossLeftRev_chain (hactOne : ∀ t, act t 1 = 1) (s : Bool) (p : ℕ × Bool) (hp : p.1 < Cat.n1 ws)
    (y : List (Fin d)) {k : ℕ} (hk : k < (portWordAt (Cat.plusProgram ws) p).length) :
    ∀ (Lp : List (ℕ × Bool)) {ρ : H} {c : CExpr P.R.signature} {o i vb : ℕ} {ρd : H},
      PosAtL outP ρ c (Cat.crossLeftRev ws s false (Lp ++ [p])) o i vb ρd →
      ∃ (x x' : ℕ × ℕ) (sC : List (FlowStep × Bool)),
        (runTgt (Cat.plusProgram ws) (Cat.crossLeftRev ws s false (Lp ++ [p])) o)[k + 1]? = some (x, false) ∧
        (runSrc (Cat.plusProgram ws) (Cat.crossLeftRev ws s false (Lp ++ [p])) o)[k]? = some (x', false) ∧
        LetterChainOK (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) c x sC x' ∧
        chainTransport T code act inProgram outP X (Cat.plusProgram ws) ρ c y sC = 1
  | [], ρ, c, o, i, vb, ρd, hpos => by
      obtain ⟨hS, hT, hC, hP⟩ := plusPasses_crossLeft1 Cat ws s false p hp hk
      have hcol := colourPort_length (Cat := Cat) (ws := ws) (Cat.colourLetter_mem s false)
      simp only [List.nil_append, PlusCatalogue.crossLeftRev, List.reverse_nil] at hpos ⊢
      have hX : PosAtL outP ρ c (Cat.crossLeft1 ws s false p) (o + 1) _ _ _ := hpos.compL.tens_r
      obtain ⟨cc, ct⟩ := tableCrossBack T code act inProgram outP X (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) hX y
        (j := k + 1) (by rw [hT]; omega) hP
      rw [hC] at cc
      have hB := compBandBack T code act inProgram outP X (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) hpos y
        (p := k + 1) (x := (o + 1, (portWordAt (Cat.plusProgram ws)
          (Cat.catAddr ws p.1 p.2 s false true, false)).length + (k + 1))) (x' := (o + 3, k)) (a := false)
        (a' := false) (by
          simp only [runTgt, PlusCatalogue.idPorts, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, lettersAt,
            leafCount, portWordAt_emptyLeaf Cat ws, List.length_nil, List.range_zero, List.map_nil, List.nil_append]
          simp [hT, List.getElem?_range, show k + 1 < (portWordAt (Cat.plusProgram ws) p).length + 1 by omega])
        (by
          simp only [runSrc, leafCount, PlusCatalogue.idPorts, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram]
          rw [List.getElem?_append_right (by simp [lettersAt, hcol])]
          simp [lettersAt, hcol, hk])
        (movesPerm_srcMoves_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _ rfl _ _ y _)
      refine ⟨(o + 3, k), (o + 1, k), [(.band i (k + 1), false), (.cross (o + 1) (k + 1), false)], ?_, ?_,
        letterChainOK_append _ _ [_] [_] _ _ _ hB.1 cc, ?_⟩
      · simp only [runTgt, leafCount, PlusCatalogue.idPorts, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram]
        rw [List.getElem?_append_right (by simp [lettersAt, hcol])]
        simp [lettersAt, hcol, hk]
      · simp only [runSrc, leafCount, PlusCatalogue.idPorts, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram,
          lettersAt, portWordAt_emptyLeaf Cat ws, List.length_nil, List.range_zero, List.map_nil, List.nil_append]
        simp [hS, show k < (portWordAt (Cat.plusProgram ws) p).length + 1 by omega]
      · rw [show [(FlowStep.band i (k + 1), false), (FlowStep.cross (o + 1) (k + 1), false)] =
          [(FlowStep.band i (k + 1), false)] ++ [(FlowStep.cross (o + 1) (k + 1), false)] from rfl,
          chainTransport_append, hB.2, ct, one_mul]
  | q :: Lp, ρ, c, o, i, vb, ρd, hpos => by
      simp only [List.cons_append, PlusCatalogue.crossLeftRev] at hpos ⊢
      have hrev : (Lp ++ [p]).reverse = p :: Lp.reverse := by simp
      obtain ⟨x, x', sC, hx, hx', hch, htr⟩ := crossLeftRev_chain hactOne s p hp y hk Lp hpos.compR.tens_l
      have hxl : k + 1 < (runTgt (Cat.plusProgram ws) (Cat.crossLeftRev ws s false (Lp ++ [p]))
          (o + leafCount (CExpr.tensor (Cat.idPorts ws (Lp ++ [p]).reverse) (Cat.crossLeft1 ws s false q)))).length :=
        (List.getElem?_eq_some_iff.mp hx).1
      have hxl' : k < (runSrc (Cat.plusProgram ws) (Cat.crossLeftRev ws s false (Lp ++ [p]))
          (o + leafCount (CExpr.tensor (Cat.idPorts ws (Lp ++ [p]).reverse) (Cat.crossLeft1 ws s false q)))).length :=
        (List.getElem?_eq_some_iff.mp hx').1
      have hB := compBandBack T code act inProgram outP X (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) hpos y
        (p := k) (x := (o, k)) (x' := x') (a := false) (a' := false)
        (by
          simp only [runTgt]
          rw [hrev, List.getElem?_append_left (by
            have := runTgt_idPorts_head Cat ws p Lp.reverse o hk
            exact (List.getElem?_eq_some_iff.mp this).1)]
          exact runTgt_idPorts_head Cat ws p Lp.reverse o hk)
        (by simp only [runSrc]; rw [List.getElem?_append_left hxl']; exact hx')
        (movesPerm_srcMoves_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _
          (by simp [OccFree, occFree_crossLeftRev]) _ _ y _)
      refine ⟨x, (o, k), sC ++ [(.band i k, false)], ?_, ?_,
        letterChainOK_append _ _ _ _ _ _ _ hch hB.1, ?_⟩
      · simp only [runTgt]; rw [List.getElem?_append_left hxl]; exact hx
      · simp only [runSrc]
        rw [hrev, List.getElem?_append_left (by
          have := runSrc_idPorts_head Cat ws p Lp.reverse o hk
          exact (List.getElem?_eq_some_iff.mp this).1)]
        exact runSrc_idPorts_head Cat ws p Lp.reverse o hk
      · rw [chainTransport_append, hB.2, htr, one_mul]

end Rail

/-! ## The root of a detached node -/

section Root

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature)

/-- **The expansion of a detached node of `D⁺` after its inclusion**, with the tree `tm` between the identities of the
two colour wires, the crossing of the colour wire with the string `Ys` of the ports of its target, and the equality
tensor `two` of two legs beside the identity of `Ys`. -/
def detachedPlusE (s : Bool) (incl one tm two : CExpr P.R.signature) (Ys : List (ℕ × Bool)) : CExpr P.R.signature :=
  .comp incl
    (.comp (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor (.comp one tm) (.identity (Cat.colourPort ws s false))))
      (.comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false Ys))
        (.tensor two (Cat.idPorts ws Ys))))

/-- **The crossing node at the root of the tree of a detached node sits after the inclusion, the identity of the dual
colour wire and the unit of the equality tensor.** -/
theorem detachedPlusE_root_pos (s : Bool) (incl one two cj : CExpr P.R.signature) (Yr Yd : ℕ × Bool)
    (Ys : List (ℕ × Bool)) (ρ : H) :
    ∃ (ic vbc : ℕ) (ρc : H), PosAtL outP ρ (detachedPlusE Cat ws s incl one (Cat.crossNodeC ws s Yr Yd cj) two Ys)
      (Cat.crossNodeC ws s Yr Yd cj) (leafCount incl + 1 + leafCount one) ic vbc ρc := by
  have h := (((((PosAtL.refl (outP := outP) (ρ := ρ)
    (c := detachedPlusE Cat ws s incl one (Cat.crossNodeC ws s Yr Yd cj) two Ys)).compR).compL).tens_r).tens_l).compR
  exact ⟨_, _, _, h.congr_o (by simp [leafCount] <;> omega)⟩

/-- **The chain from the target of a detached node to the crossing node at the root of its tree** (Lemma
14.47): when the tree is the crossing node on the port `Y` (the first port of the string `Ys` of the target)
and the equality tensor of two legs reads two letters and writes none, the letter `k` of the target of the node,
for `k` within `Y`, is joined to the letter `k` of the identity of `Y` beside the subtree of the crossing node by a
chain of move `1`. -/
theorem detachedRoot_chain (hactOne : ∀ t, act t 1 = 1) (s : Bool) (incl one two cj : CExpr P.R.signature)
    (Yr Yd : ℕ × Bool) (Ys : List (ℕ × Bool)) (hY : Yr.1 < Cat.n1 ws)
    (htwoS : inLen (Cat.plusProgram ws) two = 2) (htwoT : ∀ o, runTgt (Cat.plusProgram ws) two o = [])
    {ρ : H} {c : CExpr P.R.signature} {oE iE vbE : ℕ} {ρE : H}
    (hE : PosAtL outP ρ c (detachedPlusE Cat ws s incl one (Cat.crossNodeC ws s Yr Yd cj) two (Yr :: Ys))
      oE iE vbE ρE)
    (y : List (Fin d)) {k : ℕ} (hk : k < (portWordAt (Cat.plusProgram ws) Yr).length) :
    ∃ (b : ℕ × ℕ) (sT : List (FlowStep × Bool)),
      holeBnd (Cat.plusProgram ws) (detachedPlusE Cat ws s incl one (Cat.crossNodeC ws s Yr Yd cj) two (Yr :: Ys))
        oE false k = some b ∧
      LetterChainOK (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) c b sT
        (oE + (leafCount incl + 1 + leafCount one) + 15, k) ∧
      chainTransport T code act inProgram outP X (Cat.plusProgram ws) ρ c y sT = 1 := by
  have hcol := colourPort_length (Cat := Cat) (ws := ws) (Cat.colourLetter_mem s true)
  unfold detachedPlusE at hE ⊢
  set tm := Cat.crossNodeC ws s Yr Yd cj with htm
  set A : CExpr P.R.signature := .tensor (.identity (Cat.colourPort ws s true))
    (.tensor (.comp one tm) (.identity (Cat.colourPort ws s false))) with hA
  set CL := Cat.crossLeft ws s false (Yr :: Ys) with hCL
  set B : CExpr P.R.signature := .tensor (.identity (Cat.colourPort ws s true)) CL with hB
  set C : CExpr P.R.signature := .tensor two (Cat.idPorts ws (Yr :: Ys)) with hC
  have hR1 := hE.compR
  have hR2 := hR1.compR
  have hCLp := hR2.compL.tens_r
  have hCLe : CL = Cat.crossLeftRev ws s false (Ys.reverse ++ [Yr]) := by
    rw [hCL, PlusCatalogue.crossLeft, List.reverse_cons]
  rw [hCLe] at hCLp
  obtain ⟨x, x', sC, hx, hx', hch, htr⟩ := crossLeftRev_chain Cat ws T code act inProgram outP X hactOne s Yr hY y hk
    Ys.reverse hCLp
  rw [← hCLe] at hx hx'
  -- the band from the target of the node into the crossing of the colour wire
  have hb2 := compBandBack T code act inProgram outP X (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) hR2 y
    (p := k + 2) (x := x)
    (x' := (oE + leafCount incl + leafCount A + leafCount B + leafCount two, k)) (a := false) (a' := false)
    (by
      simp only [hB, runTgt]
      rw [List.getElem?_append_right (by simp [lettersAt, hcol])]
      simpa [lettersAt, hcol] using hx)
    (by
      simp only [hC, runSrc]
      rw [List.getElem?_append_right (by rw [length_runSrc, htwoS]; omega), length_runSrc, htwoS,
        show k + 2 - 2 = k by omega]
      exact runSrc_idPorts_head Cat ws Yr Ys _ hk)
    (by
      simp only [hC, srcMoves, htwoS, show ¬ (k + 2 < 2) by omega, ↓reduceIte]
      exact movesPerm_srcMoves_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _
        (occFree_idPorts Cat ws _) _ _ y _)
  -- the band from the crossing of the colour wire up to the target of the tree
  have hb1 := compBandBack T code act inProgram outP X (Cat.plusProgram ws) (plusPasses (Cat.plusProgram ws)) hR1 y
    (p := k + 1) (x := (oE + (leafCount incl + 1 + leafCount one) + 15, k)) (x' := x') (a := false) (a' := false)
    (by
      have hct := runTgt_crossNodeC (ws := Cat.plusProgram ws) (ws₀ := ws) Cat s Yr Yd cj
        (oE + leafCount incl + leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)) +
          leafCount one) k hk
      simp only [hA, runTgt]
      rw [List.getElem?_append_right (by simp [lettersAt, hcol]),
        List.getElem?_append_left (by
          simp only [lettersAt, hcol, List.length_map, List.length_range, show k + 1 - 1 = k by omega]
          exact (List.getElem?_eq_some_iff.mp hct).1)]
      simp only [lettersAt, hcol, List.length_map, List.length_range, show k + 1 - 1 = k by omega]
      rw [hct]
      simp only [leafCount, Option.some.injEq, Prod.mk.injEq, and_true]
      omega)
    (by
      simp only [hB, runSrc]
      rw [List.getElem?_append_right (by simp [lettersAt, hcol])]
      simpa [lettersAt, hcol, leafCount] using hx')
    (by
      simp only [srcMoves]
      exact movesPerm_srcMoves_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _
        (by simp [hB, OccFree, hCL, PlusCatalogue.crossLeft, occFree_crossLeftRev]) _ _ y _)
  refine ⟨(oE + leafCount incl + leafCount A + leafCount B + leafCount two, k),
    [(.band (iE + 1 + nComp incl + 1 + nComp A) (k + 2), false)] ++ sC ++
      [(.band (iE + 1 + nComp incl) (k + 1), false)], ?_, ?_, ?_⟩
  · simp only [holeBnd, runTgt, hC]
    rw [htwoT, List.nil_append, runTgt_idPorts_head Cat ws Yr Ys _ hk]
    rfl
  · exact letterChainOK_append _ _ _ _ _ _ _ (letterChainOK_append _ _ _ _ _ _ _ hb2.1 hch) hb1.1
  · rw [chainTransport_append, chainTransport_append, hb2.2, htr, hb1.2, one_mul, one_mul]

/-- **The equality tensor of two legs of a detached node reads two letters and writes none**, when each of its legs
reads one letter. -/
theorem occAt_eqTwo_lens (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ)
    (k : Option (Fin P.R.signature.coupons)) (a b : Letter) {two : CExpr P.R.signature}
    (htwo : Cat.occAt ws leg i j k [a, b] [] = some two)
    (hleg : ∀ o, inLen (Cat.plusProgram ws) (leg i j o a) = 1 ∧ inLen (Cat.plusProgram ws) (leg i j o b) = 1) :
    inLen (Cat.plusProgram ws) two = 2 ∧ ∀ o, runTgt (Cat.plusProgram ws) two o = [] := by
  unfold PlusCatalogue.occAt at htwo
  obtain ⟨kk, -, rfl⟩ := Option.map_eq_some_iff.mp htwo
  refine ⟨?_, fun o => ?_⟩
  · simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, inLen, (hleg 0).1, (hleg 1).2, portWordAt,
      Cat.word_emptyAddr ws]
  · simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws]

end Root

/-! ## The root of an island core -/

section Island

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The target letter `k` of the island core of a detached node whose enlarged recursion is a strip at its root is
the letter `k` of the identity of `Y` of the strip**, when the empty word is empty in the evaluation program. -/
theorem islandRoot_tgt {ws' : WordProgram} (hemp : portWordAt ws' (Cat.emptyAddr ws, false) = [])
    (I : IslandPorts P.R.signature) (rd : CExpr P.R.signature) (pN : ℕ × Bool) (Yw : Word) (ec : CExpr P.R.signature)
    (oE' k : ℕ) (hk : k < (portWordAt ws' (I.wp 0)).length) :
    holeBnd ws' (.tensor (.identity (Cat.emptyAddr ws, false)) (.comp rd (.comp (.table I.labCl pN I.root)
        (.comp (.table I.labCu I.root I.leg) (stripNodeC I Yw 0 ec))))) oE' false k =
      some (oE' + (1 + leafCount rd + 1 + 1) + 1, k) := by
  simp only [holeBnd, runTgt, lettersAt, hemp, List.length_nil, List.range_zero, List.map_nil, List.nil_append]
  rw [runTgt_stripNodeC (ws' := ws') I Yw 0 ec _ k hk]
  simp only [leafCount, Option.map_some]
  congr 2
  omega

/-- **The strip at the root of an island core sits after the identity of the empty word, the legs of the bank wire,
the closure and the unit of the enlarged COPY.** -/
theorem islandRoot_pos {H : Type} [Group H] (outP : CExpr P.R.signature → H) (ρ : H)
    (I : IslandPorts P.R.signature) (rd : CExpr P.R.signature) (pN : ℕ × Bool) (Yw : Word) (ec : CExpr P.R.signature) :
    ∃ (is vbs : ℕ) (ρs : H), PosAtL outP ρ (.tensor (.identity (Cat.emptyAddr ws, false)) (.comp rd
        (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) (stripNodeC I Yw 0 ec)))))
      (stripNodeC I Yw 0 ec) (1 + leafCount rd + 1 + 1) is vbs ρs := by
  have h := ((((PosAtL.refl (outP := outP) (ρ := ρ) (c := (.tensor (.identity (Cat.emptyAddr ws, false)) (.comp rd
        (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) (stripNodeC I Yw 0 ec))))
        : CExpr P.R.signature))).tens_r).compR).compR).compR
  exact ⟨_, _, _, h.congr_o (by simp [leafCount] <;> omega)⟩

/-- The empty word is empty in a program extending the program of `D⁺`. -/
theorem portWordAt_emptyAddr_ext (m : WordProgram) :
    portWordAt (Cat.plusProgram ws ++ m) (Cat.emptyAddr ws, false) = [] := by
  have hlt : Cat.emptyAddr ws < (Cat.plusProgram ws).length := by
    have h1 := Cat.le_length_plusProgram ws
    have h2 := Cat.n0_lt_n1' ws
    unfold PlusCatalogue.emptyAddr
    omega
  simp [portWordAt, word_prefix _ _ _ hlt, Cat.word_emptyAddr ws]

end Island

end SymPlGH.Paper.Section14Record
