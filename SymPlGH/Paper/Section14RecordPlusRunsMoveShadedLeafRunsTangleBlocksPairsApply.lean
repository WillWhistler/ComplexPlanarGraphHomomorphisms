module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksPairsTree
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCoarse

/-!
# Occurrences at paired places of the box of a closed tree are chained (Lemma 14.40, (R3); Lemma 14.22)

In a box whose joins carry the occurrences on the letters outside the runs with ends and whose target is read by runs
of leaves, two occurrences standing letter by letter at places of the target paired by the box are chained
(`pair_box_blocks`). The box of a closed tree applied to the base vector of its wire is the base vector, with no
occurrence, and the expansion of the detached tree (`boxApply_eq`); in it, and in the expansion of a detached tree
itself, two occurrences of a node standing with their first letters at places of the target paired by the map of the
tree are chained (`pair_detachedAt_in`), when the readouts of the tree have the shape `cat (cat X^∨ Z) X` or
`cat (cat X Z) X^∨`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Two occurrences at paired places of the target of a box are chained** (see the head of the file). -/
theorem pair_box_blocks {ws : WordProgram} {e : CExpr P.R.signature} {W : List (ℕ × Bool)} {π : TPt → TPt} {Q : ℕ}
    (hQ : 0 < Cat.qLen ws Q) (hT : Tangle (Cat.plusProgram ws) e 0 π) (hG : GoodOn Cat ws e 0 Q (NoEnd Cat ws e 0))
    (hR : TgtRunsAt Cat ws e W) {TB TB' : OccBlock} (hB : OccAtO Cat ws e 0 Q TB) (hB' : OccAtO Cat ws e 0 Q TB')
    {j j' : ℕ} (hj : j < (runTgt (Cat.plusProgram ws) e 0).length) (hπ : π (.t j) = .t j')
    (hx : (tgtL (Cat.plusProgram ws) e 0)[j]? = some (blockLetter (Cat.plusProgram ws) Q TB 0))
    (hx' : (tgtL (Cat.plusProgram ws) e 0)[j']? = some (blockLetter (Cat.plusProgram ws) Q TB' 0)) :
    ChainLinked (Cat.plusProgram ws) e Q TB TB' := by
  obtain ⟨B'', hB'', hx'', hc⟩ := pair_of_tangleS hT hG hj hπ hB hQ hx
  have e' : B'' = TB' := tgt_block_unique hR hQ hB'' hB' hx'' hx'
  subst e'
  exact hc.chainLinked

/-- **The target of the box applied to the base vector is read by the identities on the ports of the items.** -/
theorem tgtRunsAt_detShapeE_comp {ws : WordProgram} {base incl one tm two cl : CExpr P.R.signature}
    {Y : List (ℕ × Bool)} {cT cF : ℕ × Bool} (htwo : ∀ o', (tgtL (Cat.plusProgram ws) two o').length = 0) :
    TgtRunsAt Cat ws (.comp base (detShapeE incl one tm two cl (Cat.idPorts ws Y) cT cF)) Y := by
  unfold detShapeE
  set o4 := 0 + leafCount base + leafCount incl + leafCount (CExpr.tensor (.identity cT) (.tensor (.comp one tm)
    (.identity cF))) + leafCount (CExpr.tensor (.identity cT) cl) + leafCount two
  refine ⟨idRuns Y o4, ?_, idRuns_ports Y o4, fun R hR => ?_⟩
  · have e2 : tgtL (Cat.plusProgram ws) two (0 + leafCount base + leafCount incl + leafCount (CExpr.tensor
        (.identity cT) (.tensor (.comp one tm) (.identity cF))) + leafCount (CExpr.tensor (.identity cT) cl)) = [] :=
      List.length_eq_zero_iff.mp (htwo _)
    simp only [tgtL_comp, tgtL_tensor, e2, List.nil_append]
    rw [tgtL_idPorts_runs]
  · exact RunLeaf.comp_right (RunLeaf.comp_right (RunLeaf.comp_right (RunLeaf.comp_right
      (RunLeaf.tensor_right (runLeaf_idRuns Cat ws Y o4 hR)))))

/-- **The target of the expansion of a detached tree is read by the identities on the ports of its items.** -/
theorem tgtRunsAt_detShapeE {ws : WordProgram} {incl one tm two cl : CExpr P.R.signature}
    {Y : List (ℕ × Bool)} {cT cF : ℕ × Bool} (htwo : ∀ o', (tgtL (Cat.plusProgram ws) two o').length = 0) :
    TgtRunsAt Cat ws (detShapeE incl one tm two cl (Cat.idPorts ws Y) cT cF) Y := by
  unfold detShapeE
  set o4 := 0 + leafCount incl + leafCount (CExpr.tensor (.identity cT) (.tensor (.comp one tm)
    (.identity cF))) + leafCount (CExpr.tensor (.identity cT) cl) + leafCount two
  refine ⟨idRuns Y o4, ?_, idRuns_ports Y o4, fun R hR => ?_⟩
  · have e2 : tgtL (Cat.plusProgram ws) two (0 + leafCount incl + leafCount (CExpr.tensor
        (.identity cT) (.tensor (.comp one tm) (.identity cF))) + leafCount (CExpr.tensor (.identity cT) cl)) = [] :=
      List.length_eq_zero_iff.mp (htwo _)
    simp only [tgtL_comp, tgtL_tensor, e2, List.nil_append]
    rw [tgtL_idPorts_runs]
  · exact RunLeaf.comp_right (RunLeaf.comp_right (RunLeaf.comp_right
      (RunLeaf.tensor_right (runLeaf_idRuns Cat ws Y o4 hR))))

variable {R : Record}

/-- **The box of a closed tree applied to the base vector** is the composite of the base vector, with no occurrence of
a node of the flattened prefix, and the expansion of the detached tree. -/
theorem boxApply_eq (hT : R.WellTyped K) {n tag pw N c : ℕ} {t : RTree} {m0 : Letter}
    (h0 : R.exprs[n]? = some (.fixed tag [] [pw])) (h1 : R.exprs[n + 1]? = some (.detached t N))
    (h2 : R.exprs[n + 2]? = some (.scalar c (n + 1))) (h3 : R.exprs[n + 3]? = some (.apply (n + 2) n))
    (hpw : R.program.word pw = [m0])
    (hx0 : ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R n = some x)
    (hx1 : ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R (n + 1) = some x) {x : CExpr P.R.signature}
    (hx : Record.plusAt Cat (Cat.legTag R.program) K R (n + 3) = some x) :
    ∃ base X, x = .comp base X ∧ Record.plusAt Cat (Cat.legTag R.program) K R (n + 1) = some X ∧
      (K.detached t R.program N).src = [m0] ∧
      ∀ Q, Q < Cat.n0 R.program → ∀ o' B, ¬ OccAtO Cat R.program base o' Q B := by
  obtain ⟨hn3, he3⟩ := exprs_get_of_getElem? h3
  obtain ⟨hn1, he1⟩ := exprs_get_of_getElem? h1
  obtain ⟨hn0, he0⟩ := exprs_get_of_getElem? h0
  have hl0 : R.exprLegs K n = some ([], [Item.node pw false]) := by
    rw [exprLegs_eq K R n hn0, he0]; rfl
  obtain ⟨src1, tgt1, hlg1, -, -, -⟩ := hT (n + 1) hn1
  have hlg1' := hlg1
  rw [exprLegs_eq K R (n + 1) hn1, he1] at hlg1'
  simp only [ENode.legs, Option.map_eq_some_iff, Prod.mk.injEq] at hlg1'
  obtain ⟨l, hl, hsrc1, htgt1⟩ := hlg1'
  have hl1 : R.exprLegs K (n + 1) = some ((K.detached t R.program N).src.map Item.wire, dualItems l) := by
    rw [hlg1, hsrc1, htgt1]
  obtain ⟨hl2, hp2⟩ := plusAt_scalar_sl Cat K h2 (by omega)
  rw [hl1] at hl2
  obtain ⟨src3, tgt3, hlg3, -⟩ := hT (n + 3) hn3
  have hlg3' := hlg3
  rw [exprLegs_eq K R (n + 3) hn3, he3] at hlg3'
  simp only [ENode.legs, show n < n + 3 by omega, show n + 2 < n + 3 by omega, ↓reduceIte, hl0, hl2,
    Option.bind_some] at hlg3'
  have hsrc : (K.detached t R.program N).src = [m0] := by
    split at hlg3'
    · next hc =>
      have : itemsWord R.program ((K.detached t R.program N).src.map Item.wire) =
          (K.detached t R.program N).src := by
        generalize (K.detached t R.program N).src = L
        induction L with
        | nil => rfl
        | cons a L ih => simp only [List.map_cons, itemsWord, List.flatMap_cons, Item.word] at ih ⊢; rw [ih]; rfl
      rw [this] at hc
      rw [← hc]; simp [itemsWord, Item.word, hpw]
    · cases hlg3'
  obtain ⟨x0, hx0⟩ := hx0
  obtain ⟨x1, hx1⟩ := hx1
  obtain ⟨k, hk, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) h0 hx0
  rw [← hp2] at hx1
  obtain ⟨-, hp3⟩ := plusAt_apply_sl Cat K hT h3 (by omega) (by omega) hx0 hx1 hl0 hl2
  rw [hp2] at hx1
  rw [hp3] at hx
  cases hx
  exact ⟨_, x1, rfl, hx1, hsrc, fun Q hQ o' =>
    wrapOcc_dead hQ n 0 k _ _ (boxApply_flatW_listed _) (boxApply_flatW_listed _) o'⟩

/-- The composite of the base vector and the expansion of a detached tree meet with no occurrence at their interface. -/
theorem iface_boxApply {ws : WordProgram} {base incl one tm two cl idY : CExpr P.R.signature} {cT cF : ℕ × Bool}
    {Q : ℕ} {S : ℕ × ℕ → Prop} (hbase : ∀ o' B, ¬ OccAtO Cat ws base o' Q B)
    (hincl : ∀ o' B, ¬ OccAtO Cat ws incl o' Q B) :
    IfaceS Cat ws (.comp base (detShapeE incl one tm two cl idY cT cF)) 0 Q S (tgtL (Cat.plusProgram ws) base 0)
      (srcLs (Cat.plusProgram ws) (detShapeE incl one tm two cl idY cT cF) (0 + leafCount base)) := by
  refine IfaceS.of_ifaceOn (ifaceOn_dead
    (fun z hz => blockless_dead_left (hbase 0) (tgtL_lt Cat ws base hz)) (fun y hy B p hB _ hBy => ?_))
  have hyl : y.1 < 0 + leafCount base + leafCount incl := by
    exact (srcLs_lt Cat ws _ (by simpa [detShapeE, srcLs, runSrc] using hy)).2
  have hleaf : B.leaf = y.1 := by rw [← hBy]; rfl
  rcases hB.of_comp with h | h
  · exact hbase 0 B h
  · rcases h.of_comp with h | h
    · exact hincl _ B h
    · have := (occ_leaf_range h).1; omega

variable {q : ℕ} (hFC : Cat.FlatCat) (hBk : Backward R.program) (hq : q < R.program.length)
  (hQl : 0 < Cat.qLen R.program (Cat.flatAddr R.program q))
include hFC hBk hq hQl

/-- **Two occurrences at paired places of an expression around the expansion of a detached tree are chained**: the
expansion `X` of the detached tree at the offset `o` of `e`, with its target, its runs and its ends. -/
theorem pair_detachedAt_in {j w : ℕ} {t : RTree} {m0 : Letter} (he : R.exprs[j]? = some (.detached t w))
    {X : CExpr P.R.signature} (hX : Record.plusAt Cat (Cat.legTag R.program) K R j = some X)
    (hsrc : (K.detached t R.program w).src = [m0]) (hcol : ∀ c, Cat.colourLetter (Cat.side m0) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side m0) t)
    (hports : ∀ l, t.items = some l → ∀ q ∈ Cat.ports R.program (dualItems l), q.1 < Cat.n1 R.program)
    (hlenY : ∀ l, t.items = some l →
      mapTreeLen Cat R.program t = Cat.pLen R.program (Cat.ports R.program (dualItems l)))
    (hsh : TreeCatShape R.program t) {e : CExpr P.R.signature}
    (heq : (∃ base, e = .comp base X ∧ ∀ o' B, ¬ OccAtO Cat R.program base o' (Cat.flatAddr R.program q) B) ∨ e = X)
    {π : TPt → TPt}
    (hT : Tangle (Cat.plusProgram R.program) e 0 π)
    (hlen : (runTgt (Cat.plusProgram R.program) e 0).length = mapTreeLen Cat R.program t)
    (hpart : ∀ k, k < mapTreeLen Cat R.program t → (match mapTreePart Cat R.program t k with
      | some k' => π (.t k) = .t k'
      | none => ∃ x, π (.t k) = .e x))
    {TB TB' : OccBlock} (hB : OccAtO Cat R.program e 0 (Cat.flatAddr R.program q) TB)
    (hB' : OccAtO Cat R.program e 0 (Cat.flatAddr R.program q) TB') {k k' : ℕ} (hk : k < mapTreeLen Cat R.program t)
    (hp : mapTreePart Cat R.program t k = some k')
    (hx : (tgtL (Cat.plusProgram R.program) e 0)[k]? =
      some (blockLetter (Cat.plusProgram R.program) (Cat.flatAddr R.program q) TB 0))
    (hx' : (tgtL (Cat.plusProgram R.program) e 0)[k']? =
      some (blockLetter (Cat.plusProgram R.program) (Cat.flatAddr R.program q) TB' 0)) :
    ChainX Cat R.program e 0 (Cat.flatAddr R.program q) TB TB' := by
  obtain ⟨m, kI, kO, kW, l, tm, hm, hkI, hkO, htm, hkW, hl, rfl⟩ := plusAt_detached_eq (Cat := Cat) he hX
  rw [hsrc] at hm
  cases hm
  set ws := R.program
  set s := Cat.side m0
  have hQ : Cat.flatAddr ws q < Cat.n0 ws := Cat.flatAddr_lt ws q hq
  have hc2 : ∀ a ∈ [Cat.colourLetter s true, Cat.colourLetter s false], a ∈ Cat.letters := by
    simp [hcol true, hcol false]
  have hc1 : ∀ a ∈ [Cat.colourLetter s false], a ∈ Cat.letters := by simp [hcol false]
  have hnil : ∀ a ∈ ([] : Word), a ∈ Cat.letters := by simp
  have htm' : Cat.treeMap ws (Cat.legTag ws) j s t 2 = some (tm.1, tm.2) := htm
  set Y := Cat.ports ws (dualItems l)
  set mm := mapTreeLen Cat ws t
  have hmY : Cat.pLen ws Y = mm := (hlenY l hl).symm
  have hm' : portsLenT (Cat.plusProgram ws) Y = mm := by rw [← hmY]; rfl
  have hincl : ∀ o' B, ¬ OccAtO Cat ws (Cat.wrapOcc ws (Cat.legTag ws j 0) kI (Cat.wl m0)
      [Cat.colourLetter s true, Cat.colourLetter s false]) o' (Cat.flatAddr ws q) B :=
    fun o' => wrapOcc_dead hQ j 0 kI _ _ (Cat.wl_listed m0) hc2 o'
  have hone : ∀ o' B, ¬ OccAtO Cat ws (Cat.wrapOcc ws (Cat.legTag ws j 1) kO [] [Cat.colourLetter s false]) o'
      (Cat.flatAddr ws q) B := fun o' => wrapOcc_dead hQ j 1 kO _ _ hnil hc1 o'
  have htwo : ∀ o' B, ¬ OccAtO Cat ws (Cat.wrapOcc ws (Cat.legTag ws j tm.2) kW
      [Cat.colourLetter s true, Cat.colourLetter s false] []) o' (Cat.flatAddr ws q) B :=
    fun o' => wrapOcc_dead hQ j tm.2 kW _ _ hc2 hnil o'
  have honeS : ∀ o', srcLs (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws j 1) kO [] [Cat.colourLetter s false])
      o' = [] := fun o' => by
    have := (wrapOcc_lengths (Cat := Cat) (ws := ws) j 1 kO [] _ hnil hc1 o').1
    rw [← length_srcLs] at this; exact List.length_eq_zero_iff.mp this
  have htwoS : ∀ o', (srcLs (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws j tm.2) kW
      [Cat.colourLetter s true, Cat.colourLetter s false] []) o').length = 2 := fun o' => by
    have := (wrapOcc_lengths (Cat := Cat) (ws := ws) j tm.2 kW _ [] hc2 hnil o').1
    rw [← length_srcLs] at this; rw [this]; rfl
  have htwoT : ∀ o', (tgtL (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws j tm.2) kW
      [Cat.colourLetter s true, Cat.colourLetter s false] []) o').length = 0 := fun o' => by
    rw [length_tgtL]
    exact (wrapOcc_lengths (Cat := Cat) (ws := ws) j tm.2 kW _ [] hc2 hnil o').2
  have hspec := fun o' => mapSpec_treeMap j s hcol t 2 tm.1 tm.2 htm' hok o'
  have hPL := pairLift_mapTree hFC hBk hq hQl s t l hl hok hsh
  have hFm : Cat.pLen ws (mapTreePorts Cat ws s t) = mm := pLen_mapTreePorts s t hok
  set D := detShapeE (Cat.wrapOcc ws (Cat.legTag ws j 0) kI (Cat.wl m0)
      [Cat.colourLetter s true, Cat.colourLetter s false])
    (Cat.wrapOcc ws (Cat.legTag ws j 1) kO [] [Cat.colourLetter s false]) tm.1
    (Cat.wrapOcc ws (Cat.legTag ws j tm.2) kW [Cat.colourLetter s true, Cat.colourLetter s false] [])
    (Cat.crossLeft ws s false Y) (Cat.idPorts ws Y) (Cat.colourPort ws s true) (Cat.colourPort ws s false) with hD
  have hGD : ∀ (o : ℕ) (S : ℕ × ℕ → Prop), EndFree Cat ws D o S →
      (∀ k, k < mm → ¬ LiftCrossOK Cat ws (Cat.flatAddr ws q) (mapTreePorts Cat ws s t) Y k →
        ¬ S (detTA Cat ws (Cat.wrapOcc ws (Cat.legTag ws j 0) kI (Cat.wl m0)
          [Cat.colourLetter s true, Cat.colourLetter s false])
          (Cat.wrapOcc ws (Cat.legTag ws j 1) kO [] [Cat.colourLetter s false]) tm.1 s o k)) →
      GoodOn Cat ws D o (Cat.flatAddr ws q) S := fun o S hEF hEsc =>
    goodOn_detShapeE hFC hBk hq hcol hl (hports l hl) hincl hone htwo honeS htwoS htm' hok hsh
      (fun k hk => hEsc k (by rw [← hmY]; exact hk)) hEF
  have hR : TgtRunsAt Cat ws D Y := tgtRunsAt_detShapeE htwoT
  rcases heq with ⟨base, rfl, hbase⟩ | rfl
  · -- around the base vector
    refine pair_detShape_core (e := .comp base D) (o := 0 + leafCount base) hcol (hports l hl) hm' hmY hspec
      htwoS htwoT (fun a b h => LinkedAt.comp_right h)
      (fun x hx => by rw [endsAt_comp]; exact List.mem_append_right _ hx) rfl hQl hT hlen hpart
      (tgtRunsAt_detShapeE_comp htwoT)
      (fun S hEF hEsc => GoodOn.comp (GoodOn.of_goodE (goodE_dead (hbase 0))) (hGD _ S hEF.comp_right hEsc)
        (iface_boxApply hbase hincl))
      hPL hFm hB hB' hk hp hx hx'
  · -- the expansion itself
    exact pair_detShape_core (e := D) (o := 0) hcol (hports l hl) hm' hmY hspec htwoS htwoT
      (fun a b h => h) (fun x hx => hx) rfl hQl hT hlen hpart hR (fun S hEF hEsc => hGD 0 S hEF hEsc)
      hPL hFm hB hB' hk hp hx hx'

omit hFC hBk hq hQl in
/-- **The target of the box of a closed tree applied to the base vector is read by runs of leaves**, on the ports of
the duals of the items of the tree. -/
theorem tgtRunsAt_boxApply (hT : R.WellTyped K) {n tag pw N c : ℕ} {t : RTree} {m0 : Letter}
    (h0 : R.exprs[n]? = some (.fixed tag [] [pw])) (h1 : R.exprs[n + 1]? = some (.detached t N))
    (h2 : R.exprs[n + 2]? = some (.scalar c (n + 1))) (h3 : R.exprs[n + 3]? = some (.apply (n + 2) n))
    (hpw : R.program.word pw = [m0])
    (hx0 : ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R n = some x)
    (hx1 : ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R (n + 1) = some x)
    (hcol : ∀ c, Cat.colourLetter (Cat.side m0) c ∈ Cat.letters) {x : CExpr P.R.signature}
    (hx : Record.plusAt Cat (Cat.legTag R.program) K R (n + 3) = some x) :
    ∃ l, t.items = some l ∧ TgtRunsAt Cat R.program x (Cat.ports R.program (dualItems l)) := by
  obtain ⟨hn3, he3⟩ := exprs_get_of_getElem? h3
  obtain ⟨hn1, he1⟩ := exprs_get_of_getElem? h1
  obtain ⟨hn0, he0⟩ := exprs_get_of_getElem? h0
  have hl0 : R.exprLegs K n = some ([], [Item.node pw false]) := by
    rw [exprLegs_eq K R n hn0, he0]; rfl
  obtain ⟨src1, tgt1, hlg1, -, -, -⟩ := hT (n + 1) hn1
  have hlg1' := hlg1
  rw [exprLegs_eq K R (n + 1) hn1, he1] at hlg1'
  simp only [ENode.legs, Option.map_eq_some_iff, Prod.mk.injEq] at hlg1'
  obtain ⟨l, hl, hsrc1, htgt1⟩ := hlg1'
  have hl1 : R.exprLegs K (n + 1) = some ((K.detached t R.program N).src.map Item.wire, dualItems l) := by
    rw [hlg1, hsrc1, htgt1]
  obtain ⟨hl2, hp2⟩ := plusAt_scalar_sl Cat K h2 (by omega)
  rw [hl1] at hl2
  obtain ⟨src3, tgt3, hlg3, -⟩ := hT (n + 3) hn3
  have hlg3' := hlg3
  rw [exprLegs_eq K R (n + 3) hn3, he3] at hlg3'
  simp only [ENode.legs, show n < n + 3 by omega, show n + 2 < n + 3 by omega, ↓reduceIte, hl0, hl2,
    Option.bind_some] at hlg3'
  have hsrc : (K.detached t R.program N).src = [m0] := by
    split at hlg3'
    · next hc =>
      have : itemsWord R.program ((K.detached t R.program N).src.map Item.wire) =
          (K.detached t R.program N).src := by
        generalize (K.detached t R.program N).src = L
        induction L with
        | nil => rfl
        | cons a L ih => simp only [List.map_cons, itemsWord, List.flatMap_cons, Item.word] at ih ⊢; rw [ih]; rfl
      rw [this] at hc
      rw [← hc]; simp [itemsWord, Item.word, hpw]
    · cases hlg3'
  obtain ⟨x0, hx0⟩ := hx0
  obtain ⟨x1, hx1⟩ := hx1
  obtain ⟨k, hk, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) h0 hx0
  rw [← hp2] at hx1
  obtain ⟨-, hp3⟩ := plusAt_apply_sl Cat K hT h3 (by omega) (by omega) hx0 hx1 hl0 hl2
  rw [hp2] at hx1
  rw [hp3] at hx
  cases hx
  obtain ⟨m, kI, kO, kW, l', tm, hm, hkI, hkO, htm, hkW, hl', hX1⟩ := plusAt_detached_eq (Cat := Cat) h1 hx1
  rw [hsrc] at hm; cases hm
  refine ⟨l', hl', ?_⟩
  rw [hX1]
  have hc2 : ∀ a ∈ [Cat.colourLetter (Cat.side m0) true, Cat.colourLetter (Cat.side m0) false], a ∈ Cat.letters := by
    simp [hcol true, hcol false]
  exact tgtRunsAt_detShapeE_comp fun o' => by
    rw [length_tgtL]
    exact (wrapOcc_lengths (Cat := Cat) (ws := R.program) (n + 1) tm.2 kW _ [] hc2 (by simp) o').2

end SymPlGH.Paper.Section14Record
