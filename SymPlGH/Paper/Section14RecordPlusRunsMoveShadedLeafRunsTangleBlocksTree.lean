module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCross
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleCrossNode

/-!
# The crossings of a colour letter with a port carry the occurrences (Lemma 14.40, (R3); Lemma 14.22)

For a node `Q` of the flattened prefix, the crossing of a colour letter with a port from the right
(`PlusCatalogue.crossProgram`) carries the occurrences of `Q` along its joins (`goodE_crossP`); so does the crossing from the
left, the crossing of the dual port bent at its two ends (`PlusCatalogue.crossPinv`, `goodE_crossPinv`): the
occurrences of the port pass the cup, the crossing and the cap whole, port by port.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## The letters of the leaves -/

theorem tgtL_identity' (w : ℕ × Bool) (o : ℕ) :
    tgtL (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) w) o = lts o (Cat.plen ws w) := by
  simp [tgtL, runTgt, lettersAt_fst_lts, PlusCatalogue.plen]

theorem srcLs_identity' (w : ℕ × Bool) (o : ℕ) :
    srcLs (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) w) o = lts o (Cat.plen ws w) := by
  simp [srcLs, runSrc, lettersAt_fst_lts, PlusCatalogue.plen]

theorem tgtL_cup' (w : ℕ × Bool) (o : ℕ) :
    tgtL (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) w) o =
      lts o (Cat.plen ws w) ++ (lts o (Cat.plen ws w)).reverse := by
  simp [tgtL, runTgt, lettersAt_fst_lts, PlusCatalogue.plen, List.map_reverse]

theorem srcLs_cap' (w : ℕ × Bool) (o : ℕ) :
    srcLs (Cat.plusProgram ws) (CExpr.cap (S := P.R.signature) w) o =
      (lts o (Cat.plen ws w)).reverse ++ lts o (Cat.plen ws w) := by
  simp [srcLs, runSrc, lettersAt_fst_lts, PlusCatalogue.plen, List.map_reverse]

theorem srcLs_table' (l : ℕ) (s t : ℕ × Bool) (o : ℕ) :
    srcLs (Cat.plusProgram ws) (CExpr.table (S := P.R.signature) l s t) o =
      lts o (portWordAt (Cat.plusProgram ws) s).length := by
  simp [srcLs, runSrc, lettersAt_fst_lts]

theorem tgtL_table' (l : ℕ) (s t : ℕ × Bool) (o : ℕ) :
    tgtL (Cat.plusProgram ws) (CExpr.table (S := P.R.signature) l s t) o =
      (List.range (portWordAt (Cat.plusProgram ws) t).length).map
        fun j => (o, (portWordAt (Cat.plusProgram ws) s).length + j) := by
  simp [tgtL, runTgt, Function.comp_def]

theorem lts_succ' (o m : ℕ) : lts o (m + 1) = lts o m ++ [(o, m)] := by
  simp [lts, List.range_succ]

theorem range_map_succ (o a m : ℕ) :
    (List.range (m + 1)).map (fun j => (o, a + j)) = (o, a) :: (List.range m).map (fun i => (o, a + 1 + i)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ List.cons (by simp) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]; omega

/-- A colour letter carries no occurrence of a node of the flattened prefix. -/
theorem portOccs_leaf_plus {a : Letter} (ha : a ∈ Cat.letters) {Q : ℕ} (hQ : Q < Cat.n0 ws) (b : Bool) :
    portOccs (Cat.plusProgram ws) Q (Cat.leafAddr ws a, b) = [] := by
  have hlg := leaf_gt_n0 (Cat := Cat) (ws := ws) a
  simp only [portOccs, List.map_eq_nil_iff]
  exact subOcc_of_letter ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr ws _ ha)⟩ (by omega) _

theorem blockless_colour {c : CExpr P.R.signature} {o o' Q : ℕ} {s c' : Bool} (hQ : Q < Cat.n0 ws)
    (hm : (o', CExpr.identity (Cat.colourPort ws s c')) ∈ leavesFrom c o) (k : ℕ) :
    Blockless Cat ws c o Q (o', k) :=
  blockless_of_leaf hm (fun bp hbp => by
    simp only [leafPorts, List.mem_singleton] at hbp
    subst hbp
    exact portOccs_leaf_plus (Cat.colourLetter_mem s c') hQ false)

/-- The run of a leaf with one port. -/
theorem runLeaf_of_mem {c d : CExpr P.R.signature} {o o' : ℕ} {w : ℕ × Bool} (hm : (o', d) ∈ leavesFrom c o)
    (hd : leafPorts (Cat.plusProgram ws) d = [(0, w)]) : RunLeaf Cat ws c o (o', w, false) := ⟨d, hm, by simpa using hd⟩

theorem runLeaf_of_mem_bwd {c d : CExpr P.R.signature} {o o' : ℕ} {w : ℕ × Bool} (hm : (o', d) ∈ leavesFrom c o)
    (hd : leafPorts (Cat.plusProgram ws) d = [(0, w)]) : RunLeaf Cat ws c o (o', dualP w, true) :=
  ⟨d, hm, by simpa [dualP_dualP] using hd⟩

theorem runLetters_fwd (o : ℕ) (w : ℕ × Bool) : Cat.runLetters ws (o, w, false) = lts o (Cat.plen ws w) := rfl

theorem runLetters_bwd (o : ℕ) (w : ℕ × Bool) :
    Cat.runLetters ws (o, dualP w, true) = (lts o (Cat.plen ws w)).reverse := by
  simp [PlusCatalogue.runLetters, plen_dualP]

theorem segTie_leaf {c d : CExpr P.R.signature} {o o' Q : ℕ} {w : ℕ × Bool} (hm : (o', d) ∈ leavesFrom c o)
    (hd : leafPorts (Cat.plusProgram ws) d = [(0, w)]) :
    SegTie Cat ws c o Q (lts o' (Cat.plen ws w)) w (Cat.runBlock ws Q (o', w, false)) :=
  segTie_of_runTie (runTie_of_runLeaf (runLeaf_of_mem hm hd))

theorem segTie_leaf_bwd {c d : CExpr P.R.signature} {o o' Q : ℕ} {w : ℕ × Bool} (hm : (o', d) ∈ leavesFrom c o)
    (hd : leafPorts (Cat.plusProgram ws) d = [(0, w)]) :
    SegTie Cat ws c o Q (lts o' (Cat.plen ws w)).reverse (dualP w) (Cat.runBlock ws Q (o', dualP w, true)) := by
  have h := segTie_of_runTie (Q := Q) (runTie_of_runLeaf (runLeaf_of_mem_bwd hm hd))
  rw [runLetters_bwd] at h
  exact h

/-! ## The crossing from the right -/

variable {Q : ℕ} (hQ : Q < Cat.n0 ws)
include hQ

/-- **The crossing of a colour letter with a port carries the occurrences.** -/
theorem goodE_crossP {w : ℕ × Bool} (hw : w.1 < Cat.n1 ws) (sc cc : Bool) (o : ℕ) :
    GoodE Cat ws (Cat.crossProgram ws sc cc w) o Q := by
  obtain ⟨-, -, -, hsh⟩ := crossP_occs hw hQ sc cc
  have hn01 := Cat.n0_lt_n1' ws
  have hlg := leaf_gt_n0 (Cat := Cat) (ws := ws) (Cat.colourLetter sc cc)
  refine goodE_crossShape hsh (by simp only [PlusCatalogue.catAddr]; omega) (fun pn a h => ?_) o
  have h1 : (Cat.plusProgram ws).getD (Cat.catAddr ws w.1 w.2 sc cc true) .empty =
      .cat (Cat.portNode ws w.1 w.2) (Cat.leafAddr ws (Cat.colourLetter sc cc)) :=
    getD_of_getElem? (by rw [Cat.getElem?_catAddr ws w.1 hw]; rfl)
  simp only at h
  rw [h1] at h
  injection h with _ h2
  subst h2; omega

/-! ## The crossing from the left -/

/-- **The crossing of a colour letter with a port from the left carries the occurrences.** -/
theorem goodE_crossPinv {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) (sc cc : Bool) (o : ℕ) :
    GoodE Cat ws (Cat.crossPinv ws sc cc p) o Q := by
  have hwd : (dualP p).1 < Cat.n1 ws := hp
  obtain ⟨hs, ht, hls, -⟩ := crossP_occs (w := dualP p) hwd hQ sc cc
  set L := Cat.plen ws p with hL
  have hLd : Cat.plen ws (dualP p) = L := plen_dualP Cat ws p
  rw [hLd] at hls
  have hcol : Cat.plen ws (Cat.colourPort ws sc cc) = 1 := colourPort_length (Cat.colourLetter_mem sc cc)
  set col := Cat.colourPort ws sc cc
  set sP := (Cat.catAddr ws (dualP p).1 (dualP p).2 sc cc true, false)
  set tP := (Cat.catAddr ws (dualP p).1 (dualP p).2 sc cc false, false)
  set E := Cat.crossPinv ws sc cc p with hE
  have hEe : E = .comp (.tensor (.cup p) (.tensor (.identity col) (.identity p)))
      (.comp (.tensor (.identity p) (.tensor (.table Cat.crossLabel sP tP) (.identity p)))
        (.tensor (.identity p) (.tensor (.identity col) (.cap p)))) := rfl
  -- the leaves
  have hlv : leavesFrom E o = [(o, .cup p), (o + 1, .identity col), (o + 2, .identity p), (o + 3, .identity p),
      (o + 4, .table Cat.crossLabel sP tP), (o + 5, .identity p), (o + 6, .identity p), (o + 7, .identity col),
      (o + 8, .cap p)] := by
    rw [hEe]; simp [leavesFrom, leafCount, Nat.add_assoc]
  have hm : ∀ e, e ∈ [(o, CExpr.cup (S := P.R.signature) p), (o + 1, .identity col), (o + 2, .identity p),
      (o + 3, .identity p), (o + 4, .table Cat.crossLabel sP tP), (o + 5, .identity p), (o + 6, .identity p),
      (o + 7, .identity col), (o + 8, .cap p)] → e ∈ leavesFrom E o := fun e he => by rw [hlv]; exact he
  -- the letters at the two composites
  set A : CExpr P.R.signature := .tensor (.cup p) (.tensor (.identity col) (.identity p)) with hAdef
  set M : CExpr P.R.signature := .tensor (.identity p) (.tensor (.table Cat.crossLabel sP tP) (.identity p))
    with hMdef
  set Bt : CExpr P.R.signature := .tensor (.identity p) (.tensor (.identity col) (.cap p)) with hBdef
  have hLp : (portWordAt (Cat.plusProgram ws) p).length = L := rfl
  have hcp : (portWordAt (Cat.plusProgram ws) col).length = 1 := hcol
  have hlt : (portWordAt (Cat.plusProgram ws) tP).length = L + 1 := by
    obtain ⟨-, -, -, hsh⟩ := crossP_occs (w := dualP p) hwd hQ sc cc
    rw [(crossShape_letters hsh).1, hls]
  have hT1 : tgtL (Cat.plusProgram ws) A o = lts o L ++ ((lts o L).reverse ++ ((o + 1, 0) :: lts (o + 2) L)) := by
    simp only [hAdef, tgtL, runTgt, leafCount, List.map_append]
    simp [lettersAt_fst_lts, lts, hLp, hcp, Nat.add_assoc, List.map_reverse]
  have hS1 : srcLs (Cat.plusProgram ws) (.comp M Bt) (o + 3) =
      lts (o + 3) L ++ (lts (o + 4) L ++ ((o + 4, L) :: lts (o + 5) L)) := by
    simp only [hMdef, srcLs, runSrc, leafCount, List.map_append, hls]
    simp [lettersAt_fst_lts, lts, hLp, Nat.add_assoc, List.range_succ]
  have hT2 : tgtL (Cat.plusProgram ws) M (o + 3) = lts (o + 3) L ++ ((o + 4, L + 1) ::
      ((List.range L).map fun i => (o + 4, L + 1 + 1 + i)) ++ lts (o + 5) L) := by
    simp only [hMdef, tgtL, runTgt, leafCount, List.map_append, hls, hlt]
    simp [lettersAt_fst_lts, lts, hLp, Nat.add_assoc, List.range_succ_eq_map, Function.comp_def]
    intro i _; omega
  have hS2 : srcLs (Cat.plusProgram ws) Bt (o + 6) =
      lts (o + 6) L ++ ((o + 7, 0) :: ((lts (o + 8) L).reverse ++ lts (o + 8) L)) := by
    simp only [hBdef, srcLs, runSrc, leafCount, List.map_append]
    simp [lettersAt_fst_lts, lts, hLp, hcp, Nat.add_assoc, List.map_reverse]
  have hpair1 : (tgtL (Cat.plusProgram ws) A o, srcLs (Cat.plusProgram ws) (.comp M Bt) (o + 3)) ∈
      compPairs (Cat.plusProgram ws) E o := by
    rw [hEe]; exact List.mem_cons_self
  have hpair2 : (tgtL (Cat.plusProgram ws) M (o + 3), srcLs (Cat.plusProgram ws) Bt (o + 6)) ∈
      compPairs (Cat.plusProgram ws) (.comp M Bt) (o + 3) := List.mem_cons_self
  rw [hT1, hS1] at hpair1
  rw [hT2, hS2] at hpair2
  have memEq : ∀ {l : List (List (ℕ × ℕ) × List (ℕ × ℕ))} {a b a' b' : List (ℕ × ℕ)}, (a, b) ∈ l → a' = a → b' = b →
      (a', b') ∈ l := fun h h1 h2 => by rw [h1, h2]; exact h
  have hcp1 : leafPorts (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) p) = [(0, p)] := rfl
  have hip : leafPorts (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) p) = [(0, p)] := rfl
  have hcap : leafPorts (Cat.plusProgram ws) (CExpr.cap (S := P.R.signature) p) = [(0, p)] := rfl
  -- the first composite
  have hi1 : IfaceOn Cat ws E o Q (lts o L ++ ((lts o L).reverse ++ ([(o + 1, 0)] ++ lts (o + 2) L)))
      (lts (o + 3) L ++ (lts (o + 4) L ++ ([(o + 4, L)] ++ lts (o + 5) L))) := by
    have htab := hm (o + 4, .table Cat.crossLabel sP tP) (by simp)
    have hsrc := segTie_table_src (Q := Q) htab hs ht (by rw [hls, hLd])
    rw [hLd] at hsrc
    refine IfaceOn.append ?_ (IfaceOn.append ?_ (IfaceOn.append ?_ ?_ (by simp)) (by simp [length_lts]))
      (by simp [length_lts])
    · exact ifaceOn_seg (T₁ := []) (S₁ := []) (T₂ := (lts o L).reverse ++ ((o + 1, 0) :: lts (o + 2) L))
        (S₂ := lts (o + 4) L ++ ((o + 4, L) :: lts (o + 5) L)) (memEq hpair1 (by simp) (by simp)) rfl
        (segTie_leaf (hm _ (by simp)) hcp1) (segTie_leaf (hm _ (by simp)) hip)
    · exact ifaceOn_seg (T₁ := lts o L) (S₁ := lts (o + 3) L) (T₂ := (o + 1, 0) :: lts (o + 2) L)
        (S₂ := (o + 4, L) :: lts (o + 5) L) (memEq hpair1 (by simp) (by simp)) (by simp [length_lts])
        (segTie_leaf_bwd (hm _ (by simp)) hcp1) hsrc
    · refine ifaceOn_dead (fun x hx => ?_) (fun y hy => ?_)
      · simp only [List.mem_singleton] at hx; subst hx
        exact blockless_colour (s := sc) (c' := cc) hQ (hm (o + 1, .identity col) (by simp)) 0
      · simp only [List.mem_singleton] at hy; subst hy
        have := (table_blockless (Q := Q) htab hs ht (by rw [hls, hLd])).1
        rwa [hLd] at this
    · exact ifaceOn_seg (T₁ := lts o L ++ (lts o L).reverse ++ [(o + 1, 0)])
        (S₁ := lts (o + 3) L ++ lts (o + 4) L ++ [(o + 4, L)]) (T₂ := []) (S₂ := [])
        (memEq hpair1 (by simp) (by simp)) (by simp [length_lts])
        (segTie_leaf (hm _ (by simp)) hip) (segTie_leaf (hm _ (by simp)) hip)
  -- the second composite
  have hlv2 : leavesFrom (.comp M Bt) (o + 3) = [(o + 3, .identity p), (o + 4, .table Cat.crossLabel sP tP),
      (o + 5, .identity p), (o + 6, .identity p), (o + 7, .identity col), (o + 8, .cap p)] := by
    simp [hMdef, hBdef, leavesFrom, leafCount, Nat.add_assoc]
  have hm2 : ∀ e, e ∈ [(o + 3, CExpr.identity (S := P.R.signature) p), (o + 4, .table Cat.crossLabel sP tP),
      (o + 5, .identity p), (o + 6, .identity p), (o + 7, .identity col), (o + 8, .cap p)] →
      e ∈ leavesFrom (.comp M Bt) (o + 3) := fun e he => by rw [hlv2]; exact he
  have hi2 : IfaceOn Cat ws (.comp M Bt) (o + 3) Q
      (lts (o + 3) L ++ ([(o + 4, L + 1)] ++ (((List.range L).map fun i => (o + 4, L + 1 + 1 + i)) ++ lts (o + 5) L)))
      (lts (o + 6) L ++ ([(o + 7, 0)] ++ ((lts (o + 8) L).reverse ++ lts (o + 8) L))) := by
    have htab := hm2 (o + 4, .table Cat.crossLabel sP tP) (by simp)
    have htgt := segTie_table_tgt (Q := Q) htab hs ht (by rw [hls, hLd])
    rw [hLd, hls] at htgt
    refine IfaceOn.append ?_ (IfaceOn.append ?_ (IfaceOn.append ?_ ?_ (by simp [length_lts])) (by simp))
      (by simp [length_lts])
    · exact ifaceOn_seg (T₁ := []) (S₁ := [])
        (T₂ := (o + 4, L + 1) :: (((List.range L).map fun i => (o + 4, L + 1 + 1 + i)) ++ lts (o + 5) L))
        (S₂ := (o + 7, 0) :: ((lts (o + 8) L).reverse ++ lts (o + 8) L))
        (memEq hpair2 (by simp) (by simp)) rfl
        (segTie_leaf (hm2 _ (by simp)) hip) (segTie_leaf (hm2 _ (by simp)) hip)
    · refine ifaceOn_dead (fun x hx => ?_) (fun y hy => ?_)
      · simp only [List.mem_singleton] at hx; subst hx
        have := (table_blockless (Q := Q) htab hs ht (by rw [hls, hLd])).2
        rwa [hls] at this
      · simp only [List.mem_singleton] at hy; subst hy
        exact blockless_colour (s := sc) (c' := cc) hQ (hm2 (o + 7, .identity col) (by simp)) 0
    · exact ifaceOn_seg (T₁ := lts (o + 3) L ++ [(o + 4, L + 1)]) (S₁ := lts (o + 6) L ++ [(o + 7, 0)])
        (T₂ := lts (o + 5) L) (S₂ := lts (o + 8) L) (memEq hpair2 (by simp) (by simp)) (by simp [length_lts]) htgt (segTie_leaf_bwd (hm2 _ (by simp)) hcap)
    · exact ifaceOn_seg (T₂ := []) (S₂ := [])
        (T₁ := lts (o + 3) L ++ [(o + 4, L + 1)] ++ (List.range L).map fun i => (o + 4, L + 1 + 1 + i))
        (S₁ := lts (o + 6) L ++ [(o + 7, 0)] ++ (lts (o + 8) L).reverse)
        (memEq hpair2 (by simp) (by simp)) (by simp [length_lts])
        (segTie_leaf (hm2 _ (by simp)) hip) (segTie_leaf (hm2 _ (by simp)) hcap)
  -- the joins
  have hA : GoodE Cat ws A o Q := (goodE_cup p o Q).tensor ((goodE_identity col _ Q).tensor (goodE_identity p _ Q))
  have hM : GoodE Cat ws M (o + 3) Q :=
    (goodE_identity p _ Q).tensor ((goodE_crossP hQ hwd sc cc _).tensor (goodE_identity p _ Q))
  have hB : GoodE Cat ws Bt (o + 6) Q :=
    (goodE_identity p _ Q).tensor ((goodE_identity col _ Q).tensor (goodE_cap p _ Q))
  have hMB : GoodE Cat ws (.comp M Bt) (o + 3) Q :=
    GoodE.comp hM hB (by
      have e2 : srcLs (Cat.plusProgram ws) Bt (o + 3 + leafCount M) = srcLs (Cat.plusProgram ws) Bt (o + 6) := rfl
      rw [e2, hT2, hS2]; simpa using hi2)
  rw [hEe]
  exact GoodE.comp hA hMB (by
    have e2 : srcLs (Cat.plusProgram ws) (.comp M Bt) (o + leafCount A) =
      srcLs (Cat.plusProgram ws) (.comp M Bt) (o + 3) := rfl
    rw [e2, hT1, hS1]; exact hi1)

end SymPlGH.Paper.Section14Record
