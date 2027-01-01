module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTree
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleOcc

/-!
# The crossing of a tree map carries the occurrences (Lemma 14.40, (R3); Lemma 14.22)

The crossing of a colour letter with one port from the left (`PlusCatalogue.crossRight` of one port) carries the
occurrences of a node of the flattened prefix (`goodE_crossRightOne`); and the shape of a crossing of a tree map and of
a readout with one more absorbed crossing (`crossShapeE`: the cup `Y Y^∨`, the colour passing `Y`, the inner map
between `Y` and `Y^∨`) carries them when the inner map does and its source is one letter carrying none
(`goodE_crossShapeE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem leafCount_crossPinv (sc cc : Bool) (p : ℕ × Bool) : leafCount (Cat.crossPinv ws sc cc p) = 9 := by
  simp [PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, leafCount]

theorem tgtL_crossPinv (sc cc : Bool) (p : ℕ × Bool) (o : ℕ) :
    tgtL (Cat.plusProgram ws) (Cat.crossPinv ws sc cc p) o =
      lts (o + 6) (Cat.plen ws p) ++ [(o + 7, 0)] := by
  have hcp : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws sc cc)).length = 1 :=
    colourPort_length (Cat.colourLetter_mem sc cc)
  simp only [PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, tgtL, runTgt, leafCount, List.map_append]
  simp [lettersAt_fst_lts, lts, hcp, Nat.add_assoc, PlusCatalogue.plen]

theorem srcLs_crossPinv (sc cc : Bool) (p : ℕ × Bool) (o : ℕ) :
    srcLs (Cat.plusProgram ws) (Cat.crossPinv ws sc cc p) o = [(o + 1, 0)] ++ lts (o + 2) (Cat.plen ws p) := by
  have hcp : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws sc cc)).length = 1 :=
    colourPort_length (Cat.colourLetter_mem sc cc)
  simp only [PlusCatalogue.crossPinv, srcLs, runSrc, leafCount, List.map_append]
  simp [lettersAt_fst_lts, lts, hcp, Nat.add_assoc, PlusCatalogue.plen]

theorem leaves_crossPinv (sc cc : Bool) (p : ℕ × Bool) (o : ℕ) :
    (o + 6, CExpr.identity (S := P.R.signature) p) ∈ leavesFrom (Cat.crossPinv ws sc cc p) o ∧
    (o + 7, CExpr.identity (S := P.R.signature) (Cat.colourPort ws sc cc)) ∈ leavesFrom (Cat.crossPinv ws sc cc p) o ∧
    (o + 1, CExpr.identity (S := P.R.signature) (Cat.colourPort ws sc cc)) ∈ leavesFrom (Cat.crossPinv ws sc cc p) o ∧
    (o + 2, CExpr.identity (S := P.R.signature) p) ∈ leavesFrom (Cat.crossPinv ws sc cc p) o := by
  simp [PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, leavesFrom, leafCount, Nat.add_assoc]

variable {Q : ℕ} (hQ : Q < Cat.n0 ws)
include hQ

/-- **The crossing of a colour letter with one port from the left carries the occurrences.** -/
theorem goodE_crossRightOne {Y : ℕ × Bool} (hY : Y.1 < Cat.n1 ws) (sc cc : Bool) (o : ℕ) :
    GoodE Cat ws (Cat.crossRight ws sc cc [Y]) o Q := by
  set L := Cat.plen ws Y
  set col := Cat.colourPort ws sc cc
  have hcp : (portWordAt (Cat.plusProgram ws) col).length = 1 := colourPort_length (Cat.colourLetter_mem sc cc)
  have h0 : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).length = 0 :=
    portWordAt_emptyAddr_length_t Cat ws
  set F : CExpr P.R.signature := .tensor (Cat.crossPinv ws sc cc Y) (.identity (Cat.emptyAddr ws, false)) with hF
  set G : CExpr P.R.signature := .tensor (.identity Y) (.identity col) with hG
  have hE : Cat.crossRight ws sc cc [Y] = .comp F G := rfl
  have hlF : leafCount F = 10 := by simp [hF, leafCount, leafCount_crossPinv]
  have hT : tgtL (Cat.plusProgram ws) F o = lts (o + 6) L ++ [(o + 7, 0)] := by
    have hLY : (portWordAt (Cat.plusProgram ws) Y).length = L := rfl
    simp only [hF, tgtL_tensor, tgtL_crossPinv, tgtL_identity', PlusCatalogue.plen, h0]
    simp [lts, hLY]
  have hS : srcLs (Cat.plusProgram ws) G (o + 10) = lts (o + 10) L ++ [(o + 11, 0)] := by
    have hLY : (portWordAt (Cat.plusProgram ws) Y).length = L := rfl
    simp only [hG, srcLs_tensor, srcLs_identity', leafCount]
    simp [lts, PlusCatalogue.plen, hcp, Nat.add_assoc, hLY]
  have hpair : (lts (o + 6) L ++ [(o + 7, 0)], lts (o + 10) L ++ [(o + 11, 0)]) ∈
      compPairs (Cat.plusProgram ws) (.comp F G) o := by
    rw [← hT, ← hS, ← hlF]; exact List.mem_cons_self
  have hlv := leaves_crossPinv (Cat := Cat) (ws := ws) sc cc Y o
  have hin : ∀ e, e ∈ leavesFrom (Cat.crossPinv ws sc cc Y) o → e ∈ leavesFrom (CExpr.comp F G) o :=
    fun e he => by simp only [hF, leavesFrom, List.mem_append]; exact .inl (.inl he)
  have hG1 : (o + 10, CExpr.identity (S := P.R.signature) Y) ∈ leavesFrom (CExpr.comp F G) o := by
    simp [hF, hG, leavesFrom, leafCount, leafCount_crossPinv, Nat.add_assoc]
  have hG2 : (o + 11, CExpr.identity (S := P.R.signature) col) ∈ leavesFrom (CExpr.comp F G) o := by
    simp [hF, hG, leavesFrom, leafCount, leafCount_crossPinv, Nat.add_assoc]
  have hip : leafPorts (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) Y) = [(0, Y)] := rfl
  have hiface : IfaceOn Cat ws (.comp F G) o Q (lts (o + 6) L ++ [(o + 7, 0)]) (lts (o + 10) L ++ [(o + 11, 0)]) := by
    refine IfaceOn.append ?_ ?_ (by simp [length_lts])
    · exact ifaceOn_seg (T₁ := []) (S₁ := []) (T₂ := [(o + 7, 0)]) (S₂ := [(o + 11, 0)]) (by simpa using hpair) rfl
        (segTie_leaf (hin _ hlv.1) hip) (segTie_leaf hG1 hip)
    · refine ifaceOn_dead (fun x hx => ?_) (fun y hy => ?_)
      · simp only [List.mem_singleton] at hx; subst hx
        exact blockless_colour (s := sc) (c' := cc) hQ (hin _ hlv.2.1) 0
      · simp only [List.mem_singleton] at hy; subst hy
        exact blockless_colour (s := sc) (c' := cc) hQ hG2 0
  rw [hE]
  refine GoodE.comp ((goodE_crossPinv hQ hY sc cc o).tensor (goodE_identity _ _ Q))
    ((goodE_identity _ _ Q).tensor (goodE_identity _ _ Q)) ?_
  rw [hlF, hT, hS]; exact hiface

omit hQ in
theorem leafCount_crossRightOne (sc cc : Bool) (Y : ℕ × Bool) : leafCount (Cat.crossRight ws sc cc [Y]) = 12 := by
  simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts, leafCount, leafCount_crossPinv]

omit hQ in
theorem letters_crossRightOne (sc cc : Bool) (Y : ℕ × Bool) (o : ℕ) :
    srcLs (Cat.plusProgram ws) (Cat.crossRight ws sc cc [Y]) o = [(o + 1, 0)] ++ lts (o + 2) (Cat.plen ws Y) ∧
    tgtL (Cat.plusProgram ws) (Cat.crossRight ws sc cc [Y]) o = lts (o + 10) (Cat.plen ws Y) ++ [(o + 11, 0)] ∧
    (o + 1, CExpr.identity (S := P.R.signature) (Cat.colourPort ws sc cc)) ∈
      leavesFrom (Cat.crossRight ws sc cc [Y]) o ∧
    (o + 2, CExpr.identity (S := P.R.signature) Y) ∈ leavesFrom (Cat.crossRight ws sc cc [Y]) o ∧
    (o + 10, CExpr.identity (S := P.R.signature) Y) ∈ leavesFrom (Cat.crossRight ws sc cc [Y]) o ∧
    (o + 11, CExpr.identity (S := P.R.signature) (Cat.colourPort ws sc cc)) ∈
      leavesFrom (Cat.crossRight ws sc cc [Y]) o := by
  have hcp : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws sc cc)).length = 1 :=
    colourPort_length (Cat.colourLetter_mem sc cc)
  have h0 : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).length = 0 :=
    portWordAt_emptyAddr_length_t Cat ws
  have hE : Cat.crossRight ws sc cc [Y] = .comp (.tensor (Cat.crossPinv ws sc cc Y) (.identity (Cat.emptyAddr ws, false)))
      (.tensor (.identity Y) (.identity (Cat.colourPort ws sc cc))) := rfl
  have hl := leaves_crossPinv (Cat := Cat) (ws := ws) sc cc Y o
  rw [hE]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [srcLs, runSrc, List.map_append]
    rw [← srcLs, srcLs_crossPinv]
    simp [lettersAt_fst_lts, h0, lts]
  · simp only [tgtL, runTgt, leafCount_crossPinv, leafCount, List.map_append]
    simp [lettersAt_fst_lts, hcp, lts, PlusCatalogue.plen, Nat.add_assoc]
  · simp only [leavesFrom, List.mem_append]; exact .inl (.inl hl.2.2.1)
  · simp only [leavesFrom, List.mem_append]; exact .inl (.inl hl.2.2.2)
  · simp [leavesFrom, leafCount_crossPinv, leafCount, Nat.add_assoc]
  · simp [leavesFrom, leafCount_crossPinv, leafCount, Nat.add_assoc]

/-- **The shape of a crossing of a tree map carries the occurrences**, when the inner map carries them and its source
is one letter at a leaf carrying none. -/
theorem goodE_crossShapeE {Y : ℕ × Bool} (hY : Y.1 < Cat.n1 ws) (sc : Bool) (inner : CExpr P.R.signature) (o : ℕ)
    (hin : GoodE Cat ws inner (o + 16) Q)
    (hsrc : ∃ x d, srcLs (Cat.plusProgram ws) inner (o + 16) = [x] ∧ (x.1, d) ∈ leavesFrom inner (o + 16) ∧
      ∀ bp ∈ leafPorts (Cat.plusProgram ws) d, portOccs (Cat.plusProgram ws) Q bp.2 = []) :
    GoodE Cat ws (crossShapeE (Cat.colourPort ws sc false) Y (dualP Y) (Cat.crossRight ws sc false [Y]) inner) o Q := by
  obtain ⟨x, d, hx, hxd, hxp⟩ := hsrc
  set L := Cat.plen ws Y with hL
  have hLd : Cat.plen ws (dualP Y) = L := plen_dualP Cat ws Y
  obtain ⟨hCs, hCt, hC1, hC2, hC10, hC11⟩ := letters_crossRightOne (Cat := Cat) (ws := ws) sc false Y (o + 2)
  set col := Cat.colourPort ws sc false
  set CR := Cat.crossRight ws sc false [Y]
  have hcp : (portWordAt (Cat.plusProgram ws) col).length = 1 := colourPort_length (Cat.colourLetter_mem sc false)
  have hLY : (portWordAt (Cat.plusProgram ws) Y).length = L := rfl
  have hLYd : (portWordAt (Cat.plusProgram ws) (dualP Y)).length = L := hLd
  have hlCR : leafCount CR = 12 := leafCount_crossRightOne sc false Y
  set A : CExpr P.R.signature := .tensor (.identity col) (.cup Y) with hA
  set B1 : CExpr P.R.signature := .tensor CR (.identity (dualP Y)) with hB1
  set B2 : CExpr P.R.signature := .tensor (.identity Y) (.tensor inner (.identity (dualP Y))) with hB2
  have hE : crossShapeE col Y (dualP Y) CR inner = .comp A (.comp B1 B2) := rfl
  have hlA : leafCount A = 2 := rfl
  have hlB1 : leafCount B1 = 13 := by simp [hB1, leafCount, hlCR]
  -- the letters
  have hT1 : tgtL (Cat.plusProgram ws) A o = [(o, 0)] ++ (lts (o + 1) L ++ (lts (o + 1) L).reverse) := by
    simp only [hA, tgtL_tensor, tgtL_identity', tgtL_cup', PlusCatalogue.plen, hcp, leafCount]
    simp [lts, hLY]
  have hS1 : srcLs (Cat.plusProgram ws) (.comp B1 B2) (o + 2) =
      [(o + 3, 0)] ++ (lts (o + 4) L ++ lts (o + 14) L) := by
    show srcLs (Cat.plusProgram ws) B1 (o + 2) = _
    simp only [hB1, srcLs_tensor, hCs, srcLs_identity', hlCR, hLd, ← hL]
    simp [Nat.add_assoc]
  have hT2 : tgtL (Cat.plusProgram ws) B1 (o + 2) = lts (o + 12) L ++ ([(o + 13, 0)] ++ lts (o + 14) L) := by
    simp only [hB1, tgtL_tensor, hCt, tgtL_identity', hlCR, hLd, ← hL]
    simp [Nat.add_assoc]
  have hS2 : srcLs (Cat.plusProgram ws) B2 (o + 15) = lts (o + 15) L ++ ([x] ++ lts (o + 16 + leafCount inner) L) := by
    simp only [hB2, srcLs_tensor, srcLs_identity', leafCount, hLd]
    rw [show o + 15 + 1 = o + 16 by omega, hx]
  -- the leaves
  have hmA : ∀ e, e ∈ leavesFrom A o → e ∈ leavesFrom (.comp A (.comp B1 B2)) o := fun e he => by
    simp only [leavesFrom, List.mem_append]; exact .inl he
  have hmCR : ∀ e, e ∈ leavesFrom CR (o + 2) → e ∈ leavesFrom (.comp A (.comp B1 B2)) o := fun e he =>
    List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl he)))))
  have hmCR2 : ∀ e, e ∈ leavesFrom CR (o + 2) → e ∈ leavesFrom (.comp B1 B2) (o + 2) := fun e he =>
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inl he)))
  have hA0 : (o, CExpr.identity (S := P.R.signature) col) ∈ leavesFrom (.comp A (.comp B1 B2)) o :=
    hmA _ (by simp [hA, leavesFrom])
  have hA1 : (o + 1, CExpr.cup (S := P.R.signature) Y) ∈ leavesFrom (.comp A (.comp B1 B2)) o :=
    hmA _ (by simp [hA, leavesFrom, leafCount])
  have hYd1 : (o + 14, CExpr.identity (S := P.R.signature) (dualP Y)) ∈ leavesFrom (.comp A (.comp B1 B2)) o := by
    simp [hA, hB1, leavesFrom, leafCount, hlCR, Nat.add_assoc]
  have hYd2 : (o + 14, CExpr.identity (S := P.R.signature) (dualP Y)) ∈ leavesFrom (.comp B1 B2) (o + 2) := by
    simp [hB1, leavesFrom, leafCount, hlCR, Nat.add_assoc]
  have hY15 : (o + 15, CExpr.identity (S := P.R.signature) Y) ∈ leavesFrom (.comp B1 B2) (o + 2) := by
    simp [hB1, hB2, leavesFrom, leafCount, hlCR, Nat.add_assoc]
  have hYdl : (o + 16 + leafCount inner, CExpr.identity (S := P.R.signature) (dualP Y)) ∈
      leavesFrom (.comp B1 B2) (o + 2) := by
    simp [hB1, hB2, leavesFrom, leafCount, hlCR, Nat.add_assoc]
  have hxin : (x.1, d) ∈ leavesFrom (.comp B1 B2) (o + 2) := by
    simp only [hB1, hB2, leavesFrom, List.mem_append, leafCount, hlCR]
    right; right; left
    rw [show o + 2 + (12 + 1) + 1 = o + 16 by omega]; exact hxd
  have hip : ∀ w : ℕ × Bool, leafPorts (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) w) = [(0, w)] :=
    fun _ => rfl
  have hcup : leafPorts (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) Y) = [(0, Y)] := rfl
  have memEq : ∀ {l : List (List (ℕ × ℕ) × List (ℕ × ℕ))} {a b a' b' : List (ℕ × ℕ)}, (a, b) ∈ l → a' = a →
      b' = b → (a', b') ∈ l := fun h h1 h2 => by rw [h1, h2]; exact h
  have hpair1 : ([(o, 0)] ++ (lts (o + 1) L ++ (lts (o + 1) L).reverse),
      [(o + 3, 0)] ++ (lts (o + 4) L ++ lts (o + 14) L)) ∈ compPairs (Cat.plusProgram ws) (.comp A (.comp B1 B2)) o := by
    rw [← hT1, ← hS1, ← hlA]; exact List.mem_cons_self
  have hpair2 : (lts (o + 12) L ++ ([(o + 13, 0)] ++ lts (o + 14) L),
      lts (o + 15) L ++ ([x] ++ lts (o + 16 + leafCount inner) L)) ∈ compPairs (Cat.plusProgram ws) (.comp B1 B2) (o + 2) := by
    rw [← hT2, ← hS2, show o + 15 = o + 2 + leafCount B1 by rw [hlB1]]; exact List.mem_cons_self
  have hi1 : IfaceOn Cat ws (.comp A (.comp B1 B2)) o Q ([(o, 0)] ++ (lts (o + 1) L ++ (lts (o + 1) L).reverse))
      ([(o + 3, 0)] ++ (lts (o + 4) L ++ lts (o + 14) L)) := by
    refine IfaceOn.append ?_ (IfaceOn.append ?_ ?_ (by simp [length_lts])) rfl
    · refine ifaceOn_dead (fun x hx => ?_) (fun y hy => ?_)
      · simp only [List.mem_singleton] at hx; subst hx
        exact blockless_colour (s := sc) (c' := false) hQ hA0 0
      · simp only [List.mem_singleton] at hy; subst hy
        exact blockless_colour (s := sc) (c' := false) hQ (hmCR _ hC1) 0
    · exact ifaceOn_seg (T₁ := [(o, 0)]) (S₁ := [(o + 3, 0)]) (T₂ := (lts (o + 1) L).reverse)
        (S₂ := lts (o + 14) L) (memEq hpair1 (by simp) (by simp)) rfl
        (segTie_leaf hA1 hcup) (segTie_leaf (hmCR _ hC2) (hip Y))
    · have h2 := segTie_leaf (Q := Q) hYd1 (hip (dualP Y))
      rw [hLd] at h2
      exact ifaceOn_seg (T₁ := [(o, 0)] ++ lts (o + 1) L) (S₁ := [(o + 3, 0)] ++ lts (o + 4) L) (T₂ := [])
        (S₂ := []) (memEq hpair1 (by simp) (by simp)) (by simp [length_lts])
        (segTie_leaf_bwd hA1 hcup) h2
  have hi2 : IfaceOn Cat ws (.comp B1 B2) (o + 2) Q (lts (o + 12) L ++ ([(o + 13, 0)] ++ lts (o + 14) L))
      (lts (o + 15) L ++ ([x] ++ lts (o + 16 + leafCount inner) L)) := by
    refine IfaceOn.append ?_ (IfaceOn.append ?_ ?_ rfl) (by simp [length_lts])
    · exact ifaceOn_seg (T₁ := []) (S₁ := []) (T₂ := [(o + 13, 0)] ++ lts (o + 14) L)
        (S₂ := [x] ++ lts (o + 16 + leafCount inner) L) (memEq hpair2 (by simp) (by simp)) rfl
        (segTie_leaf (hmCR2 _ hC10) (hip Y)) (segTie_leaf hY15 (hip Y))
    · refine ifaceOn_dead (fun z hz => ?_) (fun y hy => ?_)
      · simp only [List.mem_singleton] at hz; subst hz
        exact blockless_colour (s := sc) (c' := false) hQ (hmCR2 _ hC11) 0
      · simp only [List.mem_singleton] at hy; subst hy
        exact blockless_of_leaf hxin hxp
    · have h1 := segTie_leaf (Q := Q) hYd2 (hip (dualP Y))
      have h2 := segTie_leaf (Q := Q) hYdl (hip (dualP Y))
      rw [hLd] at h1 h2
      exact ifaceOn_seg (T₁ := lts (o + 12) L ++ [(o + 13, 0)]) (S₁ := lts (o + 15) L ++ [x]) (T₂ := [])
        (S₂ := []) (memEq hpair2 (by simp) (by simp)) (by simp [length_lts]) h1 h2
  have gA : GoodE Cat ws A o Q := (goodE_identity _ _ Q).tensor (goodE_cup _ _ Q)
  have gB1 : GoodE Cat ws B1 (o + 2) Q := (goodE_crossRightOne hQ hY sc false (o + 2)).tensor (goodE_identity _ _ Q)
  have gB2 : GoodE Cat ws B2 (o + 15) Q := by
    refine (goodE_identity _ _ Q).tensor (GoodE.tensor ?_ (goodE_identity _ _ Q))
    rw [show o + 15 + leafCount (CExpr.identity (S := P.R.signature) Y) = o + 16 by simp [leafCount]]
    exact hin
  have gB : GoodE Cat ws (.comp B1 B2) (o + 2) Q :=
    GoodE.comp gB1 (by rw [show o + 2 + leafCount B1 = o + 15 by rw [hlB1]]; exact gB2)
      (by rw [show o + 2 + leafCount B1 = o + 15 by rw [hlB1], hT2, hS2]; exact hi2)
  rw [hE]
  exact GoodE.comp gA gB (by rw [hlA, hT1, hS1]; exact hi1)

end SymPlGH.Paper.Section14Record
