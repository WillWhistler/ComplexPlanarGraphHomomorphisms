module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigRootPieces
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigLegsKit
public import SymPlGH.Paper.Section14RecordPlusRunsFlowBalance
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowRuns

/-!
# The positions carried along the rail of a detached tree (Section 14.10; proof of Lemma 14.23)

At a reading whose letters carry positions (`LettersOK`), a letter entering an arm with no occurrence is not moved
(`movesPerm_srcMoves_occFree`), and the crossing of a colour letter with the string of a list of ports from its right
carries the position at the letter `j` of its source to the letter `j + 1` of its target (`crossLeftRev_letterVal`):
along the identities of the ports by bands, along the crossing of a port by the passage of its table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Moves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A letter entering an arm with no occurrence is not moved.** -/
theorem movesPerm_srcMoves_occFree (hactOne : ∀ t, act t 1 = 1) :
    ∀ (g : CExpr R₀.signature), OccFree g = true → ∀ (ρ : H) (vb : ℕ) (y : List (Fin d)) (j : ℕ),
      movesPerm (srcMoves T code act inProgram outP X ws ρ g vb y j) = 1
  | .comp f _, h, ρ, vb, y, j => by
      simp only [OccFree, Bool.and_eq_true] at h
      exact movesPerm_srcMoves_occFree hactOne f h.1 ρ vb y j
  | .tensor f g, h, ρ, vb, y, j => by
      simp only [OccFree, Bool.and_eq_true] at h
      simp only [srcMoves]
      split_ifs
      · simp only [movesPerm, movesPerm_srcMoves_occFree hactOne f h.1, topCL_occFree code act inProgram outP hactOne g h.2,
          moveAtOpt_one, one_mul]
      · exact movesPerm_srcMoves_occFree hactOne g h.2 _ _ y _
  | .occ _, _, _, _, _, _ | .read _, _, _, _, _, _ | .select _, _, _, _, _, _ | .identity _, _, _, _, _, _
  | .cup _, _, _, _, _, _ | .cap _, _, _, _, _, _ | .table _ _ _, _, _, _, _, _ => rfl

end Moves

section Rail

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem runSrc_idPortsR : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    runSrc (Cat.plusProgram ws) (Cat.idPorts ws ps) o = runTgt (Cat.plusProgram ws) (Cat.idPorts ws ps) o
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: ps, o => by
      show runSrc _ (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) o =
        runTgt _ (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) o
      simp only [runSrc, runTgt, runSrc_idPortsR (q :: ps)]

theorem length_runTgt_idPortsR (ps : List (ℕ × Bool)) (o : ℕ) :
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws ps) o).length = railPortsLen Cat ws ps := by
  rw [length_runTgt_out P.X, length_outLettersC_idPorts]

theorem length_outLettersC_crossLeftRev (s c : Bool) :
    ∀ qs : List (ℕ × Bool), (∀ q ∈ qs, q.1 < Cat.n1 ws) →
      (outLettersC P.X (Cat.plusProgram ws) (Cat.crossLeftRev ws s c qs)).length = railPortsLen Cat ws qs + 1
  | [], _ => by
      simp [PlusCatalogue.crossLeftRev, outLettersC, railPortsLen, PlusCatalogue.colourPort, portWordAt,
        Cat.word_leafAddr ws _ (Cat.colourLetter_mem s c)]
  | q :: rest, hq => by
      simp only [PlusCatalogue.crossLeftRev, outLettersC, List.length_append, List.length_map]
      rw [length_outLettersC_crossLeftRev s c rest (fun q' h => hq q' (List.mem_cons_of_mem _ h))]
      simp [railPortsLen]; omega

theorem getD_append_lt_L (A B : List ((ℕ × ℕ) × Bool)) {k : ℕ} (hk : k < A.length) :
    (A ++ B).getD k letDflt = A.getD k letDflt := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem getD_append_ge_L (A B : List ((ℕ × ℕ) × Bool)) {k : ℕ} (hk : A.length ≤ k) :
    (A ++ B).getD k letDflt = B.getD (k - A.length) letDflt := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

theorem getElem?_map_fst_of {l : List ((ℕ × ℕ) × Bool)} {k : ℕ} (hk : k < l.length) :
    (l.map Prod.fst)[k]? = some (l.getD k letDflt).1 := by
  rw [List.getElem?_map, List.getD_eq_getElem _ _ hk, List.getElem?_eq_getElem hk]; rfl

theorem getD_mem_of_ltL {l : List ((ℕ × ℕ) × Bool)} {k : ℕ} (hk : k < l.length) : l.getD k letDflt ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

section Chain

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin P.R.signature.coupons → RT.Perms → TSel P.R.readerCount → TSel P.R.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel P.R.readerCount → TSel P.R.readerCount}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

theorem mem_letterVals_comp_right {ρ : H} {f g : CExpr P.R.signature} {vb tb o : ℕ} {y t : List (Fin d)}
    {σ : TSel P.R.readerCount} {x : ℕ × ℕ} {v : ℕ}
    (h : (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ
      (.comp f g) vb tb o y t σ) (hx : o + leafCount f ≤ x.1) :
    (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ g
      (vb + nVars f) (tb + nTurns P.X (Cat.plusProgram ws) letterCup f) (o + leafCount f) y t
      (flowAt T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ f vb tb y t σ) := by
  simp only [letterVals, List.mem_append] at h
  rcases h with h | h
  · have := letterVals_range ρ f vb tb o y t σ x v h; omega
  · exact h

theorem mem_letterVals_tensor_left {ρ : H} {f g : CExpr P.R.signature} {vb tb o : ℕ} {y t : List (Fin d)}
    {σ : TSel P.R.readerCount} {x : ℕ × ℕ} {v : ℕ}
    (h : (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ
      (.tensor f g) vb tb o y t σ) (hx : x.1 < o + leafCount f) :
    (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF
      (permLift (outP g) ρ) f vb tb o y t
      (T.moveSel P.R.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
        (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen (Cat.plusProgram ws) f))) := by
  simp only [letterVals, List.mem_append] at h
  rcases h with h | h
  · exact h
  · have := letterVals_range ρ g _ _ _ y t _ x v h; omega

theorem mem_letterVals_tensor_right {ρ : H} {f g : CExpr P.R.signature} {vb tb o : ℕ} {y t : List (Fin d)}
    {σ : TSel P.R.readerCount} {x : ℕ × ℕ} {v : ℕ}
    (h : (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ
      (.tensor f g) vb tb o y t σ) (hx : o + leafCount f ≤ x.1) :
    (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ g
      (vb + nVars f) (tb + nTurns P.X (Cat.plusProgram ws) letterCup f) (o + leafCount f) y t
      (σ.drop (inLen (Cat.plusProgram ws) f)) := by
  simp only [letterVals, List.mem_append] at h
  rcases h with h | h
  · have := letterVals_range _ f vb tb o y t _ x v h; omega
  · exact h

/-- **The crossing of a colour letter with the string of a list of ports from its right carries the position at the
letter `j` of its source to the letter `j + 1` of its target**, at a reading whose letters carry positions. -/
theorem crossLeftRev_letterVal (hactOne : ∀ t, act t 1 = 1) (s c : Bool) :
    ∀ (qs : List (ℕ × Bool)), (∀ q ∈ qs, q.1 < Cat.n1 ws) → ∀ (ρ : H) (vb tb o : ℕ) (y t : List (Fin d))
      (σ : TSel P.R.readerCount),
      LettersOK T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF
        (plusPasses (Cat.plusProgram ws)) tabTurns ρ (Cat.crossLeftRev ws s c qs) vb tb o y t σ →
      ∀ j < railPortsLen Cat ws qs, ∀ v : ℕ,
      (((runSrc (Cat.plusProgram ws) (Cat.crossLeftRev ws s c qs) o).getD j letDflt).1, v) ∈
        letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ
          (Cat.crossLeftRev ws s c qs) vb tb o y t σ →
      (((runTgt (Cat.plusProgram ws) (Cat.crossLeftRev ws s c qs) o).getD (j + 1) letDflt).1, v) ∈
        letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ
          (Cat.crossLeftRev ws s c qs) vb tb o y t σ
  | [], _, _, _, _, _, _, _, _, _, j, hj, _, _ => by simp [railPortsLen] at hj
  | q :: rest, hq, ρ, vb, tb, o, y, t, σ, hLO, j, hj, v, hv => by
      have hq1 := hq q List.mem_cons_self
      have hqr : ∀ q' ∈ rest, q'.1 < Cat.n1 ws := fun q' h => hq q' (List.mem_cons_of_mem _ h)
      have hcolL := Cat.colourLetter_mem s c
      have hsrcW : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c true, false) =
          portWordAt (Cat.plusProgram ws) q ++ [Cat.colourLetter s c] := by
        simp [portWordAt, Cat.word_catAddr ws q.1 hq1, word_portNode (Cat := Cat) (ws := ws) hq1 q.2]
      have htgtW : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c false, false) =
          Cat.colourLetter s c :: portWordAt (Cat.plusProgram ws) q := by
        simp [portWordAt, Cat.word_catAddr ws q.1 hq1, word_portNode (Cat := Cat) (ws := ws) hq1 q.2]
      have hcol : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s c)).length = 1 := by
        simp [PlusCatalogue.colourPort, portWordAt, Cat.word_leafAddr ws _ hcolL]
      have hinR := inLen_crossLeftRev Cat ws s c hcol rest (fun q' h => by
        have h1 := hqr q' h
        simp [portWordAt, Cat.word_catAddr ws q'.1 h1, word_portNode (Cat := Cat) (ws := ws) h1 q'.2])
      have houtR := length_outLettersC_crossLeftRev Cat ws s c rest hqr
      have hW := railPortsLen_reverse Cat ws rest
      set S1 : CExpr P.R.signature := .tensor (Cat.idPorts ws rest.reverse) (Cat.crossLeft1 ws s c q) with hS1
      set S2 : CExpr P.R.signature := .tensor (Cat.crossLeftRev ws s c rest) (.identity q) with hS2
      have eC : Cat.crossLeftRev ws s c (q :: rest) = .comp S1 S2 := rfl
      rw [eC] at hLO hv ⊢
      have hocc2 : OccFree S2 = true := by
        simp only [hS2, OccFree, occFree_of_cexprNoVars _ (cexprNoVars_crossLeftRev Cat ws s c rest), Bool.true_and]
      have hmv : ∀ k, movesPerm (((compMoves T code act inProgram outP P.X (Cat.plusProgram ws) ρ (.comp S1 S2) vb y).getD 0
          fun _ => []) k) = 1 := fun k =>
        movesPerm_srcMoves_occFree T code act inProgram outP P.X (Cat.plusProgram ws) hactOne S2 hocc2 ρ _ y k
      have lI : (runSrc (Cat.plusProgram ws) (Cat.idPorts ws rest.reverse) o).length = railPortsLen Cat ws rest := by
        rw [runSrc_idPortsR, length_runTgt_idPortsR, hW]
      have lIt : (runTgt (Cat.plusProgram ws) (Cat.idPorts ws rest.reverse) o).length = railPortsLen Cat ws rest := by
        rw [length_runTgt_idPortsR, hW]
      have lR : ∀ o', (runSrc (Cat.plusProgram ws) (Cat.crossLeftRev ws s c rest) o').length =
          railPortsLen Cat ws rest + 1 := fun o' => by rw [length_runSrc, hinR]
      have lRt : ∀ o', (runTgt (Cat.plusProgram ws) (Cat.crossLeftRev ws s c rest) o').length =
          railPortsLen Cat ws rest + 1 := fun o' => by rw [length_runTgt_out P.X, houtR]
      have hsplit : railPortsLen Cat ws (q :: rest) = railPortsLen Cat ws rest + (portWordAt (Cat.plusProgram ws) q).length := by
        simp [railPortsLen]; omega
      have hband := band_mem ρ (.comp S1 S2) vb tb o y t σ hLO 0
        ((runTgt (Cat.plusProgram ws) S1 o).map Prod.fst)
        ((runSrc (Cat.plusProgram ws) S2 (o + leafCount S1)).map Prod.fst) rfl
      by_cases hjr : j < railPortsLen Cat ws rest
      · -- a letter of the identity of the other ports
        have hx : ((runSrc (Cat.plusProgram ws) (.comp S1 S2) o).getD j letDflt) =
            (runTgt (Cat.plusProgram ws) S1 o).getD j letDflt := by
          simp only [runSrc, runTgt, hS1]
          rw [getD_append_lt_L _ _ (by rw [lI]; exact hjr), getD_append_lt_L _ _ (by rw [lIt]; exact hjr),
            runSrc_idPortsR]
        rw [hx] at hv
        obtain ⟨v', h1, h2⟩ := hband j _ _ (getElem?_map_fst_of (by simp [hS1, runTgt, lIt]; omega))
          (getElem?_map_fst_of (by simp [hS2, runSrc, lR]; omega))
        have e := letterVal_unique ρ _ vb tb o y t σ hLO _ v' v h1 hv
        rw [hmv, Equiv.Perm.one_apply, e] at h2
        have hx' : (runSrc (Cat.plusProgram ws) S2 (o + leafCount S1)).getD j letDflt =
            (runSrc (Cat.plusProgram ws) (Cat.crossLeftRev ws s c rest) (o + leafCount S1)).getD j letDflt := by
          simp only [hS2, runSrc]; rw [getD_append_lt_L _ _ (by rw [lR]; omega)]
        rw [hx'] at h2
        have hmem := getD_mem_of_ltL (l := runSrc (Cat.plusProgram ws) (Cat.crossLeftRev ws s c rest) (o + leafCount S1))
          (k := j) (by rw [lR]; omega)
        have hr := runSrc_range (Cat.plusProgram ws) _ _ _ hmem
        have h3 := mem_letterVals_tensor_left Cat ws (mem_letterVals_comp_right Cat ws h2 (by omega)) (by omega)
        have ih := crossLeftRev_letterVal hactOne s c rest hqr _ _ _ _ y t _ hLO.2.2.2.1 j hjr v h3
        have hy : (runTgt (Cat.plusProgram ws) (.comp S1 S2) o).getD (j + 1) letDflt =
            (runTgt (Cat.plusProgram ws) (Cat.crossLeftRev ws s c rest) (o + leafCount S1)).getD (j + 1) letDflt := by
          simp only [runTgt, hS2]; rw [getD_append_lt_L _ _ (by rw [lRt]; omega)]
        rw [hy]
        simp only [letterVals]
        exact List.mem_append_right _ (List.mem_append_left _ ih)
      · -- a letter of the port crossed
        have hi : j - railPortsLen Cat ws rest < (portWordAt (Cat.plusProgram ws) q).length := by omega
        set i := j - railPortsLen Cat ws rest with hidef
        set oc := o + leafCount (Cat.idPorts ws rest.reverse) with hoc
        have hx : ((runSrc (Cat.plusProgram ws) (.comp S1 S2) o).getD j letDflt).1 = (oc, i) := by
          simp only [runSrc, hS1, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram]
          rw [getD_append_ge_L _ _ (by rw [lI]; omega), lI, getD_lettersAt _ _ _ (by rw [hsrcW]; simp; omega)]
        rw [hx] at hv
        have hleaf : (oc, CExpr.table Cat.crossLabel (Cat.catAddr ws q.1 q.2 s c true, false)
            (Cat.catAddr ws q.1 q.2 s c false, false)) ∈ leavesFrom (.comp S1 S2) o := by
          simp [leavesFrom, hS1, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, hoc]
        have htc : tableCont (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c true, false)
            (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c true, false)).length (i + 1) = i := by
          unfold tableCont
          simp only [Bool.false_eq_true, ↓reduceIte, Cat.node_catAddr ws q.1 hq1, Cat.word_leafAddr ws _ hcolL,
            List.length_singleton, hsrcW, List.length_append]
          rw [show i + 1 + ((portWordAt (Cat.plusProgram ws) q).length + 1) - 1 =
            i + ((portWordAt (Cat.plusProgram ws) q).length + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨v', h1, h2⟩ := cross_mem ρ (.comp S1 S2) vb tb o y t σ hLO oc _ _ _ hleaf (i + 1)
          (by rw [htgtW]; simp; omega) ⟨by omega, by rw [htc]; omega⟩
        rw [htc] at h1
        have e := letterVal_unique ρ _ vb tb o y t σ hLO _ v' v h1 hv
        rw [e] at h2
        obtain ⟨v'', h3, h4⟩ := hband (railPortsLen Cat ws rest + (i + 1)) _ _
          (getElem?_map_fst_of (by simp [hS1, runTgt, lIt, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, htgtW]; omega))
          (getElem?_map_fst_of (by simp [hS2, runSrc, lR, lettersAt]; omega))
        have hT1 : ((runTgt (Cat.plusProgram ws) S1 o).getD (railPortsLen Cat ws rest + (i + 1)) letDflt).1 =
            (oc, (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c true, false)).length + (i + 1)) := by
          simp only [runTgt, hS1, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram]
          rw [getD_append_ge_L _ _ (by rw [lIt]; omega), lIt,
            show railPortsLen Cat ws rest + (i + 1) - railPortsLen Cat ws rest = i + 1 by omega]
          have hi1 : i + 1 < (portWordAt (Cat.plusProgram ws) q).length + 1 := by omega
          simp [List.getD_eq_getElem?_getD, htgtW, hoc, hi1]
        rw [hT1] at h3
        have e2 := letterVal_unique ρ _ vb tb o y t σ hLO _ v'' v h3 h2
        rw [hmv, Equiv.Perm.one_apply, e2] at h4
        have hS2l : ((runSrc (Cat.plusProgram ws) S2 (o + leafCount S1)).getD
            (railPortsLen Cat ws rest + (i + 1)) letDflt).1 =
            ((runTgt (Cat.plusProgram ws) (.comp S1 S2) o).getD (j + 1) letDflt).1 := by
          simp only [runSrc, runTgt, hS2]
          rw [getD_append_ge_L _ _ (by rw [lR]; omega), getD_append_ge_L _ _ (by rw [lRt]; omega), lR, lRt,
            show railPortsLen Cat ws rest + (i + 1) - (railPortsLen Cat ws rest + 1) = i by omega,
            show j + 1 - (railPortsLen Cat ws rest + 1) = i by omega]
        rw [← hS2l]
        exact h4

theorem mem_letterVals_comp_left {ρ : H} {f g : CExpr P.R.signature} {vb tb o : ℕ} {y t : List (Fin d)}
    {σ : TSel P.R.readerCount} {x : ℕ × ℕ} {v : ℕ}
    (h : (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ
      (.comp f g) vb tb o y t σ) (hx : x.1 < o + leafCount f) :
    (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ f vb tb o y t
      σ := by
  simp only [letterVals, List.mem_append] at h
  rcases h with h | h
  · exact h
  · have := letterVals_range _ g _ _ _ y t _ x v h; omega

theorem letterVals_comp_left_of {ρ : H} {f g : CExpr P.R.signature} {vb tb o : ℕ} {y t : List (Fin d)}
    {σ : TSel P.R.readerCount} {x : ℕ × ℕ} {v : ℕ}
    (h : (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ f vb tb o y
      t σ) :
    (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ
      (.comp f g) vb tb o y t σ := by
  simp only [letterVals]; exact List.mem_append_left _ h

theorem letterVals_tensor_right_of {ρ : H} {f g : CExpr P.R.signature} {vb tb o : ℕ} {y t : List (Fin d)}
    {σ : TSel P.R.readerCount} {x : ℕ × ℕ} {v : ℕ}
    (h : (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ g
      (vb + nVars f) (tb + nTurns P.X (Cat.plusProgram ws) letterCup f) (o + leafCount f) y t
      (σ.drop (inLen (Cat.plusProgram ws) f))) :
    (x, v) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ
      (.tensor f g) vb tb o y t σ := by
  simp only [letterVals]; exact List.mem_append_right _ h

set_option maxHeartbeats 4000000 in
/-- **The position at an output of occurrences of a detached tree is that of its identity leg**: at a reading of the
expansion of a detached tree whose letters carry positions, an output letter whose origin is the output of an
occurrence is the letter of an identity leaf of the tree (its backward identity leg), and the position at the output
there is the position at the letter of that leg, carried along the rail unmoved. -/
theorem pub_detached_root (hactOne : ∀ t, act t 1 = 1) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    (s : Bool) (Y : List (ℕ × Bool)) (hY : ∀ q ∈ Y, q.1 < Cat.n1 ws)
    {incl one tm two : CExpr P.R.signature} (pCv pC pCv' : ℕ × Bool)
    (hpCv : (portWordAt (Cat.plusProgram ws) pCv).length = 1)
    (hpCv' : (portWordAt (Cat.plusProgram ws) pCv').length = 1)
    (htwoI : inLen (Cat.plusProgram ws) two = 2) (htwoO : (outLettersC P.X (Cat.plusProgram ws) two).length = 0)
    (hTS : TablesShape P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) tabSteps tm)
    (hLeg : LegOut P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) tabSteps tm)
    (hout : (outLettersC P.X (Cat.plusProgram ws) tm).length = railPortsLen Cat ws Y)
    (ρ : H) (y t : List (Fin d)) (σ : TSel P.R.readerCount) (k : ℕ)
    (hk : k < (outLettersC P.X (Cat.plusProgram ws) tm).length)
    (hrailO : ∀ vb tb, (outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws))
      (.comp (.tensor (.identity pCv') (Cat.crossLeft ws s false Y)) (.tensor two (Cat.idPorts ws Y))) vb tb).getD k
        .occOut = .inp (k + 1))
    (hLO : LettersOK T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF
      (plusPasses (Cat.plusProgram ws)) tabTurns ρ
      (.comp incl (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC)))
        (.comp (.tensor (.identity pCv') (Cat.crossLeft ws s false Y)) (.tensor two (Cat.idPorts ws Y))))) 0 0 0 y t σ)
    (ho : (outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws))
      (.comp incl (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC)))
        (.comp (.tensor (.identity pCv') (Cat.crossLeft ws s false Y)) (.tensor two (Cat.idPorts ws Y))))) 0 0).getD k
        .occOut = .occOut) :
    ∃ (ol : ℕ) (q : ℕ × Bool), (ol, CExpr.identity q) ∈ leavesFrom
      (.comp incl (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC)))
        (.comp (.tensor (.identity pCv') (Cat.crossLeft ws s false Y)) (.tensor two (Cat.idPorts ws Y))))) 0 ∧
      ∀ w, ((ol, 0), w) ∈ letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ
        (.comp incl (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC)))
          (.comp (.tensor (.identity pCv') (Cat.crossLeft ws s false Y)) (.tensor two (Cat.idPorts ws Y))))) 0 0 0 y t σ →
      P.R.posOf (flowAt T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ
        (.comp incl (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC)))
          (.comp (.tensor (.identity pCv') (Cat.crossLeft ws s false Y)) (.tensor two (Cat.idPorts ws Y))))) 0 0 y t σ)
        k = w := by
  set CL := Cat.crossLeft ws s false Y with hCL
  set MID : CExpr P.R.signature := .tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC)) with hMID
  set RL : CExpr P.R.signature := .tensor (.identity pCv') CL with hRL
  set RR : CExpr P.R.signature := .tensor two (Cat.idPorts ws Y) with hRR
  set E : CExpr P.R.signature := .comp MID (.comp RL RR) with hE
  have hoccCL : OccFree CL = true := occFree_of_cexprNoVars _ (cexprNoVars_crossLeft Cat ws s false Y)
  have hocc : OccFree RL = true := by simp only [hRL, OccFree, hoccCL, Bool.true_and]
  -- the origin at the output is that of the tree
  have lT := length_outOrigins_shape P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) tabSteps tm
  have hMIDo : ∀ vb tb, (outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) MID vb tb).getD
      (k + 1) .occOut = PosSrc.shiftInp (inLen (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) pCv))
        (PosSrc.through (outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) one
          (vb + 0) (tb + nTurns P.X (Cat.plusProgram ws) letterCup (.identity pCv)))
          ((outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) tm
            (vb + nVars (CExpr.identity (S := P.R.signature) pCv) + nVars one)
            (tb + nTurns P.X (Cat.plusProgram ws) letterCup (.identity pCv) +
              nTurns P.X (Cat.plusProgram ws) letterCup one)).getD k .occOut)) := by
    intro vb tb
    simp only [hMID, outOrigins]
    rw [getD_append_ge_P _ _ (by simp [hpCv]), getD_map_shiftInp_P]
    simp only [List.length_map, List.length_range, hpCv, Nat.add_sub_cancel]
    rw [getD_append_lt_P _ _ (by rw [List.length_map, lT _ _ hTS]; exact hk), getD_map_through_P]
    simp [nVars, CExpr.varKinds]
  have e1 : outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) (.comp incl E) 0 0 =
      (outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) E (0 + nVars incl)
        (0 + nTurns P.X (Cat.plusProgram ws) letterCup incl)).map
        (PosSrc.through (outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) incl 0 0)) :=
    rfl
  have e2 : ∀ vb tb, outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) E vb tb =
      (outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) (.comp RL RR)
        (vb + nVars MID) (tb + nTurns P.X (Cat.plusProgram ws) letterCup MID)).map
        (PosSrc.through (outOrigins P.X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) MID vb tb)) :=
    fun _ _ => rfl
  rw [e1, getD_map_through_P, e2, getD_map_through_P, hrailO,
    show ∀ (A : List PosSrc) (j : ℕ), PosSrc.through A (.inp j) = A.getD j .occOut from fun _ _ => rfl, hMIDo] at ho
  obtain ⟨hni, hleg⟩ := hLeg hTS (0 + leafCount incl + leafCount (CExpr.identity (S := P.R.signature) pCv) +
    leafCount one) _ _ k hk
  rw [through_ni_P _ (hni), shiftInp_ni_P _ hni, through_ni_P _ hni] at ho
  obtain ⟨ol, q, hm, hr⟩ := hleg ho
  have hm' := hm
  simp only [Nat.zero_add] at hm'
  refine ⟨ol, q, by simp [hE, hMID, leavesFrom, hm'], fun w hw => ?_⟩
  set oE := 0 + leafCount incl with hoE
  set oT := 0 + leafCount incl + leafCount (CExpr.identity (S := P.R.signature) pCv) + leafCount one with hoT
  set oR := oE + leafCount MID with hoR
  have hmemT : ((ol, 0), false) ∈ runTgt (Cat.plusProgram ws) tm oT := List.mem_of_getElem? hr
  have hrT := runTgt_range (Cat.plusProgram ws) tm oT _ hmemT
  have lTt : (runTgt (Cat.plusProgram ws) tm oT).length = (outLettersC P.X (Cat.plusProgram ws) tm).length := length_runTgt_out P.X (Cat.plusProgram ws) tm oT
  have hCLrev : CL = Cat.crossLeftRev ws s false Y.reverse := rfl
  have hYr : ∀ q' ∈ Y.reverse, q'.1 < Cat.n1 ws := fun q' h => hY q' (List.mem_reverse.mp h)
  have lCLs : ∀ o', (runSrc (Cat.plusProgram ws) CL o').length = railPortsLen Cat ws Y + 1 := by
    intro o'
    rw [length_runSrc, hCLrev, inLen_crossLeftRev Cat ws s false (by
      simp [PlusCatalogue.colourPort, portWordAt, Cat.word_leafAddr ws _ (Cat.colourLetter_mem s false)]) _ (fun q' h => by
        have h1 := hYr q' h
        simp [portWordAt, Cat.word_catAddr ws q'.1 h1, word_portNode (Cat := Cat) (ws := ws) h1 q'.2]),
      railPortsLen_reverse]
  have lCLt : ∀ o', (runTgt (Cat.plusProgram ws) CL o').length = railPortsLen Cat ws Y + 1 := by
    intro o'
    rw [length_runTgt_out P.X, hCLrev, length_outLettersC_crossLeftRev Cat ws s false _ hYr, railPortsLen_reverse]
  have hkY : k < railPortsLen Cat ws Y := by rw [← hout]; exact hk
  -- the band from the tree to the rail
  have hwE := mem_letterVals_comp_right Cat ws hw (by simp only at hrT ⊢; omega)
  have hLOE := hLO.2.2
  obtain ⟨v, h1, h2⟩ := band_mem ρ E _ _ oE y t _ hLOE 0 ((runTgt (Cat.plusProgram ws) MID oE).map Prod.fst)
    ((runSrc (Cat.plusProgram ws) (.comp RL RR) oR).map Prod.fst) rfl (k + 1) (ol, 0)
    ((runSrc (Cat.plusProgram ws) CL (oR + 1)).getD k letDflt).1
    (by
      simp only [hMID, runTgt, List.map_append, List.length_map]
      rw [List.getElem?_append_right (by simp [lettersAt, hpCv]), List.getElem?_append_left (by
        simp only [List.length_map, lettersAt, List.length_range, hpCv]; rw [lTt]; omega)]
      have hr' : (runTgt (Cat.plusProgram ws) tm (oE + leafCount (CExpr.identity (S := P.R.signature) pCv) +
          leafCount one))[k]? = some ((ol, 0), false) := hr
      simp only [lettersAt, List.length_map, List.length_range, hpCv, Nat.add_sub_cancel, List.getElem?_map, hr',
        Option.map_some])
    (by
      simp only [hRL, runSrc, List.map_append]
      rw [List.getElem?_append_right (by simp [lettersAt, hpCv']), getElem?_map_fst_of (by rw [lCLs]; omega)]
      simp [lettersAt, hpCv', leafCount])
  have e₁ := letterVal_unique ρ E _ _ oE y t _ hLOE _ v w h1 hwE
  have hmv : movesPerm (((compMoves T code act inProgram outP P.X (Cat.plusProgram ws) ρ E (0 + nVars incl) y).getD 0 fun _ => []) (k + 1))
      = 1 := by
    show movesPerm (srcMoves T code act inProgram outP P.X (Cat.plusProgram ws) ρ (.comp RL RR) _ y (k + 1)) = 1
    exact movesPerm_srcMoves_occFree T code act inProgram outP P.X (Cat.plusProgram ws) hactOne RL hocc ρ _ y (k + 1)
  rw [hmv, Equiv.Perm.one_apply, e₁] at h2
  have hmemS := getD_mem_of_ltL (l := runSrc (Cat.plusProgram ws) CL (oR + 1)) (k := k) (by rw [lCLs]; omega)
  have hrS := runSrc_range (Cat.plusProgram ws) CL (oR + 1) _ hmemS
  have hlRL : leafCount RL = 1 + leafCount CL := by simp [hRL, leafCount]
  have h3 := mem_letterVals_comp_right Cat ws h2 (by omega)
  have h4 := mem_letterVals_comp_left Cat ws h3 (by rw [hlRL]; omega)
  have h5 := mem_letterVals_tensor_right Cat ws h4 (by simp only [leafCount]; omega)
  have h6 := crossLeftRev_letterVal Cat ws hactOne s false Y.reverse hYr ρ _ _ _ y t _ hLOE.2.2.2.1.2.2 k
    (by rw [railPortsLen_reverse]; exact hkY) w h5
  have hL := letterVals_comp_left_of Cat ws (g := RR) (letterVals_tensor_right_of Cat ws h6)
  have lTwo : ∀ o', (runSrc (Cat.plusProgram ws) two o').length = 2 := fun o' => by rw [length_runSrc, htwoI]
  have lTwoT : ∀ o', (runTgt (Cat.plusProgram ws) two o').length = 0 := fun o' => by rw [length_runTgt_out P.X, htwoO]
  have lIP : ∀ o', (runSrc (Cat.plusProgram ws) (Cat.idPorts ws Y) o').length = railPortsLen Cat ws Y := fun o' => by
    rw [runSrc_idPortsR, length_runTgt_idPortsR]
  obtain ⟨v₂, h7, h8⟩ := band_mem ρ (.comp RL RR) _ _ oR y t _ hLOE.2.2 0 ((runTgt (Cat.plusProgram ws) RL oR).map Prod.fst)
    ((runSrc (Cat.plusProgram ws) RR (oR + leafCount RL)).map Prod.fst) rfl (k + 2)
    ((runTgt (Cat.plusProgram ws) CL (oR + 1)).getD (k + 1) letDflt).1
    ((runSrc (Cat.plusProgram ws) (Cat.idPorts ws Y) (oR + leafCount RL + leafCount two)).getD k letDflt).1
    (by
      simp only [hRL, runTgt, List.map_append]
      rw [List.getElem?_append_right (by simp [lettersAt, hpCv'])]
      simp only [List.length_map, lettersAt, List.length_range, hpCv']
      rw [show k + 2 - 1 = k + 1 by omega, getElem?_map_fst_of (by rw [lCLt]; omega)]
      simp [leafCount])
    (by
      simp only [hRR, runSrc, List.map_append]
      rw [List.getElem?_append_right (by simp [lTwo])]
      simp only [List.length_map, lTwo]
      rw [show k + 2 - 2 = k by omega, getElem?_map_fst_of (by rw [lIP]; omega)])
  have e₂ := letterVal_unique ρ (.comp RL RR) _ _ oR y t _ hLOE.2.2 _ v₂ w h7 hL
  have hmv₂ : movesPerm (((compMoves T code act inProgram outP P.X (Cat.plusProgram ws) ρ (.comp RL RR) (0 + nVars incl + nVars MID) y).getD
      0 fun _ => []) (k + 2)) = 1 := by
    show movesPerm (srcMoves T code act inProgram outP P.X (Cat.plusProgram ws) ρ RR _ y (k + 2)) = 1
    simp only [hRR, srcMoves, htwoI, show ¬ (k + 2 < 2) by omega, if_false, Nat.add_sub_cancel]
    exact movesPerm_srcMoves_occFree T code act inProgram outP P.X (Cat.plusProgram ws) hactOne _
      (occFree_of_cexprNoVars _ (cexprNoVars_idPorts Cat ws Y)) ρ _ y k
  rw [hmv₂, Equiv.Perm.one_apply, e₂] at h8
  have h9 : (((runSrc (Cat.plusProgram ws) (Cat.idPorts ws Y) (oR + leafCount RL + leafCount two)).getD k letDflt).1, w) ∈
      letterVals T hreaders code act inProgram outP P.X (Cat.plusProgram ws) letterCup couponOutL tabF ρ (.comp incl E) 0 0 0 y t σ := by
    simp only [letterVals]
    exact List.mem_append_right _ (List.mem_append_right _ h8)
  have hlenD : k < (runTgt (Cat.plusProgram ws) (.comp incl E) 0).length := by
    simp only [hE, hRR, runTgt, List.length_append, lTwoT, length_runTgt_idPortsR]; omega
  have hT := tgtVal_mem ρ (.comp incl E) 0 0 0 y t σ hLO k hlenD
  have hTk : ((runTgt (Cat.plusProgram ws) (.comp incl E) 0).getD k letDflt).1 =
      ((runSrc (Cat.plusProgram ws) (Cat.idPorts ws Y) (oR + leafCount RL + leafCount two)).getD k letDflt).1 := by
    simp only [hE, hRR, runTgt]
    rw [getD_append_ge_L _ _ (by rw [lTwoT]; omega), lTwoT, Nat.sub_zero, runSrc_idPortsR]
  rw [hTk] at hT
  exact letterVal_unique ρ (.comp incl E) 0 0 0 y t σ hLO _ _ _ hT h9

end Chain

end Rail

end SymPlGH.Paper.Section14Record
