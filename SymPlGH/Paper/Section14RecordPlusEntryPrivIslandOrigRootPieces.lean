module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKitPieces
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRoot
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables

/-!
# The origins of the rail of a detached tree (Section 14.10; proof of Lemma 14.23)

* The identity on a list of ports has the input letters as origins, unframed (`outFlowL_idPorts`).
* The crossing of a colour letter with the string of a list of ports from its right, `Y A → A Y`, read with the origins
  of the tables of `D⁺`, has at the letter `j + 1` of its target the letter `j` of its source as origin, unframed
  (`outFlowL_crossLeftRev`): every crossing of one port passes the letters of the port, and every arm moved there is
  moved by an arm without occurrence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}

/-- The number of letters of the string of a list of ports. -/
def railPortsLen (ps : List (ℕ × Bool)) : ℕ := (ps.map fun p => (portWordAt (Cat.plusProgram ws) p).length).sum

theorem railPortsLen_reverse (ps : List (ℕ × Bool)) : railPortsLen Cat ws ps.reverse = railPortsLen Cat ws ps := by
  simp [railPortsLen, List.map_reverse, List.sum_reverse]

/-- **The identity on a list of ports has the input letters as origins**, unframed. -/
theorem outFlowL_idPorts (hactOne : ∀ t, act t 1 = 1) (ρ : H) (y : List (Fin d)) :
    ∀ (ps : List (ℕ × Bool)) (vb tb : ℕ),
      (outFlowL T code act inProgram outP X (Cat.plusProgram ws) letterCup tabOrig ρ (Cat.idPorts ws ps) vb tb y).length =
        railPortsLen Cat ws ps ∧
      ∀ k < railPortsLen Cat ws ps,
        (outFlowL T code act inProgram outP X (Cat.plusProgram ws) letterCup tabOrig ρ (Cat.idPorts ws ps) vb tb y).getD k
          FOrig.dflt = (.inp k, 1)
  | [], _, _ => by
      refine ⟨by simp [PlusCatalogue.idPorts, outFlowL, railPortsLen, portWordAt, Cat.word_emptyAddr ws], fun k hk => ?_⟩
      simp [railPortsLen] at hk
  | [p], _, _ => by
      refine ⟨by simp [PlusCatalogue.idPorts, outFlowL, railPortsLen], fun k hk => ?_⟩
      simp only [railPortsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
      simp only [PlusCatalogue.idPorts, outFlowL]
      exact FOrig.getD_map_plain_inp _ _ hk
  | p :: q :: ps, vb, tb => by
      have ih := outFlowL_idPorts hactOne ρ y (q :: ps) (vb + nVars (CExpr.identity (S := P.R.signature) p))
        (tb + nTurns X (Cat.plusProgram ws) letterCup (.identity p))
      have hsplit : railPortsLen Cat ws (p :: q :: ps) = (portWordAt (Cat.plusProgram ws) p).length +
          railPortsLen Cat ws (q :: ps) := by simp [railPortsLen]
      have hocc : OccFree (Cat.idPorts ws (q :: ps)) = true :=
        occFree_of_cexprNoVars _ (cexprNoVars_idPorts Cat ws _)
      show (outFlowL T code act inProgram outP X (Cat.plusProgram ws) letterCup tabOrig ρ
          (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) vb tb y).length = _ ∧ ∀ k < _,
        (outFlowL T code act inProgram outP X (Cat.plusProgram ws) letterCup tabOrig ρ
          (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) vb tb y).getD k FOrig.dflt = _
      simp only [outFlowL]
      refine ⟨by simp [ih.1, hsplit], fun k hk => ?_⟩
      rw [armMove_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _ _ hocc]
      by_cases hkp : k < (portWordAt (Cat.plusProgram ws) p).length
      · rw [FOrig.getD_appendO_left _ _ (by simpa using hkp), FOrig.getD_map_move,
          FOrig.getD_map_plain_inp _ _ hkp]
        simp [FOrig.move]
      · rw [FOrig.getD_appendO_right _ _ (by simp; omega), FOrig.getD_map_shiftInpF, List.length_map,
          List.length_map, List.length_range, ih.2 _ (by omega)]
        simp only [FOrig.shiftInp, PosSrc.shiftInp, inLen]
        congr 2
        omega

theorem inLen_idPorts : ∀ ps : List (ℕ × Bool), inLen (Cat.plusProgram ws) (Cat.idPorts ws ps) = railPortsLen Cat ws ps
  | [] => by simp [PlusCatalogue.idPorts, inLen, railPortsLen, portWordAt, Cat.word_emptyAddr ws]
  | [p] => by simp [PlusCatalogue.idPorts, inLen, railPortsLen]
  | p :: q :: ps => by
      show inLen (Cat.plusProgram ws) (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) = _
      rw [inLen, inLen_idPorts (q :: ps)]
      simp [inLen, railPortsLen]

theorem inLen_crossLeftRev (s c : Bool) (hcol : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s c)).length = 1) :
    ∀ qs : List (ℕ × Bool), (∀ q ∈ qs,
      (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c true, false)).length =
        (portWordAt (Cat.plusProgram ws) q).length + 1) →
      inLen (Cat.plusProgram ws) (Cat.crossLeftRev ws s c qs) = railPortsLen Cat ws qs + 1
  | [], _ => by simp [PlusCatalogue.crossLeftRev, inLen, railPortsLen, hcol]
  | q :: rest, hq => by
      simp only [PlusCatalogue.crossLeftRev, inLen, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram]
      rw [inLen_idPorts, railPortsLen_reverse, hq q List.mem_cons_self]
      simp [railPortsLen]; omega

/-- **The crossing of a colour letter with the string of a list of ports given in reverse order** (from its right,
`Y A → A Y`), read with the origins of the tables of `D⁺`, has at the letter `j + 1` of its target the letter `j` of
its source as origin, unframed, when the crossing of every port reads `Y A` and writes `A Y`. -/
theorem outFlowL_crossLeftRev (hactOne : ∀ t, act t 1 = 1) (s c : Bool) (ρ : H) (y : List (Fin d)) :
    ∀ (qs : List (ℕ × Bool)),
      (∀ q ∈ qs, portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c false, false) =
        Cat.colourLetter s c :: portWordAt (Cat.plusProgram ws) q) →
      (∀ q ∈ qs, (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c true, false)).length =
        (portWordAt (Cat.plusProgram ws) q).length + 1) →
      (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s c)).length = 1 →
      ∀ (vb tb : ℕ),
      (outFlowL T code act inProgram outP X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) ρ
        (Cat.crossLeftRev ws s c qs) vb tb y).length = railPortsLen Cat ws qs + 1 ∧
      ∀ j < railPortsLen Cat ws qs,
        (outFlowL T code act inProgram outP X (Cat.plusProgram ws) letterCup (plusTabOrig (Cat.plusProgram ws)) ρ
          (Cat.crossLeftRev ws s c qs) vb tb y).getD (j + 1) FOrig.dflt = (.inp j, 1)
  | [], _, _, hcol, _, _ => by
      refine ⟨by simp [PlusCatalogue.crossLeftRev, outFlowL, railPortsLen, hcol], fun j hj => ?_⟩
      simp [railPortsLen] at hj
  | q :: rest, hq, hqT, hcol, vb, tb => by
      have hqw := hq q List.mem_cons_self
      have hinR := inLen_crossLeftRev Cat ws s c hcol rest (fun q' h => hqT q' (List.mem_cons_of_mem _ h))
      have hip := outFlowL_idPorts Cat ws (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP)
        (X := X) (letterCup := letterCup) (tabOrig := plusTabOrig (Cat.plusProgram ws)) hactOne
      have hsplit : railPortsLen Cat ws (q :: rest) = railPortsLen Cat ws rest + (portWordAt (Cat.plusProgram ws) q).length := by
        simp [railPortsLen]; omega
      have hoccI : OccFree (CExpr.identity (S := P.R.signature) q) = true := rfl
      have hoccP : OccFree (Cat.crossLeft1 ws s c q) = true := rfl
      simp only [PlusCatalogue.crossLeftRev, outFlowL]
      rw [armMove_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _ _ hoccI,
        armMove_occFree T code act inProgram outP X (Cat.plusProgram ws) hactOne _ _ hoccP]
      have ihr := outFlowL_crossLeftRev hactOne s c (permLift (outP (.identity q)) ρ) y rest (fun q' h => hq q' (List.mem_cons_of_mem _ h))
        (fun q' h => hqT q' (List.mem_cons_of_mem _ h)) hcol
        (vb + nVars (CExpr.tensor (Cat.idPorts ws rest.reverse) (Cat.crossLeft1 ws s c q)))
        (tb + nTurns X (Cat.plusProgram ws) letterCup (.tensor (Cat.idPorts ws rest.reverse) (Cat.crossLeft1 ws s c q)))
      have hipr := hip (permLift (outP (Cat.crossLeft1 ws s c q)) ρ) y rest.reverse vb tb
      rw [railPortsLen_reverse] at hipr
      refine ⟨by simp [ihr.1, hsplit]; omega, fun j hj => ?_⟩
      rw [FOrig.getD_map_throughF]
      by_cases hjr : j < railPortsLen Cat ws rest
      · rw [FOrig.getD_appendO_left _ _ (by rw [List.length_map, ihr.1]; omega), FOrig.getD_map_move, ihr.2 j hjr]
        simp only [FOrig.move]
        rw [FOrig.through_inpF _ _ _ (.inp j, 1) (by
          rw [FOrig.getD_appendO_left _ _ (by rw [List.length_map, hipr.1]; exact hjr), FOrig.getD_map_move,
            hipr.2 j hjr]
          simp [FOrig.move])]
        simp
      · have hi : j - railPortsLen Cat ws rest < (portWordAt (Cat.plusProgram ws) q).length := by omega
        rw [FOrig.getD_appendO_right _ _ (by rw [List.length_map, ihr.1]; omega), FOrig.getD_map_shiftInpF,
          List.length_map, ihr.1, show j + 1 - (railPortsLen Cat ws rest + 1) = j - railPortsLen Cat ws rest by omega,
          FOrig.getD_map_plain_inp _ _ hi]
        simp only [FOrig.shiftInp, PosSrc.shiftInp]
        rw [FOrig.through_inpF _ _ _ (.inp j, 1) (by
          rw [FOrig.getD_appendO_right _ _ (by rw [List.length_map, hipr.1]; omega), FOrig.getD_map_shiftInpF,
            List.length_map, hipr.1, show j - railPortsLen Cat ws rest + inLen (Cat.plusProgram ws) (Cat.crossLeftRev ws s c rest) -
              railPortsLen Cat ws rest = j - railPortsLen Cat ws rest + 1 by rw [hinR]; omega]
          simp only [PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, outFlowL, FOrig.getD_table]
          rw [plusTabOrig_succ _ _ _ _ (by rw [hqw]; simpa using hi)]
          simp [FOrig.plain, PosSrc.shiftTurn, FOrig.shiftInp, PosSrc.shiftInp, inLen_idPorts, railPortsLen_reverse]
          omega)]
        simp

end SymPlGH.Paper.Section14Record
