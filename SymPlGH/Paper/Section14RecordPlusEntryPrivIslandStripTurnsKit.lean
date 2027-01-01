module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripCapChain
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTurnsAgree
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleCross

/-!
# The turn slots at a crossing node of `D⁺` agree with its strip table (Section 14.10, Lemma 14.47;
Lemma 14.37)

In `D⁺` the crossing table of the inverse crossing carries a turn slot and then its input letters (`plusTabOrig`), on a
source and a target one letter longer than the port, and its cap reads its slots when its word has letters. So at a
crossing node of `D⁺` whose links between turn slots hold at the public tuple, the first cup and the second cup carry
one value at every letter of `Yᵛ` (`slotVal_crossNodeC_cups`); with the second cup matched slot by slot to the strip
table, the turn slots at the crossing node agree with those of the strip table on the local tuples
(`stripTurnsAgree_plus`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {carries : Fin Q.R.signature.coupons → Bool} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {y : List (Fin d)}

/-- **The turn slots at a crossing node of `D⁺` agree with those of its strip table** (`StripTurnsAgree`,
Lemma 14.47): when the links between turn slots of the crossing node hold at the public tuple `tR` (its tables
carrying the origins of `plusTabOrig`, its caps reading their slots), and every slot of the second cup in the local tuple
carries the value of the slot of the strip table at the same place, the turn slots at the crossing node agree with
those of the strip table on the local tuples. -/
theorem stripTurnsAgree_plus (hactOne : ∀ t, act t 1 = 1) (cs : Bool) (Y : ℕ × Bool) (hY : Y.1 < Cat.n1 ws₀)
    (hcapR : CapsReadC X (Cat.plusProgram ws₀) letterCup (.cap Y)) (cj : CExpr Q.R.signature) (ρ : H) (vb tb : ℕ)
    (tR : List (Fin d))
    (hC : ClosedTurns T code act inProgram outP X (Cat.plusProgram ws₀) letterCup carries
      (plusTabOrig (Cat.plusProgram ws₀)) tabSteps ρ (Cat.crossNodeC ws₀ cs Y (Y.1, !Y.2) cj) vb tb y tR)
    {ws' : WordProgram} (l : ℕ) (pl w₂ w₀ : ℕ × Bool) (e : CExpr Q.R.signature) (mL : ℕ) (t' : List (Fin d))
    (he : inLen ws' e = mL) (hw₀ : (portWordAt ws' w₀).length = (portWordAt (Cat.plusProgram ws₀) Y).length)
    (h2 : ∀ k < 2 * (portWordAt (Cat.plusProgram ws₀) Y).length,
      TurnEq ((tR.drop tb).take (nTurns X (Cat.plusProgram ws₀) letterCup (Cat.crossNodeC ws₀ cs Y (Y.1, !Y.2) cj))) t'
        (2 * (portWordAt (Cat.plusProgram ws₀) Y).length + k) k) :
    StripTurnsAgree X (Cat.plusProgram ws₀) letterCup ws' (Cat.colourPort ws₀ cs false) Y (Y.1, !Y.2)
      (Cat.crossRight ws₀ cs false [Y]) l pl w₂ w₀ e mL
      ((tR.drop tb).take (nTurns X (Cat.plusProgram ws₀) letterCup (Cat.crossNodeC ws₀ cs Y (Y.1, !Y.2) cj))) t' := by
  refine stripTurnsAgree_of Cat ws₀ ws' cs Y _ l pl w₂ w₀ e mL _ t' he hw₀ h2 ?_
  intro j hj
  set m := (portWordAt (Cat.plusProgram ws₀) Y).length with hm
  set n := nTurns X (Cat.plusProgram ws₀) letterCup (Cat.crossNodeC ws₀ cs Y (Y.1, !Y.2) cj) with hn
  have hb : 2 * m + (m + j) < n := by
    obtain ⟨v, hv, -⟩ := h2 (m + j) (by omega)
    have := (List.getElem?_eq_some_iff.mp hv).1
    simp only [List.length_take, List.length_drop] at this
    omega
  have hcol := colourPort_length (Cat := Cat) (ws := ws₀) (Cat.colourLetter_mem cs false)
  have hsrc := catAddr_port_length (Cat := Cat) (ws := ws₀) hY cs false true
  have htgt := catAddr_port_length (Cat := Cat) (ws := ws₀) hY cs false false
  have htabL : (plusTabOrig (Cat.plusProgram ws₀) Cat.crossLabel (Cat.catAddr ws₀ Y.1 (!Y.2) cs false true, false)
      (Cat.catAddr ws₀ Y.1 (!Y.2) cs false false, false)).length = m + 1 := by
    simp only [plusTabOrig, List.length_cons, List.length_map, List.length_range, htgt]
    omega
  have htabC : ∀ i < m, (plusTabOrig (Cat.plusProgram ws₀) Cat.crossLabel
      (Cat.catAddr ws₀ Y.1 (!Y.2) cs false true, false) (Cat.catAddr ws₀ Y.1 (!Y.2) cs false false, false)).getD
      (1 + i) .occOut = .inp i := by
    intro i hi
    simp only [plusTabOrig, htgt, Nat.add_sub_cancel, show 1 + i = i + 1 by omega, List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  have hcapT : turnCoords X letterCup (Cat.plusProgram ws₀) (.cap Y) ≠ [] :=
    hcapR (by intro h0; rw [← List.length_eq_zero_iff] at h0; omega)
  have hcups := slotVal_crossNodeC_cups Cat ws₀ (X := X) (ws := Cat.plusProgram ws₀) (letterCup := letterCup)
    (carries := carries) (tabOrig := plusTabOrig (Cat.plusProgram ws₀)) (tabSteps := tabSteps) hactOne cs Y hcol
    htabL htabC hsrc hcapT (Y.1, !Y.2) cj ρ vb tb tR hC j hj
  rw [nTurns_identity_cup] at hcups
  rw [slotVal_slice _ _ _ _ (by omega), slotVal_slice _ _ _ _ hb, hcups]
  congr 1
  omega

end SymPlGH.Paper.Section14Record
