module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnNodes
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTree

/-!
# The far slots of a strip carry the values of the slots of its cup (Section 14.10, Lemma 14.47;
Lemma 14.37)

In the turn tuple read from an oracle at a crossing node of a tree of `D⁺`, the slots of the second cup (the cup of the
inverse crossing) come right after those of the identity of the colour wire and of the first cup; in the turn tuple
read at a strip, the slots of the strip table come first. So when the oracle value at the strip table has the slots of
the oracle value at the second cup, the slot of the crossing at the letter `k` of `Y` and the slot `k` of the strip
table carry one value (`turnEq_crossNodeC_strip`): the first clause of the agreement of the turn slots at a crossing
node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {Q : PlusData} (Cat : PlusCatalogue Q) {L : ExactFieldPresentation} {RA RA' : RecordDatum L} {d : ℕ}
  {hr : ∀ a, RA.readerCount a ≤ d} {hr' : ∀ a, RA'.readerCount a ≤ d} {A : SelAlg RA} {A' : SelAlg RA'}
  {O : ℕ → A.Sel} {O' : ℕ → A'.Sel} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {Qp : CExpr Q.R.signature → A.Sel → Prop}

theorem nTurns_identity_cup (cA Y : ℕ × Bool) :
    nTurns X ws letterCup (.tensor (.identity cA) (.cup Y)) = 2 * (portWordAt ws Y).length := by
  have := nTurns_cup X ws letterCup Y
  simp [nTurns, wordCoords, turnCoords] at this ⊢
  omega

/-- **Every slot of the cup of the inverse crossing of a crossing node and the slot of the strip table at the same place
carry one value** (Lemma 14.47): in the turn tuple read from an oracle fitting the crossing node, the slot
`nTurns (cA ⊗ cup Y) + k` is the slot `k` of the oracle value at the cup of the inverse crossing; when the oracle value
at the strip table has the slots of that value, it carries the value of the slot `k` of the turn tuple read at the
strip. -/
theorem turnEq_crossNodeC_strip2 (ws₀ : WordProgram) (cs : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature)
    (offP offQ : ℕ)
    (hfit : OracleFits (turnCoords X letterCup ws) A O Qp (Cat.crossNodeC ws₀ cs Y Yd cj) offP)
    (l : ℕ) (pl w₂ : ℕ × Bool) (rest : CExpr Q.R.signature)
    (hsel : selTurns hr' (A'.den (O' offQ)) = selTurns hr (A.den (O (offP + 2)))) :
    ∀ k < 2 * (portWordAt ws Y).length,
      TurnEq (oracleTurns hr A O (Cat.crossNodeC ws₀ cs Y Yd cj) offP)
        (oracleTurns hr' A' O' (.comp (.table l pl w₂) rest) offQ)
        (nTurns X ws letterCup (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cup Y)) + k) k := by
  intro k hk
  unfold PlusCatalogue.crossNodeC at hfit ⊢
  simp only [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
    PlusCatalogue.crossProgram] at hfit ⊢
  simp only [OracleFits, nWord] at hfit
  obtain ⟨⟨h0, h1⟩, ⟨⟨⟨⟨⟨h2, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfit
  have l0 : (selTurns hr (A.den (O offP))).length = 0 := by
    rw [length_selTurns, h0.1]; simp [turnCoords]
  have l1 : (selTurns hr (A.den (O (offP + 1)))).length = 2 * (portWordAt ws Y).length := by
    rw [length_selTurns, h1.1]
    simp [turnCoords, SymPlGH.Record.Direct.length_readsSlots, SymPlGH.Record.Direct.length_dualWord]
    omega
  have l2 : (selTurns hr (A.den (O (offP + 2)))).length = 2 * (portWordAt ws Y).length := by
    rw [length_selTurns, h2.1]
    simp [turnCoords, SymPlGH.Record.Direct.length_readsSlots, SymPlGH.Record.Direct.length_dualWord]
    omega
  have hk2 : k < (selTurns hr (A.den (O (offP + 2)))).length := by omega
  refine ⟨(selTurns hr (A.den (O (offP + 2))))[k], ?_, ?_⟩
  · rw [nTurns_identity_cup]
    simp only [oracleTurns, nWord, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    rw [show 2 * (portWordAt ws Y).length + k - (selTurns hr (A.den (O offP))).length -
        (selTurns hr (A.den (O (offP + 1)))).length = k by omega]
    rw [List.getElem?_append_left (by simpa [Nat.add_assoc] using hk2)]
    simp [Nat.add_assoc]
  · simp only [oracleTurns]
    rw [List.getElem?_append_left (by rw [hsel]; exact hk2), hsel, List.getElem?_eq_getElem hk2]

/-- **The slot of a crossing node at a letter of `Y` and the slot `k` of the strip table carry one value**: the first
clause of the agreement of the turn slots at a crossing node. -/
theorem turnEq_crossNodeC_strip (ws₀ : WordProgram) (cs : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature)
    (offP offQ : ℕ)
    (hfit : OracleFits (turnCoords X letterCup ws) A O Qp (Cat.crossNodeC ws₀ cs Y Yd cj) offP)
    (l : ℕ) (pl w₂ : ℕ × Bool) (rest : CExpr Q.R.signature)
    (hsel : selTurns hr' (A'.den (O' offQ)) = selTurns hr (A.den (O (offP + 2)))) :
    ∀ k < (portWordAt ws Y).length,
      TurnEq (oracleTurns hr A O (Cat.crossNodeC ws₀ cs Y Yd cj) offP)
        (oracleTurns hr' A' O' (.comp (.table l pl w₂) rest) offQ)
        (nTurns X ws letterCup (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cup Y)) + k) k :=
  fun k hk => turnEq_crossNodeC_strip2 Cat ws₀ cs Y Yd cj offP offQ hfit l pl w₂ rest hsel k (by omega)

theorem turnEq_left_of_slot {d : ℕ} {t u : List (Fin d)} {i j k : ℕ} (h : TurnEq t u j k) (hi : i < t.length)
    (e : slotVal t i = slotVal t j) : TurnEq t u i k := by
  obtain ⟨v, hv, hv'⟩ := h
  refine ⟨v, ?_, hv'⟩
  simp only [slotVal, hv, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at e
  rw [List.getElem?_eq_getElem hi]
  exact congrArg some (Fin.ext e)

/-- **The turn slots at a crossing node agree with those of its strip table** (`StripTurnsAgree`,
Lemma 14.47): in the turn tuples read from the oracles at the crossing node and at the strip, the oracle value at the
strip table having the slots of the oracle value at the cup of the inverse crossing, the slot of the crossing at every
letter of `Y` carries the value of the slot `k` of the strip table; and when the slot of the first cup at the letter
`j` of `Yᵛ` has the value of the slot of the second cup there (the cap of the inverse crossing joins them), it carries
the value of the dual slot `m + j` of the strip table. -/
theorem stripTurnsAgree_crossNodeC (ws₀ : WordProgram) (cs : Bool) (Y : ℕ × Bool) (cj : CExpr Q.R.signature)
    (offP offQ : ℕ)
    (hfit : OracleFits (turnCoords X letterCup ws) A O Qp (Cat.crossNodeC ws₀ cs Y (Y.1, !Y.2) cj) offP)
    (l : ℕ) (pl w₂ w₀ : ℕ × Bool) {ws' : WordProgram} (e rest : CExpr Q.R.signature) (mL : ℕ)
    (hsel : selTurns hr' (A'.den (O' offQ)) = selTurns hr (A.den (O (offP + 2))))
    (he : inLen ws' e = mL) (hw₀ : (portWordAt ws' w₀).length = (portWordAt ws Y).length)
    (hcap : ∀ j < (portWordAt ws Y).length,
      slotVal (oracleTurns hr A O (Cat.crossNodeC ws₀ cs Y (Y.1, !Y.2) cj) offP) ((portWordAt ws Y).length + j) =
        slotVal (oracleTurns hr A O (Cat.crossNodeC ws₀ cs Y (Y.1, !Y.2) cj) offP)
          (2 * (portWordAt ws Y).length + ((portWordAt ws Y).length + j))) :
    StripTurnsAgree X ws letterCup ws' (Cat.colourPort ws₀ cs false) Y (Y.1, !Y.2) (Cat.crossRight ws₀ cs false [Y]) l pl
      w₂ w₀ e mL (oracleTurns hr A O (Cat.crossNodeC ws₀ cs Y (Y.1, !Y.2) cj) offP)
      (oracleTurns hr' A' O' (.comp (.table l pl w₂) rest) offQ) := by
  have h2 := turnEq_crossNodeC_strip2 Cat ws₀ cs Y (Y.1, !Y.2) cj offP offQ hfit l pl w₂ rest hsel
  rw [nTurns_identity_cup] at h2
  have hYd : (portWordAt ws (Y.1, !Y.2)).length = (portWordAt ws Y).length := by
    unfold portWordAt; cases Y.2 <;> simp [length_dualWord]
  refine ⟨fun k hk => by rw [nTurns_identity_cup]; exact h2 k (by omega), fun j hj => ?_⟩
  rw [hYd] at hj
  rw [show j + inLen ws' e + (portWordAt ws' w₀).length - mL = (portWordAt ws Y).length + j by omega]
  have h3 := h2 ((portWordAt ws Y).length + j) (by omega)
  have hl3 : 2 * (portWordAt ws Y).length + ((portWordAt ws Y).length + j) <
      (oracleTurns hr A O (Cat.crossNodeC ws₀ cs Y (Y.1, !Y.2) cj) offP).length := by
    obtain ⟨v, hv, -⟩ := h3
    exact (List.getElem?_eq_some_iff.mp hv).1
  refine turnEq_left_of_slot h3 (by omega) ?_
  rw [show j + (portWordAt ws Y).length = (portWordAt ws Y).length + j by omega]
  exact hcap j hj

/-- **The turn slots at a crossing node agree with those of its strip table**, from the local turn tuples
(`StripTurnsAgree`): when every slot of the second cup carries the value of the slot of the strip table at the same
place, and the slot of the first cup at every letter of `Yᵛ` has the value of the slot of the second cup there. -/
theorem stripTurnsAgree_of {d : ℕ} (ws₀ ws' : WordProgram) (cs : Bool) (Y : ℕ × Bool) (CR : CExpr Q.R.signature)
    (l : ℕ) (pl w₂ w₀ : ℕ × Bool) (e : CExpr Q.R.signature) (mL : ℕ) (t t' : List (Fin d))
    (he : inLen ws' e = mL) (hw₀ : (portWordAt ws' w₀).length = (portWordAt ws Y).length)
    (h2 : ∀ k < 2 * (portWordAt ws Y).length, TurnEq t t' (2 * (portWordAt ws Y).length + k) k)
    (hcap : ∀ j < (portWordAt ws Y).length,
      slotVal t ((portWordAt ws Y).length + j) = slotVal t (2 * (portWordAt ws Y).length + ((portWordAt ws Y).length + j))) :
    StripTurnsAgree X ws letterCup ws' (Cat.colourPort ws₀ cs false) Y (Y.1, !Y.2) CR l pl w₂ w₀ e mL t t' := by
  have hYd : (portWordAt ws (Y.1, !Y.2)).length = (portWordAt ws Y).length := by
    unfold portWordAt; cases Y.2 <;> simp [length_dualWord]
  refine ⟨fun k hk => by rw [nTurns_identity_cup]; exact h2 k (by omega), fun j hj => ?_⟩
  rw [hYd] at hj
  rw [show j + inLen ws' e + (portWordAt ws' w₀).length - mL = (portWordAt ws Y).length + j by omega]
  have h3 := h2 ((portWordAt ws Y).length + j) (by omega)
  have hl3 : 2 * (portWordAt ws Y).length + ((portWordAt ws Y).length + j) < t.length := by
    obtain ⟨v, hv, -⟩ := h3
    exact (List.getElem?_eq_some_iff.mp hv).1
  refine turnEq_left_of_slot h3 (by omega) ?_
  rw [show j + (portWordAt ws Y).length = (portWordAt ws Y).length + j by omega]
  exact hcap j hj

theorem slotVal_slice {d : ℕ} (t : List (Fin d)) (tb n i : ℕ) (hi : i < n) :
    slotVal ((t.drop tb).take n) i = slotVal t (tb + i) := by
  simp [slotVal, List.getElem?_take, hi, List.getElem?_drop]

