module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodHole
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandReadoutMatch
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandDecoderChain

/-!
# The readers of the tree of a detached node and the decoders of its island core (Section 14.10, Step
'decorations'; proof of Lemma 14.23)

When the tree of a detached node and the enlarged tree of its island core have their readouts matched, the decoder
leaves reading their letters as they continue them (`DecLeafOK`), every letter of an output of a listed readout of the
tree is a target letter of the tree, and the private colour of the corresponding target letter of the second hole is
the private colour of the reader of the decoder of that readout at that output (`readout_holeColour`), the chain of the
decoder leaf having move one. So the hypothesis `hTm` of `hsegS_detached_hole` holds when every letter of the tree
without every letter of the second filling as corresponding start is such a letter of an output whose corresponding
starts include the readers of the variable of the decoder (`hTm_of_readMatch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section PosAt

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] {outP : CExpr R₀.signature → H}

theorem PosAt.exists_posAtL {c d : CExpr R₀.signature} {o i vb : ℕ} (h : PosAt c d o i vb) (ρ : H) :
    ∃ ρd, PosAtL outP ρ c d o i vb ρd := by
  induction h with
  | refl => exact ⟨ρ, .refl⟩
  | compL _ ih => obtain ⟨ρd, h⟩ := ih; exact ⟨ρd, h.compL⟩
  | compR _ ih => obtain ⟨ρd, h⟩ := ih; exact ⟨ρd, h.compR⟩
  | tens_l _ ih => obtain ⟨ρd, h⟩ := ih; exact ⟨_, h.tens_l⟩
  | tens_r _ ih => obtain ⟨ρd, h⟩ := ih; exact ⟨ρd, h.tens_r⟩

end PosAt

/-- **A decoder leaf on the letters it reads**: the port of `Aᵛ` has one letter, the empty port none, the label of the
leaf table is a leaf label, and every output `o` of the `n` reads is a letter of the word, of the outputs of the
decoder but the last, of the source of the leaf table past its first letter, and of its target. -/
def DecLeafOK {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram) (leafL : ℕ → Bool)
    (D : CExpr R₀.signature) (n : ℕ) : Prop :=
  ∀ (kd : Fin R₀.signature.coupons) (pV pw pe : ℕ × Bool) (pa l : ℕ) (p₁ p₀ : ℕ × Bool),
    D = decoderLeafC kd pV pw pe pa l p₁ p₀ → (portWordAt ws pV).length = 1 ∧ (portWordAt ws pe).length = 0 ∧
      leafL l = true ∧ ∀ o < n, o < (portWordAt ws pw).length ∧ o < ((R₀.signature.output kd).dropLast).length ∧
        1 + o < (portWordAt ws p₁).length ∧ o < (portWordAt ws p₀).length

section Read

variable {Q : PlusData} {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' : WordProgram}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {sm : Fin Q.R.letters → Bool}
  {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {y' : List (Fin d)} {fc : Fin Q.R.signature.coupons → Bool}
  {c' : CExpr Q.R.signature}

set_option hygiene false in
local notation "𝐃" => privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' 1
  c' y'

/-- **The private colour at the target of the island core, at an output of a listed readout of the tree**, is the
private colour of a reader of the decoder of the readout carrying the variable of that output. -/
theorem readout_holeColour (hactOne : ∀ t, act t 1 = 1) {e' body tm : CExpr Q.R.signature} {oE' iE' vbE' : ℕ}
    {ρE : H} {oB iB vbB : ℕ}
    (hE' : PosAtL (outPC T X' ws') 1 c' e' oE' iE' vbE' ρE)
    (hBd : PosAtL (outPC T X' ws') ρE e' body oB iB vbB ρE)
    (hP : ∀ q, holeBnd ws' e' oE' false q = ((runTgt ws' body (oE' + oB))[q]?).map Prod.fst)
    (leafL : ℕ → Bool) (hRM : ReadMatch ws ws' (outPC T X ws) fc (DecLeafOK ws' leafL) tm body)
    (hleafT : ∀ (p l : ℕ) (s t : ℕ × Bool) (j : ℕ), (p, CExpr.table l s t) ∈ leavesFrom c' 0 → leafL l = true →
      j < (portWordAt ws' t).length → passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = 1 + j)
    {ρ : H} {R : CExpr Q.R.signature} {oR iR vbR : ℕ} {ρR : H} {pR : ℕ} {u : WrapUnit Q.R.signature}
    (hT : TgtIn ws (outPC T X ws) tm ρ R oR iR vbR ρR pR) (hR : IsRU fc R u) {o : ℕ} (ho : o < u.2.2.length) :
    ∃ (m : ℕ) (kd : Fin Q.R.signature.coupons) (n : ℕ) (x₀ : ℕ × ℕ),
      (readoutUnits fc 0 (wrapUnits tm))[m]? = some (vbR, u) ∧ (decoderUnits body)[m]? = some (kd, n) ∧
      (x₀, vbE' + vbB + decOff (decoderUnits body) m + (Q.R.signature.input kd).length + 1 + o) ∈
        varLetters c' 0 0 ∧
      holeColours T code act sm X' ws' letterCup' passes' tabTurns' c' y' e' oE' false (pR + o) = 𝐃 x₀ := by
  obtain ⟨m, hm, kd, pV, pw, pe, pa, l, p₁, p₀, oD, iD, vbD, hPos, hTa, hdu, hvb, hLG⟩ :=
    hRM.2.2.2.2 ρ R oR iR vbR ρR pR u hT hR
  obtain ⟨hV, he, hll, hout⟩ := hLG kd pV pw pe pa l p₁ p₀ rfl
  obtain ⟨hk, hko, hs, hkt⟩ := hout o ho
  obtain ⟨ρD, hPosL⟩ := hPos.exists_posAtL (outP := outPC T X' ws') ρE
  have hposF := (hE'.trans hBd).trans hPosL
  have hJ : (oE' + oB + oD + 10, (CExpr.table l p₁ p₀ : CExpr Q.R.signature)) ∈ leavesFrom c' 0 := by
    refine leavesFrom_posAt hposF.posAt _ ?_
    simp [decoderLeafC, leavesFrom, leafCount, decoderExpr]
  obtain ⟨hpass, hcont⟩ := hleafT _ l p₁ p₀ o hJ hll hkt
  obtain ⟨x₀, hx₀, hch, htr⟩ := decoderLeaf_chainS (T := T) (code := code) (act := act) (inProgram := inPC T X' ws')
    (X := X') (ws := ws') (letterCup := letterCup') (passes := passes') (sm := sm) (tabTurns := tabTurns') (y := y')
    hactOne hposF hV he hk hko hs hcont hkt hpass
  refine ⟨m, kd, _, x₀, hm, hdu, by rw [← hvb]; exact hx₀, ?_⟩
  -- the target letter of the island core at the output
  have hD : (runTgt ws' (decoderLeafC kd pV pw pe pa l p₁ p₀) (oE' + oB + oD))[o]? =
      some ((oE' + oB + oD + 10, (portWordAt ws' p₁).length + o), false) := by
    simp [decoderLeafC, runTgt, leafCount, decoderExpr, List.getElem?_map, List.getElem?_range hkt]
  have hq := runTgt_tgtAt hTa (oE' + oB) o _ hD
  have hb : holeBnd ws' e' oE' false (pR + o) = some (oE' + oB + oD + 10, (portWordAt ws' p₁).length + o) := by
    rw [hP, hq]; rfl
  rw [holeColours_of hb, privColour_chain hch, htr, SiteColour.push_one]

end Read

end SymPlGH.Paper.Section14Record
