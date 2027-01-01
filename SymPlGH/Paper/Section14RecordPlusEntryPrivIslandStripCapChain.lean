module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKitPieces

/-!
# The two cups of a crossing node carry one value at the dual letters (Section 14.10, Lemma 14.47;
Lemma 14.37)

A crossing node of a tree of `D⁺` has two cups on the port `Y`: the cup beside the colour wire and the cup of the
inverse crossing. The cap of the inverse crossing reads at its input the dual of the second cup, passed by the crossing
table, and then the word `Y` of the first cup. Its links to its input, its diagonal and the diagonal of the first cup
join, at a reading of the crossing node whose links have equal framed values, the slot of the first cup at the letter
`j` of `Yᵛ` and the slot of the second cup there (`slotVal_crossNodeC_cups`): every move met on the way is the move by
an arm without occurrence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Links

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {carries : Fin R₀.signature.coupons → Bool} {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)} {y : List (Fin d)}

set_option hygiene false in
local notation "𝐒" => stepsFlowL T code act inProgram outP X ws letterCup carries tabOrig tabSteps
set_option hygiene false in
local notation "𝐎" => outFlowL T code act inProgram outP X ws letterCup tabOrig

theorem flowSteps_comp_left {f g : CExpr R₀.signature} (hor : occReadNode carries f g = false) {ρ : H} {vb tb : ℕ}
    {p : FOrig × FOrig} (h : p ∈ 𝐒 ρ f vb tb y) : p ∈ 𝐒 ρ (.comp f g) vb tb y := by
  simp only [stepsFlowL, hor, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_left _ h

theorem flowSteps_comp_right {f g : CExpr R₀.signature} (hor : occReadNode carries f g = false) {ρ : H} {vb tb : ℕ}
    {p : FOrig × FOrig} (h : p ∈ 𝐒 ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y)
    (h1 : (FOrig.through (𝐎 ρ f vb tb y) p.1).1 ≠ .occOut) (h2 : (FOrig.through (𝐎 ρ f vb tb y) p.2).1 ≠ .occOut) :
    (FOrig.through (𝐎 ρ f vb tb y) p.1, FOrig.through (𝐎 ρ f vb tb y) p.2) ∈ 𝐒 ρ (.comp f g) vb tb y := by
  simp only [stepsFlowL, hor, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, h, rfl⟩, by simpa using ⟨h1, h2⟩⟩)

theorem flowSteps_tensor_left {f g : CExpr R₀.signature} {ρ : H} {vb tb : ℕ} {p : FOrig × FOrig}
    (h : p ∈ 𝐒 (permLift (outP g) ρ) f vb tb y) :
    (FOrig.move (armMove T code act inProgram outP X ws f g ρ y vb) p.1,
      FOrig.move (armMove T code act inProgram outP X ws f g ρ y vb) p.2) ∈ 𝐒 ρ (.tensor f g) vb tb y := by
  simp only [stepsFlowL]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨p, h, rfl⟩)

theorem flowSteps_tensor_right {f g : CExpr R₀.signature} {ρ : H} {vb tb : ℕ} {p : FOrig × FOrig}
    (h : p ∈ 𝐒 ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y) :
    (FOrig.shiftInp (inLen ws f) p.1, FOrig.shiftInp (inLen ws f) p.2) ∈ 𝐒 ρ (.tensor f g) vb tb y := by
  simp only [stepsFlowL]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨p, h, rfl⟩)

theorem FOrig.move_plain_turn (M : ℕ → Equiv.Perm ℕ) (i : ℕ) : FOrig.move M (FOrig.plain (.turn i)) = FOrig.plain (.turn i) := rfl

theorem FOrig.shiftInp_plain_turn (n i : ℕ) : FOrig.shiftInp n (FOrig.plain (.turn i)) = FOrig.plain (.turn i) := rfl

theorem FOrig.through_plain_turn (A : List FOrig) (i : ℕ) : FOrig.through A (FOrig.plain (.turn i)) = FOrig.plain (.turn i) := rfl

theorem FOrig.shiftInp_plain_inp (n i : ℕ) : FOrig.shiftInp n (FOrig.plain (.inp i)) = FOrig.plain (.inp (i + n)) := rfl

/-- **A move by an arm without occurrence leaves an input letter unframed.** -/
theorem FOrig.move_plain_inp_occFree (hactOne : ∀ t, act t 1 = 1) {f g : CExpr R₀.signature} (hg : OccFree g = true) (ρ : H)
    (vb i : ℕ) : FOrig.move (armMove T code act inProgram outP X ws f g ρ y vb) (FOrig.plain (.inp i)) =
      FOrig.plain (.inp i) := by
  rw [armMove_occFree T code act inProgram outP X ws hactOne f g hg ρ y vb]
  simp [FOrig.move, FOrig.plain]

variable (T code act inProgram outP X ws letterCup carries tabOrig tabSteps) in
/-- **The links between turn slots hold at a tuple**: every link of the expression between two unframed turn slots
joins slots of one value. -/
def ClosedTurns (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d)) : Prop :=
  ∀ i j, (FOrig.plain (.turn i), FOrig.plain (.turn j)) ∈ 𝐒 ρ c vb tb y → slotVal t i = slotVal t j

theorem closedTurns_of_flowValL {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
    {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
    {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
    {ρ : H} {c : CExpr R₀.signature} {vb tb : ℕ} {t : List (Fin d)} {σ : TSel R₀.readerCount}
    (h : FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ c vb tb y t σ) :
    ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ c vb tb y t := by
  intro i j hij
  have := h.2.2 _ hij
  simpa [FOrig.val, FOrig.plain, PosSrc.val] using this

theorem no_turnLinks_occRead {f g : CExpr R₀.signature} (hor : occReadNode carries f g = true) {ρ : H} {vb tb : ℕ}
    {i j : ℕ} : (FOrig.plain (.turn i), FOrig.plain (.turn j)) ∉ 𝐒 ρ f vb tb y ∧
      (FOrig.plain (.turn i), FOrig.plain (.turn j)) ∉ 𝐒 ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y := by
  obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hor
  refine ⟨by simp [stepsFlowL], ?_⟩
  simp [stepsFlowL, FOrig.plain]

theorem closedTurns_comp_left {f g : CExpr R₀.signature} {ρ : H} {vb tb : ℕ} {t : List (Fin d)}
    (h : ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ (.comp f g) vb tb y t) :
    ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ f vb tb y t := by
  intro i j hij
  by_cases hor : occReadNode carries f g = true
  · exact absurd hij (no_turnLinks_occRead hor).1
  · exact h i j (flowSteps_comp_left (by simpa using hor) hij)

theorem closedTurns_comp_right {f g : CExpr R₀.signature} {ρ : H} {vb tb : ℕ} {t : List (Fin d)}
    (h : ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ (.comp f g) vb tb y t) :
    ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ g (vb + nVars f)
      (tb + nTurns X ws letterCup f) y t := by
  intro i j hij
  by_cases hor : occReadNode carries f g = true
  · exact absurd hij (no_turnLinks_occRead hor).2
  · exact h i j (flowSteps_comp_right (by simpa using hor) hij
      (by rw [FOrig.through_plain_turn]; simp [FOrig.plain]) (by rw [FOrig.through_plain_turn]; simp [FOrig.plain]))

theorem closedTurns_tensor_left {f g : CExpr R₀.signature} {ρ : H} {vb tb : ℕ} {t : List (Fin d)}
    (h : ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ (.tensor f g) vb tb y t) :
    ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps (permLift (outP g) ρ) f vb tb y t :=
  fun i j hij => h i j (flowSteps_tensor_left hij)

theorem closedTurns_tensor_right {f g : CExpr R₀.signature} {ρ : H} {vb tb : ℕ} {t : List (Fin d)}
    (h : ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ (.tensor f g) vb tb y t) :
    ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ g (vb + nVars f)
      (tb + nTurns X ws letterCup f) y t :=
  fun i j hij => h i j (flowSteps_tensor_right hij)

end Links

section Cross

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {carries : Fin Q.R.signature.coupons → Bool} {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)} {y : List (Fin d)}

set_option hygiene false in
local notation "𝐒" => stepsFlowL T code act inProgram outP X ws letterCup carries tabOrig tabSteps
set_option hygiene false in
local notation "𝐎" => outFlowL T code act inProgram outP X ws letterCup tabOrig

variable (hactOne : ∀ t, act t 1 = 1) (cs : Bool) (Y : ℕ × Bool)
  (hcol : (portWordAt ws (Cat.colourPort ws₀ cs false)).length = 1)
  (htabL : (tabOrig Cat.crossLabel (Cat.catAddr ws₀ Y.1 (!Y.2) cs false true, false)
    (Cat.catAddr ws₀ Y.1 (!Y.2) cs false false, false)).length = (portWordAt ws Y).length + 1)
  (htabC : ∀ i < (portWordAt ws Y).length, (tabOrig Cat.crossLabel (Cat.catAddr ws₀ Y.1 (!Y.2) cs false true, false)
    (Cat.catAddr ws₀ Y.1 (!Y.2) cs false false, false)).getD (1 + i) .occOut = .inp i)
  (hsrcC : (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) cs false true, false)).length = (portWordAt ws Y).length + 1)

include hactOne htabL htabC hsrcC in
theorem outFlowL_crossLayer_far (ρ : H) (vb tb : ℕ) {j : ℕ} (hj : j < (portWordAt ws Y).length) :
    (𝐎 ρ (.tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y))) vb tb y).getD
      (j + 1 + (portWordAt ws Y).length) FOrig.dflt = FOrig.plain (.inp (j + (portWordAt ws Y).length)) := by
  simp only [outFlowL, PlusCatalogue.crossProgram]
  rw [FOrig.getD_appendO_right _ _ (by simp), FOrig.getD_map_shiftInpF]
  simp only [List.length_map, List.length_range, show j + 1 + (portWordAt ws Y).length - (portWordAt ws Y).length =
    1 + j by omega]
  rw [FOrig.getD_appendO_left _ _ (by simp only [List.length_map]; omega), FOrig.getD_map_move, FOrig.getD_table,
    htabC j hj]
  simp only [PosSrc.shiftTurn]
  rw [FOrig.move_plain_inp_occFree hactOne (by rfl : OccFree (CExpr.identity (S := Q.R.signature) Y) = true),
    FOrig.shiftInp_plain_inp]
  simp [inLen]

include htabL hsrcC in
theorem outFlowL_crossLayer_near (ρ : H) (vb tb : ℕ) {k : ℕ} (hk : k < (portWordAt ws Y).length) :
    (𝐎 ρ (.tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y))) vb tb y).getD
      ((portWordAt ws Y).length + k + 1 + (portWordAt ws Y).length) FOrig.dflt =
      FOrig.plain (.inp (k + ((portWordAt ws Y).length + 1) + (portWordAt ws Y).length)) := by
  simp only [outFlowL, PlusCatalogue.crossProgram]
  rw [FOrig.getD_appendO_right _ _ (by simp), FOrig.getD_map_shiftInpF]
  simp only [List.length_map, List.length_range]
  rw [FOrig.getD_appendO_right _ _ (by simp only [List.length_map]; omega), FOrig.getD_map_shiftInpF]
  simp only [List.length_map, htabL]
  rw [show (portWordAt ws Y).length + k + 1 + (portWordAt ws Y).length - (portWordAt ws Y).length -
    ((portWordAt ws Y).length + 1) = k by omega, FOrig.getD_map_plain_inp _ _ hk]
  simp [FOrig.shiftInp, PosSrc.shiftInp, inLen, hsrcC, FOrig.plain]

include hactOne hcol in
theorem outFlowL_cupLayer_far (ρ : H) (vb tb : ℕ) {j : ℕ} (hj : j < (portWordAt ws Y).length) :
    (𝐎 ρ (.tensor (.cup Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.identity Y))) vb tb y).getD
      (j + (portWordAt ws Y).length) FOrig.dflt = FOrig.plain (.turn (tb + (j + (portWordAt ws Y).length))) := by
  simp only [outFlowL]
  rw [FOrig.getD_appendO_left _ _ (by simp; omega), FOrig.getD_map_move, FOrig.getD_map_plain_turn _ _ _ (by omega)]
  rfl

include hactOne hcol in
theorem outFlowL_cupLayer_near (ρ : H) (vb tb : ℕ) {k : ℕ} (hk : k < (portWordAt ws Y).length) :
    (𝐎 ρ (.tensor (.cup Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.identity Y))) vb tb y).getD
      (k + ((portWordAt ws Y).length + 1) + (portWordAt ws Y).length) FOrig.dflt = FOrig.plain (.inp (1 + k)) := by
  simp only [outFlowL]
  rw [FOrig.getD_appendO_right _ _ (by simp; omega), FOrig.getD_map_shiftInpF]
  simp only [List.length_map, List.length_range]
  rw [FOrig.getD_appendO_right _ _ (by simp [hcol]; omega), FOrig.getD_map_shiftInpF]
  simp only [List.length_map, List.length_range, hcol]
  rw [show k + ((portWordAt ws Y).length + 1) + (portWordAt ws Y).length -
    ((portWordAt ws Y).length + (portWordAt ws Y).length) - 1 = k by omega, FOrig.getD_map_plain_inp _ _ hk]
  simp [FOrig.shiftInp, PosSrc.shiftInp, inLen, hcol, FOrig.plain]
  omega

include hactOne hcol htabL htabC hsrcC in
/-- **The links of the cap of the inverse crossing**: in the links of the inverse crossing of the colour letter with
`Y`, the slot of its cap at the letter `j` is joined to the slot of its cup at the letter `j` of `Yᵛ`, the slot at the
letter `m + k` to the input letter `1 + k` (the letter `k` of `Y` after the colour), and the cap carries its diagonal;
all unframed. -/
theorem crossPinv_capLinks (hcapT : turnCoords X letterCup ws (.cap Y) ≠ []) (ρ : H) (vb tb : ℕ) :
    ∃ pc : ℕ, ∀ j < (portWordAt ws Y).length,
      (FOrig.plain (.turn (pc + j)), FOrig.plain (.turn (tb + (j + (portWordAt ws Y).length)))) ∈
        𝐒 ρ (Cat.crossPinv ws₀ cs false Y) vb tb y ∧
      (FOrig.plain (.turn (pc + ((portWordAt ws Y).length + j))), FOrig.plain (.inp (1 + j))) ∈
        𝐒 ρ (Cat.crossPinv ws₀ cs false Y) vb tb y ∧
      (FOrig.plain (.turn (pc + j)),
        FOrig.plain (.turn (pc + ((portWordAt ws Y).length + (portWordAt ws Y).length - 1 - j)))) ∈
        𝐒 ρ (Cat.crossPinv ws₀ cs false Y) vb tb y := by
  have hcap : ∀ (ρ₃ : H) (vb₃ tb₃ i : ℕ), i < (portWordAt ws Y).length + (portWordAt ws Y).length →
      (FOrig.plain (.turn (tb₃ + i)), FOrig.plain (.inp i)) ∈ 𝐒 ρ₃ (.cap Y) vb₃ tb₃ y := by
    intro ρ₃ vb₃ tb₃ i hi
    simp only [stepsFlowL, if_neg hcapT, List.map_append, List.mem_append, List.map_map, List.mem_map, List.mem_range]
    exact Or.inl ⟨i, hi, rfl⟩
  have hdiag : ∀ (ρ₃ : H) (vb₃ tb₃ i : ℕ), i < (portWordAt ws Y).length →
      (FOrig.plain (.turn (tb₃ + i)),
        FOrig.plain (.turn (tb₃ + ((portWordAt ws Y).length + (portWordAt ws Y).length - 1 - i)))) ∈
        𝐒 ρ₃ (.cap Y) vb₃ tb₃ y := by
    intro ρ₃ vb₃ tb₃ i hi
    simp only [stepsFlowL, if_neg hcapT, List.map_append, List.mem_append, List.map_map, List.mem_map, List.mem_range,
      turnDiagPairs]
    exact Or.inr ⟨i, hi, rfl⟩
  unfold PlusCatalogue.crossPinv
  refine ⟨tb + nTurns X ws letterCup (.tensor (.cup Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.identity Y)))
    + nTurns X ws letterCup (.tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y)))
    + nTurns X ws letterCup (.identity Y) + nTurns X ws letterCup (.identity (Cat.colourPort ws₀ cs false)),
    fun j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := flowSteps_comp_right (carries := carries)
      (f := .tensor (.cup Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.identity Y)))
      (g := .comp (.tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y)))
        (.tensor (.identity Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y)))) (ρ := ρ) (vb := vb)
      (tb := tb) rfl (flowSteps_comp_right (carries := carries)
      (f := .tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y)))
      (g := .tensor (.identity Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y))) rfl
      (flowSteps_tensor_right (f := .identity Y) (g := .tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y))
        (flowSteps_tensor_right (f := .identity (Cat.colourPort ws₀ cs false)) (g := .cap Y)
          (hcap _ _ _ j (by omega)))) ?_ ?_) ?_ ?_
    · simp only [FOrig.shiftInp_plain_turn, FOrig.shiftInp_plain_inp, FOrig.through_plain_turn] at h
      rw [show FOrig.plain (PosSrc.inp (j + inLen ws (CExpr.identity (Cat.colourPort ws₀ cs false)) +
          inLen ws (CExpr.identity Y))) = (PosSrc.inp (j + 1 + (portWordAt ws Y).length), 1) by
        simp [FOrig.plain, inLen, hcol]] at h
      rw [FOrig.through_inpF _ _ _ _ (outFlowL_crossLayer_far Cat ws₀ hactOne cs Y htabL htabC hsrcC _ _ _ hj)] at h
      simp only [FOrig.plain, mul_one] at h
      rw [FOrig.through_inpF _ _ _ _ (outFlowL_cupLayer_far Cat ws₀ hactOne cs Y hcol _ _ _ hj)] at h
      simpa [FOrig.plain] using h
    · simp only [FOrig.shiftInp_plain_turn, FOrig.through_plain_turn]
      simp [FOrig.plain]
    · simp only [FOrig.shiftInp_plain_inp]
      rw [show FOrig.plain (PosSrc.inp (j + inLen ws (CExpr.identity (Cat.colourPort ws₀ cs false)) +
          inLen ws (CExpr.identity Y))) = (PosSrc.inp (j + 1 + (portWordAt ws Y).length), 1) by
        simp [FOrig.plain, inLen, hcol]]
      rw [FOrig.through_inpF _ _ _ _ (outFlowL_crossLayer_far Cat ws₀ hactOne cs Y htabL htabC hsrcC _ _ _ hj)]
      simp [FOrig.plain]
    · simp only [FOrig.shiftInp_plain_turn, FOrig.through_plain_turn]
      simp [FOrig.plain]
    · simp only [FOrig.shiftInp_plain_inp]
      rw [show FOrig.plain (PosSrc.inp (j + inLen ws (CExpr.identity (Cat.colourPort ws₀ cs false)) +
          inLen ws (CExpr.identity Y))) = (PosSrc.inp (j + 1 + (portWordAt ws Y).length), 1) by
        simp [FOrig.plain, inLen, hcol]]
      rw [FOrig.through_inpF _ _ _ _ (outFlowL_crossLayer_far Cat ws₀ hactOne cs Y htabL htabC hsrcC _ _ _ hj)]
      simp only [FOrig.plain, mul_one]
      rw [FOrig.through_inpF _ _ _ _ (outFlowL_cupLayer_far Cat ws₀ hactOne cs Y hcol _ _ _ hj)]
      simp [FOrig.plain]
  · have h := flowSteps_comp_right (carries := carries)
      (f := .tensor (.cup Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.identity Y)))
      (g := .comp (.tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y)))
        (.tensor (.identity Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y)))) (ρ := ρ) (vb := vb)
      (tb := tb) rfl (flowSteps_comp_right (carries := carries)
      (f := .tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y)))
      (g := .tensor (.identity Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y))) rfl
      (flowSteps_tensor_right (f := .identity Y) (g := .tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y))
        (flowSteps_tensor_right (f := .identity (Cat.colourPort ws₀ cs false)) (g := .cap Y)
          (hcap _ _ _ ((portWordAt ws Y).length + j) (by omega)))) ?_ ?_) ?_ ?_
    · simp only [FOrig.shiftInp_plain_turn, FOrig.shiftInp_plain_inp, FOrig.through_plain_turn] at h
      rw [show FOrig.plain (PosSrc.inp ((portWordAt ws Y).length + j +
          inLen ws (CExpr.identity (Cat.colourPort ws₀ cs false)) + inLen ws (CExpr.identity Y))) =
          (PosSrc.inp ((portWordAt ws Y).length + j + 1 + (portWordAt ws Y).length), 1) by
        simp [FOrig.plain, inLen, hcol]] at h
      rw [FOrig.through_inpF _ _ _ _ (outFlowL_crossLayer_near Cat ws₀ cs Y htabL hsrcC _ _ _ hj)] at h
      simp only [FOrig.plain, mul_one] at h
      rw [FOrig.through_inpF _ _ _ _ (outFlowL_cupLayer_near Cat ws₀ hactOne cs Y hcol _ _ _ hj)] at h
      simpa [FOrig.plain] using h
    · simp only [FOrig.shiftInp_plain_turn, FOrig.through_plain_turn]
      simp [FOrig.plain]
    · simp only [FOrig.shiftInp_plain_inp]
      rw [show FOrig.plain (PosSrc.inp ((portWordAt ws Y).length + j +
          inLen ws (CExpr.identity (Cat.colourPort ws₀ cs false)) + inLen ws (CExpr.identity Y))) =
          (PosSrc.inp ((portWordAt ws Y).length + j + 1 + (portWordAt ws Y).length), 1) by
        simp [FOrig.plain, inLen, hcol]]
      rw [FOrig.through_inpF _ _ _ _ (outFlowL_crossLayer_near Cat ws₀ cs Y htabL hsrcC _ _ _ hj)]
      simp [FOrig.plain]
    · simp only [FOrig.shiftInp_plain_turn, FOrig.through_plain_turn]
      simp [FOrig.plain]
    · simp only [FOrig.shiftInp_plain_inp]
      rw [show FOrig.plain (PosSrc.inp ((portWordAt ws Y).length + j +
          inLen ws (CExpr.identity (Cat.colourPort ws₀ cs false)) + inLen ws (CExpr.identity Y))) =
          (PosSrc.inp ((portWordAt ws Y).length + j + 1 + (portWordAt ws Y).length), 1) by
        simp [FOrig.plain, inLen, hcol]]
      rw [FOrig.through_inpF _ _ _ _ (outFlowL_crossLayer_near Cat ws₀ cs Y htabL hsrcC _ _ _ hj)]
      simp only [FOrig.plain, mul_one]
      rw [FOrig.through_inpF _ _ _ _ (outFlowL_cupLayer_near Cat ws₀ hactOne cs Y hcol _ _ _ hj)]
      simp [FOrig.plain]
  · have h := flowSteps_comp_right (carries := carries)
      (f := .tensor (.cup Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.identity Y)))
      (g := .comp (.tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y)))
        (.tensor (.identity Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y)))) (ρ := ρ) (vb := vb)
      (tb := tb) rfl (flowSteps_comp_right (carries := carries)
      (f := .tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y)))
      (g := .tensor (.identity Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y))) rfl
      (flowSteps_tensor_right (f := .identity Y) (g := .tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y))
        (flowSteps_tensor_right (f := .identity (Cat.colourPort ws₀ cs false)) (g := .cap Y)
          (hdiag _ _ _ j hj))) ?_ ?_) ?_ ?_
    · simp only [FOrig.shiftInp_plain_turn, FOrig.through_plain_turn] at h
      exact h
    all_goals (simp only [FOrig.shiftInp_plain_turn, FOrig.through_plain_turn]; simp [FOrig.plain])

include hactOne hcol htabL htabC hsrcC in
/-- **The two cups of a crossing node carry one value at every letter of `Yᵛ`** (Lemma 14.47): at a reading of
the crossing node whose links have equal framed values, the slot of the first cup at the letter `j` of `Yᵛ` has the
value of the slot of the cup of the inverse crossing there. The cap of the inverse crossing joins them: its slot at
the letter `j` is joined to the second cup, its slot at the letter `m + k` (`k = m - 1 - j`) to the letter `k` of the
first cup, and its diagonal and the diagonal of the first cup close the chain. -/
theorem slotVal_crossNodeC_cups (hcapT : turnCoords X letterCup ws (.cap Y) ≠ []) (Yd : ℕ × Bool)
    (cj : CExpr Q.R.signature) (ρ : H) (vb tb : ℕ) (t : List (Fin d))
    (hC : ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ (Cat.crossNodeC ws₀ cs Y Yd cj)
      vb tb y t) :
    ∀ j < (portWordAt ws Y).length, slotVal t (tb + ((portWordAt ws Y).length + j)) =
      slotVal t (tb + nTurns X ws letterCup (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cup Y)) +
        (j + (portWordAt ws Y).length)) := by
  intro j hj
  set m := (portWordAt ws Y).length with hm
  set F : CExpr Q.R.signature := .tensor (.identity (Cat.colourPort ws₀ cs false)) (.cup Y) with hF
  set CR : CExpr Q.R.signature := Cat.crossRight ws₀ cs false [Y] with hCR
  set G : CExpr Q.R.signature := .comp (.tensor CR (.identity Yd)) (.tensor (.identity Y) (.tensor cj (.identity Yd)))
    with hG
  have hX : Cat.crossNodeC ws₀ cs Y Yd cj = .comp F G := rfl
  rw [hX] at hC
  have hv : ∀ a b : ℕ, (FOrig.plain (.turn a), FOrig.plain (.turn b)) ∈ 𝐒 ρ (.comp F G) vb tb y →
      slotVal t a = slotVal t b := hC
  -- the pairs of the inverse crossing, lifted to the crossing node
  have hlift : ∀ p ∈ 𝐒 (permLift (outP (.identity (Cat.emptyAddr ws₀, false))) (permLift (outP (.identity Yd)) ρ))
      (Cat.crossPinv ws₀ cs false Y) (vb + nVars F) (tb + nTurns X ws letterCup F) y,
      (FOrig.through (𝐎 ρ F vb tb y)
        (FOrig.move (armMove T code act inProgram outP X ws CR (.identity Yd) ρ y (vb + nVars F))
          (FOrig.move (armMove T code act inProgram outP X ws (Cat.crossPinv ws₀ cs false Y)
            (.identity (Cat.emptyAddr ws₀, false)) (permLift (outP (.identity Yd)) ρ) y (vb + nVars F)) p.1)),
       FOrig.through (𝐎 ρ F vb tb y)
        (FOrig.move (armMove T code act inProgram outP X ws CR (.identity Yd) ρ y (vb + nVars F))
          (FOrig.move (armMove T code act inProgram outP X ws (Cat.crossPinv ws₀ cs false Y)
            (.identity (Cat.emptyAddr ws₀, false)) (permLift (outP (.identity Yd)) ρ) y (vb + nVars F)) p.2))) ∈
        𝐒 ρ (.comp F G) vb tb y ∨
      ((FOrig.through (𝐎 ρ F vb tb y)
        (FOrig.move (armMove T code act inProgram outP X ws CR (.identity Yd) ρ y (vb + nVars F))
          (FOrig.move (armMove T code act inProgram outP X ws (Cat.crossPinv ws₀ cs false Y)
            (.identity (Cat.emptyAddr ws₀, false)) (permLift (outP (.identity Yd)) ρ) y (vb + nVars F)) p.1))).1 =
          .occOut ∨
        (FOrig.through (𝐎 ρ F vb tb y)
        (FOrig.move (armMove T code act inProgram outP X ws CR (.identity Yd) ρ y (vb + nVars F))
          (FOrig.move (armMove T code act inProgram outP X ws (Cat.crossPinv ws₀ cs false Y)
            (.identity (Cat.emptyAddr ws₀, false)) (permLift (outP (.identity Yd)) ρ) y (vb + nVars F)) p.2))).1 =
          .occOut) := by
    intro p hp
    by_cases h1 : (FOrig.through (𝐎 ρ F vb tb y)
        (FOrig.move (armMove T code act inProgram outP X ws CR (.identity Yd) ρ y (vb + nVars F))
          (FOrig.move (armMove T code act inProgram outP X ws (Cat.crossPinv ws₀ cs false Y)
            (.identity (Cat.emptyAddr ws₀, false)) (permLift (outP (.identity Yd)) ρ) y (vb + nVars F)) p.1))).1 =
          .occOut
    · exact Or.inr (Or.inl h1)
    by_cases h2 : (FOrig.through (𝐎 ρ F vb tb y)
        (FOrig.move (armMove T code act inProgram outP X ws CR (.identity Yd) ρ y (vb + nVars F))
          (FOrig.move (armMove T code act inProgram outP X ws (Cat.crossPinv ws₀ cs false Y)
            (.identity (Cat.emptyAddr ws₀, false)) (permLift (outP (.identity Yd)) ρ) y (vb + nVars F)) p.2))).1 =
          .occOut
    · exact Or.inr (Or.inr h2)
    have h3 := flowSteps_tensor_left (carries := carries) (f := Cat.crossPinv ws₀ cs false Y)
      (g := .identity (Cat.emptyAddr ws₀, false)) (tb := tb + nTurns X ws letterCup F) hp
    have h4 := flowSteps_comp_left (carries := carries)
      (g := .tensor (.identity Y) (Cat.crossRight ws₀ cs false [])) rfl h3
    have h5 := flowSteps_tensor_left (carries := carries) (f := CR) (g := .identity Yd) (ρ := ρ) h4
    have h6 := flowSteps_comp_left (carries := carries) (g := .tensor (.identity Y) (.tensor cj (.identity Yd))) rfl h5
    exact Or.inl (flowSteps_comp_right (carries := carries) (f := F) (g := G) rfl h6 h1 h2)
  have hlt : ∀ a b : ℕ, (FOrig.plain (.turn a), FOrig.plain (.turn b)) ∈
      𝐒 (permLift (outP (.identity (Cat.emptyAddr ws₀, false))) (permLift (outP (.identity Yd)) ρ))
        (Cat.crossPinv ws₀ cs false Y) (vb + nVars F) (tb + nTurns X ws letterCup F) y → slotVal t a = slotVal t b := by
    intro a b h
    rcases hlift _ h with h' | h' | h'
    · simp only [FOrig.move_plain_turn, FOrig.through_plain_turn] at h'
      exact hv a b h'
    · simp only [FOrig.move_plain_turn, FOrig.through_plain_turn] at h'
      simp [FOrig.plain] at h'
    · simp only [FOrig.move_plain_turn, FOrig.through_plain_turn] at h'
      simp [FOrig.plain] at h'
  obtain ⟨pc, hpc⟩ := crossPinv_capLinks Cat ws₀ (carries := carries) (tabSteps := tabSteps) hactOne cs Y hcol htabL
    htabC hsrcC hcapT (permLift (outP (.identity (Cat.emptyAddr ws₀, false))) (permLift (outP (.identity Yd)) ρ))
    (vb + nVars F) (tb + nTurns X ws letterCup F)
  set k := m - 1 - j with hk
  have hkm : k < m := by omega
  -- the cap at the letter `j`: the second cup
  have e1 := hlt _ _ (hpc j hj).1
  -- the cap diagonal at `j`
  have e2 := hlt _ _ (hpc j hj).2.2
  -- the cap at the letter `m + k`: the letter `k` of the first cup
  have e3 : slotVal t (pc + (m + k)) = slotVal t (tb + k) := by
    rcases hlift _ (hpc k hkm).2.1 with h' | h' | h'
    · rw [FOrig.move_plain_inp_occFree hactOne rfl, FOrig.move_plain_inp_occFree hactOne rfl,
        FOrig.move_plain_turn, FOrig.move_plain_turn, FOrig.through_plain_turn] at h'
      have hF1 : (𝐎 ρ F vb tb y).getD (1 + k) FOrig.dflt = FOrig.plain (.turn (tb + k)) := by
        simp only [hF, outFlowL]
        rw [FOrig.getD_appendO_right _ _ (by simp [hcol]), FOrig.getD_map_shiftInpF]
        simp only [List.length_map, List.length_range, hcol, show 1 + k - 1 = k by omega]
        rw [FOrig.getD_map_plain_turn _ _ _ (by omega)]
        rfl
      rw [show FOrig.plain (PosSrc.inp (1 + k)) = (PosSrc.inp (1 + k), 1) from rfl,
        FOrig.through_inpF _ _ _ _ hF1] at h'
      simp only [FOrig.plain, mul_one] at h'
      exact hv _ _ h'
    · simp only [FOrig.move_plain_turn, FOrig.through_plain_turn] at h'
      simp [FOrig.plain] at h'
    · rw [FOrig.move_plain_inp_occFree hactOne rfl, FOrig.move_plain_inp_occFree hactOne rfl] at h'
      have hF1 : (𝐎 ρ F vb tb y).getD (1 + k) FOrig.dflt = FOrig.plain (.turn (tb + k)) := by
        simp only [hF, outFlowL]
        rw [FOrig.getD_appendO_right _ _ (by simp [hcol]), FOrig.getD_map_shiftInpF]
        simp only [List.length_map, List.length_range, hcol, show 1 + k - 1 = k by omega]
        rw [FOrig.getD_map_plain_turn _ _ _ (by omega)]
        rfl
      rw [show FOrig.plain (PosSrc.inp (1 + k)) = (PosSrc.inp (1 + k), 1) from rfl,
        FOrig.through_inpF _ _ _ _ hF1] at h'
      simp [FOrig.plain] at h'
  -- the diagonal of the first cup at `k`
  have e4 : slotVal t (tb + k) = slotVal t (tb + (m + m - 1 - k)) := by
    have hd : (FOrig.plain (.turn (tb + nTurns X ws letterCup (.identity (Cat.colourPort ws₀ cs false)) + k)),
        FOrig.plain (.turn (tb + nTurns X ws letterCup (.identity (Cat.colourPort ws₀ cs false)) + (m + m - 1 - k)))) ∈
        𝐒 ρ (.cup Y) (vb + nVars (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ cs false)))
          (tb + nTurns X ws letterCup (.identity (Cat.colourPort ws₀ cs false))) y := by
      simp only [stepsFlowL, turnDiagPairs, List.map_map, List.mem_map, List.mem_range]
      exact ⟨k, hkm, rfl⟩
    have h' := flowSteps_comp_left (carries := carries) (g := G) rfl
      (flowSteps_tensor_right (f := .identity (Cat.colourPort ws₀ cs false)) (g := .cup Y) hd)
    simp only [FOrig.shiftInp_plain_turn] at h'
    have := hv _ _ h'
    simpa [SymPlGH.Evaluation.Odd.Record.nTurns_identity] using this
  rw [show m + m - 1 - k = m + j by omega] at e4
  rw [show m + m - 1 - j = m + k by omega] at e2
  rw [← e4, ← e3, ← e2, e1]

end Cross

end SymPlGH.Paper.Section14Record
