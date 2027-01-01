module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandCup
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInsert
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedBase
public import SymPlGH.Paper.Section14PlusDiscRotMoves
public import SymPlGH.Paper.Section14PlusDiscMovesOne
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigAlg
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowRuns
public import SymPlGH.Paper.Section14PlusCrossWireLeaves

/-!
# The wires of the letters of the string of a crossing wrap (Section 14.10, Lemma 14.47)

The term of a crossing wrap `.wrap p Y χ da` is `(1_p ⊗ cup_Y) ; (χ ⊗ 1_{Y^∨}) ; (1_Y ⊗ T_da ⊗ 1_{Y^∨})`. The cup of
the letter `j` of `Y` stands at the leaf `2 j` after the identity of the port. Its letter enters the crossings `χ` at
the place `|p| + j` of their source with no move: the crossings have no occurrence and the identity beside them has top
label `1` (`WireBands.crossWrap_left`). Its dual runs through the identities of `Y^∨` beside `χ` and beside the wrapped
disc to the front place `|Y| + |vd| + (|Y| - 1 - j)` with no move (`WireBands.crossWrap_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws W : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {o vb : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X W passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X W passes ρ c y

variable {turn : ℕ × ℕ → ℕ → Prop}

local notation "𝐞" => FeedsTurn T code act inProgram outP X W passes ρ c y turn

variable {ps : List (ℕ × Bool)} {Ip chiF Izd Iz b Izd' : CExpr P.R.signature}

local notation "𝐆" => CExpr.tensor Ip (Cat.cupPorts ws ps)
local notation "𝐌" => CExpr.tensor chiF Izd
local notation "𝐋" => CExpr.tensor Iz (CExpr.tensor b Izd')

/-- A letter entering the first arm without occurrences of a tensor product whose second arm has none either has no
move. -/
theorem movesPerm_srcMoves_tensor_occless_one (hact : ∀ t, act t 1 = 1) (ρ' : H) {f g : CExpr P.R.signature}
    (hf : Occless f) (hg : Occless g) (vb' : ℕ) (y' : List (Fin d)) {j : ℕ} (hj : j < inLen W f) :
    movesPerm (srcMoves T code act inProgram outP X W ρ' (.tensor f g) vb' y' j) = 1 := by
  rw [movesPerm_srcMoves_tensor_occless hact ρ' hf vb' y' hj, armMove,
    topCL_eq_one_of_labelsOne hact g _ _ (labelsOne_of_occless code g _ hg), moveAtOpt_one]

/-- **The letter `j` of the string of a crossing wrap enters the crossings** at the place `|p| + j` of their source
with no move. -/
theorem WireBands.crossWrap_left {L3 : CExpr P.R.signature}
    (h : 𝐛 l (.comp (𝐆) (.comp (𝐌) L3)) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ u ∈ ps, (portWordAt W u).length = 1) {np : ℕ} (hIp : (runTgt W Ip o).length = np)
    (hchi : Occless chiF) (hIzd : Occless Izd) (hin : np + ps.length ≤ inLen W chiF) {j : ℕ}
    (hj : j < ps.length) :
    ∃ S, ((runSrc W chiF (o + leafCount (𝐆))).map Prod.fst)[np + j]? = some S ∧
      𝐰 (o + leafCount Ip + 2 * j, 0) S 1 := by
  obtain ⟨a, -, ha, -, hL, -⟩ := h.comp_left.tensor_right.bandCup hact hp j hj
  have hlt : np + j < (runSrc W chiF (o + leafCount (𝐆))).length := by rw [length_runSrc]; omega
  refine ⟨((runSrc W chiF (o + leafCount (𝐆)))[np + j]'hlt).1,
    by rw [List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl, ?_⟩
  have ha' : ((runTgt W (𝐆) o).map Prod.fst)[np + j]? = some a := by
    simp only [runTgt, List.map_append]
    rw [List.getElem?_append_right (by simp [hIp]), List.length_map, hIp, Nat.add_sub_cancel_left]
    exact ha
  have hb : ((runSrc W (.comp (𝐌) L3) (o + leafCount (𝐆))).map Prod.fst)[np + j]? =
      some ((runSrc W chiF (o + leafCount (𝐆)))[np + j]'hlt).1 := by
    simp only [runSrc, List.map_append]
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, List.getElem?_eq_getElem hlt]
    rfl
  have hw := h.here ha' hb
  have hm : movesPerm (srcMoves T code act inProgram outP X W l (.comp (𝐌) L3) (vb + nVars (𝐆)) y (np + j)) = 1 :=
    movesPerm_srcMoves_tensor_occless_one W hact l hchi hIzd _ _ (by omega)
  rw [hm] at hw
  simpa only [mul_one] using hL.trans hw

/-- **The dual of the letter `j` of the string of a crossing wrap runs to its front place** `|Y| + |vd| + (|Y| - 1 -
j)` with no move, through the identities of the dual string beside the crossings and beside the wrapped disc. -/
theorem WireBands.crossWrap_right
    (h : 𝐛 l (.comp (𝐆) (.comp (𝐌) (𝐋))) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ u ∈ ps, (portWordAt W u).length = 1) {np nb nvd : ℕ} (hIp : (runTgt W Ip o).length = np)
    (hinχ : inLen W chiF = np + ps.length) (htχ : ∀ t, (runTgt W chiF t).length = ps.length + nb)
    (hfIzd : OccFree Izd = true) (heIzd : ∀ t, runSrc W Izd t = runTgt W Izd t) (hinIzd : inLen W Izd = ps.length)
    (hinIz : inLen W Iz = ps.length) (htIz : ∀ t, (runTgt W Iz t).length = ps.length)
    (hinb : inLen W b = nb) (htb : ∀ t, (runTgt W b t).length = nvd)
    (hfIzd' : OccFree Izd' = true) (heIzd' : ∀ t, runSrc W Izd' t = runTgt W Izd' t)
    (hinIzd' : inLen W Izd' = ps.length)
    {fr : List ℕ} (hfr : FrontFeeds W (𝐞) (.comp (𝐆) (.comp (𝐌) (𝐋))) o fr) {j : ℕ} (hj : j < ps.length) :
    𝐞 (o + leafCount Ip + 2 * j, 0) (fr.getD (ps.length + nvd + (ps.length - 1 - j)) 0) := by
  obtain ⟨-, dd, -, hd, -, hR⟩ := h.comp_left.tensor_right.bandCup hact hp j hj
  set n := ps.length with hn
  set oX := o + leafCount (𝐆) with hoX
  set oD := oX + leafCount chiF with hoD
  -- the band from the cups to the crossings and the identities beside them
  have hlt1 : n - 1 - j < (runSrc W Izd oD).length := by rw [length_runSrc]; omega
  set S1 := ((runSrc W Izd oD)[n - 1 - j]'hlt1).1 with hS1
  have hd' : ((runTgt W (𝐆) o).map Prod.fst)[np + (n + (n - 1 - j))]? = some dd := by
    simp only [runTgt, List.map_append]
    rw [List.getElem?_append_right (by simp [hIp]), List.length_map, hIp, Nat.add_sub_cancel_left]
    exact hd
  have hb1 : ((runSrc W (.comp (𝐌) (𝐋)) oX).map Prod.fst)[np + (n + (n - 1 - j))]? = some S1 := by
    simp only [runSrc, List.map_append]
    rw [List.getElem?_append_right (by simp [length_runSrc, hinχ]), List.length_map, length_runSrc, hinχ,
      show np + (n + (n - 1 - j)) - (np + n) = n - 1 - j by omega, List.getElem?_map,
      List.getElem?_eq_getElem hlt1]
    rfl
  have hw1 := h.here hd' hb1
  have hm1 : movesPerm (srcMoves T code act inProgram outP X W l (.comp (𝐌) (𝐋)) (vb + nVars (𝐆)) y
      (np + (n + (n - 1 - j)))) = 1 := by
    show movesPerm (srcMoves T code act inProgram outP X W l (𝐌) (vb + nVars (𝐆)) y (np + (n + (n - 1 - j)))) = 1
    rw [srcMoves_tensor_right l chiF Izd _ y (by omega), hinχ]
    exact movesPerm_srcMoves_occFree T code act inProgram outP X W hact Izd hfIzd _ _ _ _
  rw [hm1] at hw1
  -- the band from the identities beside the crossings to those beside the wrapped disc
  have hlt2 : n - 1 - j < (runSrc W Izd' (oX + leafCount (𝐌) + leafCount Iz + leafCount b)).length := by
    rw [length_runSrc]; omega
  set S2 := ((runSrc W Izd' (oX + leafCount (𝐌) + leafCount Iz + leafCount b))[n - 1 - j]'hlt2).1 with hS2
  have ht2 : ((runTgt W (𝐌) oX).map Prod.fst)[(n + nb) + (n - 1 - j)]? = some S1 := by
    simp only [runTgt, List.map_append]
    rw [List.getElem?_append_right (by simp [htχ]), List.length_map, htχ, Nat.add_sub_cancel_left,
      List.getElem?_map, ← heIzd, List.getElem?_eq_getElem hlt1]
    rfl
  have hs2 : ((runSrc W (𝐋) (oX + leafCount (𝐌))).map Prod.fst)[(n + nb) + (n - 1 - j)]? = some S2 := by
    simp only [runSrc, List.map_append]
    rw [List.getElem?_append_right (by simp [length_runSrc, hinIz]; omega), List.length_map, length_runSrc, hinIz,
      List.getElem?_append_right (by simp [length_runSrc, hinb]; omega), List.length_map, length_runSrc, hinb,
      show n + nb + (n - 1 - j) - n - nb = n - 1 - j by omega, List.getElem?_map, List.getElem?_eq_getElem hlt2]
    rfl
  have hw2 := h.comp_right.here ht2 hs2
  have hm2 : movesPerm (srcMoves T code act inProgram outP X W l (𝐋) (vb + nVars (𝐆) + nVars (𝐌)) y
      ((n + nb) + (n - 1 - j))) = 1 := by
    rw [srcMoves_tensor_right l Iz _ _ y (by omega), hinIz,
      srcMoves_tensor_right l b Izd' _ y (by omega), hinb]
    exact movesPerm_srcMoves_occFree T code act inProgram outP X W hact Izd' hfIzd' _ _ _ _
  rw [hm2] at hw2
  -- the front
  have htf : ((runTgt W (.comp (𝐆) (.comp (𝐌) (𝐋))) o).map Prod.fst)[n + nvd + (n - 1 - j)]? = some S2 := by
    simp only [runTgt, List.map_append]
    rw [List.getElem?_append_right (by simp [htIz]; omega), List.length_map, htIz,
      List.getElem?_append_right (by simp [htb]; omega), List.length_map, htb,
      show n + nvd + (n - 1 - j) - n - nvd = n - 1 - j by omega, List.getElem?_map, ← heIzd',
      List.getElem?_eq_getElem hlt2]
    rfl
  exact FeedsTurn.before (hfr _ _ htf) (by simpa only [mul_one] using (hR.trans hw1).trans hw2)

end SymPlGH.Paper.Section14Record
