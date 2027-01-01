module

public import SymPlGH.Paper.Section14PlusDiscFamilyWireChi
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapLeft
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapRight
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeIdent

/-!
# The two paths from the cup of a rotation wrap (Lemma 14.47)

Inside the flattened disc a cup letter leads to the left output through
the two colour crossings and the arm move of the child. Its other path
leads to the reflected output on the right with the identity move.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {q : ℕ × Bool}
  {oR oL : Option (RotSide P)}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐘" => Cat.pws ws [q]
local notation "𝐧" => (portWordAt 𝐖 q).length
local notation "𝐩" => rotSideColours Cat oR ++ rotSideColours Cat oL
local notation "𝐱" => flatten Cat ws (rotChi Cat ws oR oL q)

private theorem chiEnds_word (hW : Cat.WordsListed ws) : Cat.Listed 𝐘 := by
  simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, PlusCatalogue.Listed]
    using PlusCatalogue.portWordAt_listed hW q

private theorem chiEnds_list (side : Option (RotSide P)) : Cat.Listed (rotSideColours Cat side) := by
  cases side with
  | none => intro a h; cases h
  | some sp =>
    intro a h
    simp only [rotSideColours, colourPair, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact Cat.colourLetter_mem _ _

/-- No occurrences and both widths of the crossing of one side. -/
theorem sideChi_wireEnds (hW : Cat.WordsListed ws) (q : ℕ × Bool) (side : Option (RotSide P)) (o : ℕ) :
    OccFree (flatten Cat ws (sideChi Cat ws q side)) = true ∧
    (runSrc 𝐖 (flatten Cat ws (sideChi Cat ws q side)) o).length = (rotSideColours Cat side).length + 𝐧 ∧
    (runTgt 𝐖 (flatten Cat ws (sideChi Cat ws q side)) o).length = 𝐧 + (rotSideColours Cat side).length := by
  cases side with
  | none =>
    rw [sideChi, flatten, rotSideColours, rotPos_idFree, rotPos_ends, bandIds_tgt Cat ws _ (chiEnds_word hW)]
    simp [PlusCatalogue.pws]
  | some sp =>
    refine ⟨rfl, ?_, ?_⟩
    · change (runSrc 𝐖 (.tensor (CExpr.identity (S := P.R.signature) (Cat.colourPort ws sp.side true))
        (Cat.crossRight ws sp.side false [q])) o).length = 2 + 𝐧
      simp only [runSrc, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
        PlusCatalogue.idPorts, List.length_append, lettersAt, List.length_map, List.length_range,
        List.length_nil, colourPort_length (Cat.colourLetter_mem sp.side true),
        colourPort_length (Cat.colourLetter_mem sp.side false), bandIds_empty]
      omega
    · change (runTgt 𝐖 (.tensor (crossDualExpr Cat ws sp.side [q])
        (.identity (Cat.colourPort ws sp.side false))) _).length = 𝐧 + 2
      simp only [runTgt, crossDualExpr, PlusCatalogue.idPorts, List.length_append, lettersAt, List.length_map,
        List.length_range, List.length_nil, colourPort_length (Cat.colourLetter_mem sp.side true),
        colourPort_length (Cat.colourLetter_mem sp.side false)]
      omega

/-- The crossing of a wrap has no occurrences and exchanges the two boundary widths. -/
theorem rotChi_wireEnds (hW : Cat.WordsListed ws) (q : ℕ × Bool) (oR oL : Option (RotSide P)) (o : ℕ) :
    OccFree 𝐱 = true ∧ (runSrc 𝐖 𝐱 o).length = (𝐩).length + 𝐧 ∧
      (runTgt 𝐖 𝐱 o).length = 𝐧 + (𝐩).length := by
  simp only [rotChi, flatten]
  refine ⟨?_, ?_, ?_⟩
  · simp only [OccFree, rotPos_idFree, (sideChi_wireEnds hW q oL o).1,
      (sideChi_wireEnds hW q oR o).1, Bool.and_self]
  · rw [runSrc, runSrc, List.length_append, rotPos_ends, bandIds_tgt Cat ws _ (chiEnds_list _),
      (sideChi_wireEnds hW q oL _).2.1, List.length_append, Nat.add_assoc]
  · rw [runTgt, runTgt, List.length_append, bandIds_tgt Cat ws _ (chiEnds_list _),
      (sideChi_wireEnds hW q oR _).2.2, List.length_append, Nat.add_assoc]

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)} {o i vb j : ℕ} {l : H}
  {Δ : Disc Letter (Section14Composite.Piece P)}

local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 (plusPasses 𝐖) ρ c y
local notation "𝐊" => plusKinds Cat ws
local notation "𝐯𝐩" => Section14Composite.leafPorts Cat ws 𝐘
local notation "𝐢₀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (𝐩))
local notation "𝐢₁" => Cat.idPorts ws (𝐯𝐩)
local notation "𝐢₂" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 𝐘))
local notation "𝐛" => flatten Cat ws (Disc.term 𝐊 Δ)
local notation "𝐂" => CExpr.tensor 𝐢₀ (Cat.cupPorts ws (𝐯𝐩))
local notation "𝐈" => CExpr.tensor 𝐱 𝐢₂
local notation "𝐭" => CExpr.tensor 𝐢₁ (.tensor 𝐛 𝐢₂)
local notation "𝐄" => flatten Cat ws (Disc.term 𝐊 (.wrap (𝐩) 𝐘 (rotChi Cat ws oR oL q) Δ))
local notation "𝐚" => o + leafCount (𝐂) + leafCount (𝐈)
local notation "𝐯" => vb + nVars (𝐂) + nVars (𝐈)
local notation "𝐟" => o + leafCount 𝐢₀ + 2 * j
local notation "𝐦" => armMove T code act inProgram outP X 𝐖 𝐢₁ (.tensor 𝐛 𝐢₂) l y (𝐯) j

/-- Both paths from the same cup letter, with their output slots in the two identity trees of the wrap. -/
theorem rotWrap_wireEnds (hact : ∀ t, act t 1 = 1) (hq : q.1 < Cat.n1 ws) (hW : Cat.WordsListed ws)
    (hpos : PosAtL outP ρ c 𝐄 o i vb l) (hb : inLen 𝐖 𝐛 = (𝐩).length) (hj : j < 𝐧) :
    (∃ v, ((runTgt 𝐖 𝐢₁ (𝐚)).map Prod.fst)[j]? = some v ∧ 𝐰 (𝐟,0) v 𝐦) ∧
    (∃ v, ((runTgt 𝐖 𝐢₂ ((𝐚) + leafCount 𝐢₁ + leafCount 𝐛)).map Prod.fst)[𝐧 - 1 - j]? = some v ∧
      𝐰 (𝐟,0) v 1) := by
  change PosAtL outP ρ c (.comp (𝐂) (.comp (𝐈) (𝐭))) o i vb l at hpos
  have hY : Cat.Listed 𝐘 := chiEnds_word hW
  have hp : Cat.Listed (𝐩) := PlusCatalogue.listed_append.mpr ⟨chiEnds_list _, chiEnds_list _⟩
  have hdual : Cat.Listed (dualStr 𝐊 𝐘) := by rw [dualStr_eq, PlusCatalogue.listed_dual]; exact hY
  have hn : (𝐯𝐩).length = 𝐧 := by simp [Section14Composite.leafPorts, PlusCatalogue.pws]
  have hc := rotChi_wireEnds hW q oR oL (o + leafCount (𝐂))
  have hs₁ : inLen 𝐖 𝐢₁ = (𝐯𝐩).length := by
    rw [bandIds_inLen Cat ws _ hY, Section14Composite.leafPorts, List.length_map]
  have hs₂ : inLen 𝐖 𝐢₂ = (𝐯𝐩).length := by
    rw [bandIds_inLen Cat ws _ hdual, dualStr_eq]
    simp [Section14Composite.leafPorts, WordNode.dualWord]
  have hχ : WireSlice T code act inProgram outP X 𝐖 (plusPasses 𝐖) ρ c y 𝐱
      (o + leafCount (𝐂)) (𝐩).length 0 (𝐯𝐩).length := by
    rw [hn]
    exact wireSlice_rotChi hact hq hY hpos.compR.compL.tens_l
  have h := hpos.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram)
    (X := X) (ws := 𝐖) (passes := plusPasses 𝐖) (y := y)
  have hj' : j < (𝐯𝐩).length := by rwa [hn]
  have hp₀ := bandIds_tgt Cat ws _ hp o
  have hsingle := bandIds_single Cat ws _ hY
  have hi₁ := IsIdTree.idPorts Cat ws (𝐯𝐩)
  have hi₂ := IsIdTree.idPorts Cat ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 𝐘))
  refine ⟨h.rotWrapLeft hact hsingle hp₀ hi₁ hi₂ hc.1 hχ hs₁ hj', ?_⟩
  have hz := h.rotWrapRight hact hsingle hp₀ hi₁ hi₂ hc.1
    (by rw [hn]; exact hc.2.1) (by rw [hn]; exact hc.2.2) hs₁ hs₂ hb hj'
  rwa [hn] at hz

private theorem chiEnds_id_at {w : Word} (h : Cat.Listed w) (o : ℕ) {j : ℕ} (hj : j < w.length) :
    ((runTgt 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) o).map Prod.fst)[j]? =
      some (o + j,0) := by
  rw [← rotPos_ends, List.getElem?_map, wireIdent_src Cat ws _ (bandIds_single Cat ws w h) o j
    (by simpa [Section14Composite.leafPorts] using hj)]
  rfl

/-- The two paths at their explicit leaf coordinates. -/
theorem rotWrap_wirePoints (hact : ∀ t, act t 1 = 1) (hq : q.1 < Cat.n1 ws) (hW : Cat.WordsListed ws)
    (hpos : PosAtL outP ρ c 𝐄 o i vb l) (hb : inLen 𝐖 𝐛 = (𝐩).length) (hj : j < 𝐧) :
    𝐰 (𝐟,0) ((𝐚) + j,0) 𝐦 ∧
    𝐰 (𝐟,0) ((𝐚) + leafCount 𝐢₁ + leafCount 𝐛 + (𝐧 - 1 - j),0) 1 := by
  obtain ⟨⟨v,hv,hv'⟩,⟨w,hw,hw'⟩⟩ := rotWrap_wireEnds (T := T) (code := code) (inProgram := inProgram)
    (X := X) (y := y) hact hq hW hpos hb hj
  have hY : Cat.Listed 𝐘 := chiEnds_word hW
  have hdual : Cat.Listed (dualStr 𝐊 𝐘) := by rw [dualStr_eq, PlusCatalogue.listed_dual]; exact hY
  have hj' : j < (𝐘).length := by simpa [PlusCatalogue.pws] using hj
  have hr : 𝐧 - 1 - j < (dualStr 𝐊 𝐘).length := by
    rw [dualStr_eq]
    simp only [WordNode.dualWord, List.length_map, List.length_reverse]
    simpa [PlusCatalogue.pws] using (show 𝐧 - 1 - j < 𝐧 by omega)
  rw [chiEnds_id_at hY _ hj', Option.some.injEq] at hv
  rw [chiEnds_id_at hdual _ hr, Option.some.injEq] at hw
  subst v w
  exact ⟨hv',hw'⟩



end SymPlGH.Paper.Section14Record
