module

public import SymPlGH.Paper.Section14PlusDetachedNodeInv
public import SymPlGH.Paper.Section14PlusDetachedCrossLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupComp
public import SymPlGH.Paper.Section14PlusDetachedSimCrossLeft
public import SymPlGH.Paper.Section14RecordPlusEntryValuesLifts

/-! # Lookup of the tree target at the final crossing and identities of a detached tree -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {e : ℕ × CExpr P.R.signature} {x : ℕ × ℕ} {o : ℕ} {s : Bool}
    {q : ℕ × Bool} {Y : List (ℕ × Bool)}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐧" => (portWordAt 𝐖 q).length
local notation "𝐭" => Cat.crossProgram ws s false q

private theorem detLookup_ids (he : e ∈ leavesFrom (Cat.idPorts ws Y) o)
    (hx : x ∈ (runSrc 𝐖 e.2 e.1).map Prod.fst ∨ x ∈ (runTgt 𝐖 e.2 e.1).map Prod.fst) :
    ∃ g < (portLens 𝐖 Y).sum, identsLetter (portLens 𝐖 Y) (x.1 - o) x.2 = some g := by
  have hu := idPorts_leaf_letters Cat ws 𝐖 Y o e he x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  obtain ⟨g,hg⟩ := List.mem_iff_getElem?.mp hz
  have hb := (List.getElem?_eq_some_iff.mp hg).1
  rw [wireIdents_length] at hb
  exact ⟨g, hb, (idPorts_src_idx _ _ _ _ hg).2.2⟩

/-- The two positions between the input and output port letters carry the colour. -/
private theorem detLookup_tab (hq : q.1 < Cat.n1 ws) {b : ℕ}
    (hx : x ∈ (runSrc 𝐖 𝐭 b).map Prod.fst ∨ x ∈ (runTgt 𝐖 𝐭 b).map Prod.fst)
    (hc : (leafLetterF Cat ws 𝐭 x.2).map (colF Cat) ≠ some true) :
    x.2 < 𝐧 ∨ 𝐧 + 2 ≤ x.2 ∧ x.2 < 2 * 𝐧 + 2 := by
  have ha : portWordAt 𝐖 (Cat.catAddr ws q.1 q.2 s false true, false) =
      portWordAt 𝐖 q ++ [Cat.colourLetter s false] := by
    change (𝐖).word _ = _
    rw [Cat.word_catAddr ws q.1 hq, ite_eq_left rfl, word_portNode hq]
  have hb : portWordAt 𝐖 (Cat.catAddr ws q.1 q.2 s false false, false) =
      Cat.colourLetter s false :: portWordAt 𝐖 q := by
    change (𝐖).word _ = _
    rw [Cat.word_catAddr ws q.1 hq, ite_eq_right (by decide), word_portNode hq]
  have hlim : x.2 < 2 * 𝐧 + 2 := by
    simp only [PlusCatalogue.crossProgram, runSrc, runTgt, lettersAt, ha, hb, List.length_append,
      List.length_nil, List.length_cons, List.map_map, Function.comp_def, List.mem_map,
      List.mem_range] at hx
    rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp only <;> omega
  have h1 : x.2 ≠ 𝐧 := by
    intro h
    apply hc
    simp [PlusCatalogue.crossProgram, leafLetterF, ha, h, colF_colourLetter]
  have h2 : x.2 ≠ 𝐧 + 1 := by
    intro h
    apply hc
    simp [PlusCatalogue.crossProgram, leafLetterF, ha, hb, h, colF_colourLetter]
  omega


set_option maxHeartbeats 1500000 in
private theorem detLookup_cross {ps : List (ℕ × Bool)}
    (hps : ∀ q ∈ ps, q.1 < Cat.n1 ws)
    (he : e ∈ leavesFrom (Cat.crossLeftRev ws s false ps) o)
    (he1 : e.1 = x.1)
    (hx : x ∈ (runSrc 𝐖 e.2 e.1).map Prod.fst ∨ x ∈ (runTgt 𝐖 e.2 e.1).map Prod.fst)
    (hc : (leafLetterF Cat ws e.2 x.2).map (colF Cat) ≠ some true) :
    ∃ g < (portLens 𝐖 ps.reverse).sum, crossLeftIdx Cat ws s false ps o x = some g := by
  induction ps generalizing o with
  | nil =>
    simp only [PlusCatalogue.crossLeftRev, leavesFrom, List.mem_singleton] at he
    subst e
    have ht : x.2 < 1 := by
      simp only [runSrc, runTgt, lettersAt, word_colourPort, List.length_singleton,
        List.map_map, Function.comp_def, List.mem_map, List.mem_range, or_self] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hi
    exact (hc (by simp [leafLetterF, word_colourPort, show x.2 = 0 by omega, colF_colourLetter])).elim
  | cons q ps ih =>
    have hq := hps q (by simp)
    have htail : ∀ q ∈ ps, q.1 < Cat.n1 ws := fun b h => hps b (List.mem_cons_of_mem _ h)
    rw [portLens_sum_reverse_cons]
    change e ∈ leavesFrom (.comp (.tensor (Cat.idPorts ws ps.reverse) (Cat.crossProgram ws s false q))
      (.tensor (Cat.crossLeftRev ws s false ps) (.identity q))) o at he
    have ht : leafCount (Cat.crossProgram ws s false q) = 1 := rfl
    have hl : ∀ b, leavesFrom (Cat.crossProgram ws s false q) b = [(b, Cat.crossProgram ws s false q)] := fun _ => rfl
    simp only [leavesFrom, List.mem_append, List.mem_singleton, leafCount, ht, hl, ← Nat.add_assoc] at he
    rcases he with (he|rfl)|(he|rfl)
    · obtain ⟨g,hg,hi⟩ := detLookup_ids he hx
      have hh := leavesFrom_bound _ _ _ he
      rw [he1] at hh
      refine ⟨g, by omega, ?_⟩
      rw [crossLeftIdx]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left hh.2, hi]
    · have hxx : x.1 = o + leafCount (Cat.idPorts ws ps.reverse) := he1.symm
      have hh := detLookup_tab (s := s) hq hx hc
      rw [crossLeftIdx]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hxx]
      rcases hh with hh|hh
      · rw [ite_eq_left hh]
        refine ⟨_, ?_, rfl⟩
        omega
      · rw [ite_eq_right (by omega), ite_eq_left hh]
        refine ⟨_, ?_, rfl⟩
        omega
    · have hh := leavesFrom_bound _ _ _ he
      rw [he1] at hh
      obtain ⟨g,hg,hi⟩ := ih htail he
      exact ⟨g, by omega, (crossLeftIdx_rec q ps o x hh.1 hh.2).trans hi⟩
    · have hxx : x.1 = o + leafCount (Cat.idPorts ws ps.reverse) + 1 + leafCount (Cat.crossLeftRev ws s false ps) := he1.symm
      have hlt : x.2 < (portWordAt 𝐖 q).length := by
        simp only [runSrc, runTgt, lettersAt, List.map_map, Function.comp_def, List.mem_map, List.mem_range, or_self] at hx
        obtain ⟨i,hi,rfl⟩ := hx
        exact hi
      rw [crossLeftIdx]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hxx, ite_eq_left hlt]
      refine ⟨_, ?_, rfl⟩
      omega

variable {K : RecordKit} {r : Record} {incl one tm two : CExpr P.R.signature}
    {U : ℕ × ℕ → Prop} {iT vbT : ℕ}

local notation "𝐖𝐫" => Cat.plusProgram r.program
local notation "𝐨𝐓" => o + leafCount incl + 1 + leafCount one
local notation "𝐨𝐂" => 𝐨𝐓 + leafCount tm + 2
local notation "𝐂𝐋" => Cat.crossLeft r.program s false Y
local notation "𝐨𝐘" => 𝐨𝐂 + leafCount 𝐂𝐋 + leafCount two
local notation "𝐈𝐘" => Cat.idPorts r.program Y

/-- Every selected letter on the upper crossing or final identity comes from a target
letter of the tree map. The crossing discards the two colour slots of each table. -/
theorem Record.detached_lookup
    (hps : ∀ q ∈ Y.reverse, q.1 < Cat.n1 r.program)
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet 𝐖𝐫 (Record.plusD Cat K r) 0 x)
    (ht : PosAt (Record.plusD Cat K r) (detachedE Cat r.program s Y incl one tm two) o iT vbT)
    (hout : outLettersC P.X 𝐖𝐫 tm = (Cat.pws r.program Y).map P.X.letterOf) :
    (∀ x : ℕ × ℕ, U x → 𝐨𝐂 ≤ x.1 → x.1 < 𝐨𝐂 + leafCount 𝐂𝐋 →
      ∃ (g : ℕ) (a : (ℕ × ℕ) × Bool), crossLeftIdx Cat r.program s false Y.reverse 𝐨𝐂 x = some g ∧
        (runTgt 𝐖𝐫 tm 𝐨𝐓)[g]? = some a) ∧
    (∀ x : ℕ × ℕ, U x → 𝐨𝐘 ≤ x.1 → x.1 < 𝐨𝐘 + leafCount 𝐈𝐘 →
      ∃ (g : ℕ) (a : (ℕ × ℕ) × Bool), identsLetter (portLens 𝐖𝐫 Y) (x.1 - 𝐨𝐘) x.2 = some g ∧
        (runTgt 𝐖𝐫 tm 𝐨𝐓)[g]? = some a) := by
  have hlen : (runTgt 𝐖𝐫 tm 𝐨𝐓).length = (portLens 𝐖𝐫 Y).sum := by
    rw [length_runTgt_outL (X := P.X), hout, List.length_map, portLens_sum]
    rfl
  have pCL : PosAt (Record.plusD Cat K r) 𝐂𝐋 𝐨𝐂 _ _ :=
    detPosAt_congr ht.compR.compR.compL.tens_r (by simp only [leafCount]; omega)
  have pIY : PosAt (Record.plusD Cat K r) 𝐈𝐘 𝐨𝐘 _ _ :=
    detPosAt_congr ht.compR.compR.compR.tens_r (by simp only [leafCount]; omega)
  constructor
  · intro x hu h1 h2
    obtain ⟨e, he, he1, hePD, hxe⟩ := leafLet_sub_pos pCL (hUl _ hu) h1 h2
    have hc : (leafLetterF Cat r.program e.2 x.2).map (colF Cat) ≠ some true := by
      intro hc
      have hbit := hU x hu
      have heb : (x.1,e.2) ∈ leavesFrom (Record.plusD Cat K r) 0 := by rw [← he1]; exact hePD
      obtain ⟨x1, x2⟩ := x
      rw [colAt_of_leaf (leavesFrom_nodup _ 0) heb x2, hc] at hbit
      contradiction
    obtain ⟨g,hg,hi⟩ := detLookup_cross (s := s) hps he he1 hxe hc
    rw [List.reverse_reverse, ← hlen] at hg
    exact ⟨g, _, hi, List.getElem?_eq_getElem hg⟩
  · intro x hu h1 h2
    obtain ⟨e, he, _, _, hxe⟩ := leafLet_sub_pos pIY (hUl _ hu) h1 h2
    obtain ⟨g,hg,hi⟩ := detLookup_ids he hxe
    rw [← hlen] at hg
    exact ⟨g, _, hi, List.getElem?_eq_getElem hg⟩


end SymPlGH.Paper.Section14Record
