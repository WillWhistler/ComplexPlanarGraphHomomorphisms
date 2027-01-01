module

public import SymPlGH.Paper.Section14PlusDiscFamilyWireSlice
public import SymPlGH.Paper.Section14PlusDiscChiWire
public import SymPlGH.Paper.Section14CompositeRotationDisc
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosIds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBox

/-!
# The port letters at the colour crossings of a wrap (Lemma 14.47)

The two crossings of a side carry the whole port left by two positions.
An absent side leaves it in place. The bands join these slices at the
same intermediate offsets in the disc.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws₀ : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {s c0 : Bool} {q : ℕ × Bool} {o i vb : ℕ} {l : H}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 (plusPasses 𝐖) ρ c y
local notation "𝐒" => WireSlice T code act inProgram outP X 𝐖 (plusPasses 𝐖) ρ c y
local notation "𝐧" => (portWordAt 𝐖 q).length

/-- The port in a single ordinary crossing, from position one to position zero. -/
theorem wireSlice_crossRightOne (hact : ∀ t, act t 1 = 1) (hq : q.1 < Cat.n1 ws₀)
    (hcol : Cat.colourLetter s c0 ∈ Cat.letters)
    (hpos : PosAtL outP ρ c (Cat.crossRight ws₀ s c0 [q]) o i vb l) :
    𝐒 (Cat.crossRight ws₀ s c0 [q]) o 1 0 𝐧 := by
  intro u hu
  have e : Cat.crossRight ws₀ s c0 [q] = .comp (.tensor (Cat.crossPinv ws₀ s c0 q) (Cat.idPorts ws₀ []))
      (.tensor (.identity q) (.identity (Cat.colourPort ws₀ s c0))) := rfl
  refine ⟨(o+2,u), (o+10,u), ?_, ?_, wire_crossRightOne hact hq hcol hpos hu⟩
  · rw [e]
    simp only [runSrc, lettersAt, leafCount, PlusCatalogue.crossPinv, colourPort_length hcol, List.map_append,
      List.map_map, List.nil_append, List.append_assoc]
    rw [idx_range_app, idx_range_app_left _ hu]
    rfl
  · rw [e]
    simp only [runTgt, lettersAt, leafCount, PlusCatalogue.crossPinv, PlusCatalogue.crossProgram,
      PlusCatalogue.idPorts, List.map_append, List.map_map, Nat.zero_add]
    rw [idx_range_app_left _ hu]
    rfl

/-- The corresponding slice of the dual crossing from its chains in the disc. -/
theorem wireSlice_crossDualExpr (hact : ∀ t, act t 1 = 1) (hq : q.1 < Cat.n1 ws₀)
    (hpos : PosAtL outP ρ c (crossDualExpr Cat ws₀ s [q]) o i vb l) :
    𝐒 (crossDualExpr Cat ws₀ s [q]) o 1 0 𝐧 := by
  intro u hu
  refine ⟨(o+1,u), (o+10,u), ?_, ?_, wire_crossDual hact hq
    (Cat.colourLetter_mem s false) (Cat.colourLetter_mem s true) hpos hu⟩
  · simp only [crossDualExpr, PlusCatalogue.idPorts, runSrc, lettersAt, leafCount,
      colourPort_length (Cat.colourLetter_mem s true), List.map_append, List.map_map,
      List.append_nil]
    rw [idx_range_app, idx_range _ hu]
    rfl
  · simp only [crossDualExpr, PlusCatalogue.idPorts, PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev,
      PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, List.reverse_singleton, List.reverse_nil,
      runTgt, lettersAt, leafCount, List.map_append, List.map_map, List.nil_append, Nat.zero_add]
    rw [idx_range_app_left _ hu]
    rfl

private theorem chi_id_length {w : Word} (hl : Cat.Listed w) (o : ℕ) :
    (runTgt 𝐖 (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ w)) o).length = w.length := by
  obtain ⟨_,_,_,ht,_⟩ := tangle_idPorts (Cat := Cat) (ws := ws₀) o (Section14Composite.leafPorts Cat ws₀ w)
  rw [ht]
  have e := congrArg List.length (pws_leafPorts (Cat := Cat) (ws := ws₀) w hl)
  simpa only [PlusCatalogue.pws, List.length_flatMap, Function.comp_def, portsLenT] using e

private theorem chi_colours_listed (side : Option (RotSide P)) : Cat.Listed (rotSideColours Cat side) := by
  cases side with
  | none => intro a h; cases h
  | some sp =>
    intro a h
    simp only [rotSideColours, colourPair, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact Cat.colourLetter_mem _ _

private theorem chi_side_free (side : Option (RotSide P)) :
    OccFree (flatten Cat ws₀ (sideChi Cat ws₀ q side)) = true := by
  cases side with
  | none => exact rotPos_idFree Cat ws₀ _
  | some sp => rfl

/-- A present side moves the port past the colour and the dual colour. -/
theorem wireSlice_sideChi (hact : ∀ t, act t 1 = 1) (hq : q.1 < Cat.n1 ws₀)
    (hlist : Cat.Listed (Cat.pws ws₀ [q]))
    {side : Option (RotSide P)}
    (hpos : PosAtL outP ρ c (flatten Cat ws₀ (sideChi Cat ws₀ q side)) o i vb l) :
    𝐒 (flatten Cat ws₀ (sideChi Cat ws₀ q side)) o (rotSideColours Cat side).length 0 𝐧 := by
  cases side with
  | none =>
    rw [sideChi, flatten, rotSideColours, List.length_nil]
    apply WireSlice.of_ends (rotPos_ends Cat ws₀ _ o)
    rw [chi_id_length hlist]
    simp [PlusCatalogue.pws]
  | some sp =>
    simp only [sideChi, flatten, Section14Composite.crossPiece, crossDualPiece] at hpos ⊢
    refine WireSlice.comp (r := 1) ?_ ?_ hpos.wireBands hact rfl
    · refine WireSlice.tensor_right
        (wireSlice_crossRightOne hact hq (Cat.colourLetter_mem sp.side false) hpos.compL.tens_r) ?_ ?_
      · rw [rotPos_ends, chi_id_length]
        · rfl
        · intro a h; cases List.mem_singleton.mp h; exact Cat.colourLetter_mem _ _
      · rw [chi_id_length]
        · rfl
        · intro a h; cases List.mem_singleton.mp h; exact Cat.colourLetter_mem _ _
    · exact (wireSlice_crossDualExpr hact hq hpos.compR.tens_l).tensor_left _

/-- First pass the left side and then the right, conserving the width of the entire port. -/
theorem wireSlice_rotChi (hact : ∀ t, act t 1 = 1) (hq : q.1 < Cat.n1 ws₀)
    (hlist : Cat.Listed (Cat.pws ws₀ [q]))
    {oR oL : Option (RotSide P)}
    (hpos : PosAtL outP ρ c (flatten Cat ws₀ (rotChi Cat ws₀ oR oL q)) o i vb l) :
    𝐒 (flatten Cat ws₀ (rotChi Cat ws₀ oR oL q)) o
      (rotSideColours Cat oR ++ rotSideColours Cat oL).length 0 𝐧 := by
  simp only [rotChi, flatten] at hpos ⊢
  refine WireSlice.comp (r := (rotSideColours Cat oR).length) ?_ ?_ hpos.wireBands hact ?_
  · refine WireSlice.tensor_right (wireSlice_sideChi hact hq hlist hpos.compL.tens_r) ?_ ?_
    · rw [rotPos_ends, chi_id_length (chi_colours_listed _), List.length_append]
    · rw [chi_id_length (chi_colours_listed _), Nat.add_zero]
  · exact (wireSlice_sideChi hact hq hlist hpos.compR.tens_l).tensor_left _
  · simp only [OccFree, chi_side_free, rotPos_idFree, Bool.and_self]

theorem wireSlice_rotChi_of_wordsListed (hact : ∀ t, act t 1 = 1) (hq : q.1 < Cat.n1 ws₀)
    (hW : Cat.WordsListed ws₀) {oR oL : Option (RotSide P)}
    (hpos : PosAtL outP ρ c (flatten Cat ws₀ (rotChi Cat ws₀ oR oL q)) o i vb l) :
    𝐒 (flatten Cat ws₀ (rotChi Cat ws₀ oR oL q)) o
      (rotSideColours Cat oR ++ rotSideColours Cat oL).length 0 𝐧 := by
  refine wireSlice_rotChi hact hq ?_ hpos
  simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, PlusCatalogue.Listed]
    using PlusCatalogue.portWordAt_listed hW q



end SymPlGH.Paper.Section14Record
