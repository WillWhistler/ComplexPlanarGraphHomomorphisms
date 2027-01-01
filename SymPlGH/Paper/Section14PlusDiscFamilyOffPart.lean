module

public import SymPlGH.Paper.Section14PlusDiscFamilyOffWeight
public import SymPlGH.Paper.Section14PlusDiscFamilyOffCross
public import SymPlGH.Paper.Section14RecordPlusPorts
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds

/-! Label counts of the concrete primitive pieces in a symbolic disc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CoreProg (wordLens)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐥" => coLW (wordLens (𝐖))
local notation "𝐚" => ecAr (S := P.R.signature) (𝐥)
local notation "𝐥𝐞" => leafPorts Cat ws

theorem coAr_ident (w : Word) :
    (𝐚) (Cat.idPorts ws (𝐥𝐞 w)) = coIdAr w.length := by
  rw [coAr_idPorts, leafPorts, List.length_map]

theorem coAr_bend (w : Word) (h : Cat.Listed w) :
    (𝐚) (Cat.cupPorts ws (𝐥𝐞 w)) = coCupAr w.length := by
  rw [coAr_cupPorts, leafPorts, List.length_map]
  intro p hp
  rw [coLW_cup_wordLens, bandIds_single Cat ws w h p hp]

theorem coAr_rotPair (w : Word) (h : Cat.Listed w) :
    (𝐚) (Cat.capPorts ws (𝐥𝐞 w)) = coCapAr w.length := by
  rw [coAr_capPorts, leafPorts, List.length_map]
  intro p hp
  rw [coLW_cap_wordLens, bandIds_single Cat ws w h p hp]

theorem coAr_close (p : ℕ) (hp : p < ws.length) :
    (𝐚) (.cap (Cat.flatAddr ws p,true)) = 12 * (Cat.flatW (ws.word p)).length + 3 := by
  change (𝐥) (capTok (Cat.flatAddr ws p,true)) + 0 = _
  rw [coLW_cap_wordLens, Nat.add_zero]
  simp [portWordAt, Cat.word_flatAddr ws p hp, WordNode.dualWord, PlusCatalogue.flatW]

theorem coAr_tablePort (s c : Bool) (p : ℕ × Bool) (hp : Cat.Low ws p) :
    (𝐚) (Cat.crossProgram ws s c p) = 6 * (portWordAt (𝐖) p).length + 8 := by
  obtain ⟨q, b⟩ := p
  change q < Cat.n1 ws at hp
  change (𝐥) (2,Cat.crossLabel,(Cat.catAddr ws q b s c true,false),
    (Cat.catAddr ws q b s c false,false)) + 0 = _
  rw [coLW_table_wordLens, Nat.add_zero]
  have h : portWordAt (𝐖) (Cat.catAddr ws q b s c true,false) =
      portWordAt (𝐖) (q,b) ++ [Cat.colourLetter s c] := by
    change (𝐖).word _ = _
    rw [Cat.word_catAddr ws q hp, word_portNode (Cat := Cat) (ws := ws) hp]
    rfl
  rw [h, List.length_append, List.length_singleton, Nat.add_sub_cancel]

theorem coAr_crossRight1 (s c : Bool) (p : ℕ × Bool) (hp : Cat.Low ws p) :
    (𝐚) (Cat.crossRight1 ws s c p) = 30 * (portWordAt (𝐖) p).length + 28 := by
  have hf : (portWordAt (𝐖) (p.1,!p.2)).length = (portWordAt (𝐖) p).length := by
    rw [sLength_portWordAt, sLength_portWordAt]
  have hi (p : ℕ × Bool) : (𝐚) (.identity p) = 1 := rfl
  have hu : (𝐚) (.cup p) = 12 * (portWordAt (𝐖) p).length + 3 :=
    (Nat.add_zero ((𝐥) (cupTok p))).trans (coLW_cup_wordLens _ _)
  have hc : (𝐚) (.cap p) = 12 * (portWordAt (𝐖) p).length + 3 :=
    (Nat.add_zero ((𝐥) (capTok p))).trans (coLW_cap_wordLens _ _)
  simp only [PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, ecAr_comp, ecAr_tensor, hi, hu, hc,
    coAr_tablePort Cat ws s c (p.1,!p.2) hp, hf]
  omega

theorem coAr_colour_len (s c : Bool) : (portWordAt (𝐖) (Cat.colourPort ws s c)).length = 1 := by
  rw [PlusCatalogue.colourPort]
  change ((𝐖).word _).length = _
  rw [Cat.word_leafAddr ws _ (Cat.colourLetter_mem s c)]
  rfl

theorem coAr_cross (s : Bool) (ps : List (ℕ × Bool)) (hp : ∀ p ∈ ps, Cat.Low ws p) :
    (𝐚) (crossPiece Cat ws s ps).expr = coRightAr ps.length (sWLen Cat ws ps) :=
  coAr_crossRight Cat ws _ s false ps (fun p h => coAr_crossRight1 Cat ws s false p (hp p h))

theorem coAr_crossDual (s : Bool) (ps : List (ℕ × Bool)) (hp : ∀ p ∈ ps, Cat.Low ws p) :
    (𝐚) (crossDualPiece Cat ws s ps).expr = coDualAr ps.length (sWLen Cat ws ps) :=
  coAr_crossDualExpr Cat ws _ s ps (fun p h => coAr_tablePort Cat ws s false p (hp p h))
    (by rw [coLW_cap_wordLens, coAr_colour_len]) (by rw [coLW_cup_wordLens, coAr_colour_len])

end SymPlGH.Paper.Section14Composite
