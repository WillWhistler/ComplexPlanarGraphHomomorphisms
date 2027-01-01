module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryTraceP
public import SymPlGH.Paper.Section14PlusDiscFamilyTracesCode
public import SymPlGH.Paper.Section14PlusDiscFamilyPlaceItems

/-! Computing the insertion traces needed for the keys of a placed cup. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens inProgram inProgram_run entProgram entProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}

section Disc
variable (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (ts : Program I (Option (List (DTok P))) eI (optionBitEncoding (dtoksBits P)))
    (j : Program I ℕ eI NB) (Xs : Program I (List (List SItem)) eI (listBitEncoding swBits))

/-- Read the sequence of insertion traces on a present symbolic disc. -/
def keyPlaceDiscP : Program I (Option (List (List Step × ℕ))) eI
    (optionBitEncoding (listBitEncoding traceBits)) :=
  obindProgram ts [] ((optionSome _).comp
    (sCupTracesP (inProgram W) (inProgram lens) (entProgram (dtoksBits P)) (inProgram j) (inProgram Xs)))

private theorem keyPlaceDiscP_run (x : I) (ws : WordProgram) (d : Option (SDisc P))
    (hw : W.run x = Cat.plusProgram ws) (hl : lens.run x = wordLens (Cat.plusProgram ws))
    (ht : ts.run x = d.map (Disc.stoks Cat ws)) :
    (keyPlaceDiscP W lens ts j Xs).run x =
      d.map fun a => sCupTraces Cat ws a (j.run x) (Xs.run x) := by
  rw [keyPlaceDiscP, obindProgram_run, ht]
  cases d with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.bind_some, Program.comp_run, optionSome_run]
    rw [sCupTracesP_run Cat ws _ _ _ _ _ _ a (by rw [inProgram_run, hw])
      (by rw [inProgram_run, hl]) (by rw [entProgram_run]), inProgram_run, inProgram_run]

end Disc

variable (ws W : Program I WordProgram eI programBits)
    (lens G : Program I (List ℕ) eI LNB) (p n : Program I ℕ eI NB)
    (l : Program I (Option (List Item × List Item)) eI OLegsB)
    (A : Program I (TokParts P) eI (tokPartsBits P))

/-- Split the target items and use their expanded prefix length for the first insertion.
The trace is absent if either the item cut or the disc is missing. -/
def keyPlaceP : Program I (Option (List (List Step × ℕ))) eI (optionBitEncoding (listBitEncoding traceBits)) :=
  let j := sWLenP (inProgram lens) (portsP CP (inProgram ws) srcE)
  let ts := (projectFirst _ _).comp A
  obindProgram (placeItemsP ws n l) ([], [])
    (keyPlaceDiscP (inProgram W) (inProgram lens) (inProgram ts) j (inProgram (sCupBlocksP CP ws lens p G)))

theorem keyPlaceP_run (x : I) (sa : SNodeParts P) (na : NodeParts P)
    (hw : W.run x = Cat.plusProgram (ws.run x)) (hl : lens.run x = wordLens (W.run x))
    (ha : A.run x = sa.toks Cat (ws.run x)) (hra : NPRel Cat (ws.run x) sa na) :
    (keyPlaceP CP ws W lens G p n l A).run x =
      match (l.run x).bind fun la => splitItems (ws.run x) (n.run x) la.2, na.disc with
      | some c, some da => some (cupTraces (plusKinds Cat (ws.run x)) da (discLetters Cat (ws.run x) c.1).length
          (cupBlocks Cat (ws.run x) (p.run x) (G.run x)))
      | _, _ => none := by
  rw [hw] at hl
  rw [keyPlaceP, obindProgram_run, placeItemsP_run]
  cases he : (l.run x).bind (fun la => splitItems (ws.run x) (n.run x) la.2) with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    rw [keyPlaceDiscP_run (Cat := Cat) _ _ _ _ _ _ (ws.run x) sa.disc (by rw [inProgram_run, hw])
      (by rw [inProgram_run, hl]) (by rw [inProgram_run, Program.comp_run, projectFirst_run, ha]; rfl)]
    rw [inProgram_run, sCupBlocksP_run CP ws lens p G x hl]
    rw [sWLenP_run (Cat := Cat) (ws.run x) _ _ _ (by rw [inProgram_run, hl]), portsProgram_run]
    simp only [inProgram_run, srcE, Program.comp_run, entProgram_run, projectFirst_run, sWLen, spellW_ports]
    rcases optRel_cases hra.1 with ⟨hs, hd⟩ | ⟨d, da, hs, hd, hr⟩
    · rw [hs, hd]
      rfl
    · rw [hs, hd, Option.map_some, ← cupTraces_rel _ _ _ hr, sCupBlocks_spell]


end SymPlGH.Paper.Section14Composite
