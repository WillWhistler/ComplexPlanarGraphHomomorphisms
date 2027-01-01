module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosIds
public import SymPlGH.Paper.Section14CompositeExpansion

/-!
# Identity bands on the listed letters of a word

The identity at the list of leaf ports carries the given letters on both boundaries
and introduces no occurrences or variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem bandIds_empty : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).length = 0 := by
  simp [portWordAt, Cat.word_emptyAddr ws]

theorem bandIds_single (Xs : Word) (h : Cat.Listed Xs) :
    ∀ p ∈ Section14Composite.leafPorts Cat ws Xs, (portWordAt (Cat.plusProgram ws) p).length = 1 := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  simp [portWordAt, Cat.word_leafAddr ws a (h a ha)]

theorem bandIds_free (Xs : Word) :
    OccFree (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs)) = true :=
  rotPos_idFree Cat ws _

private theorem bandIds_vars : ∀ ps : List (ℕ × Bool), CExpr.varKinds (Cat.idPorts ws ps) = []
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
    simp only [PlusCatalogue.idPorts, CExpr.varKinds, bandIds_vars (q :: ps), List.nil_append]

theorem bandIds_zero (Xs : Word) :
    nVars (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs)) = 0 := by
  rw [nVars, bandIds_vars]
  rfl

variable (X : CompressedExpansion P.R.signature)

theorem bandIds_in (Xs : Word) (h : Cat.Listed Xs) :
    inLettersC X (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs)) =
      Xs.map X.letterOf := by
  induction Xs with
  | nil =>
    simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, inLettersC, portWordAt, Cat.word_emptyAddr ws]
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := PlusCatalogue.listed_cons.mp h
    cases xs with
    | nil =>
      simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, inLettersC, portWordAt, Cat.word_leafAddr ws a ha]
    | cons b xs =>
      change (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false)).map X.letterOf ++
        inLettersC X (Cat.plusProgram ws)
          (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (b :: xs))) = _
      rw [ih hs]
      simp [portWordAt, Cat.word_leafAddr ws a ha]

private theorem bandIds_same : ∀ ps : List (ℕ × Bool),
    outLettersC X (Cat.plusProgram ws) (Cat.idPorts ws ps) =
      inLettersC X (Cat.plusProgram ws) (Cat.idPorts ws ps)
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
    simp only [PlusCatalogue.idPorts, inLettersC, outLettersC, bandIds_same (q :: ps)]

theorem bandIds_out (Xs : Word) (h : Cat.Listed Xs) :
    outLettersC X (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs)) =
      Xs.map X.letterOf := by
  rw [bandIds_same, bandIds_in Cat ws X Xs h]

theorem bandIds_inLen (Xs : Word) (h : Cat.Listed Xs) :
    inLen (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs)) = Xs.length := by
  rw [← length_inLettersC P.X, bandIds_in Cat ws P.X Xs h, List.length_map]

theorem bandIds_tgt (Xs : Word) (h : Cat.Listed Xs) (o : ℕ) :
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs)) o).length =
      Xs.length := by
  rw [← rotPos_ends, length_runSrc, bandIds_inLen Cat ws Xs h]


end SymPlGH.Paper.Section14Record
