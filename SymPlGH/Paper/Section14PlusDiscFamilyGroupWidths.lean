module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds

/-!
# The lists of port widths read at a bend (Lemma 14.47)

An empty word of identities is represented by one identity of width zero, which
has no letter at any slot. The empty cup has no cup leaves.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem cupGroup_widths (W : WordProgram) : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    ((leavesFrom (Cat.cupPorts ws ps) o).filterMap fun e => match e.2 with
      | .cup q => some (portWordAt W q).length
      | _ => none) = cupGroupLens W ps
  | [], _ => rfl
  | [_], _ => rfl
  | p::q::qs, o => by
    simp [PlusCatalogue.cupPorts, leavesFrom, List.filterMap_append, cupGroup_widths W (q::qs), cupGroupLens]

theorem idents_widths : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    ((leavesFrom (Cat.idPorts ws ps) o).filterMap fun e => match e.2 with
      | .identity q => some (portWordAt (Cat.plusProgram ws) q).length
      | _ => none) = if ps = [] then [0] else portLens (Cat.plusProgram ws) ps
  | [], o => by simp [PlusCatalogue.idPorts, leavesFrom, bandIds_empty Cat ws]
  | [_], _ => rfl
  | p::q::qs, o => by
    simp [PlusCatalogue.idPorts, leavesFrom, idents_widths (q::qs), portLens]

theorem identsLetter_zero_width (rel t : ℕ) : identsLetter [0] rel t = none := by
  cases rel <;> simp [identsLetter]

theorem identsLetter_widths_eq (W : WordProgram) (ps : List (ℕ × Bool)) (rel t : ℕ) :
    identsLetter (if ps = [] then [0] else portLens W ps) rel t = identsLetter (portLens W ps) rel t := by
  cases ps with
  | nil => rw [ite_eq_left rfl, identsLetter_zero_width]; simp [identsLetter, portLens]
  | cons p ps => rfl

theorem identsLetter_widths (ps : List (ℕ × Bool)) (o rel t : ℕ) :
    identsLetter ((leavesFrom (Cat.idPorts ws ps) o).filterMap fun e => match e.2 with
      | .identity q => some (portWordAt (Cat.plusProgram ws) q).length
      | _ => none) rel t = identsLetter (portLens (Cat.plusProgram ws) ps) rel t := by
  rw [idents_widths, identsLetter_widths_eq]

theorem identsLetter_widths_nil (o rel t : ℕ) :
    identsLetter ((leavesFrom (Cat.idPorts ws []) o).filterMap fun e => match e.2 with
      | .identity q => some (portWordAt (Cat.plusProgram ws) q).length
      | _ => none) rel t = none := by
  rw [idents_widths, ite_eq_left rfl, identsLetter_zero_width]

theorem portLens_sum (ps : List (ℕ × Bool)) :
    (portLens (Cat.plusProgram ws) ps).sum = (Cat.portsWord ws ps).length := by
  rw [PlusCatalogue.portsWord, List.length_flatMap]
  rfl

theorem cupGroupLens_sum (ps : List (ℕ × Bool)) :
    (cupGroupLens (Cat.plusProgram ws) ps).sum = (Cat.portsWord ws ps).length :=
  portLens_sum Cat ws ps


end SymPlGH.Paper.Section14Composite
