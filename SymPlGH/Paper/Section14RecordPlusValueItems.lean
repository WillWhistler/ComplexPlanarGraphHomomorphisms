module

public import SymPlGH.Paper.Section14RecordPlusValueNodes

/-!
# The identities, cups and pairings of items denote those of their expanded words

Over the program of the expansion of a record: the identity, the cup of the dual and the pairing of the ports of a list
of items denote the identity, the cup and the pairing of the expansion of its word (`cden_idItems`,
`cden_idItemsDual`, `cden_cupItemsDual`, `cden_capItems`); the identity, the cup and the pairing at a node of the
program those of the expansion of its word (`cden_identNode`, `cden_cupNode`, `cden_capNodeDual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped BigOperators

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {wk : ℕ → Word} {ws : WordProgram}

theorem PieceHyps.flatW_listed (h : PieceHyps Cat ws dimE) : ∀ W : Word, Cat.Listed (Cat.flatW W)
  | [] => by simp [PlusCatalogue.flatW]
  | a :: W => by
      have := h.flatW_listed W
      simp only [PlusCatalogue.flatW, List.flatMap_cons, PlusCatalogue.listed_append] at this ⊢
      exact ⟨h.wl a, this⟩

theorem PieceHyps.listedE (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a) (W : Word) :
    Cat.Listed (expandW wk W) := by
  rw [← flatW_eq hwl]; exact h.flatW_listed W

theorem PieceHyps.dfitsE (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a) (W : Word) :
    DFits dimE P (expandW wk W) :=
  h.dfits (h.listedE hwl W)

variable (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
include h hwl

theorem cden_idItems (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    CDen (Cat.plusProgram ws) (Cat.idPorts ws (Cat.ports ws l)) (NVal.idOn (expandW wk (itemsWord ws l))) := by
  have := cden_idPorts h (Cat.ports ws l)
  rwa [pws_ports h hwl l hl, flatW_eq hwl] at this

theorem cden_idItemsDual (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    CDen (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (Cat.ports ws l)))
      (NVal.idOn (expandW wk (WordNode.dualWord (itemsWord ws l)))) := by
  have := cden_idPorts h (dualPorts (Cat.ports ws l))
  rwa [pws_dualPorts, pws_ports h hwl l hl, flatW_eq hwl, ← expandW_dual] at this

theorem cden_cupItemsDual (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    CDen (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts (Cat.ports ws l)))
      (NVal.cupOf (expandW wk (WordNode.dualWord (itemsWord ws l)))) := by
  have := cden_cupPorts h (dualPorts (Cat.ports ws l))
  rwa [pws_dualPorts, pws_ports h hwl l hl, flatW_eq hwl, ← expandW_dual] at this

theorem cden_capItems (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    CDen (Cat.plusProgram ws) (Cat.capPorts ws (Cat.ports ws l)) (NVal.capOf (expandW wk (itemsWord ws l))) := by
  have := cden_capPorts h (Cat.ports ws l)
  rwa [pws_ports h hwl l hl, flatW_eq hwl] at this

theorem cden_identNode {p : ℕ} (hp : p < ws.length) :
    CDen (P := P) (Cat.plusProgram ws) (.identity (Cat.flatAddr ws p, false)) (NVal.idOn (expandW wk (ws.word p))) := by
  have := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.flatAddr ws p, false)
  rwa [port_flat hp, if_neg (by simp), flatW_eq hwl] at this

theorem cden_cupNode {p : ℕ} (hp : p < ws.length) :
    CDen (P := P) (Cat.plusProgram ws) (.cup (Cat.flatAddr ws p, false)) (NVal.cupOf (expandW wk (ws.word p))) := by
  have := cden_cup (pw := Cat.plusProgram ws) h.turns (Cat.flatAddr ws p, false) (h.dfits (h.port _))
  rwa [port_flat hp, if_neg (by simp), flatW_eq hwl] at this

theorem cden_capNodeDual {p : ℕ} (hp : p < ws.length) :
    CDen (P := P) (Cat.plusProgram ws) (.cap (Cat.flatAddr ws p, true))
      (NVal.capOf (expandW wk (WordNode.dualWord (ws.word p)))) := by
  have := cden_cap (pw := Cat.plusProgram ws) h.turns (Cat.flatAddr ws p, true) (h.dfits (h.port _))
  rwa [port_flat hp, if_pos rfl, flatW_eq hwl, ← expandW_dual] at this

end SymPlGH.Paper.Section14Record
