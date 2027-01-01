module

public import SymPlGH.Paper.Section14RecordPlusEval
public import SymPlGH.Paper.Section14RecordPlusEntryIslandRails
public import SymPlGH.Paper.Section14RecordPlusEvalLayout
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTree

/-!
# The rest of a detached tree and the core of its island (Section 14.10)

After its inclusion a detached node of `D⁺` is the equality tensor of one leg followed by its tree between the
identities of the two colour wires, then its rail: the crossing of the colour wire with its string and the equality
tensor of two legs (`nodePlus_detached_rest`). After the legs of the bank wire and the closure, its island core is the
unit of the enlarged COPY followed by the enlarged recursion of its tree of the strand (`evalIsland_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The rest of a detached node after its inclusion.** -/
theorem nodePlus_detached_rest (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature)) {i : ℕ} {t : RTree}
    {w : ℕ} {incl rest : CExpr P.R.signature}
    (h : Cat.nodePlus ws leg K legs env i (.detached t w) = some (.comp incl rest)) {m : Letter}
    (hm : (K.detached t ws w).src = [m]) :
    ∃ (one two tm : CExpr P.R.signature) (j' : ℕ) (l : List Item),
      Cat.occAt ws leg i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one ∧
      Cat.treeMap ws leg i (Cat.side m) t 2 = some (tm, j') ∧
      Cat.occAt ws leg i j' (Cat.eqTwo (Cat.side m))
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two ∧
      t.items = some l ∧
      rest = .comp (.tensor (.identity (Cat.colourPort ws (Cat.side m) true))
          (.tensor (.comp one tm) (.identity (Cat.colourPort ws (Cat.side m) false))))
        (.comp (.tensor (.identity (Cat.colourPort ws (Cat.side m) true))
            (Cat.crossLeft ws (Cat.side m) false (Cat.ports ws (dualItems l))))
          (.tensor two (Cat.idPorts ws (Cat.ports ws (dualItems l))))) := by
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨incl', -, one, hone, tm, htm, two, htwo, l, hl, heq⟩ := h
  simp only [CExpr.comp.injEq] at heq
  exact ⟨one, two, tm.1, tm.2, l, hone, htm, htwo, hl, heq.2.symm⟩

variable (Ev : EvalData (P := P)) (K : RecordKit) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The core of the island of a detached node**: the unit of the enlarged COPY followed by the enlarged recursion
of its tree of the strand. -/
theorem evalIsland_core (r : Record) {i : ℕ} {t : RTree} {w : ℕ} {r₁ tcl core : CExpr P.R.signature}
    (h : evalIsland Cat Ev K leg r i t w =
      some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))))
    {sg : Bool × ℕ × GPTree} (hd : evalDetached Cat Ev K r.program t w = some sg) :
    ∃ body, islandBody (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
        (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1))
        (sg.2.2.toG (Cat.plusProgram r.program).word (Ev.decL sg.1) (Ev.decZ sg.1)) 0 = some body ∧
      core = .comp (.table (Ev.labCu sg.1) (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false)
          (Ev.decZ sg.1) (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
          (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1)).root
          (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false)
          (Ev.decZ sg.1) (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
          (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1)).leg) body := by
  unfold evalIsland at h
  rw [hd, Option.bind_some] at h
  obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp h
  unfold islandCore at hc
  obtain ⟨body, hbody, rfl⟩ := Option.map_eq_some_iff.mp hc
  simp only [CExpr.tensor.injEq, CExpr.comp.injEq] at hce
  exact ⟨body, hbody, hce.2.2.2.symm⟩

/-- **The written words of the island core of a detached node sit at their ports**: the tree of the strand is placed
from the offset `0`, its port lists read in the evaluation program. -/
theorem islandPlaced_evalIsland (r : Record) {i : ℕ} {t : RTree} {w : ℕ} (hlt : i < r.exprs.length)
    (hi : r.exprs.getD i (.cup 0) = .detached t w) {sg : Bool × ℕ × GPTree}
    (hd : evalDetached Cat Ev K r.program t w = some sg)
    (good : ∀ ξ ∈ islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2,
      ∀ e ∈ ξ.map Prod.fst, e < evalBase Cat Ev K r i) (empty : ℕ × Bool) (lCl lCu lDp lSl lDl : ℕ)
    (dec : ℕ → Option (Fin P.R.signature.coupons)) :
    IslandPlaced (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 empty lCl lCu lDp lSl lDl dec) (Record.evalProgram Cat Ev K r)
      (evalWords Cat Ev K r.program (Cat.plusProgram r.program) (r.exprs.take i)).word (Ev.leafP r.program)
      (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) 0 sg.2.2 := by
  intro k ξ hk
  have hk' : (islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2)[3 + k]? =
      some ξ := by
    simp only [islandPortLists]
    rw [List.getElem?_append_right (by simp)]
    simpa using hk
  show (Record.evalProgram Cat Ev K r).word (islandAddr (Ev.leafP r.program) (Cat.colourLetter sg.1 false)
    (Ev.decZ sg.1) (evalBase Cat Ev K r i) sg.2.2 (3 + (0 + k))) = _
  rw [Nat.zero_add]
  exact word_evalProgram_island Cat Ev K r hlt hi hd good (3 + k) ξ hk'

end SymPlGH.Paper.Section14Record
