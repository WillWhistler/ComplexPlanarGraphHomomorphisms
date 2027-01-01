module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Faces
public import SymPlGH.Complexity.Structured.FramedListSet

/-!
# The dart code after the contraction by machines (Lemma 14.8 on records)

The dart code after the contraction (`DartCode.m2Code`): the surviving darts with the bridged rotation and the
pairing renumbered by rank, their shores and colours, and their corner names with the corner of `ra` named as the
corner of `R (L z)`. `m2CodeP` computes it on a record of the shape `opShape`, where the darts are those below the
rotation table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run memP memP_run eqP eqP_run mapWithProgram
  mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run)

namespace M2

/-- The four darts that the contraction removes, read on the record and the dart. -/
def gone4P : Program M2In (List ℕ) rdBits LNB := numsP [m2zSP, LP gP m2zSP, bP, rcP]

/-- **The surviving darts**, among the darts below the rotation table. -/
def keptDartsP : Program M2In (List ℕ) rdBits LNB :=
  flatMapWithProgram (shapeDartsP m2rP) (ifProgram (memP (entProgram NB) (inProgram gone4P)) (constant _ LNB []) (singleProgram (entProgram NB)))

theorem keptDartsP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    keptDartsP.run x = (List.range x.1.graph.count).filter (x.1.graph.m2Keep (x.1.m2z x.2)) := by
  have hm : min x.1.graph.count (x.1.graph.left.length + 1) = x.1.graph.count := Nat.min_eq_left h
  simp only [keptDartsP, flatMapWithProgram_run, shapeDartsP_run, m2rP, projectFirst_run, hm, ifProgram_run, memP_run, entProgram_run,
    inProgram_run, gone4P, numsP_run, singleProgram_run, constant_run]
  rw [← flatMap_ite_eq_filter]
  congr 1; funext i
  simp only [DartCode.m2Keep, List.map_cons, List.map_nil, m2zSP_run, LP_run, gP, graphP_run, m2rP, projectFirst_run,
    bP_run, rcP_run]
  by_cases h1 : i = x.1.m2z x.2 <;> by_cases h2 : i = x.1.graph.L (x.1.m2z x.2) <;>
    by_cases h3 : i = x.1.graph.R (x.1.m2z x.2) <;> by_cases h4 : i = x.1.graph.R (x.1.graph.L (x.1.m2z x.2)) <;>
    simp [h1, h2, h3, h4]

/-- A datum of the record and the dart, read with a dart. -/
abbrev upI {X : Type} {eX : BitEncoding X} (p : Program M2In X rdBits eX) : Program (ℕ × M2In) X (prodBitEncoding NB rdBits) eX :=
  inProgram (eA := NB) p

/-- The rank of a number among the surviving darts. -/
def rank4P {I : Type} {eI : BitEncoding I} (up : ∀ {X : Type} {eX : BitEncoding X}, Program M2In X rdBits eX →
    Program I X eI eX) (i : Program I ℕ eI NB) : Program I ℕ eI NB :=
  rankP (up m2zSP) (up (LP gP m2zSP)) (up bP) (up rcP) i

/-- **The bridged rotation** (`m2Left`) at a dart. -/
def m2LeftP (i : Program (ℕ × M2In) ℕ (prodBitEncoding NB rdBits) NB) : Program (ℕ × M2In) ℕ (prodBitEncoding NB rdBits) NB :=
  let L : Program (ℕ × M2In) ℕ (prodBitEncoding NB rdBits) NB := LP (upI gP) i
  ifProgram (eqP L (upI bP)) (upI (LP gP rcP)) (ifProgram (eqP L (upI rcP)) (upI (LP gP bP)) L)

/-- **The dart code after the contraction, by a machine.** -/
def m2CodeP : Program M2In DartCode rdBits dartBits :=
  let i : Program (ℕ × M2In) ℕ (prodBitEncoding NB rdBits) NB := entProgram NB
  let rk (j : Program (ℕ × M2In) ℕ (prodBitEncoding NB rdBits) NB) := rank4P upI j
  dartP (lengthProgram keptDartsP)
    (mapWithProgram keptDartsP (rk (m2LeftP i)))
    (mapWithProgram keptDartsP (rk (RP (upI gP) i)))
    (mapWithProgram keptDartsP (shoreAtP (upI m2rP) i))
    (mapWithProgram keptDartsP (shadedAtP (upI gP) i))
    ((setFramedList NB).comp (((rank4P (fun p => p) raProgram).fanout (getDP rcP (cornerNamesListP m2rP) 0)).fanout
      (mapWithProgram keptDartsP (getDP i (cornerNamesListP (upI m2rP)) 0))))

theorem m2CodeP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    m2CodeP.run x = x.1.graph.m2Code (x.1.m2z x.2) := by
  have hk := keptDartsP_run x h
  have hra := raProgram_run x h
  simp only [m2CodeP, dartP_run, lengthProgram_run, mapWithProgram_run, hk, Program.comp_run, Function.comp_apply,
    Program.fanout_run, setFramedList_run, DartCode.m2Code, DartCode.restrict]
  congr 1
  case e_left =>
    apply List.map_congr_left
    intro j _
    simp only [rank4P, rankP_run, upI, inProgram_run, m2LeftP, ifProgram_run, eqP_run, LP_run, entProgram_run, gP, graphP_run, m2rP,
      projectFirst_run, bP_run, rcP_run, m2zSP_run, DartCode.m2Left, decide_eq_true_eq]
    rfl
  case e_right =>
    apply List.map_congr_left
    intro j _
    simp only [rank4P, rankP_run, upI, inProgram_run, RP_run, entProgram_run, gP, graphP_run, m2rP, projectFirst_run, bP_run,
      rcP_run, m2zSP_run, LP_run]
    rfl
  all_goals try (apply List.map_congr_left; intro j _; simp [upI, DartCode.shadedAt]; done)
  all_goals simp only [rank4P, rankP_run, hra, getDP_run, cornerNamesListP_run, rcP_run, m2rP, projectFirst_run,
    m2zSP_run, LP_run, gP, graphP_run, bP_run, upI, inProgram_run, entProgram_run, DartCode.m2ra, List.map_map]
  all_goals try rfl

end M2

end SymPlGH.Paper.Section14Record
