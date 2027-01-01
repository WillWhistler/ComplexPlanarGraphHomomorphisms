module

public import SymPlGH.Paper.Section14RecordProgramLeafOpRun
public import SymPlGH.Paper.Section14RecordMoveWLPEmission

/-!
# The dart code and the trees after the unshaded doubled leaf by machines (Lemma 14.11, proof of Lemma 14.23)

Machines for the parts of the move at an unshaded doubled leaf (`wlpStep`) read on the dart code and the trees: the
dart code after the move (`DartCode.leafGraph`), the cleared tree of the hub read off its tokens (`hubSplit`), the
tree of the hub after the move (`hubAfter`), and the stretches and vertex trees after the move. They compute their
operations on records of the shape of the run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run takeP takeP_run dropP dropP_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run isNatProgram isNatProgram_run)

theorem leafKeep_eq_keep4 (c : DartCode) (d : ℕ) : c.leafKeep d = keep4 d (c.L d) (c.R d) (c.R (c.L d)) := by
  funext i; simp [DartCode.leafKeep, DartCode.leafGone, keep4]

theorem linv_eq_lpre (c : DartCode) (x : ℕ) : c.Linv x = c.Lpre x := rfl

section Darts

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (d : Program I ℕ eI NB)

/-- The rank of a dart among the survivors of the leaf. -/
def leafRankP (i : Program I ℕ eI NB) : Program I ℕ eI NB :=
  rankP d (LP (graphP r) d) (RP (graphP r) d) (RP (graphP r) (LP (graphP r) d)) i

@[simp] theorem leafRankP_run (i : Program I ℕ eI NB) (j : I) :
    (leafRankP r d i).run j = (r.run j).graph.leafRank (d.run j) (i.run j) := by
  simp [leafRankP, rankP_run, DartCode.leafRank, leafKeep_eq_keep4]

/-- The survival test of a dart after the leaf. -/
def leafKeepP (i : Program I ℕ eI NB) : Program I Bool eI BB :=
  notP (memP i (numsP [d, LP (graphP r) d, RP (graphP r) d, RP (graphP r) (LP (graphP r) d)]))

@[simp] theorem leafKeepP_run (i : Program I ℕ eI NB) (j : I) :
    (leafKeepP r d i).run j = (r.run j).graph.leafKeep (d.run j) (i.run j) := by
  simp only [leafKeepP, notP_run, memP_run, numsP_run, LP_run, RP_run, graphP_run, List.map_cons, List.map_nil,
    leafKeep_eq_keep4, keep4_eq]

/-- **The rotation after the leaf** at a dart. -/
def leafLeftP (i : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (eqP (LP (graphP r) i) (RP (graphP r) d)) (LP (graphP r) (RP (graphP r) (LP (graphP r) d))) (LP (graphP r) i)

@[simp] theorem leafLeftP_run (i : Program I ℕ eI NB) (j : I) :
    (leafLeftP r d i).run j = (r.run j).graph.leafLeft (d.run j) (i.run j) := by
  simp [leafLeftP, DartCode.leafLeft]

/-- **The dart code after the leaf** (`DartCode.leafGraph`). -/
def leafGraphP : Program I DartCode eI dartBits :=
  let kept := flatMapWithProgram (shapeDartsP r) (ifProgram (leafKeepP (inProgram r) (inProgram d) (entProgram NB)) (singleProgram (entProgram NB))
    (constant _ LNB []))
  let i : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  dartP (lengthProgram kept)
    (mapWithProgram kept (leafRankP (inProgram r) (inProgram d) (leafLeftP (inProgram r) (inProgram d) i)))
    (mapWithProgram kept (leafRankP (inProgram r) (inProgram d) (RP (graphP (inProgram r)) i)))
    (mapWithProgram kept (shoreAtP (inProgram r) i))
    (mapWithProgram kept (shadedAtP (graphP (inProgram r)) i))
    (setAtP (mapWithProgram kept (getDP i (cornerNamesListP (inProgram r)) 0))
      (leafRankP r d (lpreP r (RP (graphP r) d)))
      (getDP (RP (graphP r) (LP (graphP r) d)) (cornerNamesListP r) 0))

theorem leafGraphP_run (j : I) (hs : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (leafGraphP r d).run j = (r.run j).graph.leafGraph (d.run j) := by
  have hm : min (r.run j).graph.count ((r.run j).graph.left.length + 1) = (r.run j).graph.count := Nat.min_eq_left hs
  have hk : (flatMapWithProgram (shapeDartsP r) (ifProgram (leafKeepP (inProgram r) (inProgram d) (entProgram NB)) (singleProgram (entProgram NB))
      (constant _ LNB []))).run j = (List.range (r.run j).graph.count).filter ((r.run j).graph.leafKeep (d.run j)) := by
    simp only [flatMapWithProgram_run, shapeDartsP_run, hm, ifProgram_run, leafKeepP_run, inProgram_run, entProgram_run, singleProgram_run,
      constant_run]
    exact M2Close.flatMap_ite_eq_filter_gen _ _
  have hl := lpreP_run r (RP (graphP r) d) j hs
  simp only [leafGraphP, dartP_run, lengthProgram_run, mapWithProgram_run, hk, setAtP_run, leafRankP_run, hl, RP_run, LP_run,
    graphP_run, getDP_run, cornerNamesListP_run, DartCode.leafGraph, DartCode.restrict, DartCode.leafKi,
    linv_eq_lpre, DartCode.leafR₂]
  congr 1
  all_goals first
    | rfl
    | (funext i; rfl)
    | (funext i; simp [DartCode.R, DartCode.shadedAt, DartCode.leafRank]; done)
    | (congr 1; funext i; simp; done)
    | (congr 2; funext i; simp [DartCode.leafRank])

end Darts

end SymPlGH.Paper.Section14Record
