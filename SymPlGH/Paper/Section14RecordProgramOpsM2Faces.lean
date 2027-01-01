module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Scalars

/-!
# The faces after the contraction by machines (Lemma 14.8 on records)

A face after the contraction (`m2FaceOf`): its surviving darts renumbered by rank, the items of each dart
(`m2Entry` on the items relabelled after re-rooting, followed through the steps of the normal form), and its content
(the top of the cup chain for the face of `ra`). `m2FaceP` computes it on a record of the shape `opShape`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run takeP takeP_run
  dropP dropP_run idxOfProgram idxOfProgram_run memP memP_run eqP eqP_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  subP subP_run isNatProgram isNatProgram_run notP notP_run)

/-- A face. -/
abbrev M2Face := List ℕ × List (List RItem) × ℕ

/-- **A face after the contraction at `d`**, as in `m2Core`. -/
def m2FaceOf (r : Record) (d : ℕ) (f : M2Face) : M2Face :=
  let g := r.graph
  let z := r.m2z d
  let b := g.R z
  let rc := g.R (g.L z)
  let ra := g.m2ra z
  let a := g.R ra
  let Lb := g.L b
  let keep := g.m2Keep z
  let rank := rankBelow keep
  let B := r.keyBound
  let K₀ := 2 * B
  let K₁ := 2 * B + 1
  let tx := r.rerootAt B ra
  let tx' := r.rerootAt B rc
  let Fz := r.m2Interval z
  let ps := intervalPieces Fz
  let wy := m2Write r.program ps
  let nf := (m2Merge ps K₀ wy.2 tx tx').norm (wy.1, K₁)
  let steps := m2Steps ps K₀ nf.2.2
  let relab := relabel B (tx.keys ++ tx'.keys)
  let pn := pieceNodes r.program ps
  let old := fun i => (faceItems f i).map relab
  let E := fun i => fuseSteps steps (m2Entry old Lb rc ra (r.stretchItems a).length
    (r.stretchItems (g.L z)).length (intervalItems Fz) K₀ wy.2 i)
  let darts := f.1.filter keep
  (darts.map rank, darts.map E, if ra ∈ f.1 then cupChainTop pn f.2.2 r.exprs.length else f.2.2)

/-- A face with a record and a dart. -/
abbrev FRD := M2Face × M2In

/-- The encoding of a face with a record and a dart. -/
abbrev frdBits : BitEncoding FRD := prodBitEncoding faceBits rdBits

/-- A dart with a face, a record and a dart. -/
abbrev DFRD := ℕ × FRD

/-- The encoding of a dart with a face, a record and a dart. -/
abbrev dfrdBits : BitEncoding DFRD := prodBitEncoding NB frdBits

namespace M2

/-- A datum of the record and the dart, read with a face. -/
abbrev upF {X : Type} {eX : BitEncoding X} (p : Program M2In X rdBits eX) : Program FRD X frdBits eX :=
  inProgram (eA := faceBits) p
/-- A datum of the record and the dart, read with a dart and a face. -/
abbrev upD {X : Type} {eX : BitEncoding X} (p : Program M2In X rdBits eX) : Program DFRD X dfrdBits eX :=
  inProgram (eA := NB) (upF p)

/-- The face. -/
abbrev fF : Program FRD M2Face frdBits faceBits := entProgram faceBits
/-- The darts of the face. -/
abbrev fDarts : Program FRD (List ℕ) frdBits LNB := (projectFirst LNB _).comp fF
/-- The items of the face. -/
abbrev fItems : Program FRD (List (List RItem)) frdBits (listBitEncoding (listBitEncoding ritemBits)) :=
  (projectFirst _ NB).comp ((projectSecond LNB _).comp fF)
/-- The content of the face. -/
abbrev fContent : Program FRD ℕ frdBits NB := (projectSecond _ NB).comp ((projectSecond LNB _).comp fF)

/-- The relabelled items of a dart of the face (`old`). -/
def oldP (j : Program DFRD ℕ dfrdBits NB) : Program DFRD (List RItem) dfrdBits (listBitEncoding ritemBits) :=
  mapWithProgram (getDP (idxOfProgram j (inProgram fDarts)) (inProgram fItems) [])
    (relabelP (inProgram (upD m2BP)) (inProgram (upD newKeysP)) (entProgram ritemBits))

theorem oldP_run (j : Program DFRD ℕ dfrdBits NB) (y : DFRD) :
    (oldP j).run y = (faceItems y.2.1 (j.run y)).map (relabel (upD m2BP |>.run y) (upD newKeysP |>.run y)) := by
  simp only [oldP, mapWithProgram_run, relabelP_run, inProgram_run, entProgram_run, getDP_run, idxOfProgram_run, faceItems]
  rfl

/-- The side item of the new crossing. -/
def sideItemP (side : Bool) : Program DFRD RItem dfrdBits ritemBits :=
  ritemP (upD K₀P) (constant _ _ (some side)) ((projectSecond programBits NB).comp (upD wyP))

/-- **The items of a dart after the contraction, before the merged items** (`m2Entry`). -/
def m2EntryP : Program DFRD (List RItem) dfrdBits (listBitEncoding ritemBits) :=
  let i : Program DFRD ℕ dfrdBits NB := entProgram NB
  let base := ifProgram (eqP i (upD LbP)) (appP (appP (oldP (upD LbP)) (singleProgram (sideItemP true)))
    (dropP (upD ncP) (oldP (upD rcP)))) (oldP i)
  ifProgram (eqP i (upD raProgram)) (appP (appP (appP (takeP (upD naP) base) (upD movedP)) (singleProgram (sideItemP false)))
    (dropP (upD naP) base)) base

/-- **The items of a dart after the contraction** (`E`). -/
def dartItemsP : Program DFRD (List RItem) dfrdBits (listBitEncoding ritemBits) := fuseItemsP (upD stepsAllP) m2EntryP

/-- The four darts that the contraction removes. -/
def goneP : Program FRD (List ℕ) frdBits LNB :=
  numsP [upF m2zSP, upF (LP gP m2zSP), upF bP, upF rcP]

/-- The surviving darts of the face. -/
def keptP : Program FRD (List ℕ) frdBits LNB :=
  flatMapWithProgram fDarts (ifProgram (memP (entProgram NB) (inProgram goneP)) (constant _ LNB []) (singleProgram (entProgram NB)))

/-- **A face after the contraction, by a machine.** -/
def m2FaceP : Program FRD M2Face frdBits faceBits :=
  (mapWithProgram keptP (rankP (inProgram (upF m2zSP)) (inProgram (upF (LP gP m2zSP))) (inProgram (upF bP)) (inProgram (upF rcP)) (entProgram NB))).fanout
    ((mapWithProgram keptP dartItemsP).fanout
      (ifProgram (memP (upF raProgram) fDarts)
        (ifProgram (isNatProgram (lengthProgram (upF pnP)) 0) fContent
          (subP (addP (lengthProgram (exprsP (upF m2rP))) (lengthProgram (upF pnP))) (natProgram 1)))
        fContent))

theorem keptP_run (f : M2Face) (x : M2In) : keptP.run (f, x) = f.1.filter (x.1.graph.m2Keep (x.1.m2z x.2)) := by
  simp only [keptP, flatMapWithProgram_run, ifProgram_run, memP_run, entProgram_run, inProgram_run, goneP, numsP_run, singleProgram_run,
    constant_run]
  rw [← flatMap_ite_eq_filter]
  congr 1; funext i
  simp only [DartCode.m2Keep]
  by_cases h1 : i = x.1.m2z x.2 <;> by_cases h2 : i = x.1.graph.L (x.1.m2z x.2) <;>
    by_cases h3 : i = x.1.graph.R (x.1.m2z x.2) <;> by_cases h4 : i = x.1.graph.R (x.1.graph.L (x.1.m2z x.2)) <;>
    simp [h1, h2, h3, h4, upF, bP, rcP, m2zSP]

/-- **A face after the contraction is computed by its machine**, on a record of the shape. -/
theorem m2FaceP_run (f : M2Face) (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    m2FaceP.run (f, x) = m2FaceOf x.1 x.2 f := by
  have hra := raProgram_run x h
  have htx := txP_run x h
  have hkeys : newKeysP.run x = (x.1.rerootAt x.1.keyBound (x.1.graph.m2ra (x.1.m2z x.2))).keys ++
      (x.1.rerootAt x.1.keyBound (x.1.graph.R (x.1.graph.L (x.1.m2z x.2)))).keys := by
    rw [newKeysP_run, htx, tx'P_run]
  have hsteps : stepsAllP.run x = m2Steps (intervalPieces (x.1.m2Interval (x.1.m2z x.2))) (2 * x.1.keyBound)
      ((m2Merge (intervalPieces (x.1.m2Interval (x.1.m2z x.2))) (2 * x.1.keyBound)
        (m2Write x.1.program (intervalPieces (x.1.m2Interval (x.1.m2z x.2)))).2
        (x.1.rerootAt x.1.keyBound (x.1.graph.m2ra (x.1.m2z x.2)))
        (x.1.rerootAt x.1.keyBound (x.1.graph.R (x.1.graph.L (x.1.m2z x.2))))).norm
        ((m2Write x.1.program (intervalPieces (x.1.m2Interval (x.1.m2z x.2)))).1, 2 * x.1.keyBound + 1)).2.2 := by
    rw [stepsAllP_run, nfProgram_run, psP_run, K₀P_run, wyP_run, htx, tx'P_run]
  have hna : naP.run x = (x.1.stretchItems (x.1.graph.R (x.1.graph.m2ra (x.1.m2z x.2)))).length := by
    simp only [naP, lengthProgram_run, stretchItemsP_run, aP, RP_run, gP, graphP_run, m2rP, projectFirst_run, hra]
  have hnc : ncP.run x = (x.1.stretchItems (x.1.graph.L (x.1.m2z x.2))).length := by
    simp only [ncP, lengthProgram_run, stretchItemsP_run, LP_run, gP, graphP_run, m2rP, projectFirst_run, m2zSP_run]
  unfold m2FaceOf
  simp only [m2FaceP, Program.fanout_run, mapWithProgram_run, keptP_run]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply List.map_congr_left
    intro i _
    simp only [rankP_run, inProgram_run, entProgram_run, upF, m2zSP_run, LP_run, bP_run, rcP_run, gP, graphP_run, m2rP,
      projectFirst_run]
    rfl
  · apply List.map_congr_left
    intro i _
    simp only [dartItemsP, fuseItemsP_run, upD, upF, inProgram_run, hsteps]
    congr 1
    simp only [m2EntryP, ifProgram_run, eqP_run, entProgram_run, inProgram_run, LbP_run, hra, appP_run, oldP_run, singleProgram_run,
      dropP_run, takeP_run, hnc, hna, rcP_run, movedP_run, sideItemP, ritemP_run, K₀P_run, constant_run,
      Program.comp_run, Function.comp_apply, projectSecond_run, wyP_run, upD, upF, m2BP_run, hkeys, m2Entry,
      decide_eq_true_eq]
  · simp only [ifProgram_run, memP_run, upF, inProgram_run, hra, entProgram_run, projectFirst_run, isNatProgram_run, lengthProgram_run, pnP_run,
      subP_run, addP_run, exprsP_run, m2rP, natProgram_run, projectSecond_run, Program.comp_run, Function.comp_apply,
      cupChainTop, decide_eq_true_eq, List.length_eq_zero_iff]

end M2

end SymPlGH.Paper.Section14Record
