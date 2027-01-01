module

public import SymPlGH.Paper.Section14RecordProgramVisitTrees
public import SymPlGH.Paper.Section14RecordProgramLeafFace
public import SymPlGH.Paper.Section14RecordProgramLeafWLPDarts

/-!
# The trees, stretches and readings after the visit by machines (proof of Theorem 14.10, `The diagram`)

With the data of the visit given by machines (the face of the walk, the deleted corner, the key and node of `Q` and
the base of the new keys), the vertex trees (`vtAfterP`), the stretches (`stretchAfterP`) and the faces
(`faceAfterP`) after the visit are computed on every record of the shape of the run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run memP memP_run enumProgram enumProgram_run flattenProgram flattenProgram_run dropP dropP_run zipP zipP_run
  filterWithProgram filterWithProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run subP subP_run singleProgram
  singleProgram_run notP notP_run)

local notation "consP" => SymPlGH.Evaluation.Odd.Record.EvenProg.consP

/-! ## Trees -/

section Trees

variable {J : Type} {eJ : BitEncoding J}

/-- A crossing with the key `key` on the node `node` by the string itself, above the tree `t`. -/
def crossTreeP (key node : Program J ℕ eJ NB) (t : Program J RTree eJ rtreeBits) : Program J RTree eJ rtreeBits :=
  rtreeP (consP (natProgram 1) (consP key (consP node (consP (natProgram 0) (rtreeCodeP t)))))
    (fun j => .crossing (key.run j) (node.run j) false (t.run j)) fun j => by
      simp [RTree.code]

@[simp] theorem crossTreeP_run (key node : Program J ℕ eJ NB) (t : Program J RTree eJ rtreeBits) (j : J) :
    (crossTreeP key node t).run j = .crossing (key.run j) (node.run j) false (t.run j) := rfl

end Trees

/-! ## The data of the visit as machines -/

/-- **Machines for the data of a visit** on the record `r`: the face of the walk, the deleted corner, the key and
node of `Q` and the base of the new keys. -/
structure VisitMachines {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData) (V : J → WBVisitKeys) where
  host : Program J (List ℕ) eJ LNB
  kb : Program J ℕ eJ NB
  kQ : Program J ℕ eJ NB
  PQ : Program J ℕ eJ NB
  b : Program J ℕ eJ NB
  host_run : ∀ j, (r.run j).graph.count ≤ (r.run j).graph.left.length + 1 → host.run j = (V j).host (r.run j)
  kb_run : ∀ j, (r.run j).graph.count ≤ (r.run j).graph.left.length + 1 → kb.run j = (V j).kb (r.run j)
  kQ_run : ∀ j, kQ.run j = (V j).kQ
  PQ_run : ∀ j, PQ.run j = (V j).PQ
  b_run : ∀ j, b.run j = (V j).b

namespace VisitMachines

variable {J : Type} {eJ : BitEncoding J} {r : Program J Record eJ recordData} {V : J → WBVisitKeys}
  (W : VisitMachines r V)

/-- The machines lifted under an entry. -/
def liftV {A : Type} {eA : BitEncoding A} : VisitMachines (inProgram (eA := eA) r) (fun x : A × J => V x.2) where
  host := inProgram W.host
  kb := inProgram W.kb
  kQ := inProgram W.kQ
  PQ := inProgram W.PQ
  b := inProgram W.b
  host_run x hx := W.host_run x.2 hx
  kb_run x hx := W.kb_run x.2 hx
  kQ_run x := W.kQ_run x.2
  PQ_run x := W.PQ_run x.2
  b_run x := W.b_run x.2

/-- The visited corner at a dart. -/
def visitedVP (x : Program J ℕ eJ NB) : Program J Bool eJ BB := Section14Record.visitedP r W.host W.kb x

theorem visitedVP_run (x : Program J ℕ eJ NB) (j : J) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.visitedVP x).run j = (V j).visited (r.run j) (x.run j) :=
  Section14Record.visitedP_run r W.host W.kb x j (V j) (W.host_run j hj) (W.kb_run j hj)

/-- The entering side of the visit of the corner at `x` (`WBVisitKeys.enterItem`). -/
def enterItemP (x : Program J ℕ eJ NB) : Program J RItem eJ ritemBits :=
  ritemP (addP W.b x) ((optionSome BB).comp (notP (isRootP r x))) W.PQ
/-- The leaving side of the visit of the corner at `x` (`WBVisitKeys.leaveItem`). -/
def leaveItemP (x : Program J ℕ eJ NB) : Program J RItem eJ ritemBits :=
  ritemP (addP W.b x) ((optionSome BB).comp (isRootP r x)) W.PQ

theorem enterItemP_run (x : Program J ℕ eJ NB) (j : J) :
    (W.enterItemP x).run j = (V j).enterItem (r.run j) (x.run j) := by
  simp [enterItemP, WBVisitKeys.enterItem, WBVisitKeys.cornerKey, isRootP_run, W.b_run, W.PQ_run]
theorem leaveItemP_run (x : Program J ℕ eJ NB) (j : J) :
    (W.leaveItemP x).run j = (V j).leaveItem (r.run j) (x.run j) := by
  simp [leaveItemP, WBVisitKeys.leaveItem, WBVisitKeys.cornerKey, isRootP_run, W.b_run, W.PQ_run]

/-- The key of the visit of the `j`-th hanging tree on the edge of `e` (`WBVisitKeys.fringeKey`). -/
def fringeKeyP (e k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  addP (addP W.b (natMulProgram (countP (graphP r)) (addP k (natProgram 1)))) e

theorem fringeKeyP_run (e k : Program J ℕ eJ NB) (j : J) :
    (W.fringeKeyP e k).run j = (V j).fringeKey (r.run j) (e.run j) (k.run j) := by
  simp [fringeKeyP, WBVisitKeys.fringeKey, W.b_run]

/-! ## Stretches -/

/-- **A stretch after the visit** (`WBVisitKeys.stretchAfter`). -/
def stretchAfterP (s : Program J (ℕ × List (Bool × RTree)) eJ stretchBits) : Program J (ℕ × List (Bool × RTree)) eJ stretchBits :=
  let e := (projectFirst NB _).comp s
  let x : Program ((ℕ × (Bool × RTree)) × J) (ℕ × (Bool × RTree)) (prodBitEncoding (prodBitEncoding NB hangBits) eJ)
    (prodBitEncoding NB hangBits) := entProgram _
  let t := (projectSecond NB hangBits).comp x
  ifProgram (memP e W.host)
    (e.fanout (mapWithProgram (enumProgram ((projectSecond NB _).comp s))
      ((hgSideP t).fanout (crossTreeP (W.liftV.fringeKeyP (inProgram e) ((projectFirst NB hangBits).comp x)) (inProgram W.PQ)
        (hgTreeP t)))))
    s

theorem stretchAfterP_run (s : Program J (ℕ × List (Bool × RTree)) eJ stretchBits) (j : J)
    (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.stretchAfterP s).run j = (V j).stretchAfter (r.run j) (s.run j) := by
  unfold WBVisitKeys.stretchAfter
  simp only [stretchAfterP, ifProgram_run, memP_run, Program.comp_run, projectFirst_run, W.host_run j hj]
  by_cases h : (s.run j).1 ∈ (V j).host (r.run j)
  · simp only [h, decide_true, ite_true, Program.fanout_run, projectFirst_run, mapWithProgram_run, enumProgram_run,
      Program.comp_run, projectSecond_run]
    refine Prod.ext rfl ?_
    dsimp only
    conv_rhs => rw [mapIdx_eq_map_enum']
    apply List.map_congr_left
    intro x _
    simp [hgSideP_run, hgTreeP_run, fringeKeyP_run, liftV, W.PQ_run]
  · simp [h]


/-! ## The items of the stretches and the sectors -/

/-- **The items of the stretch on the edge of `e` after the visit** (`WBVisitKeys.stretchItemsAfter`). -/
def stretchItemsAfterP (e : Program J ℕ eJ NB) : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  let x : Program ((ℕ × (Bool × RTree)) × J) (ℕ × (Bool × RTree)) (prodBitEncoding (prodBitEncoding NB hangBits) eJ)
    (prodBitEncoding NB hangBits) := entProgram _
  let k := W.liftV.fringeKeyP (inProgram e) ((projectFirst NB hangBits).comp x)
  ifProgram (memP e W.host)
    (flattenProgram (mapWithProgram (enumProgram (stretchOfP r e))
      (consP (ritemP k (constant _ _ (some false)) (inProgram W.PQ))
        (appP (ritemsP.comp (hgTreeP ((projectSecond NB hangBits).comp x)))
          (singleProgram (ritemP k (constant _ _ (some true)) (inProgram W.PQ)))))))
    (mbStretchItemsP r e)

theorem stretchItemsAfterP_run (e : Program J ℕ eJ NB) (j : J) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.stretchItemsAfterP e).run j = (V j).stretchItemsAfter (r.run j) (e.run j) := by
  unfold WBVisitKeys.stretchItemsAfter WBVisitKeys.stretch
  simp only [stretchItemsAfterP, ifProgram_run, memP_run, W.host_run j hj]
  by_cases h : e.run j ∈ (V j).host (r.run j)
  · simp only [h, decide_true, ite_true, flattenProgram_run, mapWithProgram_run, enumProgram_run, stretchOfP_run, Record.stretchOf]
    congr 1
    conv_rhs => rw [mapIdx_eq_map_enum']
    apply List.map_congr_left
    intro x _
    simp [hgTreeP_run, fringeKeyP_run, liftV, W.PQ_run, ritemsP_run]
  · simp [h, mbStretchItemsP_run]

/-- The entering side read at the start of the sector at `u` (`WBVisitKeys.sectorX`). -/
def sectorXP (u : Program J ℕ eJ NB) : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  ifProgram (W.visitedVP (LP (graphP r) u)) (singleProgram (W.enterItemP (LP (graphP r) u))) (constant _ _ [])
/-- The leaving side read at the end of the sector at `u` (`WBVisitKeys.sectorY`). -/
def sectorYP (u : Program J ℕ eJ NB) : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  ifProgram (W.visitedVP (lpreP r u)) (singleProgram (W.leaveItemP (lpreP r u))) (constant _ _ [])

theorem sectorXP_run (u : Program J ℕ eJ NB) (j : J) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.sectorXP u).run j = (V j).sectorX (r.run j) (u.run j) := by
  unfold WBVisitKeys.sectorX
  simp only [sectorXP, ifProgram_run, W.visitedVP_run _ j hj, LP_run, graphP_run, singleProgram_run, W.enterItemP_run, constant_run]

theorem sectorYP_run (u : Program J ℕ eJ NB) (j : J) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.sectorYP u).run j = (V j).sectorY (r.run j) (u.run j) := by
  unfold WBVisitKeys.sectorY
  simp only [sectorYP, ifProgram_run, W.visitedVP_run _ j hj, lpreP_run r u j hj, singleProgram_run, W.leaveItemP_run, constant_run,
    linv_eq_lpre]
  rfl

/-- **The items of a dart of a face after the visit** (`WBVisitKeys.entry`). -/
def visitEntryP (w w' : Program J ℕ eJ NB) (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) :
    Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  appP (appP (appP (W.stretchItemsAfterP (RP (graphP r) w)) (W.sectorXP (RP (graphP r) w')))
      (filterWithProgram (dropP (lengthProgram (mbStretchItemsP r (RP (graphP r) w))) its)
        (notP (eqP (itKeyP (entProgram ritemBits)) (inProgram W.kQ)))))
    (W.sectorYP (RP (graphP r) w'))

theorem visitEntryP_run (w w' : Program J ℕ eJ NB) (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) (j : J)
    (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.visitEntryP w w' its).run j = (V j).entry (r.run j) (w.run j) (w'.run j) (its.run j) := by
  unfold WBVisitKeys.entry
  simp only [visitEntryP, appP_run, W.stretchItemsAfterP_run _ j hj, RP_run, graphP_run, W.sectorXP_run _ j hj, filterWithProgram_run,
    dropP_run, lengthProgram_run, mbStretchItemsP_run, notP_run, eqP_run, itKeyP_run, entProgram_run, inProgram_run, W.kQ_run,
    W.sectorYP_run _ j hj]
  congr 2

end VisitMachines

/-! ## Faces -/

namespace VisitMachines

variable {J : Type} {eJ : BitEncoding J} {r : Program J Record eJ recordData} {V : J → WBVisitKeys}
  (W : VisitMachines r V)

/-- **A face after the visit** (`WBVisitKeys.faceAfter`). -/
def faceAfterP (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) :
    Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits :=
  let ds := faceDartsP f
  let a : Program (((ℕ × ℕ) × List RItem) × J) ((ℕ × ℕ) × List RItem)
    (prodBitEncoding (prodBitEncoding (prodBitEncoding NB NB) (listBitEncoding ritemBits)) eJ)
    (prodBitEncoding (prodBitEncoding NB NB) (listBitEncoding ritemBits)) := entProgram _
  let ww := (projectFirst (prodBitEncoding NB NB) (listBitEncoding ritemBits)).comp a
  ds.fanout (Program.fanout (mapWithProgram (zipP [] (zipP 0 ds (rotateListP ds (subP (lengthProgram ds) (natProgram 1)))) (faceEntriesP f))
      (W.liftV.visitEntryP ((projectFirst NB NB).comp ww) ((projectSecond NB NB).comp ww)
        ((projectSecond (prodBitEncoding NB NB) (listBitEncoding ritemBits)).comp a)))
    (faceContentP f))

theorem faceAfterP_run (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (j : J)
    (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.faceAfterP f).run j = (V j).faceAfter (r.run j) (f.run j) := by
  unfold WBVisitKeys.faceAfter
  simp only [faceAfterP, Program.fanout_run, faceDartsP_run, mapWithProgram_run, zipP_run, rotateListP_run, subP_run,
    lengthProgram_run, natProgram_run, faceEntriesP_run, faceContentP_run]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  apply List.map_congr_left
  intro x _
  rw [W.liftV.visitEntryP_run _ _ _ (x, j) hj]
  rfl

end VisitMachines

end SymPlGH.Paper.Section14Record
