module

public import SymPlGH.Paper.Section14RecordPlusEvalIslandTokens
public import SymPlGH.Paper.Section14RecordPlusEvalPrograms
public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain
public import SymPlGH.Even.Direct.Core.CoreCross
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenamePlus

/-!
# The words of the island cores as programs (Section 14.10)

The port lists of the island core of a tree are those of its nodes in preorder (`islandLists_eq_flatMap`), and they
read the strings of the listed readouts only at the listed readouts of the tree (`islandPortLists_congr`). The words
written for them have the lengths of their port lists (`length_crossNodesSeq`), and their addresses do not depend on
the addresses of the ports (`crossSeqAddress_addr`), so the length of the evaluation program before a node is the
length of the program of `D⁺` and the lengths of the port lists of the earlier detached nodes
(`length_evalWords`).

At a node of a record (`TX`) the side and the tree of a detached node (`dSideP`, `dTreeP`), the port lists of its
island core (`dListsP`), the length of its words (`dWordsLenP`) and the length of the evaluation program before it
(`dBaseP`) are programs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run takeP takeP_run lengthProgram lengthProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run dualCount seqOffset
  seqOffsetProgram seqOffsetProgram_run length_crossNodes crossSeqAddress_eq)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  isNatProgram isNatProgram_run)

/-! ## The port lists by nodes -/

section Lists

variable (leafP : Letter → ℕ × Bool) (A : Letter) (Zw : ℕ → Word)

/-- **The port lists of one node of a tree**: three at a strip, two at a listed readout. -/
def itemLists (it : ℕ × (ℕ × Bool)) : List (List (ℕ × Bool)) :=
  if it.1 = 2 then [[it.2], [(it.2.1, !it.2.2)], [it.2] ++ (legPorts leafP A ++ [(it.2.1, !it.2.2)])]
  else if it.1 = 3 then
    [wordPorts leafP (Zw it.2.1), [leafP (A.1, !A.2)] ++ (wordPorts leafP (Zw it.2.1) ++ [leafP A])]
  else []

theorem islandLists_eq_flatMap : ∀ g : GPTree, islandLists leafP A Zw g = g.items.flatMap (itemLists leafP A Zw)
  | .unit => by simp [islandLists, GPTree.items, itemLists]
  | .prod a b => by
      simp [islandLists, GPTree.items, itemLists, islandLists_eq_flatMap a, islandLists_eq_flatMap b]
  | .strip y c => by
      simp [islandLists, GPTree.items, itemLists, islandLists_eq_flatMap c]
  | .dec k => by simp [islandLists, GPTree.items, itemLists]

theorem islandLists_congr {Zw' : ℕ → Word} : ∀ g : GPTree, (∀ k ∈ g.decs, Zw k = Zw' k) →
    islandLists leafP A Zw g = islandLists leafP A Zw' g
  | .unit, _ => rfl
  | .prod a b, h => by
      simp only [islandLists]
      rw [islandLists_congr a fun k hk => h k (by simp [GPTree.decs, hk]),
        islandLists_congr b fun k hk => h k (by simp [GPTree.decs, hk])]
  | .strip y c, h => by
      simp only [islandLists]
      rw [islandLists_congr c fun k hk => h k (by simpa [GPTree.decs] using hk)]
  | .dec k, h => by
      simp only [islandLists]
      rw [h k (by simp [GPTree.decs])]

theorem islandPortLists_congr {Zw' : ℕ → Word} (g : GPTree) (h : ∀ k ∈ g.decs, Zw k = Zw' k) :
    islandPortLists leafP A Zw g = islandPortLists leafP A Zw' g := by
  unfold islandPortLists
  rw [islandLists_congr leafP A Zw g h]

end Lists

/-! ## Lengths and addresses -/

theorem length_crossNodesSeq (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))),
    (crossNodesSeq addr n ξs).length = seqOffset ξs ξs.length
  | _, [] => rfl
  | n, ξ :: ξs => by
      rw [crossNodesSeq, List.length_append, length_crossNodesSeq addr _ ξs, length_crossNodes]
      simp only [seqOffset, List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.take_length]

theorem crossSeqAddress_addr (addr addr' : ℕ → ℕ) (n : ℕ) (ξs : List (List (ℕ × Bool))) (k : ℕ) :
    crossSeqAddress addr n ξs k = crossSeqAddress addr' n ξs k := by
  rw [crossSeqAddress_eq, crossSeqAddress_eq]

section Words

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (ws : WordProgram)

/-- The length of the words of the island core of one node. -/
def nodeWordsLen : ENode → ℕ
  | .detached t w => match evalDetached Cat Ev K ws t w with
    | some (s, _, g) =>
        seqOffset (islandPortLists (Ev.leafP ws) (Cat.colourLetter s false) (Ev.decZ s) g)
          (islandPortLists (Ev.leafP ws) (Cat.colourLetter s false) (Ev.decZ s) g).length
    | none => 0
  | _ => 0

theorem length_evalWords : ∀ (acc : WordProgram) (es : List ENode),
    (evalWords Cat Ev K ws acc es).length = acc.length + (es.map (nodeWordsLen Cat Ev K ws)).sum
  | acc, [] => by simp [evalWords]
  | acc, e :: es => by
      cases e with
      | detached t w =>
          simp only [evalWords, List.map_cons, List.sum_cons, nodeWordsLen]
          cases evalDetached Cat Ev K ws t w with
          | none => rw [length_evalWords acc es]; simp
          | some sg =>
              obtain ⟨s, b, g⟩ := sg
              simp only
              rw [length_evalWords, List.length_append, length_crossNodesSeq]
              omega
      | _ => simp only [evalWords, List.map_cons, List.sum_cons, nodeWordsLen]; rw [length_evalWords acc es]; simp

/-- **The length of the evaluation program before a node**: the program of `D⁺` and the words of the island cores of
the earlier nodes. -/
theorem evalBase_eq (r : Record) (i : ℕ) :
    evalBase Cat Ev K r i =
      (Cat.plusProgram r.program).length + ((r.exprs.take i).map (nodeWordsLen Cat Ev K r.program)).sum := by
  unfold evalBase
  rw [length_evalWords]

end Words

/-! ## The programs at a node -/

section Prog

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)}
  (EP : Ev.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB)

/-- The colour wire of a side. -/
def colourP {Y : Type} {eY : BitEncoding Y} (s : Program Y Bool eY BB) : Program Y Letter eY PB :=
  ifProgram s (constant eY PB (Cat.colour true)) (constant eY PB (Cat.colour false))

@[simp] theorem colourP_run {Y : Type} {eY : BitEncoding Y} (s : Program Y Bool eY BB) (y : Y) :
    (colourP (Cat := Cat) s).run y = Cat.colourLetter (s.run y) false := by
  cases h : s.run y <;> simp [colourP, ifProgram_run, h, constant_run, PlusCatalogue.colourLetter]

/-- The source of the map `φ_ψ` of the detached tree of a node. -/
def dSrcP : Program TX Word TXB WB := KP.detSrc.comp (xTree.fanout (xWs.fanout (numP xE 0)))
/-- The bank letter of a detached node. -/
def dMP : Program TX Letter TXB PB := getDP (natProgram 0) (dSrcP KP) (0, false)
/-- The side of a detached node. -/
def dSideP : Program TX Bool TXB BB := CP.side.comp (dMP KP)
/-- The tree of the strand of a detached node. -/
def dTreeP : Program TX GPTree TXB gptreeBits := EP.gt.comp ((dSideP CP KP).fanout (xTree.fanout xWs))
/-- The colour wire of the side of a detached node. -/
def dColP : Program TX Letter TXB PB := colourP (Cat := Cat) (dSideP CP KP)

@[simp] theorem dColP_run (x : TX) : (dColP CP KP).run x = Cat.colourLetter ((dSideP CP KP).run x) false := by
  simp [dColP]

/-- The port of a letter at a node. -/
def leafOfP {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits) (a : Program Y Letter eY PB) :
    Program Y (ℕ × Bool) eY PB :=
  EP.leafP.comp (ws.fanout a)

@[simp] theorem leafOfP_run {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits)
    (a : Program Y Letter eY PB) (y : Y) : (leafOfP EP ws a).run y = Ev.leafP (ws.run y) (a.run y) := by
  simp [leafOfP, EP.leafP_run]

/-- The dual of a letter. -/
def islDualLetterP {Y : Type} {eY : BitEncoding Y} (a : Program Y Letter eY PB) : Program Y Letter eY PB :=
  ((projectFirst NB BB).comp a).fanout (SymPlGH.Evaluation.Odd.Record.EvenProg.notP ((projectSecond NB BB).comp a))

@[simp] theorem islDualLetterP_run {Y : Type} {eY : BitEncoding Y} (a : Program Y Letter eY PB) (y : Y) :
    (islDualLetterP a).run y = ((a.run y).1, !(a.run y).2) := by
  simp [islDualLetterP, SymPlGH.Evaluation.Odd.Record.EvenProg.notP_run]

/-- The ports of the letters of a word. -/
def wordPortsP {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits) (u : Program Y Word eY WB) :
    Program Y (List (ℕ × Bool)) eY RB :=
  mapWithProgram u (leafOfP EP (inProgram ws) (entProgram PB))

@[simp] theorem wordPortsP_run {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits)
    (u : Program Y Word eY WB) (y : Y) : (wordPortsP EP ws u).run y = wordPorts (Ev.leafP (ws.run y)) (u.run y) := by
  simp [wordPortsP, wordPorts, inProgram_run, entProgram_run]

/-- The ports of the enlarged leg. -/
def legPortsP {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits) (a : Program Y Letter eY PB) :
    Program Y (List (ℕ × Bool)) eY RB :=
  consP (leafOfP EP ws (islDualLetterP a)) (consP (leafOfP EP ws (islDualLetterP a)) (singleProgram (leafOfP EP ws a)))

@[simp] theorem legPortsP_run {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits)
    (a : Program Y Letter eY PB) (y : Y) : (legPortsP EP ws a).run y = legPorts (Ev.leafP (ws.run y)) (a.run y) := by
  simp [legPortsP, legPorts]

/-- The port lists of one node of the tree of a detached node, as a program (`itemLists`). -/
def itemListsP : Program ((ℕ × (ℕ × Bool)) × TX) (List (List (ℕ × Bool)))
    (prodBitEncoding (prodBitEncoding NB PB) TXB) (listBitEncoding RB) :=
  let tg := (projectFirst NB PB).comp (entProgram _)
  let y := (projectSecond NB PB).comp (entProgram _)
  let ws := inProgram (eA := prodBitEncoding NB PB) xWs
  let A := inProgram (eA := prodBitEncoding NB PB) (dColP CP KP)
  let Z := dZP.comp ((inProgram (eA := prodBitEncoding NB PB) (dSideP CP KP)).fanout ((projectFirst NB BB).comp y))
  let yd := ((projectFirst NB BB).comp y).fanout (SymPlGH.Evaluation.Odd.Record.EvenProg.notP ((projectSecond NB BB).comp y))
  ifProgram (isNatProgram tg 2)
    (consP (singleProgram y) (consP (singleProgram yd) (singleProgram (consP y (appP (legPortsP EP ws A) (singleProgram yd)))))) <|
  ifProgram (isNatProgram tg 3)
    (consP (wordPortsP EP ws Z) (singleProgram (consP (leafOfP EP ws (islDualLetterP A))
      (appP (wordPortsP EP ws Z) (singleProgram (leafOfP EP ws A))))))
    (constant _ (listBitEncoding RB) [])

theorem itemListsP_run (it : ℕ × (ℕ × Bool)) (x : TX) :
    (itemListsP CP EP KP dZP).run (it, x) =
      itemLists (Ev.leafP (xWs.run x)) (Cat.colourLetter ((dSideP CP KP).run x) false)
        (fun k => dZP.run ((dSideP CP KP).run x, k)) it := by
  obtain ⟨tg, y⟩ := it
  unfold itemListsP itemLists
  by_cases h2 : tg = 2
  · subst h2; simp [ifProgram_run, isNatProgram_run, inProgram_run, entProgram_run, SymPlGH.Evaluation.Odd.Record.EvenProg.notP_run]
  · by_cases h3 : tg = 3
    · subst h3; simp [ifProgram_run, isNatProgram_run, inProgram_run, entProgram_run]
    · simp [ifProgram_run, isNatProgram_run, h2, h3, constant_run]

/-- **The port lists of the island core of a detached node**, as a program (`islandPortLists`). -/
def dListsP : Program TX (List (List (ℕ × Bool))) TXB (listBitEncoding RB) :=
  appP (consP (consP (leafOfP EP xWs (islDualLetterP (dColP CP KP))) (singleProgram (leafOfP EP xWs (dColP CP KP))))
    (consP (legPortsP EP xWs (dColP CP KP)) (singleProgram (appP (legPortsP EP xWs (dColP CP KP))
      (legPortsP EP xWs (dColP CP KP))))))
    (flatMapWithProgram ((injOutP (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB))) GPTree.items
      GPTree.items_injective).comp (dTreeP CP EP KP)) (itemListsP CP EP KP dZP))

theorem dListsP_run (x : TX) :
    (dListsP CP EP KP dZP).run x =
      islandPortLists (Ev.leafP (xWs.run x)) (Cat.colourLetter ((dSideP CP KP).run x) false)
        (fun k => dZP.run ((dSideP CP KP).run x, k)) ((dTreeP CP EP KP).run x) := by
  have hit : ((injOutP (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB))) GPTree.items
      GPTree.items_injective).comp (dTreeP CP EP KP)).run x = ((dTreeP CP EP KP).run x).items := rfl
  simp only [dListsP, appP_run, consP_run, singleProgram_run, leafOfP_run, legPortsP_run, islDualLetterP_run,
    flatMapWithProgram_run, hit, itemListsP_run, colourP_run, dColP_run, islandPortLists]
  rw [islandLists_eq_flatMap]

/-- **The length of the words of the island core of a node**, as a program (`nodeWordsLen`). -/
def dWordsLenP : Program TX ℕ TXB NB :=
  ifProgram (isNatProgram (enodeTagP xE) 10)
    (ifProgram (isNatProgram (lengthProgram (dSrcP KP)) 1)
      (seqOffsetProgram (lengthProgram (dListsP CP EP KP dZP)) (dListsP CP EP KP dZP)) (constant _ NB 0))
    (constant _ NB 0)

/-- The strings of the listed readouts of the detached nodes of a record are read by `dZP`. -/
def DecZReads (r : Record) : Prop :=
  ∀ j t w m, r.exprs.getD j (.cup 0) = .detached t w → (K.detached t r.program w).src = [m] →
    ∀ k ∈ (Ev.gt (Cat.side m) t r.program).decs, dZP.run (Cat.side m, k) = Ev.decZ (Cat.side m) k

theorem dWordsLenP_run (b : ℕ) (r : Record) (legsL : List (Option (List Item × List Item))) (j : ℕ)
    (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r) (hj : j < r.exprs.length) :
    (dWordsLenP CP EP KP dZP).run (txOf b r legsL j (r.exprs[j])) = nodeWordsLen Cat Ev K r.program r.exprs[j] := by
  have hE : xE.run (txOf b r legsL j (r.exprs[j])) = r.exprs[j] := rfl
  have hgetD : r.exprs.getD j (.cup 0) = r.exprs[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  generalize r.exprs[j] = e at hE hgetD ⊢
  cases e with
  | detached t w =>
      have hsrc := KP.detSrc_run t r.program w
      have hT : xTree.run (txOf b r legsL j (.detached t w)) = t := by simp [xTree, txOf, ENode.fields]
      have hW : xWs.run (txOf b r legsL j (.detached t w)) = r.program := by simp [xWs, xR, txOf]
      have hw : (numP xE 0).run (txOf b r legsL j (.detached t w)) = w := by simp [numP_run, xE, txOf, ENode.fields]
      have hS : (dSrcP KP).run (txOf b r legsL j (.detached t w)) = (K.detached t r.program w).src := by
        show KP.detSrc.run (xTree.run _, (xWs.run _, (numP xE 0).run _)) = _
        rw [hT, hW, hw, hsrc]
      have htag : (enodeTagP xE).run (txOf b r legsL j (.detached t w)) = 10 := rfl
      have hL : (lengthProgram (dSrcP KP)).run (txOf b r legsL j (.detached t w)) =
          (K.detached t r.program w).src.length := by rw [lengthProgram_run, hS]
      unfold dWordsLenP nodeWordsLen evalDetached
      rw [ifProgram_run, isNatProgram_run, htag, if_pos (by decide), ifProgram_run, isNatProgram_run, hL]
      rcases hm : (K.detached t r.program w).src with _ | ⟨m, _ | ⟨m', rest⟩⟩
      · simp only [hm]; simp [constant_run]
      · simp only [hm]
        have hM : (dMP KP).run (txOf b r legsL j (.detached t w)) = m := by
          rw [dMP, getDP_run, hS, hm]; rfl
        have hSd : (dSideP CP KP).run (txOf b r legsL j (.detached t w)) = Cat.side m := by
          rw [dSideP, Program.comp_run, hM, CP.side_run]
        have hTr : (dTreeP CP EP KP).run (txOf b r legsL j (.detached t w)) = Ev.gt (Cat.side m) t r.program := by
          show EP.gt.run ((dSideP CP KP).run _, (xTree.run _, xWs.run _)) = _
          rw [hSd, hT, hW, EP.gt_run]
        simp only [List.length_singleton, decide_true, ↓reduceIte, seqOffsetProgram_run, lengthProgram_run, dListsP_run]
        rw [hSd, hTr, hW, islandPortLists_congr _ _ _ _ (hZ j t w m hgetD hm)]
      · simp only [hm]; simp [constant_run]
  | _ => simp [dWordsLenP, ifProgram_run, isNatProgram_run, enodeTagP, txOf, ENode.fields, constant_run, nodeWordsLen]

/-- The length of the program of `D⁺`, as a program. -/
def plusLenP : Program TX ℕ TXB NB :=
  let n1 := addP (addP (CP.flatLen.comp xWs) (natProgram 1)) (natProgram Cat.letters.length)
  addP (natMulProgram (natProgram 18) n1) (natMulProgram (natProgram (4 * Cat.letters.length)) n1)

theorem plusLenP_run (x : TX) : (plusLenP CP).run x = (Cat.plusProgram (xWs.run x)).length := by
  rw [PlusCatalogue.length_plusProgram]
  simp [plusLenP, addP_run, natMulProgram_run, natProgram_run, CP.flatLen_run, PlusCatalogue.n1, PlusCatalogue.n0]

/-- **The length of the evaluation program before a node**, as a program (`evalBase`). -/
def dBaseP : Program TX ℕ TXB NB :=
  addP (plusLenP CP) (naturalListSum.comp (mapWithProgram (enumProgram (takeP xI (exprsP xR)))
    ((dWordsLenP CP EP KP dZP).comp ((entProgram (prodBitEncoding NB enodeBits)).fanout
      ((projectSecond _ TCtxB).comp (projectSecond (prodBitEncoding NB enodeBits) TXB))))))

theorem dBaseP_run (b : ℕ) (r : Record) (legsL : List (Option (List Item × List Item))) (i : ℕ) (e : ENode)
    (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r) :
    (dBaseP CP EP KP dZP).run (txOf b r legsL i e) = evalBase Cat Ev K r i := by
  rw [evalBase_eq]
  simp only [dBaseP, addP_run, plusLenP_run, Program.comp_run, naturalListSum_run, mapWithProgram_run, enumProgram_run,
    takeP_run, exprsP_run, Program.fanout_run, entProgram_run, projectSecond_run, projectFirst_run, txOf]
  congr 1
  apply congrArg
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_take]
  have hj : j < r.exprs.length := by simp at h2; omega
  exact dWordsLenP_run CP EP KP dZP b r legsL j hZ hj

end Prog

end SymPlGH.Paper.Section14Record
