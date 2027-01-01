module

public import SymPlGH.Paper.Section14RecordProgramBits
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Pieces of the record of the entrance, and their machines (Lemma 14.21)

The chain of the boxes of a face in closed form (`chainC`) and its machine (`chainProgram`);
the darts of a walk two at a time (`pairsOfProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run takeP
  takeP_run dropP dropP_run flattenProgram flattenProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run addP addP_run subP subP_run)

/-! ## The expressions in closed form -/

/-- The node joining the `i`-th box (`i ≥ 1`) of a chain from `base` with the content so far. -/
def chainLink (base : ℕ) (p : ENode × ℕ) : List ENode :=
  if p.2 = 0 then [p.1] else [p.1, .juxt (base + 2 * (p.2 - 1)) (base + 2 * p.2 - 1)]

/-- **The chain of the boxes of a face in closed form.** -/
def chainC (base : ℕ) (bs : List ENode) : List ENode × ℕ :=
  (bs.zipIdx.flatMap (chainLink base), base + 2 * (bs.length - 1))

theorem length_chainC (base base' : ℕ) (bs : List ENode) :
    (chainC base bs).1.length = (chainC base' bs).1.length := by
  simp only [chainC, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  by_cases h : p.2 = 0 <;> simp [chainLink, h]


/-! ## The machine of the chain -/

theorem zipIdx_eq_map_mapIdx {α : Type} (l : List α) :
    l.zipIdx = (l.mapIdx fun k a => (k, a)).map fun p => (p.2, p.1) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem zipIdx_one_eq {α : Type} (l : List α) :
    l.zipIdx 1 = (l.mapIdx fun k a => (k, a)).map fun p => (p.2, p.1 + 1) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [Nat.add_comm]

/-- The input of the chain: the address and the boxes. -/
abbrev chainInBits : BitEncoding (ℕ × List ENode) := prodBitEncoding NB (listBitEncoding enodeBits)

/-- The node `juxt a b`. -/
def juxtP {J : Type} {eJ : BitEncoding J} (a c : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  enodeP ((natProgram 2).fanout ((consP a (singleProgram c)).fanout ((constant _ LNB []).fanout ((constant _ LNB []).fanout
    (constant _ (optionBitEncoding rtreeBits) none))))) (fun j => .juxt (a.run j) (c.run j)) fun _ => by
      simp [ENode.fields]

/-- **The machine of the chain of the boxes of a face.** -/
def chainProgram : Program (ℕ × List ENode) (List ENode × ℕ) chainInBits
    (prodBitEncoding (listBitEncoding enodeBits) NB) :=
  let base : Program (ℕ × List ENode) ℕ chainInBits NB := projectFirst NB _
  let bs : Program (ℕ × List ENode) (List ENode) chainInBits (listBitEncoding enodeBits) := projectSecond NB _
  let eE := prodBitEncoding (prodBitEncoding NB enodeBits) chainInBits
  let k : Program _ ℕ eE NB := (projectFirst NB enodeBits).comp (projectFirst _ chainInBits)
  let e : Program _ ENode eE enodeBits := (projectSecond NB enodeBits).comp (projectFirst _ chainInBits)
  let b0 : Program _ ℕ eE NB := base.comp (projectSecond _ chainInBits)
  let link : Program _ (List ENode) eE (listBitEncoding enodeBits) :=
    ifProgram (isNatProgram k 0) (singleProgram e) (consP e (singleProgram (juxtP (addP b0 (natMulProgram (natProgram 2) (subP k (natProgram 1))))
      (subP (addP b0 (natMulProgram (natProgram 2) k)) (natProgram 1)))))
  (flatMapWithProgram (enumProgram bs) link).fanout (addP base (natMulProgram (natProgram 2) (subP (lengthProgram bs) (natProgram 1))))

theorem chainProgram_run (base : ℕ) (bs : List ENode) : chainProgram.run (base, bs) = chainC base bs := by
  simp only [chainProgram, Program.fanout_run, flatMapWithProgram_run, enumProgram_run, ifProgram_run, isNatProgram_run, singleProgram_run,
    consP_run, juxtP, enodeP_run, addP_run, natMulProgram_run, natProgram_run, subP_run, lengthProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, chainC, zipIdx_eq_map_mapIdx, List.flatMap_map, Function.comp_apply]
  refine Prod.ext ?_ rfl
  refine List.flatMap_congr fun p _ => ?_
  by_cases h : p.1 = 0 <;> simp [chainLink, h]

/-! ## The darts two at a time -/

/-- The positions `0, …, n - 1` of a list of length `n`. -/
def indicesP {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA)) :
    Program I (List ℕ) eI LNB :=
  (mapFramedList (projectFirst NB eA)).comp (enumProgram l)

@[simp] theorem indicesP_run {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A}
    (l : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (indicesP l).run i = List.range (l.run i).length := by
  simp only [indicesP, Program.comp_run, Function.comp_apply, mapFramedList_run, enumProgram_run]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

/-- **The machine of the darts two at a time.** -/
def pairsOfProgram {A : Type} (eA : BitEncoding A) :
    Program (List A) (List (List A)) (listBitEncoding eA) (listBitEncoding (listBitEncoding eA)) :=
  let l : Program (List A) (List A) (listBitEncoding eA) (listBitEncoding eA) := Program.identity _
  let eI := prodBitEncoding NB (listBitEncoding eA)
  let chunk : Program (ℕ × List A) (List A) eI (listBitEncoding eA) :=
    takeP (natProgram 2) (dropP (natMulProgram (natProgram 2) (projectFirst NB _)) (projectSecond NB _))
  let count : Program (List A) ℕ (listBitEncoding eA) NB := divTwo.comp (addP (lengthProgram l) (natProgram 1))
  mapWithProgram (takeP count (indicesP l)) chunk

/-- The darts of a walk two at a time, in closed form. -/
def chunksOf {α : Type} (l : List α) : List (List α) :=
  (List.range ((l.length + 1) / 2)).map fun i => (l.drop (2 * i)).take 2

theorem pairsOfProgram_run {A : Type} (eA : BitEncoding A) (l : List A) :
    (pairsOfProgram eA).run l = chunksOf l := by
  simp only [pairsOfProgram, mapWithProgram_run, takeP_run, indicesP_run, Program.comp_run, Function.comp_apply,
    divTwo_run, addP_run, lengthProgram_run, natProgram_run, Program.identity_run, id, dropP_run, natMulProgram_run, projectFirst_run,
    projectSecond_run, List.take_range, chunksOf]
  congr 2
  omega

/-! ## Nodes of the expressions -/

section Nodes

variable {J : Type} {eJ : BitEncoding J}

/-- The node of an expression with a tag and numbers, no strings and no tree. -/
def plainNodeP (tag : ℕ) (args : Program J (List ℕ) eJ LNB) (e : J → ENode)
    (h : ∀ j, (e j).fields = (tag, args.run j, [], [], none)) : Program J ENode eJ enodeBits :=
  enodeP ((natProgram tag).fanout (args.fanout ((constant _ LNB []).fanout ((constant _ LNB []).fanout
    (constant _ (optionBitEncoding rtreeBits) none))))) e fun j => by rw [h]; rfl

/-- The node `close a i p`. -/
def closeP (a i p : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  plainNodeP 5 (consP a (consP i (singleProgram p))) (fun j => .close (a.run j) (i.run j) (p.run j)) fun _ => by
    simp [ENode.fields]

/-- The node `scalar c a`. -/
def scalarP (c a : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  plainNodeP 7 (consP c (singleProgram a)) (fun j => .scalar (c.run j) (a.run j)) fun _ => by simp [ENode.fields]

/-- The node `rotate a k`. -/
def rotateP (a k : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  plainNodeP 4 (consP a (singleProgram k)) (fun j => .rotate (a.run j) (k.run j)) fun _ => by simp [ENode.fields]

/-- The node `fixed t s g`. -/
def fixedP (t : Program J ℕ eJ NB) (src tgt : Program J (List ℕ) eJ LNB) : Program J ENode eJ enodeBits :=
  enodeP ((natProgram 0).fanout ((singleProgram t).fanout (src.fanout (tgt.fanout (constant _ (optionBitEncoding rtreeBits)
    none))))) (fun j => .fixed (t.run j) (src.run j) (tgt.run j)) fun _ => by simp [ENode.fields]

@[simp] theorem juxtP_run (a c : Program J ℕ eJ NB) (j : J) : (juxtP a c).run j = .juxt (a.run j) (c.run j) := rfl
@[simp] theorem closeP_run (a i p : Program J ℕ eJ NB) (j : J) :
    (closeP a i p).run j = .close (a.run j) (i.run j) (p.run j) := rfl
@[simp] theorem scalarP_run (c a : Program J ℕ eJ NB) (j : J) : (scalarP c a).run j = .scalar (c.run j) (a.run j) :=
  rfl
@[simp] theorem rotateP_run (a k : Program J ℕ eJ NB) (j : J) : (rotateP a k).run j = .rotate (a.run j) (k.run j) :=
  rfl
@[simp] theorem fixedP_run (t : Program J ℕ eJ NB) (src tgt : Program J (List ℕ) eJ LNB) (j : J) :
    (fixedP t src tgt).run j = .fixed (t.run j) (src.run j) (tgt.run j) := rfl

/-- A letter of the program of the strings. -/
def letterP (a : Program J ℕ eJ NB) (inv : Bool) : Program J (WordNode ℕ ℕ) eJ wordNodeBits :=
  castP wordNodeBits ((natProgram (if inv then 2 else 1)).fanout (a.fanout (natProgram 0)))
    (fun j => .letter (a.run j) inv) fun j => by cases inv <;> rfl

@[simp] theorem letterP_run (a : Program J ℕ eJ NB) (inv : Bool) (j : J) :
    (letterP a inv).run j = .letter (a.run j) inv := rfl

end Nodes

/-! ## The tree of a site -/

/-- **The tokens of the tree of a site** with program nodes from `o`, the readout `k` and the shaded darts `bs`. -/
def treeCode (o k : ℕ) (bs : List ℕ) : List ℕ :=
  if bs.length ≤ 1 then [2, o, k, o, 0] else
    0 :: bs.length :: ((bs.tail.zipIdx 1).flatMap (fun p => [1, o + p.2, o + p.2, 1, 3, p.1 + 2]) ++ [2, o, k, o, 0])

/-- The input of the tree of a site. -/
abbrev treeInBits : BitEncoding (ℕ × ℕ × List ℕ) := prodBitEncoding NB (prodBitEncoding NB LNB)

/-- **The machine of the tokens of the tree of a site.** -/
def treeCodeProgram : Program (ℕ × ℕ × List ℕ) (List ℕ) treeInBits LNB :=
  let o : Program _ ℕ treeInBits NB := projectFirst NB _
  let k : Program _ ℕ treeInBits NB := (projectFirst NB LNB).comp (projectSecond NB _)
  let bs : Program _ (List ℕ) treeInBits LNB := (projectSecond NB LNB).comp (projectSecond NB _)
  let leaf : Program _ (List ℕ) treeInBits LNB := consP (natProgram 2) (consP o (consP k (consP o (singleProgram (natProgram 0)))))
  let eE := prodBitEncoding (prodBitEncoding NB NB) treeInBits
  let jj : Program _ ℕ eE NB := addP ((projectFirst NB NB).comp (projectFirst _ treeInBits)) (natProgram 1)
  let c : Program _ ℕ eE NB := (projectSecond NB NB).comp (projectFirst _ treeInBits)
  let oE : Program _ ℕ eE NB := o.comp (projectSecond _ treeInBits)
  let cross : Program _ (List ℕ) eE LNB :=
    consP (natProgram 1) (consP (addP oE jj) (consP (addP oE jj) (consP (natProgram 1) (consP (natProgram 3)
      (singleProgram (addP c (natProgram 2)))))))
  let tail_ : Program _ (List ℕ) treeInBits LNB := dropP (natProgram 1) bs
  ifProgram (SymPlGH.Evaluation.Odd.Record.EvenProg.leP (lengthProgram bs) (natProgram 1)) leaf
    (consP (natProgram 0) (consP (lengthProgram bs) (appP (flatMapWithProgram (enumProgram tail_) cross) leaf)))

theorem treeCodeProgram_run (o k : ℕ) (bs : List ℕ) : treeCodeProgram.run (o, k, bs) = treeCode o k bs := by
  simp only [treeCodeProgram, ifProgram_run, SymPlGH.Evaluation.Odd.Record.EvenProg.leP_run, lengthProgram_run, natProgram_run,
    consP_run, singleProgram_run, appP_run, flatMapWithProgram_run, enumProgram_run, dropP_run, addP_run, Program.comp_run,
    Function.comp_apply, projectFirst_run, projectSecond_run, treeCode, decide_eq_true_eq]
  split_ifs with h
  · rfl
  · rw [List.drop_one, zipIdx_one_eq]
    simp only [List.flatMap_map]

/-! ## The program nodes of a site -/

/-- The dual of a node of the program. -/
def dualNodeP {J : Type} {eJ : BitEncoding J} (a : Program J ℕ eJ NB) : Program J (WordNode ℕ ℕ) eJ wordNodeBits :=
  castP wordNodeBits ((natProgram 4).fanout (a.fanout (natProgram 0))) (fun j => .dual (a.run j)) fun _ => rfl

@[simp] theorem dualNodeP_run {J : Type} {eJ : BitEncoding J} (a : Program J ℕ eJ NB) (j : J) :
    (dualNodeP a).run j = .dual (a.run j) := rfl

/-- The input of the program nodes of a site: its shore, the wire of its readout, its first node and its shaded
darts. -/
abbrev siteProgInBits : BitEncoding (Bool × ℕ × ℕ × List ℕ) := prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB LNB))

/-- **The machine of the program nodes of a site**: the leaf of the string of the readout (inverse), the leaves of
the class wires `cw s m j` for `j = 1, …, m`, and the dual of the last, for `m` shaded darts. -/
def siteNodesProgram (cw : Program (Bool × ℕ × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding NB NB)) NB) :
    Program (Bool × ℕ × ℕ × List ℕ) WordProgram siteProgInBits programBits :=
  let eE := prodBitEncoding NB siteProgInBits
  let jj : Program _ ℕ eE NB := projectFirst NB _
  let inp : Program _ (Bool × ℕ × ℕ × List ℕ) eE siteProgInBits := projectSecond NB _
  let sh : Program _ Bool eE BB := (projectFirst BB _).comp inp
  let wire : Program _ ℕ eE NB := (projectFirst NB _).comp ((projectSecond BB _).comp inp)
  let o : Program _ ℕ eE NB := (projectFirst NB LNB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp inp))
  let m : Program _ ℕ eE NB :=
    lengthProgram ((projectSecond NB LNB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp inp)))
  let bs : Program (Bool × ℕ × ℕ × List ℕ) (List ℕ) siteProgInBits LNB :=
    (projectSecond NB LNB).comp ((projectSecond NB _).comp (projectSecond BB _))
  mapWithProgram (indicesP (appP bs (constant _ LNB [0, 0])))
    (ifProgram (isNatProgram jj 0) (letterP wire true)
      (ifProgram (SymPlGH.Record.Direct.CoreProg.eqP jj (addP m (natProgram 1))) (dualNodeP (addP o m))
        (letterP (cw.comp (sh.fanout (m.fanout jj))) false)))

theorem siteNodesProgram_run (cw : Program (Bool × ℕ × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding NB NB)) NB)
    (s : Bool) (w o : ℕ) (bs : List ℕ) :
    (siteNodesProgram cw).run (s, w, o, bs) = (List.range (bs.length + 2)).map fun j =>
      if j = 0 then .letter w true else if j = bs.length + 1 then .dual (o + bs.length)
      else .letter (cw.run (s, bs.length, j)) false := by
  simp only [siteNodesProgram, mapWithProgram_run, indicesP_run, appP_run, constant_run, List.length_append,
    Program.comp_run, Function.comp_apply, projectSecond_run, projectFirst_run, ifProgram_run, isNatProgram_run, letterP_run,
    Program.fanout_run, lengthProgram_run, SymPlGH.Record.Direct.CoreProg.eqP_run, addP_run, natProgram_run, dualNodeP_run]
  refine List.map_congr_left fun j _ => ?_
  by_cases h : j = 0 <;> by_cases h' : j = bs.length + 1 <;> simp [h, h']

/-! ## Walks along tables -/

section Walk

open SymPlGH.Complexity.TM2ThreadedListFold

/-- Two tables. -/
abbrev tablesBits : BitEncoding (List ℕ × List ℕ) := prodBitEncoding LNB LNB

/-- A number with two tables. -/
abbrev walkInBits : BitEncoding (ℕ × (List ℕ × List ℕ)) := prodBitEncoding NB tablesBits

/-- The state of a walk: the current number and the numbers passed. -/
abbrev walkStateBits : BitEncoding (ℕ × List ℕ) := prodBitEncoding NB LNB

variable (step : Program (ℕ × (List ℕ × List ℕ)) ℕ walkInBits NB)

/-- One step of a walk. -/
def tableStepProgram : Program ((ℕ × List ℕ) × (List ℕ × List ℕ)) (ℕ × List ℕ)
    (prodBitEncoding walkStateBits tablesBits) walkStateBits :=
  let eS := prodBitEncoding walkStateBits tablesBits
  let cur : Program _ ℕ eS NB := (projectFirst NB LNB).comp (projectFirst walkStateBits tablesBits)
  let acc : Program _ (List ℕ) eS LNB := (projectSecond NB LNB).comp (projectFirst walkStateBits tablesBits)
  (step.comp (cur.fanout (projectSecond walkStateBits tablesBits))).fanout (appP acc (singleProgram cur))

theorem stateAfter_tableStep (t : List ℕ × List ℕ) : ∀ (k d : ℕ) (acc : List ℕ),
    stateAfter (tableStepProgram step).run (d, acc) (List.replicate k t) =
      ((fun e => step.run (e, t))^[k] d, acc ++ (List.range k).map fun j => (fun e => step.run (e, t))^[j] d)
  | 0, d, acc => by simp
  | k + 1, d, acc => by
      rw [List.replicate_succ, stateAfter, List.foldl_cons]
      have := stateAfter_tableStep t k (step.run (d, t)) (acc ++ [d])
      rw [stateAfter] at this
      have hs : (tableStepProgram step).run ((d, acc), t) = (step.run (d, t), acc ++ [d]) := by
        simp [tableStepProgram]
      rw [hs, this, List.range_succ_eq_map]
      refine Prod.ext (Function.iterate_succ_apply _ _ _).symm ?_
      simp only [List.map_cons, List.map_map, Function.iterate_zero_apply, List.append_assoc, List.singleton_append]
      congr 2

/-- The entries of a walk: the tables, once for each entry of the first. -/
def walkEntriesProgram : Program (ℕ × (List ℕ × List ℕ)) (List (List ℕ × List ℕ)) walkInBits
    (listBitEncoding tablesBits) :=
  mapWithProgram ((projectFirst LNB LNB).comp (projectSecond NB tablesBits)) (inProgram (projectSecond NB tablesBits))

theorem walkEntriesProgram_run (j : ℕ × (List ℕ × List ℕ)) :
    walkEntriesProgram.run j = j.2.1.map fun _ => j.2 := by
  simp [walkEntriesProgram]

/-- **The walk of a step along tables**: the first numbers of the walk from a number, as many as the entries of
the first table. -/
def tableIteratesProgram : Program (ℕ × (List ℕ × List ℕ)) (List ℕ) walkInBits LNB :=
  (projectSecond NB LNB).comp ((projectSecond unaryNatBitEncoding walkStateBits).comp
    ((cappedThreadFold walkStateBits tablesBits (tableStepProgram step) (0, [])).comp
      (((physicalMonomialBudget walkInBits 5 2).fanout
        ((projectFirst NB tablesBits).fanout (constant walkInBits LNB []))).fanout walkEntriesProgram)))

theorem tableIteratesProgram_run
    (hstep : ∀ e t, NB.size (step.run (e, t)) ≤ max (NB.size e) (LNB.size t.1)) (j : ℕ × (List ℕ × List ℕ)) :
    (tableIteratesProgram step).run j =
      (List.range j.2.1.length).map fun k => (fun e => step.run (e, j.2))^[k] j.1 := by
  rcases j with ⟨d, t⟩
  set g := fun e => step.run (e, t)
  have hentries : (t.1.map fun _ => t) = List.replicate t.1.length t := by simp [List.map_const']
  set s := walkInBits.size (d, t)
  have hsd : NB.size d ≤ s := by simp only [s, walkInBits, prodBitEncoding_size]; omega
  have hst : LNB.size t.1 ≤ s := by
    simp only [s, walkInBits, tablesBits, prodBitEncoding_size]; omega
  have hmem : ∀ k, NB.size (g^[k] d) ≤ s := by
    intro k
    induction k with
    | zero => exact hsd
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hstep _ _).trans (max_le ih hst)
  have hlen : t.1.length ≤ s := (length_le_listBitEncodingSize natBitEncoding t.1).trans hst
  have hprefix : ∀ consumed remaining, (t.1.map fun _ => t) = consumed ++ remaining →
      walkStateBits.size (stateAfter (tableStepProgram step).run (d, []) consumed) ≤ 5 * (s + 1) ^ 2 := by
    intro consumed remaining h
    rw [hentries] at h
    have hc : consumed = List.replicate consumed.length t :=
      List.eq_replicate_iff.2 ⟨rfl, fun y hy => List.eq_of_mem_replicate (h ▸ List.mem_append_left _ hy)⟩
    have hcl : consumed.length ≤ t.1.length := by have := congrArg List.length h; simp at this; omega
    rw [hc, stateAfter_tableStep]
    have hl := listBitEncoding_size_le natBitEncoding
      (([] : List ℕ) ++ (List.range consumed.length).map fun j => g^[j] d) s fun e he => by
        simp only [List.nil_append, List.mem_map, List.mem_range] at he
        obtain ⟨k, -, rfl⟩ := he
        exact hmem k
    rw [prodBitEncoding_size]
    have h1 := hmem consumed.length
    change LNB.size _ ≤ _ at hl
    simp only [List.length_append, List.length_nil, List.length_map, List.length_range, Nat.zero_add] at hl
    have h2 : consumed.length * (s + 1) ≤ s * (s + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have e : (tableIteratesProgram step).run (d, t) =
      ((cappedThreadFold walkStateBits tablesBits (tableStepProgram step) (0, [])).run
        (((physicalMonomialBudget walkInBits 5 2).run (d, t), (d, [])), walkEntriesProgram.run (d, t))).2.2 := rfl
  rw [e, physicalMonomialBudget_run, walkEntriesProgram_run]
  simp only
  rw [cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ hprefix]
  simp only [foldWords_eq_stateAfter]
  rw [hentries, stateAfter_tableStep]
  simp only [List.nil_append]
  rfl

end Walk

end SymPlGH.Paper.Section14Record
