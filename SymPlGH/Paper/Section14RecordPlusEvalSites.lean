module

public import SymPlGH.Paper.Section14RecordPlusEval

/-!
# The sites of the variables of `D⁺` and of its evaluation expression (Section 14.10; Lemma 14.23)

Every variable of the expansion `D⁺` sits at a site: the occurrence of the local tensor `j` of the node `i`, or its
leg `o` read by the legs of the expansion (`SiteKey`). The sites are listed in the order of the variables
(`Record.pubSites`, mirroring `PlusCatalogue.nodePlus`), with the occurrences of the inclusion and of the equality
tensors of one, two and three legs of the colour of a detached tree marked as forced. The evaluation expression
(`Record.evalWith`) has the same variables at every node but the detached trees and the fixed tensors: at a detached
tree the occurrence of every listed readout with all its outputs, in the order of the variables of the expansion; at
a fixed tensor the legs of its source, its occurrence and all its outputs (`Record.evalSites`). A site of the
evaluation is a site of the expansion or a further reader (`evalSrcList`); the forced variables of the expansion have
the label `c₁` (`pubForcedList`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The site of a variable**: the occurrence of the local tensor `j` of the node `i` (`forced` at the inclusion and
the equality tensors of a detached tree), or the leg `o` of that local tensor. -/
inductive SiteKey
  | occ (i j : ℕ) (forced : Bool)
  | leg (i j o : ℕ)
  deriving DecidableEq

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (legVar : ℕ → ℕ → ℕ → Bool)

/-- **The sites of a local tensor with its legs** (`PlusCatalogue.wrapOcc`): the legs of its source that carry a
variable, its occurrence, the legs of its target that carry a variable. -/
def wrapSites (i j : ℕ) (u v : Word) (forced : Bool) : List SiteKey :=
  ((List.range u.length).filter (legVar i j)).map (SiteKey.leg i j) ++ [SiteKey.occ i j forced] ++
    ((List.range v.length).filter fun o => legVar i j (u.length + o)).map fun o => SiteKey.leg i j (u.length + o)

/-- The sites of a local tensor, if the catalogue has it. -/
def occSites {α : Type} (k : Option α) (i j : ℕ) (u v : Word) (forced : Bool) : Option (List SiteKey) :=
  k.map fun _ => wrapSites legVar i j u v forced

/-- **The sites of a listed readout with `d` absorbed crossings** (`PlusCatalogue.readoutMap`): the sites of its
listed readout. -/
def readoutSites (i : ℕ) (s : Bool) (k : ℕ) (j : ℕ) : Option (List SiteKey) :=
  occSites legVar (Cat.readout s k) i j [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)) false

mutual
/-- **The sites of the tree of a detached tree** (`PlusCatalogue.treeMap`), with its readouts in the order of the
variables (the local tensor and the number of outputs) and the counter of its local tensors. -/
def treeSites (i : ℕ) (s : Bool) : RTree → ℕ → Option ((List SiteKey × List (ℕ × ℕ)) × ℕ)
  | .equality cs, j => forestSites i s cs j
  | .crossing _ _ _ c, j => treeSites i s c j
  | .readout _ k _ d, j => (readoutSites Cat legVar i s k j).map fun l =>
      ((l, [(j, (Cat.wl (Cat.readoutWire s k)).length)]), j + d + 1)
  | .corner _, _ => none

/-- The sites of the further legs of an equality tensor (`PlusCatalogue.forestMap`): the occurrence of the equality
tensor of three legs, then the rest of the forest, then the first subtree. -/
def forestSites (i : ℕ) (s : Bool) : RForest → ℕ → Option ((List SiteKey × List (ℕ × ℕ)) × ℕ)
  | .nil, _ => none
  | .cons t .nil, j => treeSites i s t j
  | .cons t rest, j =>
      (occSites legVar (Cat.eqDup s) i j [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false] true).bind fun dup =>
        (treeSites i s t (j + 1)).bind fun tj =>
          (forestSites i s rest tj.2).map fun rj => ((dup ++ rj.1.1 ++ tj.1.1, rj.1.2 ++ tj.1.2), rj.2)
end

variable (K : RecordKit)

/-- **The sites of a detached tree** (`PlusCatalogue.nodePlus` at `.detached`), with its readouts: the inclusion, the
equality tensor of one leg, the tree, the equality tensor of two legs. -/
def detachedSites (i : ℕ) (t : RTree) (w : ℕ) : Option (List SiteKey × List (ℕ × ℕ)) :=
  match (K.detached t ws w).src with
  | [m] =>
      (occSites legVar (Cat.inclusion (Cat.side m) m) i 0 (Cat.wl m)
          [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] true).bind fun incl =>
        (occSites legVar (Cat.eqOne (Cat.side m)) i 1 [] [Cat.colourLetter (Cat.side m) false] true).bind fun one =>
          (treeSites Cat legVar i (Cat.side m) t 2).bind fun tm =>
            (occSites legVar (Cat.eqTwo (Cat.side m)) i tm.2
              [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] true).map
              fun two => (incl ++ one ++ tm.1.1 ++ two, tm.1.2)
  | _ => none

/-- The sites of the transport of a current past a list of ports: the reader after each port. -/
def transSites (i : ℕ) (D : List (ℕ × Bool)) : List SiteKey := List.replicate D.length (SiteKey.leg i 0 0)

/-- **The sites of the side of a rotation past the ports `D`** (`PlusCatalogue.sideCore`): the transport where the
side is transported, the sites `xs` of the given expression otherwise. -/
def sideCoreSites (i : ℕ) (D : List (ℕ × Bool)) (wires tgtWires : List Item) (xs : List SiteKey) : List SiteKey :=
  match wires, tgtWires with
  | [], [] => []
  | [.wire a], [.wire b] =>
      match Cat.wl a with
      | [(N, true)] =>
          if (Cat.inclusion (Cat.side a) a).isSome ∧
              Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
              Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
              Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)] then
            transSites i D
          else xs
      | [(M, false)] =>
          if Cat.bank M ∧ Cat.wl b = [(Cat.trF ws (dualPorts D) M, false)] then transSites i (dualPorts D)
          else xs
      | _ => xs
  | _, _ => xs

/-- The sites of the side of a rotation (`PlusCatalogue.sideE`). -/
def sideSites (i : ℕ) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (xs : List SiteKey) :
    List SiteKey :=
  if ok then sideCoreSites Cat ws i D wires tgtWires xs else xs

/-- **The sites of a node of the expansion `D⁺`** (`PlusCatalogue.nodePlus`), from the sites of the earlier nodes; at a
transport the reader of its target letter is its leg `0`. -/
def pubNodeSites (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (List SiteKey)) (i : ℕ) :
    ENode → Option (List SiteKey)
  | .fixed t s g => occSites legVar (Cat.fixed t (legWord ws s) (legWord ws g)) i 0
      (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)) false
  | .fixedMap t s g => occSites legVar (Cat.fixed t (legWord ws s) (legWord ws g)) i 0
      (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)) false
  | .cup _ => some []
  | .ident _ => some []
  | .rotMap tR tL j k => (env tR).bind fun xR => (env tL).bind fun xL => (env j).bind fun xJ =>
      (legs tR).bind fun lR => (legs tL).bind fun lL => (legs j).bind fun lJ =>
        (splitItems ws k lJ.2).bind fun cJ =>
          (splitItems ws ((itemsWord ws lR.1).length - k) lR.1).bind fun cR =>
            (splitItems ws ((itemsWord ws lL.1).length - k) lL.1).bind fun cL =>
              (splitItems ws k lL.2).bind fun cLt => (splitItems ws k lR.2).map fun cRt =>
                sideSites Cat ws i (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 xL ++
                  sideSites Cat ws i (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 xR ++ xJ
  | .juxt a b => (env a).bind fun x => (env b).map fun y => x ++ y
  | .mtensor a b => (env a).bind fun x => (env b).map fun y => x ++ y
  | .placeCup _ a _ => env a
  | .rotate a _ => env a
  | .close a _ _ => env a
  | .apply m a => (env a).bind fun x => (env m).map fun y => x ++ y
  | .mcomp a b => (env a).bind fun x => (env b).map fun y => x ++ y
  | .scalar _ a => env a
  | .bend a _ => env a
  | .transport _ _ _ => some [SiteKey.leg i 0 0]
  | .detached t w => (detachedSites Cat ws legVar K i t w).map Prod.fst

/-- The sites of the evaluation of a fixed tensor: the legs of its source carrying a variable, its occurrence and
all its outputs. -/
def evalFixedSites (i : ℕ) (u v : Word) : List SiteKey :=
  ((List.range u.length).filter (legVar i 0)).map (SiteKey.leg i 0) ++ [SiteKey.occ i 0 false] ++
    (List.range v.length).map fun o => SiteKey.leg i 0 (u.length + o)

/-- **The sites of a node of the evaluation expression** (`evalNode`): at a detached tree the occurrence of every
listed readout with all its outputs, in the order of the variables of the expansion; at a fixed tensor
`evalFixedSites`; elsewhere the sites of the expansion. -/
def evalNodeSites (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (List SiteKey)) (i : ℕ) :
    ENode → Option (List SiteKey)
  | .detached t w => (detachedSites Cat ws legVar K i t w).map fun d =>
      d.2.flatMap fun jz => SiteKey.occ i jz.1 false :: (List.range jz.2).map fun o => SiteKey.leg i jz.1 (1 + o)
  | .fixed t s g => (Cat.fixed t (legWord ws s) (legWord ws g)).map fun _ =>
      evalFixedSites legVar i (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
  | .fixedMap t s g => (Cat.fixed t (legWord ws s) (legWord ws g)).map fun _ =>
      evalFixedSites legVar i (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
  | e => pubNodeSites Cat ws legVar K legs env i e

/-- The sites of all nodes of an expression list, after those of an earlier prefix. -/
def sitesFrom (node : (ℕ → Option (List SiteKey)) → ℕ → ENode → Option (List SiteKey)) :
    ℕ → List (Option (List SiteKey)) → List ENode → List (Option (List SiteKey))
  | _, acc, [] => acc
  | i, acc, e :: rest => sitesFrom node (i + 1) (acc ++ [node (fun j => acc.getD j none) i e]) rest

/-- **The sites of the variables of the expansion `D⁺` of a record**, at its root. -/
def Record.pubSites (r : Record) : List SiteKey :=
  ((sitesFrom (pubNodeSites Cat r.program legVar K (r.exprLegs K)) 0 [] r.exprs).getD r.rootNode none).getD []

/-- **The sites of the variables of the evaluation expression of a record**, at its root. -/
def Record.evalSites (r : Record) : List SiteKey :=
  ((sitesFrom (evalNodeSites Cat r.program legVar K (r.exprLegs K)) 0 [] r.exprs).getD r.rootNode none).getD []

/-- **The sources of the variables of the evaluation** in a list of public sites: the index of the site of each
variable among the public sites, or none at a further reader. -/
def srcList (pub ev : List SiteKey) : List (Option ℕ) :=
  ev.map fun k => if pub.idxOf k < pub.length then some (pub.idxOf k) else none

/-- **The forced labels of the variables of the expansion** in a list of public sites: `c₁` at a forced occurrence. -/
def forcedList {α : Type} (c₁ : α) (pub : List SiteKey) : List (Option α) :=
  pub.map fun k => match k with
    | .occ _ _ true => some c₁
    | _ => none

/-- **The sources of the variables of the evaluation expression of a record.** -/
def Record.evalSrcList (r : Record) : List (Option ℕ) :=
  srcList (Record.pubSites Cat legVar K r) (Record.evalSites Cat legVar K r)

/-- **The forced labels of the variables of the expansion of a record.** -/
def Record.pubForcedList {α : Type} (c₁ : α) (r : Record) : List (Option α) :=
  forcedList c₁ (Record.pubSites Cat legVar K r)

/-- **The sources concatenate** at two disjoint lists of public sites, the first without repeats, the evaluation
sites of each arm lying among its public sites or off all public sites. -/
theorem srcList_append (pf pg ef eg : List SiteKey) (hnd : pf.Nodup)
    (hf : ∀ k ∈ ef, k ∈ pf ∨ k ∉ pf ++ pg) (hg : ∀ k ∈ eg, k ∉ pf) :
    srcList (pf ++ pg) (ef ++ eg) =
      srcList pf ef ++ (srcList pg eg).map (Option.map (· + pf.length)) := by
  simp only [srcList, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    rcases hf k hk with h | h
    · have hi : pf.idxOf k < pf.length := List.idxOf_lt_length_iff.mpr h
      rw [List.idxOf_append_of_mem h]
      have hi2 : pf.idxOf k < (pf ++ pg).length := by rw [List.length_append]; omega
      rw [if_pos hi2, if_pos hi]
    · have h1 : k ∉ pf := fun h' => h (List.mem_append_left _ h')
      have hi : ¬ (pf ++ pg).idxOf k < (pf ++ pg).length := fun h' => h (List.idxOf_lt_length_iff.mp h')
      have hi' : ¬ pf.idxOf k < pf.length := fun h' => h1 (List.idxOf_lt_length_iff.mp h')
      simp only [hi, hi', ↓reduceIte]
  · refine List.map_congr_left fun k hk => ?_
    have h1 := hg k hk
    rw [List.idxOf_append_of_notMem h1]
    by_cases hk' : pg.idxOf k < pg.length
    · simp [hk']; omega
    · simp [hk']

theorem forcedList_append {α : Type} (c₁ : α) (pf pg : List SiteKey) :
    forcedList c₁ (pf ++ pg) = forcedList c₁ pf ++ forcedList c₁ pg := by
  simp [forcedList]

end SymPlGH.Paper.Section14Record
