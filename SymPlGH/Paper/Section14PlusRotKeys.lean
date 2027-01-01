module

public import SymPlGH.Paper.Section14PlusTextDiscKeys

/-!
# The keys of the map of a rotated form in the expansion and in the disc of its root (Lemma 14.36, with Lemma 14.43)

The map of a rotated form `.rotMap tR tL j k` has, in the expansion (`PlusCatalogue.nodePlus`), the readers after the
transports of the two sides past the ports of the dual string `Y^∨` (the left side first, then the right side; past a
list of ports the reader after the last port first), then the variables of the map `j`; in its disc (`rotMapDisc`), the
inclusion of the right side, the inclusion of the left side, the adjoint of the inclusion of the left side, the adjoint
of the inclusion of the right side (each a local tensor with its legs), then the variables of the disc of `j`.

* `transFKeys`, `sideKeys`, `rotTextKeys`: the keys of the expansion (`PlusCatalogue.transF`, `PlusCatalogue.sideE`);
* `rotOccKeys`, `rotSideInclKeys`, `rotSideAdjKeys`, `rotDiscKeys`: the keys of the disc (`rotDisc`); the reader at the
  source of the inclusion of a side carries the key of the reader after the transport of that side past the first port
  of `Y^∨`, the same current read from its other end.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item))

/-! ## The expansion -/

/-- **The keys of the transport of a current past a list of ports** (`PlusCatalogue.transF`) of the side `s` of the
map of a rotated form at the node `i`, the ports counted from `off`: the reader after the last port first, the reader
after the first port last. -/
def transFKeys (i : ℕ) (s : Bool) : ℕ → ℕ → List PlusVarKey
  | _, 0 => []
  | off, m + 1 => transFKeys i s (off + 1) m ++ [.trans i s off]

/-- **The keys of a side of the map of a rotated form** (`PlusCatalogue.sideE`), the keys `xk` of the given expression
where the side is that expression. -/
def sideKeys (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    (xk : List PlusVarKey) : List PlusVarKey :=
  if ok then
    match wires, tgtWires with
    | [], [] => []
    | [.wire a], [.wire b] =>
        match Cat.wl a with
        | [(N, true)] =>
            if (Cat.inclusion (Cat.side a) a).isSome ∧
                Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
                Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
                Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)] then
              transFKeys i s 0 D.length
            else xk
        | [(M, false)] =>
            if Cat.bank M ∧ Cat.wl b = [(Cat.trF ws (dualPorts D) M, false)] then
              transFKeys i s 0 (dualPorts D).length
            else xk
        | _ => xk
    | _, _ => xk
  else xk

/-- **The keys of the map of a rotated form in the expansion** (`PlusCatalogue.nodePlus`, `.rotMap tR tL j k` at the
node `i`): the left side, the right side, the map `j`. -/
def rotTextKeys (i tR tL j k : ℕ) (env : ℕ → List PlusVarKey) : List PlusVarKey :=
  match legs tR, legs tL, legs j with
  | some lR, some lL, some lJ =>
      match splitItems ws k lJ.2, splitItems ws ((itemsWord ws lR.1).length - k) lR.1,
          splitItems ws ((itemsWord ws lL.1).length - k) lL.1, splitItems ws k lL.2, splitItems ws k lR.2 with
      | some cJ, some cR, some cL, some cLt, some cRt =>
          sideKeys Cat ws i false (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 (env tL) ++
            sideKeys Cat ws i true (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 (env tR) ++
            env j
      | _, _, _, _, _ => []
  | _, _, _ => []

/-! ## The disc -/

/-- The keys of the legs of a word of the local tensor `j` of the map of a rotated form at the node `i`, from the leg
`offset` on (`PlusCatalogue.readsAt`). -/
def rotLegKeysAt (i j : ℕ) : ℕ → Word → List PlusVarKey
  | _, [] => []
  | offset, a :: rest =>
      (List.range (plusVarCount (leg i j offset a))).map (fun t => .rot i j (some (offset, t))) ++
        rotLegKeysAt i j (offset + 1) rest

/-- **The keys of a local tensor of the map of a rotated form with its legs** (`PlusCatalogue.wrapOcc`). -/
def rotOccKeys (i j : ℕ) (u v : Word) : List PlusVarKey :=
  rotLegKeysAt leg i j 0 u ++ [.rot i j none] ++ rotLegKeysAt leg i j u.length v

/-- The key of a variable of the inclusion of a side: the reader at its source (the first variable of the leg `0`)
carries the key of the reader after the transport of the side past the first port of `Y^∨`, where there is a port. -/
def rotInclKey (i : ℕ) (s : Bool) (nports : ℕ) : PlusVarKey → PlusVarKey
  | .rot i' j (some (0, 0)) => if 0 < nports ∧ i' = i ∧ j < 2 then .trans i s 0 else .rot i' j (some (0, 0))
  | key => key

/-- **The keys of the inclusion of a side** at the counter `j` (`inclR`, `inclL`). -/
def rotSideInclKeys (i j : ℕ) (s : Bool) (nports : ℕ) : Option (RotSide P) → List PlusVarKey
  | none => []
  | some sp => (rotOccKeys leg i j sp.incl.src sp.incl.tgt).map (rotInclKey i s nports)

/-- **The keys of the adjoint of the inclusion of a side** at the counter `j` (`adjL`, `adjR`). -/
def rotSideAdjKeys (i j : ℕ) : Option (RotSide P) → List PlusVarKey
  | none => []
  | some sp => rotOccKeys leg i j sp.adj.src sp.adj.tgt

/-- **The keys of the map of a rotated form in the disc of the root** (`rotMapDisc`, `.rotMap tR tL j k` at the node
`i`), from the keys `dk` of the disc of the map `j`: the inclusions of the right and of the left side, the adjoints of
the inclusions of the left and of the right side, the disc of `j`. -/
def rotDiscKeys (i tR tL j k : ℕ) (dk : List PlusVarKey) : List PlusVarKey :=
  match legs tR, legs tL, legs j with
  | some lR, some lL, some lJ =>
      match splitItems ws k lJ.2, splitItems ws ((itemsWord ws lR.1).length - k) lR.1,
          splitItems ws ((itemsWord ws lL.1).length - k) lL.1, splitItems ws k lL.2, splitItems ws k lR.2 with
      | some cJ, some cR, some cL, some cLt, some cRt =>
          if cJ.1.all (itemIsNode ws) then
            match rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
                (itemsWord ws cR.1) (itemsWord ws cRt.2),
                rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
                (itemsWord ws cL.1) (itemsWord ws cLt.2) with
            | some oR, some oL =>
                rotSideInclKeys leg i 0 true (Cat.ports ws cJ.1).length oR ++
                  rotSideInclKeys leg i 1 false (Cat.ports ws cJ.1).length oL ++
                  rotSideAdjKeys leg i 2 oL ++ rotSideAdjKeys leg i 3 oR ++ dk
            | _, _ => []
          else []
      | _, _, _, _, _ => []
  | _, _, _ => []

/-! ## The disc with the readers at the seams -/

/-- **The keys of a seam** of a side of the map of a rotated form, on the segment of the colour wires between the wraps
by the ports `m - 1` and `m`, which carries the current transported past the ports from `m` on: the adjoint of the
inclusion of that current at the counter `jA`, the reader of the current (with the key of the reader after the
transport of the expansion past the port `m`), and the inclusion of the current at the counter `jI`. -/
def seamKeys (i : ℕ) (s : Bool) (m jA jI : ℕ) : List PlusVarKey :=
  [.rot i jA none, .trans i s m, .rot i jI none]

/-- **The order of the seams**: between the wraps by the ports `0, …, n - 1` of the string, at the segments
`1, …, n - 1`, at each segment the present sides, the left side first. -/
def seamOrder (n : ℕ) (hasR hasL : Bool) : List (Bool × ℕ) :=
  ((List.range n).filter (· ≠ 0)).flatMap fun m =>
    (if hasL then [(false, m)] else []) ++ (if hasR then [(true, m)] else [])

/-- **The keys of the map of a rotated form in the disc with the readers at the seams**, from the keys `dk` of the
disc of its map: the inclusions of the right and of the left side, the seams in their order, with the counters
`jA s m`, `jI s m` of their local tensors, the adjoints of the inclusions of the left and of the right side, the disc
of the map. -/
def rotDiscKeysS (jA jI : Bool → ℕ → ℕ) (i tR tL j k : ℕ) (dk : List PlusVarKey) : List PlusVarKey :=
  match legs tR, legs tL, legs j with
  | some lR, some lL, some lJ =>
      match splitItems ws k lJ.2, splitItems ws ((itemsWord ws lR.1).length - k) lR.1,
          splitItems ws ((itemsWord ws lL.1).length - k) lL.1, splitItems ws k lL.2, splitItems ws k lR.2 with
      | some cJ, some cR, some cL, some cLt, some cRt =>
          if cJ.1.all (itemIsNode ws) then
            match rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
                (itemsWord ws cR.1) (itemsWord ws cRt.2),
                rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
                (itemsWord ws cL.1) (itemsWord ws cLt.2) with
            | some oR, some oL =>
                rotSideInclKeys leg i 0 true (Cat.ports ws cJ.1).length oR ++
                  rotSideInclKeys leg i 1 false (Cat.ports ws cJ.1).length oL ++
                  (seamOrder (rotPorts Cat ws cJ.1).length oR.isSome oL.isSome).flatMap
                    (fun sm => seamKeys i sm.1 sm.2 (jA sm.1 sm.2) (jI sm.1 sm.2)) ++
                  rotSideAdjKeys leg i 2 oL ++ rotSideAdjKeys leg i 3 oR ++ dk
            | _, _ => []
          else []
      | _, _, _, _, _ => []
  | _, _, _ => []

end SymPlGH.Paper.Section14Record
