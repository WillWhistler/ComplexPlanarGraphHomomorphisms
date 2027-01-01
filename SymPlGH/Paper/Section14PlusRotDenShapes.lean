module

public import SymPlGH.Paper.Section14PlusRotDenC
public import SymPlGH.Paper.Section14PlusBendChain
public import SymPlGH.Paper.Section14PlusRotKeys
public import SymPlGH.Paper.Section14CompositeRotationDiscSeam

/-!
# The disc of the map of a rotated form regrouped as its expansion (Lemma 14.36, with Lemma 14.43)

The disc with the readers at the seams (`rotDisc'`) and the expansion (`PlusCatalogue.nodePlus`) of the map of a
rotated form `.rotMap tR tL j k` have the same parts up to free ones, placed differently. Here the parts of the disc
are placed as in the expansion (`rotMapRegrouped`): the cup of the string `Y^∨` of the ports `Q` beside the wires of
the sides, the two sides (the left one beside the wires of the right side, then the right one), the map beside the
ports, and the pairing of `Y` with the first part of the target of the map. A side that is a map `β` is the chain
(`rotChainE`) of the blocks (`rotBlockE`) of its ports, the first port first: at the port `q_m` the inclusion of the
wire of the current `M_m` into the colour wires `A^∨ A` of the side, the colour `A` passing the string of `q_m` from
its left, the dual colour passing it, and the adjoint of the inclusion of the wire of `M_{m+1}`; the inclusion at the
first port and the adjoint at the last are those of the side, the others those of the seams.

* `RotRegroup`: the summed terms at the unit of the disc with the seams and of its regrouping agree;
* `RotSideChain`: the summed term at the unit of a side of the expansion, the transport past the ports `Q` with its
  two current legs bent and the readers after the ports, agrees with that of the chain of the side, the readers at
  the inclusions.

The keys of the regrouping (`rotRegroupedKeys`) are those of the disc with the seams (`rotDiscKeysS`), in the order of
the regrouping: the chain of the left side, the chain of the right side, then the disc of the map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The regrouped disc -/

/-- **The block of a port** of a side `s`: the inclusion `incl` beside the string of the port `q`, the colour passing
the string from its left, the dual colour passing it, and the string beside the adjoint `adj`. -/
def rotBlockE (s : Bool) (incl adj : Piece P) (q : ℕ × Bool) : CExpr P.R.signature :=
  .comp (.tensor incl.expr (Cat.idPorts ws [q]))
    (.comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossRight ws s false [q]))
      (.comp (.tensor (crossDualExpr Cat ws s [q]) (.identity (Cat.colourPort ws s false)))
        (.tensor (Cat.idPorts ws [q]) adj.expr)))

/-- **The chain of a side** past a list of ports, the first port first: the block of the first port with the inclusion
`incl` and the adjoint of the next seam, beside the later ports, then the first port beside the chain of the later
ports from the inclusion of that seam; at the last port the adjoint `adj`. -/
def rotChainE (s : Bool) : Piece P → List (Option (RotSide P)) → Piece P → List (ℕ × Bool) → CExpr P.R.signature
  | incl, _, adj, [q] => rotBlockE Cat ws s incl adj q
  | incl, some sm :: ss, adj, q :: q' :: rest =>
      .comp (.tensor (rotBlockE Cat ws s incl sm.adj q) (Cat.idPorts ws (q' :: rest)))
        (.tensor (Cat.idPorts ws [q]) (rotChainE s sm.incl ss adj (q' :: rest)))
  | _, _, _, _ => .identity (Cat.emptyAddr ws, false)

/-- **A side of the regrouped disc**: the identity of the ports `dualPorts (ports c₁)` for an identity side (as in the
expansion), the chain past the ports `rotPorts c₁` with the seams `ss` for a map `β`. -/
def rotSideRegrouped (c₁ : List Item) : Option (RotSide P) → List (Option (RotSide P)) → CExpr P.R.signature
  | none, _ => Cat.idPorts ws (dualPorts (Cat.ports ws c₁))
  | some sp, ss => rotChainE Cat ws sp.side sp.incl ss sp.adj (rotPorts Cat ws c₁)

/-- **The regrouped disc** of the map of a rotated form, from its sides, the seams of the right and of the left side,
the items `cJ`, `cR`, `cL`, `cLt` and the expression `xD` of the disc of its map, placed as in the expansion. -/
def rotRegroupedE (oR oL : Option (RotSide P)) (ssR ssL : List (Option (RotSide P)))
    (cJ cR cL cLt : List Item × List Item) (xD : CExpr P.R.signature) : CExpr P.R.signature :=
  let Pp := Cat.ports ws cJ.1
  let Qp := dualPorts Pp
  let G := CExpr.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1)) (rotSideRegrouped Cat ws cJ.1 oL ssL))
    (.tensor (rotSideRegrouped Cat ws cJ.1 oR ssR) (Cat.idPorts ws (Cat.ports ws cLt.2)))
  .comp (.tensor (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1))) (Cat.cupPorts ws Qp))
    (.comp (.tensor G (Cat.idPorts ws Pp))
      (.comp (.tensor (Cat.idPorts ws Qp) (.tensor xD (Cat.idPorts ws Pp)))
        (.tensor (Cat.capPorts ws Pp) (Cat.idPorts ws (Cat.ports ws cJ.2 ++ Pp)))))

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

open Classical in
/-- **The regrouped disc of the map of a rotated form** `.rotMap tR tL j k`, from the disc `dJ` of its map: defined
where the disc with the seams is (`rotMapDisc'`), with the same sides and seams. -/
noncomputable def rotMapRegrouped (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (dJ : Option (Disc Letter (Piece P))) (i tR tL j k : ℕ) : Option (CExpr P.R.signature) :=
  match dJ, legs tR, legs tL, legs j with
  | some dJ, some lR, some lL, some lJ =>
      match splitItems ws k lJ.2, splitItems ws ((itemsWord ws lR.1).length - k) lR.1,
          splitItems ws ((itemsWord ws lL.1).length - k) lL.1, splitItems ws k lL.2, splitItems ws k lR.2 with
      | some cJ, some cR, some cL, some cLt, some cRt =>
          if cJ.1.all (itemIsNode ws) then
            match rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
                (itemsWord ws cR.1) (itemsWord ws cRt.2),
                rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
                (itemsWord ws cL.1) (itemsWord ws cLt.2) with
            | some oR, some oL =>
                (seamsOf Cat ws leg cands i oR oL (rotPorts Cat ws cJ.1) 1 ((rotPorts Cat ws cJ.1).length - 1)).map
                  fun ss => rotRegroupedE Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) cJ cR cL cLt
                    (flatten Cat ws (dJ.term (plusKinds Cat ws)))
            | _, _ => none
          else none
      | _, _, _, _, _ => none
  | _, _, _, _ => none

/-! ## The keys of the regrouped disc -/

/-- **The keys of the chain of a side**, at the position `isR` (the right side, with the counters `0`, `3`, or the
left side, with `1`, `2`) of the node `i`: those of the inclusion of the side, the seams `1, …, n - 1` in their order,
and the adjoint of the inclusion of the side; none for an identity side. -/
def rotChainKeys (i : ℕ) (isR : Bool) (nports n : ℕ) (jA jI : Bool → ℕ → ℕ) : Option (RotSide P) → List PlusVarKey
  | none => []
  | some sp => rotSideInclKeys leg i (if isR then 0 else 1) isR nports (some sp) ++
      ((List.range n).filter (· ≠ 0)).flatMap (fun m => seamKeys i isR m (jA isR m) (jI isR m)) ++
      rotSideAdjKeys leg i (if isR then 3 else 2) (some sp)

/-- **The keys of the regrouped disc** of the map of a rotated form, from the keys `dk` of the disc of its map: the chain
of the left side, the chain of the right side, the disc of the map. -/
def rotRegroupedKeys (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (jA jI : Bool → ℕ → ℕ)
    (i tR tL j k : ℕ) (dk : List PlusVarKey) : List PlusVarKey :=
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
                rotChainKeys leg i false (Cat.ports ws cJ.1).length (rotPorts Cat ws cJ.1).length jA jI oL ++
                  rotChainKeys leg i true (Cat.ports ws cJ.1).length (rotPorts Cat ws cJ.1).length jA jI oR ++ dk
            | _, _ => []
          else []
      | _, _, _, _, _ => []
  | _, _, _ => []

/-! ## The data of the regrouped disc -/

/-- **Where the disc with the seams is defined, so is its regrouping**, with the same items, sides and seams, and the
keys of the regrouping are the chains of the two sides and the keys of the disc of the map. -/
theorem rotMapRegrouped_data {K : RecordKit} {legs : ℕ → Option (List Item × List Item)} {jA jI : Bool → ℕ → ℕ}
    {dJ : Disc Letter (Piece P)} {i tR tL j k : ℕ} {Δ : Disc Letter (Piece P)} (dk : List PlusVarKey)
    (h : rotMapDisc' Cat ws leg cands K legs (some dJ) i tR tL j k = some Δ) :
    ∃ lR lL lJ cJ cR cL cLt cRt oR oL ss, legs tR = some lR ∧ legs tL = some lL ∧
      legs j = some lJ ∧ splitItems ws k lJ.2 = some cJ ∧
      splitItems ws ((itemsWord ws lR.1).length - k) lR.1 = some cR ∧
      splitItems ws ((itemsWord ws lL.1).length - k) lL.1 = some cL ∧ splitItems ws k lL.2 = some cLt ∧
      splitItems ws k lR.2 = some cRt ∧ cJ.1.all (itemIsNode ws) = true ∧
      SideSpec Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
        (itemsWord ws cRt.2) oR ∧
      SideSpec Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
        (itemsWord ws cLt.2) oL ∧
      seamsOf Cat ws leg cands i oR oL (rotPorts Cat ws cJ.1) 1 ((rotPorts Cat ws cJ.1).length - 1) = some ss ∧
      Δ = rotDisc' Cat ws oR oL ss cJ.1 cJ.2 dJ ∧
      rotMapRegrouped Cat ws leg cands K legs (some dJ) i tR tL j k =
        some (rotRegroupedE Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) cJ cR cL cLt
          (flatten Cat ws (dJ.term (plusKinds Cat ws)))) ∧
      rotRegroupedKeys Cat ws leg K legs jA jI i tR tL j k dk =
        rotChainKeys leg i false (Cat.ports ws cJ.1).length (rotPorts Cat ws cJ.1).length jA jI oL ++
          rotChainKeys leg i true (Cat.ports ws cJ.1).length (rotPorts Cat ws cJ.1).length jA jI oR ++ dk := by
  unfold rotMapDisc' at h
  split at h
  · rename_i dJ' lR lL lJ e1 e2 e3 e4
    cases e1
    split at h
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      split_ifs at h with hn
      split at h
      · rename_i oR oL g1 g2
        obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, ss, e2, e3, e4, f1, f2, f3, f4, f5, hn,
          rotSidePieces_spec Cat ws leg g1, rotSidePieces_spec Cat ws leg g2, hss, rfl, ?_, ?_⟩
        · simp only [rotMapRegrouped, e2, e3, e4, f1, f2, f3, f4, f5, if_pos hn, g1, g2, hss, Option.map_some]
        · simp only [rotRegroupedKeys, e2, e3, e4, f1, f2, f3, f4, f5, if_pos hn, g1, g2]
      · cases h
    · cases h
  · cases h

/-! ## The statements -/

variable {d : ℕ}

/-- **The regrouping** (Lemma 14.43, the disc of the map of a form): at every lift and every valuation of the keys in
absolute names, the summed term at the unit of the disc with the seams of `.rotMap tR tL j k`, keyed by `rotDiscKeysS`,
is that of its regrouping, keyed by `rotRegroupedKeys`, for every disc `dJ` of the map with keys `dk` (as many as
its variables): where the pieces denote values on strings of the datum with dimensions `dimE` (`PieceHyps`), the
crossings of the colour with a concatenation are the crossings with its parts, the colour wires are undualled, and the
values of the summed terms are read from those of the datum. -/
def RotRegroup (Dt : PTData P.R.signature d) (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (jA jI : Bool → ℕ → ℕ) (i tR tL j k : ℕ) : Prop :=
  ∀ (dimE : ℕ → ℕ), PieceHyps Cat ws dimE → CrossAppendLaw Cat dimE (OldWord Cat) → (∀ s, (Cat.colour s).2 = false) →
  (∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
    Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
      Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e') →
  ∀ (dJ : Disc Letter (Piece P)) (dk : List PlusVarKey) (Δ' : Disc Letter (Piece P)) (c : CExpr P.R.signature),
    (∀ E ps, CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (dJ.term (plusKinds Cat ws))) = some (E, ps) →
      dk.length = ps.length) →
    rotMapDisc' Cat ws leg cands K legs (some dJ) i tR tL j k = some Δ' →
    rotMapRegrouped Cat ws leg cands K legs (some dJ) i tR tL j k = some c →
    ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)),
      Dt.denC P.X (Cat.plusProgram ws) ρ (flatten Cat ws (Δ'.term (plusKinds Cat ws))) α
          (rotDiscKeysS Cat ws leg K legs jA jI i tR tL j k dk) =
        Dt.denC P.X (Cat.plusProgram ws) ρ c α (rotRegroupedKeys Cat ws leg K legs jA jI i tR tL j k dk)

/-- **A side of the expansion is the chain of its side in the disc** (Lemma 14.43 with Lemma 14.36): for a side at the
position `isR` of the node `i` that is a map `β` (`SideSpec` with the counters of the position, past the string
`Y^∨` of the ports `dualPorts (ports c₁)`), spelled `N^∨ → M^∨` (the wire of its source `(N, true)`, of its target
`(M, true)`), with the seams `ss` of the position (the inclusions and adjoints at the currents `M_m`, `m = 1, …, n - 1`,
from `seamsOf`), at every lift and every valuation giving the local tensors of the inclusions and the seams the list
`c₁` or nothing, the summed term at the unit of the transport past the ports with its two current legs bent and the
readers after the ports (keyed by `transFKeys`) is that of the chain of the side (keyed by `rotChainKeys`). -/
def RotSideChain (Dt : PTData P.R.signature d) (K : RecordKit) (jA jI : Bool → ℕ → ℕ) (listOne : Fin d) : Prop :=
  ∀ (i : ℕ) (isR : Bool) (c₁ : List Item) (uS uT : Word) (sp : RotSide P) (ss : List (Option (RotSide P)))
    (N M : ℕ) (oO : Option (RotSide P)) (sp' : List (Option (RotSide P) × Option (RotSide P))),
    c₁.all (itemIsNode ws) = true →
    SideSpec Cat ws leg K i (if isR then 0 else 1) (if isR then 3 else 2)
      (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) uS uT (some sp) →
    sp.incl.src = [(N, true)] →
    sp.adj.tgt = [(M, true)] →
    seamsOf Cat ws leg cands i (if isR then some sp else oO) (if isR then oO else some sp) (rotPorts Cat ws c₁) 1
        ((rotPorts Cat ws c₁).length - 1) = some sp' →
    ss = sp'.map (if isR then Prod.fst else Prod.snd) →
    ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)),
      (∀ i' j', α (.rot i' j' none) = none ∨ α (.rot i' j' none) = some listOne) →
      Dt.denC P.X (Cat.plusProgram ws) ρ
          (bendE Cat ws (dualPorts (Cat.ports ws c₁)) N M (Cat.transF ws (dualPorts (Cat.ports ws c₁)) M)) α
          (transFKeys i isR 0 (dualPorts (Cat.ports ws c₁)).length) =
        Dt.denC P.X (Cat.plusProgram ws) ρ (rotChainE Cat ws sp.side sp.incl ss sp.adj (rotPorts Cat ws c₁)) α
          (rotChainKeys leg i isR (Cat.ports ws c₁).length (rotPorts Cat ws c₁).length jA jI (some sp))

end SymPlGH.Paper.Section14Composite
