module

public import SymPlGH.Paper.Section14CompositeDetachedDisc
public import SymPlGH.Paper.Section14RecordPlusValueItems

@[expose] public section

attribute [local simp] Function.swap

/-!
# The disc of the map of a rotated form (Section 14.10, Lemma 14.43, 'The map of a form')

In the form of a rotation each of the at most two displacement wires of the port of the map `φ` of the form is closed by
the inclusion into the matrices `[A^∨, A]` of the colour wire of its side (C1), the first wire first, which leaves the
colour wires in the port; the factors of `Y^∨` are wrapped round them (C2), each wrap crossing these colour wires as the
two maps `β` of the sides prescribe, the left side first; two adjoints of inclusions (C1) restore the two displacement
wires at which `φ` is applied, the second wire first; and the pairing (C3) of `Y^∨` with the first part of the front
completes it.

* a side of the rotation is read from the items of its source and target: none for the identity of the string of a node,
  the inclusion of its wire and the adjoint of the inclusion of the wire of its target for the map `β` of the string past
  a wire spelled as a dual bank current (`rotSidePieces`);
* the wraps by the ports of `Y^∨`, the first outermost (`rotWraps`), with the crossings `rotChi` of the colour wires;
* the disc of the node (`rotDisc`, `rotMapDisc`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The colour wires `A^∨ A` of the side `s`. -/
def colourPair (s : Bool) : Word := [Cat.colourLetter s true, Cat.colourLetter s false]

/-- **The parts of a side of a rotation that is a map `β`**: the side `s` of its wire, the inclusion of the wire into
`A^∨ A`, and the adjoint of the inclusion of the wire of its target. -/
structure RotSide (P : PlusData) where
  side : Bool
  incl : Piece P
  adj : Piece P

/-- The colour wires of a side: none for an identity. -/
def rotSideColours : Option (RotSide P) → Word
  | none => []
  | some sp => colourPair Cat sp.side

/-- The wire at which a side is applied: none for an identity. -/
def sideSrc : Option (RotSide P) → Word
  | none => []
  | some sp => sp.incl.src

/-- The wire of the target of a side: none for an identity. -/
def sideTgt : Option (RotSide P) → Word
  | none => []
  | some sp => sp.adj.tgt

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

open Classical in
/-- **A side of a rotation, from the strings it adds to the source and to the target** (the words of the items, so that
an empty node of the program adds nothing), with `Yf` the letters of the string that it passes: nothing for the
identity of the string of a node; one wire `a = K.wire w` of the source spelled as a dual bank current `(N, true)` and
one wire `b = K.wire w'` of the target spelled as `(M, true)`, with `M` the current carried back across `Yf^∨` a bank
current whose transport past `Yf` is `N`, for the map `β`; the local tensors are counted `ji` and `ja` at the node
`i`. -/
noncomputable def rotSidePieces (K : RecordKit) (i ji ja : ℕ) (Yf : Word) (uS uT : Word) : Option (Option (RotSide P)) :=
  match uS, uT with
  | [], [] => some none
  | [a], [b] =>
      match Cat.wl a with
      | [(N, true)] =>
          if (∃ w, a = K.wire w) ∧ (∃ w, b = K.wire w) ∧ Cat.bank (Cat.trW (WordNode.dualWord Yf) N) ∧
              Cat.trW Yf (Cat.trW (WordNode.dualWord Yf) N) = N ∧
              Cat.wl b = [(Cat.trW (WordNode.dualWord Yf) N, true)] then
            (Cat.occAt ws leg i ji (Cat.inclusion (Cat.side a) a) (Cat.wl a) (colourPair Cat (Cat.side a))).bind fun x =>
              (Cat.occAt ws leg i ja (Cat.inclusionAdj (Cat.side a) b) (colourPair Cat (Cat.side a)) (Cat.wl b)).map
                fun y => some ⟨Cat.side a, ⟨.local, x, Cat.wl a, colourPair Cat (Cat.side a)⟩,
                  ⟨.local, y, colourPair Cat (Cat.side a), Cat.wl b⟩⟩
          else none
      | _ => none
  | _, _ => none

/-- The crossings of the colour wires of one side with the port `q`: the colour, then the dual colour, passing it from
the left; the identity for an identity side. -/
def sideChi (q : ℕ × Bool) : Option (RotSide P) → Term Letter (Piece P)
  | none => .ident (Cat.pws ws [q])
  | some sp => .comp (.tensor (.ident [Cat.colourLetter sp.side true]) (.atom (crossPiece Cat ws sp.side [q])))
      (.tensor (.atom (crossDualPiece Cat ws sp.side [q])) (.ident [Cat.colourLetter sp.side false]))

/-- **The crossings of a wrap** by the port `q`: the colour wires of the left side pass it, then those of the right
side. -/
def rotChi (oR oL : Option (RotSide P)) (q : ℕ × Bool) : Term Letter (Piece P) :=
  .comp (.tensor (.ident (rotSideColours Cat oR)) (sideChi Cat ws q oL))
    (.tensor (sideChi Cat ws q oR) (.ident (rotSideColours Cat oL)))

/-- **The wraps by a list of ports** round a disc whose port is the colour wires of the two sides, the first port
outermost. -/
def rotWraps (oR oL : Option (RotSide P)) (D : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  D.foldr (fun q Δ => .wrap (rotSideColours Cat oR ++ rotSideColours Cat oL) (Cat.pws ws [q]) (rotChi Cat ws oR oL q) Δ) Δ

/-- **The ports wrapped in a rotation**: those of the dual of the items `c₁`, or the one port of the empty string where
there are none. -/
def rotPorts (c₁ : List Item) : List (ℕ × Bool) :=
  match dualPorts (Cat.ports ws c₁) with
  | [] => [(Cat.emptyAddr ws, false)]
  | D => D

/-- The inclusion of the wire of the right side (C1), the wire of the left side beside it. -/
def inclR (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  match oR with
  | none => Δ
  | some sp => .local (sp.incl.src ++ sideSrc oL) (some (.tensor (.atom sp.incl) (.ident (sideSrc oL)))) (.disc Δ .nil)

/-- The inclusion of the wire of the left side (C1), the colour wires of the right side before it. -/
def inclL (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  match oL with
  | none => Δ
  | some sp => .local (rotSideColours Cat oR ++ sp.incl.src) (some (.tensor (.ident (rotSideColours Cat oR)) (.atom sp.incl)))
      (.disc Δ .nil)

/-- The adjoint of the inclusion of the wire of the target of the left side (C1), the colour wires of the right side
before it. -/
def adjL (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  match oL with
  | none => Δ
  | some sp => .local (rotSideColours Cat oR ++ colourPair Cat sp.side)
      (some (.tensor (.ident (rotSideColours Cat oR)) (.atom sp.adj))) (.disc Δ .nil)

/-- The adjoint of the inclusion of the wire of the target of the right side (C1), the wire of the target of the left
side beside it. -/
def adjR (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  match oR with
  | none => Δ
  | some sp => .local (colourPair Cat sp.side ++ sideTgt oL) (some (.tensor (.atom sp.adj) (.ident (sideTgt oL))))
      (.disc Δ .nil)

/-- **The disc of the map of a rotated form**: the inclusions, the wraps by the ports (`rotPorts`) of the string `Y^∨`
of the dual of the first items `c₁` of the target of the map `φ`, the adjoints of the inclusions, the disc of `φ`, and
the pairing of `Y^∨` with `Y`. -/
def rotDisc (oR oL : Option (RotSide P)) (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  .pairing (inclR oR oL (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ)))))
    [] (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) (Cat.pws ws (Cat.ports ws c₂) ++ Cat.pws ws (Cat.ports ws c₁))
    ⟨.pairing, Cat.capPorts ws (leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁))),
      WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) ++ Cat.pws ws (Cat.ports ws c₁), []⟩

open Classical in
/-- **The disc of the map of a rotated form** `.rotMap tR tL j k`, from the disc `dJ` of the map `j` of the form and the
items of the nodes: `rotDisc`, where the disc of `j` is defined, the first `k` letters of its target are those of nodes
of the program, and the two sides are identities or maps `β` past wires spelled as dual bank currents. -/
noncomputable def rotMapDisc (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (dJ : Option (Disc Letter (Piece P)))
    (i tR tL j k : ℕ) : Option (Disc Letter (Piece P)) :=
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
            | some oR, some oL => some (rotDisc Cat ws oR oL cJ.1 cJ.2 dJ)
            | _, _ => none
          else none
      | _, _, _, _, _ => none
  | _, _, _, _ => none

/-- **A side read from its strings is right**: an identity adds no wire; a map `β` is applied at a wire `a = K.wire w`
spelled as a dual bank current `(N, true)` and has a wire `b = K.wire w'` spelled `(M, true)` as its target, with `M`
the current carried back across `Yf^∨`, a bank current whose transport past `Yf` is `N`; its inclusion and the adjoint
are the local tensors of the catalogue at the counters `ji`, `ja` of the node `i`. -/
def SideSpec (K : RecordKit) (i ji ja : ℕ) (Yf uS uT : Word) : Option (RotSide P) → Prop
  | none => uS = [] ∧ uT = []
  | some sp => ∃ a b N x y, uS = [a] ∧ uT = [b] ∧ (∃ w, a = K.wire w) ∧ (∃ w, b = K.wire w) ∧
      Cat.wl a = [(N, true)] ∧ Cat.bank (Cat.trW (WordNode.dualWord Yf) N) ∧
      Cat.trW Yf (Cat.trW (WordNode.dualWord Yf) N) = N ∧ Cat.wl b = [(Cat.trW (WordNode.dualWord Yf) N, true)] ∧
      Cat.occAt ws leg i ji (Cat.inclusion (Cat.side a) a) (Cat.wl a) (colourPair Cat (Cat.side a)) = some x ∧
      Cat.occAt ws leg i ja (Cat.inclusionAdj (Cat.side a) b) (colourPair Cat (Cat.side a)) (Cat.wl b) = some y ∧
      sp = ⟨Cat.side a, ⟨.local, x, Cat.wl a, colourPair Cat (Cat.side a)⟩,
        ⟨.local, y, colourPair Cat (Cat.side a), Cat.wl b⟩⟩

theorem rotSidePieces_spec {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : rotSidePieces Cat ws leg K i ji ja Yf uS uT = some o) : SideSpec Cat ws leg K i ji ja Yf uS uT o := by
  unfold rotSidePieces at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · rename_i a b
    split at h
    · rename_i N hN
      split_ifs at h with hg
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨a, b, N, x, y, rfl, rfl, hg.1, hg.2.1, hN, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, hx, hy, rfl⟩
    · cases h
  · cases h

/-- **Where the disc of a rotated form is defined**, its parts. -/
theorem rotMapDisc_eq_some {K : RecordKit} {legs : ℕ → Option (List Item × List Item)}
    {dJ : Option (Disc Letter (Piece P))} {i tR tL j k : ℕ} {Δ : Disc Letter (Piece P)}
    (h : rotMapDisc Cat ws leg K legs dJ i tR tL j k = some Δ) :
    ∃ dJ' lR lL lJ cJ cR cL cLt cRt oR oL, dJ = some dJ' ∧ legs tR = some lR ∧ legs tL = some lL ∧
      legs j = some lJ ∧ splitItems ws k lJ.2 = some cJ ∧
      splitItems ws ((itemsWord ws lR.1).length - k) lR.1 = some cR ∧
      splitItems ws ((itemsWord ws lL.1).length - k) lL.1 = some cL ∧ splitItems ws k lL.2 = some cLt ∧
      splitItems ws k lR.2 = some cRt ∧ cJ.1.all (itemIsNode ws) = true ∧
      SideSpec Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
        (itemsWord ws cRt.2) oR ∧
      SideSpec Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
        (itemsWord ws cLt.2) oL ∧
      Δ = rotDisc Cat ws oR oL cJ.1 cJ.2 dJ' := by
  unfold rotMapDisc at h
  split at h
  · rename_i dJ' lR lL lJ e2 e3 e4
    split at h
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      split_ifs at h with hn
      split at h
      · rename_i oR oL g1 g2
        cases h
        exact ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, rfl, e2, e3, e4, f1, f2, f3, f4, f5, hn,
          rotSidePieces_spec Cat ws leg g1, rotSidePieces_spec Cat ws leg g2, rfl⟩
      · cases h
    · cases h
  · cases h

end SymPlGH.Paper.Section14Composite
