module

public import SymPlGH.Paper.Section14PlusDiscFamilyDetached

/-!
# The disc of the map of a rotated form written with the nodes of the program (Lemma 14.36)

The disc of the map of a rotated form (`rotMapDisc`, Section 14.10) written symbolically: the inclusions of the wires
of its sides and their adjoints keep their compressed expressions and are written with the leaves of their letters;
the wraps are by the ports of the string `Y^∨` of the dual of the first items of the target of the map of the form;
the pairing pairs `Y^∨` with `Y`, all written as ports.

* `SRotSide`, `sRotSideOf`: a side of a rotation, symbolically;
* `sRotWraps`, `sInclR`, `sInclL`, `sAdjL`, `sAdjR`, `sRotDisc`: the parts of the disc;
* `sRotMapDisc`, `sRotMapParts`: **the disc of the map of a rotated form and the parts of the node**;
* `sRotMapParts_rel`: **the symbolic parts spell the parts of the node**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

section Defs

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A side of a rotation that is a map `β`, symbolically**: the side of its wire, the inclusion of the wire and the
adjoint of the inclusion of the wire of its target. -/
structure SRotSide (P : PlusData) where
  side : Bool
  incl : SPiece P
  adj : SPiece P

/-- A part whose strings are strings of letters of the datum, written with the leaves of its letters, its expression
kept. -/
def sPieceOf (p : Piece P) : SPiece P := ⟨p.kind, some p.expr, sLets Cat ws p.src, sLets Cat ws p.tgt⟩

/-- A side of a rotation, symbolically. -/
def sRotSideOf (sp : RotSide P) : SRotSide P := ⟨sp.side, sPieceOf Cat ws sp.incl, sPieceOf Cat ws sp.adj⟩

/-- The colour wires of a side, symbolically: none for an identity. -/
def sRotSideColours : Option (SRotSide P) → List SItem
  | none => []
  | some sp => sLets Cat ws (colourPair Cat sp.side)

/-- The wire at which a side is applied, symbolically. -/
def sSideSrc : Option (SRotSide P) → List SItem
  | none => []
  | some sp => sp.incl.src

/-- The wire of the target of a side, symbolically. -/
def sSideTgt : Option (SRotSide P) → List SItem
  | none => []
  | some sp => sp.adj.tgt

/-- The crossings of the colour wires of one side with the port `q`, symbolically. -/
def sSideChi (q : ℕ × Bool) : Option (SRotSide P) → STerm P
  | none => .ident [q]
  | some sp => .comp (.tensor (.ident (sLets Cat ws [Cat.colourLetter sp.side true]))
        (.atom (sCrossPiece Cat ws sp.side [q])))
      (.tensor (.atom (sCrossDualPiece Cat ws sp.side [q])) (.ident (sLets Cat ws [Cat.colourLetter sp.side false])))

/-- The crossings of a wrap by the port `q`, symbolically. -/
def sRotChi (oR oL : Option (SRotSide P)) (q : ℕ × Bool) : STerm P :=
  .comp (.tensor (.ident (sRotSideColours Cat ws oR)) (sSideChi Cat ws q oL))
    (.tensor (sSideChi Cat ws q oR) (.ident (sRotSideColours Cat ws oL)))

/-- The wraps by a list of ports, symbolically, the first port outermost. -/
def sRotWraps (oR oL : Option (SRotSide P)) (D : List (ℕ × Bool)) (Δ : SDisc P) : SDisc P :=
  D.foldr (fun q Δ => .wrap (sRotSideColours Cat ws oR ++ sRotSideColours Cat ws oL) [q] (sRotChi Cat ws oR oL q) Δ) Δ

/-- The inclusion of the wire of the right side, symbolically. -/
def sInclR (oR oL : Option (SRotSide P)) (Δ : SDisc P) : SDisc P :=
  match oR with
  | none => Δ
  | some sp => .local (sp.incl.src ++ sSideSrc oL) (some (.tensor (.atom sp.incl) (.ident (sSideSrc oL)))) (.disc Δ .nil)

/-- The inclusion of the wire of the left side, symbolically. -/
def sInclL (oR oL : Option (SRotSide P)) (Δ : SDisc P) : SDisc P :=
  match oL with
  | none => Δ
  | some sp => .local (sRotSideColours Cat ws oR ++ sp.incl.src)
      (some (.tensor (.ident (sRotSideColours Cat ws oR)) (.atom sp.incl))) (.disc Δ .nil)

/-- The adjoint of the inclusion of the wire of the target of the left side, symbolically. -/
def sAdjL (oR oL : Option (SRotSide P)) (Δ : SDisc P) : SDisc P :=
  match oL with
  | none => Δ
  | some sp => .local (sRotSideColours Cat ws oR ++ sLets Cat ws (colourPair Cat sp.side))
      (some (.tensor (.ident (sRotSideColours Cat ws oR)) (.atom sp.adj))) (.disc Δ .nil)

/-- The adjoint of the inclusion of the wire of the target of the right side, symbolically. -/
def sAdjR (oR oL : Option (SRotSide P)) (Δ : SDisc P) : SDisc P :=
  match oR with
  | none => Δ
  | some sp => .local (sLets Cat ws (colourPair Cat sp.side) ++ sSideTgt oL)
      (some (.tensor (.atom sp.adj) (.ident (sSideTgt oL)))) (.disc Δ .nil)

/-- The pairing of `Y^∨` with `Y` for the string `Y` of the ports of the items `c₁`, symbolically; its expression,
written letter by letter, is not kept. -/
def sRotPairPiece (c₁ : List Item) : SPiece P :=
  ⟨.pairing, none, dualPorts (Cat.ports ws c₁) ++ Cat.ports ws c₁, []⟩

/-- **The disc of the map of a rotated form**, symbolically. -/
def sRotDisc (oR oL : Option (SRotSide P)) (c₁ c₂ : List Item) (dJ : SDisc P) : SDisc P :=
  .pairing (sInclR oR oL (sInclL Cat ws oR oL (sRotWraps Cat ws oR oL (rotPorts Cat ws c₁)
      (sAdjL Cat ws oR oL (sAdjR Cat ws oR oL dJ)))))
    [] (dualPorts (Cat.ports ws c₁)) (Cat.ports ws c₂ ++ Cat.ports ws c₁) (sRotPairPiece Cat ws c₁)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The disc of the map of a rotated form** `.rotMap tR tL j k`, symbolically, from the symbolic disc of the map `j`
of the form. -/
def sRotMapDisc (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (dJ : Option (SDisc P))
    (i tR tL j k : ℕ) : Option (SDisc P) :=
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
            | some oR, some oL => some (sRotDisc Cat ws (oR.map (sRotSideOf Cat ws)) (oL.map (sRotSideOf Cat ws))
                cJ.1 cJ.2 dJ)
            | _, _ => none
          else none
      | _, _, _, _, _ => none
  | _, _, _, _ => none

end Defs

section Parts

variable {P : PlusData}

/-- **The symbolic parts of the map of a rotated form** (the node `.rotMap tR tL j k`): the disc of the map. The
arguments are those of the symbolic step. -/
def sRotMapParts (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item)) (_G : List ℕ)
    (senv : ℕ → SNodeParts P) (i : ℕ) (tR tL j k : ℕ) : SNodeParts P :=
  match sRotMapDisc Cat ws leg K legs (senv j).disc i tR tL j k with
  | some Δ => ⟨some Δ, some (.disc Δ .nil), none⟩
  | none => sNone

end Parts

/-! ## The symbolic disc spells the disc -/

section Rel

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **A symbolic side spells a side**: the same side, the two parts spelled with their expressions. -/
def SRotSideRel (Cat : PlusCatalogue P) (ws : WordProgram) : Option (SRotSide P) → Option (RotSide P) → Prop :=
  SOptRel fun s sp => s.side = sp.side ∧ LocalRep Cat ws s.incl sp.incl ∧ LocalRep Cat ws s.adj sp.adj

theorem rotColourPair_listed (s : Bool) : ∀ a ∈ colourPair Cat s, a ∈ Cat.letters := by
  intro a ha
  simp only [colourPair, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact Cat.colourLetter_mem _ _

theorem sPieceOf_rep {p : Piece P} (hk : p.kind = .local) (hs : ∀ a ∈ p.src, a ∈ Cat.letters)
    (ht : ∀ a ∈ p.tgt, a ∈ Cat.letters) : LocalRep Cat ws (sPieceOf Cat ws p) p :=
  ⟨⟨rfl, spellW_sLets Cat ws _ hs, spellW_sLets Cat ws _ ht, fun e he => by cases he; rfl,
      fun h => by cases h⟩, fun _ => rfl,
    fun h => (h hk).elim⟩

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem sideRel_of_spec {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : SideSpec Cat ws leg K i ji ja Yf uS uT o) : SRotSideRel Cat ws (o.map (sRotSideOf Cat ws)) o := by
  cases o with
  | none => trivial
  | some sp =>
      obtain ⟨a, b, N, x, y, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
      exact ⟨rfl, sPieceOf_rep rfl (fun c hc => Cat.wl_listed a c hc) (rotColourPair_listed _),
        sPieceOf_rep rfl (rotColourPair_listed _) (fun c hc => Cat.wl_listed b c hc)⟩

theorem spellW_sRotSideColours {so : Option (SRotSide P)} {o : Option (RotSide P)} (h : SRotSideRel Cat ws so o) :
    spellW Cat ws (sRotSideColours Cat ws so) = rotSideColours Cat o := by
  cases so <;> cases o
  · rfl
  · exact h.elim
  · exact h.elim
  · rename_i s sp
    simp only [sRotSideColours, rotSideColours, h.1]
    exact spellW_sLets Cat ws _ (rotColourPair_listed _)

theorem spellW_sSideSrc {so : Option (SRotSide P)} {o : Option (RotSide P)} (h : SRotSideRel Cat ws so o) :
    spellW Cat ws (sSideSrc so) = sideSrc o := by
  cases so <;> cases o
  · rfl
  · exact h.elim
  · exact h.elim
  · exact h.2.1.1.2.1

theorem spellW_sSideTgt {so : Option (SRotSide P)} {o : Option (RotSide P)} (h : SRotSideRel Cat ws so o) :
    spellW Cat ws (sSideTgt so) = sideTgt o := by
  cases so <;> cases o
  · rfl
  · exact h.elim
  · exact h.elim
  · exact h.2.2.1.2.2.1

theorem sSideChi_rel (q : ℕ × Bool) {so : Option (SRotSide P)} {o : Option (RotSide P)} (h : SRotSideRel Cat ws so o) :
    TermRel (spellW Cat ws) (PieceRep Cat ws) (sSideChi Cat ws q so) (sideChi Cat ws q o) := by
  cases so <;> cases o
  · exact (rfl : spellW Cat ws [q] = Cat.pws ws [q])
  · exact h.elim
  · exact h.elim
  · rename_i s sp
    simp only [sSideChi, sideChi, h.1]
    exact ⟨⟨spellW_colour1 _ _, sCrossPiece_rep _ _⟩, ⟨sCrossDualPiece_rep _ _, spellW_colour1 _ _⟩⟩

theorem sRotChi_rel (q : ℕ × Bool) {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) :
    TermRel (spellW Cat ws) (PieceRep Cat ws) (sRotChi Cat ws sR sL q) (rotChi Cat ws oR oL q) :=
  ⟨⟨spellW_sRotSideColours hR, sSideChi_rel q hL⟩, ⟨sSideChi_rel q hR, spellW_sRotSideColours hL⟩⟩

theorem sRotWraps_rel {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) :
    ∀ (D : List (ℕ × Bool)) {Δs : SDisc P} {Δ : Disc Letter (Piece P)}, DRel Cat ws Δs Δ →
      DRel Cat ws (sRotWraps Cat ws sR sL D Δs) (rotWraps Cat ws oR oL D Δ)
  | [], _, _, h => h
  | q :: D, _, _, h => by
      rw [sRotWraps, rotWraps, List.foldr_cons, List.foldr_cons, ← sRotWraps, ← rotWraps]
      exact ⟨by rw [sSpellW_append, spellW_sRotSideColours hR, spellW_sRotSideColours hL],
        (rfl : spellW Cat ws [q] = Cat.pws ws [q]), sRotChi_rel q hR hL, sRotWraps_rel hR hL D h⟩

theorem sInclR_rel {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) {Δs : SDisc P} {Δ : Disc Letter (Piece P)}
    (h : DRel Cat ws Δs Δ) : DRel Cat ws (sInclR sR sL Δs) (inclR oR oL Δ) := by
  cases sR <;> cases oR
  · exact h
  · exact hR.elim
  · exact hR.elim
  · exact ⟨by rw [sSpellW_append, spellW_sSideSrc hL]; rw [hR.2.1.1.2.1],
      ⟨hR.2.1, spellW_sSideSrc hL⟩, h, trivial⟩

theorem sInclL_rel {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) {Δs : SDisc P} {Δ : Disc Letter (Piece P)}
    (h : DRel Cat ws Δs Δ) : DRel Cat ws (sInclL Cat ws sR sL Δs) (inclL Cat oR oL Δ) := by
  cases sL <;> cases oL
  · exact h
  · exact hL.elim
  · exact hL.elim
  · exact ⟨by rw [sSpellW_append, spellW_sRotSideColours hR, hL.2.1.1.2.1],
      ⟨spellW_sRotSideColours hR, hL.2.1⟩, h, trivial⟩

theorem sAdjL_rel {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) {Δs : SDisc P} {Δ : Disc Letter (Piece P)}
    (h : DRel Cat ws Δs Δ) : DRel Cat ws (sAdjL Cat ws sR sL Δs) (adjL Cat oR oL Δ) := by
  cases sL <;> cases oL
  · exact h
  · exact hL.elim
  · exact hL.elim
  · rename_i s sp
    exact ⟨by rw [sSpellW_append, spellW_sRotSideColours hR, hL.1, spellW_sLets Cat ws _ (rotColourPair_listed _)],
      ⟨spellW_sRotSideColours hR, hL.2.2⟩, h, trivial⟩

theorem sAdjR_rel {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) {Δs : SDisc P} {Δ : Disc Letter (Piece P)}
    (h : DRel Cat ws Δs Δ) : DRel Cat ws (sAdjR Cat ws sR sL Δs) (adjR Cat oR oL Δ) := by
  cases sR <;> cases oR
  · exact h
  · exact hR.elim
  · exact hR.elim
  · rename_i s sp
    exact ⟨by rw [sSpellW_append, spellW_sSideTgt hL, hR.1, spellW_sLets Cat ws _ (rotColourPair_listed _)],
      ⟨hR.2.2, spellW_sSideTgt hL⟩, h, trivial⟩

theorem sRotDisc_rel {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) (c₁ c₂ : List Item) {Δs : SDisc P}
    {Δ : Disc Letter (Piece P)} (h : DRel Cat ws Δs Δ) :
    DRel Cat ws (sRotDisc Cat ws sR sL c₁ c₂ Δs) (rotDisc Cat ws oR oL c₁ c₂ Δ) :=
  ⟨sInclR_rel hR hL (sInclL_rel hR hL (sRotWraps_rel hR hL _ (sAdjL_rel hR hL (sAdjR_rel hR hL h)))),
    rfl, pws_dualPorts (Cat := Cat) (ws := ws) _, by rw [sSpellW_append]; rfl,
    ⟨rfl, by
      show spellW Cat ws (sPorts (dualPorts (Cat.ports ws c₁)) ++ sPorts (Cat.ports ws c₁)) = _
      rw [sSpellW_append, spellW_sPorts, spellW_sPorts, pws_dualPorts], rfl, (fun e he => by cases he),
      fun _ => .rotate (Cat.ports ws c₁)⟩⟩

theorem sRotMapDisc_rel (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) {sdJ : Option (SDisc P)}
    {dJ : Option (Disc Letter (Piece P))} (hJ : SOptRel (DRel Cat ws) sdJ dJ) (i tR tL j k : ℕ) :
    SOptRel (DRel Cat ws) (sRotMapDisc Cat ws leg K legs sdJ i tR tL j k) (rotMapDisc Cat ws leg K legs dJ i tR tL j k) := by
  cases sdJ <;> cases dJ
  · simp only [sRotMapDisc, rotMapDisc]; trivial
  · exact hJ.elim
  · exact hJ.elim
  rename_i sd d
  unfold sRotMapDisc rotMapDisc
  rcases legs tR with _ | lR
  · trivial
  rcases legs tL with _ | lL
  · trivial
  rcases legs j with _ | lJ
  · trivial
  simp only []
  rcases splitItems ws k lJ.2 with _ | cJ <;>
    rcases splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with _ | cR <;>
    rcases splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with _ | cL <;>
    rcases splitItems ws k lL.2 with _ | cLt <;> rcases splitItems ws k lR.2 with _ | cRt <;>
    try trivial
  simp only []
  split_ifs
  · rcases hR : rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
        (itemsWord ws cR.1) (itemsWord ws cRt.2) with _ | oR <;>
      rcases hL : rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
        (itemsWord ws cL.1) (itemsWord ws cLt.2) with _ | oL <;> try trivial
    exact sRotDisc_rel (sideRel_of_spec leg (rotSidePieces_spec Cat ws leg hR))
      (sideRel_of_spec leg (rotSidePieces_spec Cat ws leg hL)) _ _ hJ
  · trivial

/-- **The symbolic parts of the map of a rotated form spell the parts of the node**, where the symbolic parts of the
earlier nodes spell theirs. -/
theorem sRotMapParts_rel (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (senv : ℕ → SNodeParts P) (env : ℕ → NodeParts P) (henv : ∀ j, NPRel Cat ws (senv j) (env j))
    (i tR tL j k : ℕ) :
    NPRel Cat ws (sRotMapParts Cat K ws leg legs G senv i tR tL j k)
      (nodeParts Cat ws leg K legs G env i (.rotMap tR tL j k)) := by
  unfold sRotMapParts
  simp only [nodeParts]
  have h := sRotMapDisc_rel (Cat := Cat) (ws := ws) leg K legs (henv j).1 i tR tL j k
  revert h
  cases sRotMapDisc Cat ws leg K legs (senv j).disc i tR tL j k <;>
    cases rotMapDisc Cat ws leg K legs (env j).disc i tR tL j k <;> intro h
  · exact ⟨trivial, trivial, trivial⟩
  · exact h.elim
  · exact h.elim
  · exact ⟨h, ⟨h, trivial⟩, trivial⟩

end Rel

end SymPlGH.Paper.Section14Record
