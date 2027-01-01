module

public import SymPlGH.Paper.Section14PlusDiscFamilyStep

/-!
# The disc of a detached tree written with the nodes of the program (Lemma 14.36)

The disc of a map `φ_ψ` of a detached tree (`detachedDisc`, Section 14.10, 'Trees') written symbolically: its strings
are the leaves of the letters of the datum (the colour wires, the wires of the readouts and of the displacement wire),
and the blocks of the strings that cross the branch, which are nodes of the program (`refsCut`). Its local tensors keep
their compressed expressions. The port of each wrap by a block carries a mark, its provenance: the node, the counter of
the local tensors of the subtree, the number of wraps round it and the number of the block.

* `sLet`, `sLets`, `sPorts`: the leaf of a letter, the leaves of a string, a list of ports, as symbolic strings;
* `sCrossWraps`, `sEqDisc`, `sReadDisc0`, `sDetRead`, `sDetTree`, `sDetForest`: the parts of the disc of a tree;
* `sDetachedDisc`, `sDetachedParts`: **the disc of a detached tree and the parts of the node**;
* `sDetachedParts_rel`: **the symbolic parts spell the parts of the node**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

section Strings

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Symbolic strings of letters and of ports -/

/-- The leaf of a letter of the datum, as a letter of a symbolic string. -/
def sLet (a : Letter) : SItem := (Cat.leafAddr ws a, false)

/-- The leaves of the letters of a string. -/
def sLets (w : Word) : List SItem := w.map (sLet Cat ws)

/-- A list of ports as a symbolic string. -/
def sPorts (ps : List (ℕ × Bool)) : List SItem := ps

theorem sSpellW_append (u v : List SItem) : spellW Cat ws (u ++ v) = spellW Cat ws u ++ spellW Cat ws v := by
  simp [spellW, List.flatMap_append]

theorem sSpellW_cons (a : SItem) (v : List SItem) : spellW Cat ws (a :: v) = spellItem Cat ws a ++ spellW Cat ws v := by
  simp [spellW]

theorem spellItem_sLet (a : Letter) (ha : a ∈ Cat.letters) : spellItem Cat ws (sLet Cat ws a) = [a] := by
  simp [spellItem, sLet, portWordAt, Cat.word_leafAddr ws a ha]

theorem spellW_sLets : ∀ (w : Word), (∀ a ∈ w, a ∈ Cat.letters) → spellW Cat ws (sLets Cat ws w) = w
  | [], _ => rfl
  | a :: w, h => by
      have e : sLets Cat ws (a :: w) = sLet Cat ws a :: sLets Cat ws w := rfl
      rw [e, sSpellW_cons, spellW_sLets w (fun b hb => h b (List.mem_cons_of_mem _ hb)),
        spellItem_sLet Cat ws a (h a List.mem_cons_self)]
      rfl

theorem spellW_sPorts (ps : List (ℕ × Bool)) : spellW Cat ws (sPorts ps) = Cat.pws ws ps := rfl

theorem spellW_sLets_wl (m : Letter) : spellW Cat ws (sLets Cat ws (Cat.wl m)) = Cat.wl m :=
  spellW_sLets Cat ws _ (fun a ha => Cat.wl_listed m a ha)

end Strings

section Detached

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The parts of the disc of a tree -/

/-- The port of the disc of a subtree: the dual colour, the branch and the loop. -/
def sDetPort (s : Bool) : List SItem := sLets Cat ws (detPort Cat s)

/-- The colour passing a string from its left, symbolically. -/
def sCrossPiece (s : Bool) (ps : List (ℕ × Bool)) : SPiece P :=
  ⟨.crossing, some (crossPiece Cat ws s ps).expr, sLet Cat ws (Cat.colourLetter s false) :: sPorts ps,
    sPorts ps ++ [sLet Cat ws (Cat.colourLetter s false)]⟩

/-- The dual colour passing a string from its left, symbolically. -/
def sCrossDualPiece (s : Bool) (ps : List (ℕ × Bool)) : SPiece P :=
  ⟨.crossing, some (crossDualPiece Cat ws s ps).expr, sLet Cat ws (Cat.colourLetter s true) :: sPorts ps,
    sPorts ps ++ [sLet Cat ws (Cat.colourLetter s true)]⟩

/-- The crossings of a string with the port `A^∨ A A`, symbolically. -/
def sChiTerm (s : Bool) (ps : List (ℕ × Bool)) : STerm P :=
  .comp (.tensor (.ident (sLets Cat ws [Cat.colourLetter s true, Cat.colourLetter s false]))
      (.atom (sCrossPiece Cat ws s ps)))
    (.comp (.tensor (.ident (sLets Cat ws [Cat.colourLetter s true])) (.tensor (.atom (sCrossPiece Cat ws s ps))
        (.ident (sLets Cat ws [Cat.colourLetter s false]))))
      (.tensor (.atom (sCrossDualPiece Cat ws s ps))
        (.ident (sLets Cat ws [Cat.colourLetter s false, Cat.colourLetter s false]))))

/-- **A string crossing the branch**, symbolically: the wrap by the ports `ps`. -/
def sCrossWrap (s : Bool) (ps : List (ℕ × Bool)) (D : SDisc P) : SDisc P :=
  .wrap (sDetPort Cat ws s) (sPorts ps) (sChiTerm Cat ws s ps) D

/-- **The wraps by the blocks of a string**, symbolically, the first block outermost. -/
def sCrossWraps (s : Bool) (rs : List (ℕ × Bool)) (D : SDisc P) : SDisc P :=
  rs.foldr (fun r D => sCrossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] D) D

/-- The equality tensor with the cup of the colour between its two further legs, symbolically. -/
def sDupCupPiece (s : Bool) (dup : CExpr P.R.signature) : SPiece P :=
  ⟨.local, some (dupCupPiece Cat ws s dup).expr, sLets Cat ws (dupCupPiece Cat ws s dup).src,
    sLets Cat ws (dupCupPiece Cat ws s dup).tgt⟩

/-- An equality tensor of the tree, symbolically. -/
def sEqDisc (s : Bool) (dup : CExpr P.R.signature) (Dr Dt : SDisc P) : SDisc P :=
  .local (sDetPort Cat ws s) (some (.tensor (.ident (sLets Cat ws [Cat.colourLetter s true]))
      (.tensor (.atom (sDupCupPiece Cat ws s dup)) (.ident (sLets Cat ws [Cat.colourLetter s false])))))
    (.disc Dr (.disc Dt .nil))

/-- The readout with the loop passing its string, then the cap of the dual colour with the loop, symbolically. -/
def sReadCapPiece (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) : SPiece P :=
  ⟨.local, some (Section14Composite.readCapPiece Cat ws s k p e).expr, sDetPort Cat ws s,
    sLets Cat ws (Cat.wl (Cat.readoutWire s k))⟩

/-- A listed readout without absorbed crossings, symbolically. -/
def sReadDisc0 (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) : SDisc P :=
  .local (sDetPort Cat ws s) (some (.atom (sReadCapPiece Cat ws s k p e)))
    (.leg (sLets Cat ws (Cat.wl (Cat.readoutWire s k))) .nil)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A listed readout with `d` absorbed crossings**, symbolically. -/
def sDetRead (i : ℕ) (s : Bool) (k : ℕ) : ℕ → ℕ → ℕ → List ℕ → Option (SDisc P)
  | 0, p, j, _ => (Cat.occSelAt ws leg i j (Cat.readout s k) [Cat.colourLetter s false]
      (Cat.wl (Cat.readoutWire s k))).map fun e => sReadDisc0 Cat ws s k p e
  | d + 1, p, j, G => (readoutSplit ws p).bind fun xz =>
      (sDetRead i s k d xz.2 j (innerGaps (oflat Cat ws xz.1 true).length G)).map fun D =>
        sCrossWraps Cat ws s (refsCut Cat ws (xz.1 + 1) xz.1 true
          (wrapCuts (oflat Cat ws xz.1 true).length (oflat Cat ws xz.2 true).length G)) D

mutual
/-- **The disc of a subtree**, symbolically, with the counter of its local tensors. -/
def sDetTree (i : ℕ) (s : Bool) : RTree → ℕ → List ℕ → Option (SDisc P × ℕ)
  | .equality cs, j, G => sDetForest i s cs j G
  | .crossing _ p inv c, j, G =>
      (sDetTree i s c j (innerGaps (oflat Cat ws p (!inv)).length G)).map fun dc =>
        (sCrossWraps Cat ws s (refsCut Cat ws (p + 1) p (!inv)
          (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G)) dc.1, dc.2)
  | .readout _ k p d, j, G => (sDetRead Cat ws leg i s k d p j G).map fun D => (D, j + d + 1)
  | .corner _, _, _ => none

/-- The disc of the further subtrees at an equality tensor, symbolically. -/
def sDetForest (i : ℕ) (s : Bool) : RForest → ℕ → List ℕ → Option (SDisc P × ℕ)
  | .nil, _, _ => none
  | .cons t .nil, j, G => sDetTree i s t j G
  | .cons t rest, j, G =>
      (Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false]).bind fun dup =>
        (sDetTree i s t (j + 1) (innerGaps (dualItemsLen Cat ws rest.items) G)).bind fun tj =>
          (sDetForest i s rest tj.2 G).map fun rj => (sEqDisc Cat ws s dup rj.1 tj.1, rj.2)
end

/-- The last local tensor of a detached tree, symbolically, on the wire `m`. -/
def sTopPiece (s : Bool) (m : Letter) (incl one two : CExpr P.R.signature) : SPiece P :=
  ⟨.local, some (topPiece Cat ws s (Cat.wl m) incl one two).expr, sLets Cat ws (Cat.wl m), sLets Cat ws (detPort Cat s)⟩

/-- **The disc of a detached tree** on the wire `m`, symbolically. -/
def sDetachedDisc (i : ℕ) (m : Letter) (t : RTree) (G : List ℕ) : Option (SDisc P) :=
  let s := Cat.side m
  (Cat.occAt ws leg i 0 (Cat.inclusion s m) (Cat.wl m) [Cat.colourLetter s true, Cat.colourLetter s false]).bind
    fun incl => (Cat.occAt ws leg i 1 (Cat.eqOne s) [] [Cat.colourLetter s false]).bind fun one =>
      (sDetTree Cat ws leg i s t 2 G).bind fun dt =>
        (Cat.occAt ws leg i dt.2 (Cat.eqTwo s) [Cat.colourLetter s true, Cat.colourLetter s false] []).map fun two =>
          .local (sLets Cat ws (Cat.wl m)) (some (.atom (sTopPiece Cat ws s m incl one two))) (.disc dt.1 .nil)

end Detached

section Parts

variable {P : PlusData}

/-- **The symbolic parts of a map `φ_ψ` of a detached tree** (the node `.detached t w`): the disc of the tree. The
arguments are those of the symbolic step: the program, the legs of the local tensors, the items of the nodes, the gaps,
the symbolic parts of the earlier nodes and the address of the node. -/
def sDetachedParts (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (_legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (_senv : ℕ → SNodeParts P) (i : ℕ) (t : RTree) (w : ℕ) : SNodeParts P :=
  match (K.detached t ws w).src with
  | [m] =>
      match sDetachedDisc Cat ws leg i m t G with
      | some Δ => ⟨some Δ, some (.disc Δ .nil), none⟩
      | none => sNone
  | _ => sNone

end Parts

/-! ## The symbolic disc spells the disc -/

section Rel

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem detPort_listed (s : Bool) : ∀ a ∈ detPort Cat s, a ∈ Cat.letters := by
  intro a ha
  simp only [detPort, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> exact Cat.colourLetter_mem _ _

theorem spellW_sDetPort (s : Bool) : spellW Cat ws (sDetPort Cat ws s) = detPort Cat s :=
  spellW_sLets Cat ws _ (detPort_listed s)

theorem spellW_colour1 (s c : Bool) : spellW Cat ws (sLets Cat ws [Cat.colourLetter s c]) = [Cat.colourLetter s c] :=
  spellW_sLets Cat ws _ (by simp [Cat.colourLetter_mem])

theorem spellW_colour2 (s c s' c' : Bool) :
    spellW Cat ws (sLets Cat ws [Cat.colourLetter s c, Cat.colourLetter s' c']) =
      [Cat.colourLetter s c, Cat.colourLetter s' c'] :=
  spellW_sLets Cat ws _ (by simp [Cat.colourLetter_mem])

theorem sCrossPiece_rep (s : Bool) (ps : List (ℕ × Bool)) :
    PieceRep Cat ws (sCrossPiece Cat ws s ps) (crossPiece Cat ws s ps) := by
  refine ⟨rfl, ?_, ?_, fun _ he => (Option.some.inj he).symm, fun h => by cases h⟩
  · show spellW Cat ws (sLet Cat ws (Cat.colourLetter s false) :: sPorts ps) = _
    rw [sSpellW_cons, spellItem_sLet Cat ws _ (Cat.colourLetter_mem _ _), spellW_sPorts]; rfl
  · show spellW Cat ws (sPorts ps ++ [sLet Cat ws (Cat.colourLetter s false)]) = _
    rw [sSpellW_append, spellW_sPorts, sSpellW_cons, spellItem_sLet Cat ws _ (Cat.colourLetter_mem _ _)]; rfl

theorem sCrossDualPiece_rep (s : Bool) (ps : List (ℕ × Bool)) :
    PieceRep Cat ws (sCrossDualPiece Cat ws s ps) (crossDualPiece Cat ws s ps) := by
  refine ⟨rfl, ?_, ?_, fun _ he => (Option.some.inj he).symm, fun h => by cases h⟩
  · show spellW Cat ws (sLet Cat ws (Cat.colourLetter s true) :: sPorts ps) = _
    rw [sSpellW_cons, spellItem_sLet Cat ws _ (Cat.colourLetter_mem _ _), spellW_sPorts]; rfl
  · show spellW Cat ws (sPorts ps ++ [sLet Cat ws (Cat.colourLetter s true)]) = _
    rw [sSpellW_append, spellW_sPorts, sSpellW_cons, spellItem_sLet Cat ws _ (Cat.colourLetter_mem _ _)]; rfl

theorem sChiTerm_rel (s : Bool) (ps : List (ℕ × Bool)) :
    TermRel (spellW Cat ws) (PieceRep Cat ws) (sChiTerm Cat ws s ps) (chiTerm Cat ws s ps) :=
  ⟨⟨spellW_colour2 _ _ _ _, sCrossPiece_rep s ps⟩,
    ⟨⟨spellW_colour1 _ _, sCrossPiece_rep s ps, spellW_colour1 _ _⟩,
      ⟨sCrossDualPiece_rep s ps, spellW_colour2 _ _ _ _⟩⟩⟩

theorem sCrossWrap_rel (s : Bool) (ps : List (ℕ × Bool)) {D : SDisc P} {D' : Disc Letter (Piece P)}
    (h : DRel Cat ws D D') : DRel Cat ws (sCrossWrap Cat ws s ps D) (crossWrap Cat ws s ps D') :=
  ⟨spellW_sDetPort s, spellW_sPorts Cat ws ps, sChiTerm_rel s ps, h⟩

theorem sCrossWraps_rel (s : Bool) : ∀ (rs : List (ℕ × Bool)) {D : SDisc P} {D' : Disc Letter (Piece P)},
    DRel Cat ws D D' → DRel Cat ws (sCrossWraps Cat ws s rs D) (crossWraps Cat ws s rs D')
  | [], _, _, h => h
  | r :: rs, _, _, h => by
      rw [sCrossWraps, crossWraps, List.foldr_cons, List.foldr_cons, ← sCrossWraps, ← crossWraps]
      exact sCrossWrap_rel s _ (sCrossWraps_rel s rs h)

theorem sDupCupPiece_rep (s : Bool) (dup : CExpr P.R.signature) :
    LocalRep Cat ws (sDupCupPiece Cat ws s dup) (dupCupPiece Cat ws s dup) :=
  ⟨⟨rfl, spellW_sLets Cat ws _ (by simp [dupCupPiece, Cat.colourLetter_mem]),
    spellW_sLets Cat ws _ (by simp [dupCupPiece, Cat.colourLetter_mem]), fun e he => by cases he; rfl,
      fun h => by cases h⟩, fun _ => rfl, fun h => (h rfl).elim⟩

theorem sEqDisc_rel (s : Bool) (dup : CExpr P.R.signature) {Dr Dt : SDisc P} {Dr' Dt' : Disc Letter (Piece P)}
    (hr : DRel Cat ws Dr Dr') (ht : DRel Cat ws Dt Dt') :
    DRel Cat ws (sEqDisc Cat ws s dup Dr Dt) (eqDisc Cat ws s dup Dr' Dt') :=
  ⟨spellW_sDetPort s, ⟨spellW_colour1 _ _, sDupCupPiece_rep s dup, spellW_colour1 _ _⟩, hr, ht, trivial⟩

theorem sReadCapPiece_rep (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) :
    LocalRep Cat ws (sReadCapPiece Cat ws s k p e) (Section14Composite.readCapPiece Cat ws s k p e) :=
  ⟨⟨rfl, spellW_sDetPort s, spellW_sLets_wl Cat ws _, fun e' he => by cases he; rfl,
      fun h => by cases h⟩, fun _ => rfl,
    fun h => (h rfl).elim⟩

theorem sReadDisc0_rel (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) :
    DRel Cat ws (sReadDisc0 Cat ws s k p e) (readDisc0 Cat ws s k p e) :=
  ⟨spellW_sDetPort s, sReadCapPiece_rep s k p e, spellW_sLets_wl Cat ws _, trivial⟩

/-- A symbolic disc with a counter spells a disc with the same counter. -/
def DRelN (Cat : PlusCatalogue P) (ws : WordProgram) (a : SDisc P × ℕ) (b : Disc Letter (Piece P) × ℕ) : Prop :=
  DRel Cat ws a.1 b.1 ∧ a.2 = b.2

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem sDetRead_rel (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ),
      SOptRel (DRel Cat ws) (sDetRead Cat ws leg i s k d p j G) (detRead Cat ws leg i s k d p j G)
  | 0, p, j, G => by
      simp only [sDetRead, detRead]
      cases Cat.occSelAt ws leg i j (Cat.readout s k) [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)) with
      | none => trivial
      | some e => exact sReadDisc0_rel s k p e
  | d + 1, p, j, G => by
      simp only [sDetRead, detRead]
      cases readoutSplit ws p with
      | none => trivial
      | some xz =>
          simp only [Option.bind_some]
          have ih := sDetRead_rel i s k d xz.2 j (innerGaps (oflat Cat ws xz.1 true).length G)
          revert ih
          cases sDetRead Cat ws leg i s k d xz.2 j (innerGaps (oflat Cat ws xz.1 true).length G) <;>
            cases detRead Cat ws leg i s k d xz.2 j (innerGaps (oflat Cat ws xz.1 true).length G) <;>
            intro ih
          · trivial
          · exact ih.elim
          · exact ih.elim
          · exact sCrossWraps_rel s _ ih

mutual
theorem sDetTree_rel (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ) (G : List ℕ),
    SOptRel (DRelN Cat ws) (sDetTree Cat ws leg i s t j G) (detTree Cat ws leg i s t j G)
  | .equality cs, j, G => by
      rw [sDetTree, detTree]; exact sDetForest_rel i s cs j G
  | .crossing _ p inv c, j, G => by
      rw [sDetTree, detTree]
      have ih := sDetTree_rel i s c j (innerGaps (oflat Cat ws p (!inv)).length G)
      revert ih
      cases sDetTree Cat ws leg i s c j (innerGaps (oflat Cat ws p (!inv)).length G) <;>
        cases detTree Cat ws leg i s c j (innerGaps (oflat Cat ws p (!inv)).length G) <;> intro ih
      · trivial
      · exact ih.elim
      · exact ih.elim
      · exact ⟨sCrossWraps_rel s _ ih.1, ih.2⟩
  | .readout _ k p d, j, G => by
      rw [sDetTree, detTree]
      have ih := sDetRead_rel (Cat := Cat) (ws := ws) leg i s k d p j G
      revert ih
      cases sDetRead Cat ws leg i s k d p j G <;> cases detRead Cat ws leg i s k d p j G <;> intro ih
      · trivial
      · exact ih.elim
      · exact ih.elim
      · exact ⟨ih, rfl⟩
  | .corner _, _, _ => by rw [sDetTree, detTree]; trivial

theorem sDetForest_rel (i : ℕ) (s : Bool) : ∀ (cs : RForest) (j : ℕ) (G : List ℕ),
    SOptRel (DRelN Cat ws) (sDetForest Cat ws leg i s cs j G) (detForest Cat ws leg i s cs j G)
  | .nil, _, _ => by rw [sDetForest, detForest]; trivial
  | .cons t .nil, j, G => by
      rw [sDetForest, detForest]; exact sDetTree_rel i s t j G
  | .cons t (.cons t' rest), j, G => by
      simp only [sDetForest, detForest]
      cases Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false] with
      | none => trivial
      | some dup =>
          simp only [Option.bind_some]
          have ht := sDetTree_rel i s t (j + 1) (innerGaps (dualItemsLen Cat ws (RForest.cons t' rest).items) G)
          revert ht
          cases sDetTree Cat ws leg i s t (j + 1) (innerGaps (dualItemsLen Cat ws (RForest.cons t' rest).items) G) <;>
            cases detTree Cat ws leg i s t (j + 1) (innerGaps (dualItemsLen Cat ws (RForest.cons t' rest).items) G) <;>
            intro ht
          · trivial
          · exact ht.elim
          · exact ht.elim
          · rename_i a b
            simp only [Option.bind_some]
            rw [← ht.2]
            have hr := sDetForest_rel i s (.cons t' rest) a.2 G
            revert hr
            cases sDetForest Cat ws leg i s (.cons t' rest) a.2 G <;>
              cases detForest Cat ws leg i s (.cons t' rest) a.2 G <;> intro hr
            · trivial
            · exact hr.elim
            · exact hr.elim
            · exact ⟨sEqDisc_rel s dup hr.1 ht.1, hr.2⟩
end

theorem sTopPiece_rep (s : Bool) (m : Letter) (incl one two : CExpr P.R.signature) :
    LocalRep Cat ws (sTopPiece Cat ws s m incl one two) (topPiece Cat ws s (Cat.wl m) incl one two) :=
  ⟨⟨rfl, spellW_sLets_wl Cat ws m, spellW_sLets Cat ws _ (detPort_listed s), fun e he => by cases he; rfl,
      fun h => by cases h⟩, fun _ => rfl, fun h => (h rfl).elim⟩

theorem sDetachedDisc_rel (i : ℕ) (m : Letter) (t : RTree) (G : List ℕ) :
    SOptRel (DRel Cat ws) (sDetachedDisc Cat ws leg i m t G) (detachedDisc Cat ws leg i m t G) := by
  simp only [sDetachedDisc, detachedDisc]
  cases Cat.occAt ws leg i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] with
  | none => trivial
  | some incl =>
      simp only [Option.bind_some]
      cases Cat.occAt ws leg i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] with
      | none => trivial
      | some one =>
          simp only [Option.bind_some]
          have ht := sDetTree_rel (Cat := Cat) (ws := ws) leg i (Cat.side m) t 2 G
          revert ht
          cases sDetTree Cat ws leg i (Cat.side m) t 2 G <;> cases detTree Cat ws leg i (Cat.side m) t 2 G <;>
            intro ht
          · trivial
          · exact ht.elim
          · exact ht.elim
          · rename_i a b
            simp only [Option.bind_some]
            rw [← ht.2]
            cases Cat.occAt ws leg i a.2 (Cat.eqTwo (Cat.side m))
                [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] with
            | none => trivial
            | some two => exact ⟨spellW_sLets_wl Cat ws m, sTopPiece_rep _ m incl one two, ht.1, trivial⟩

/-- **The symbolic parts of a map `φ_ψ` of a detached tree spell the parts of the node.** -/
theorem sDetachedParts_rel (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (senv : ℕ → SNodeParts P) (env : ℕ → NodeParts P) (i : ℕ) (t : RTree) (w : ℕ) :
    NPRel Cat ws (sDetachedParts Cat K ws leg legs G senv i t w) (nodeParts Cat ws leg K legs G env i (.detached t w)) := by
  unfold sDetachedParts
  simp only [nodeParts]
  rcases hs : (K.detached t ws w).src with _ | ⟨m, _ | ⟨m', rest⟩⟩
  · exact ⟨trivial, trivial, trivial⟩
  · simp only []
    have h := sDetachedDisc_rel (Cat := Cat) (ws := ws) leg i m t G
    revert h
    cases sDetachedDisc Cat ws leg i m t G <;> cases detachedDisc Cat ws leg i m t G <;> intro h
    · exact ⟨trivial, trivial, trivial⟩
    · exact h.elim
    · exact h.elim
    · exact ⟨h, ⟨h, trivial⟩, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩

end Rel

end SymPlGH.Paper.Section14Record
