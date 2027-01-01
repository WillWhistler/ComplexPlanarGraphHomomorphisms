module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeam
public import SymPlGH.Paper.Section14PlusDiscFamilyAssembled

/-!
# The disc of the map of a rotated form with the seams, written with the nodes of the program (Lemma 14.36)

The disc of the map of a rotated form with the inclusions and their adjoints at the seams between its wraps
(`rotMapDisc'`) written symbolically: as `sRotDisc`, with the inclusion and the adjoint of each side at each seam kept
with their compressed expressions and written with the leaves of their letters, as the sides themselves.

* `sSeamAdjR`, `sSeamInclR`, `sSeamDisc`, `sRotWrapsS`, `sRotDiscS`: the parts of the disc;
* `rotSeamData`, `rotMapDisc'_eq`: the data of the disc besides the disc of the map of the form;
* `sRotMapDiscS`, `sRotMapPartsS`, `sNodePartsS`: **the disc and the parts of the node, and the symbolic step**;
* `sNodePartsS_spells`, `sDiscAt_discAt'_rel`: **the symbolic disc of every node spells its disc with the seams**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

section Defs

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The inclusions and adjoints of one seam, symbolically: those of the right side, then those of the left side. -/
abbrev SSeam (P : PlusData) : Type := Option (SRotSide P) × Option (SRotSide P)

/-- The adjoint of the inclusion at a seam of the right side, symbolically. -/
def sSeamAdjR (sL so : Option (SRotSide P)) (Δ : SDisc P) : SDisc P :=
  match so with
  | none => Δ
  | some sp => .local (sLets Cat ws (colourPair Cat sp.side) ++ sRotSideColours Cat ws sL)
      (some (.tensor (.atom sp.adj) (.ident (sRotSideColours Cat ws sL)))) (.disc Δ .nil)

/-- The inclusion at a seam of the right side, symbolically. -/
def sSeamInclR (sL so : Option (SRotSide P)) (Δ : SDisc P) : SDisc P :=
  match so with
  | none => Δ
  | some sp => .local (sp.incl.src ++ sRotSideColours Cat ws sL)
      (some (.tensor (.atom sp.incl) (.ident (sRotSideColours Cat ws sL)))) (.disc Δ .nil)

/-- **A seam**, symbolically: the adjoint and the inclusion at the left side, then those at the right side. -/
def sSeamDisc (sR sL : Option (SRotSide P)) (ss : SSeam P) (Δ : SDisc P) : SDisc P :=
  sAdjL Cat ws sR ss.2 (sInclL Cat ws sR ss.2 (sSeamAdjR Cat ws sL ss.1 (sSeamInclR Cat ws sL ss.1 Δ)))

/-- The wrap by the port `q`, symbolically. -/
def sRotWrap (sR sL : Option (SRotSide P)) (q : ℕ × Bool) (Δ : SDisc P) : SDisc P :=
  .wrap (sRotSideColours Cat ws sR ++ sRotSideColours Cat ws sL) [q] (sRotChi Cat ws sR sL q) Δ

/-- **The wraps by a list of ports with the seams between them**, symbolically. -/
def sRotWrapsS (sR sL : Option (SRotSide P)) : List (SSeam P) → List (ℕ × Bool) → SDisc P → SDisc P
  | _, [], Δ => Δ
  | _, [q], Δ => sRotWrap Cat ws sR sL q Δ
  | ss, q :: q' :: rest, Δ =>
      sRotWrap Cat ws sR sL q (sSeamDisc Cat ws sR sL (ss.headD (none, none)) (sRotWrapsS sR sL ss.tail (q' :: rest) Δ))

/-- **The disc of the map of a rotated form with the seams**, symbolically. -/
def sRotDiscS (sR sL : Option (SRotSide P)) (ss : List (SSeam P)) (c₁ c₂ : List Item) (dJ : SDisc P) : SDisc P :=
  .pairing (sInclR sR sL (sInclL Cat ws sR sL (sRotWrapsS Cat ws sR sL ss (rotPorts Cat ws c₁)
      (sAdjL Cat ws sR sL (sAdjR Cat ws sR sL dJ)))))
    [] (dualPorts (Cat.ports ws c₁)) (Cat.ports ws c₂ ++ Cat.ports ws c₁) (sRotPairPiece Cat ws c₁)

/-- The inclusions and adjoints of a seam, symbolically. -/
def symSeam (x : Option (RotSide P) × Option (RotSide P)) : SSeam P :=
  (x.1.map (sRotSideOf Cat ws), x.2.map (sRotSideOf Cat ws))

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

open Classical in
/-- **The data of the disc of the map of a rotated form with the seams** besides the disc of the map of the form: the
two sides, the inclusions and adjoints at the seams and the two parts of the target items of the map of the form. -/
noncomputable def rotSeamData (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (i tR tL j k : ℕ) :
    Option (Option (RotSide P) × Option (RotSide P) × List (Option (RotSide P) × Option (RotSide P)) × List Item ×
      List Item) :=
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
                (seamsOf Cat ws leg cands i oR oL (rotPorts Cat ws cJ.1) 1 ((rotPorts Cat ws cJ.1).length - 1)).map
                  fun ss => (oR, oL, ss, cJ.1, cJ.2)
            | _, _ => none
          else none
      | _, _, _, _, _ => none
  | _, _, _ => none

/-- The data of the disc with the seams, symbolically. -/
noncomputable def rotMapDataS (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (i tR tL j k : ℕ) :
    Option (Option (SRotSide P) × Option (SRotSide P) × List (SSeam P) × List Item × List Item) :=
  (rotSeamData Cat ws leg cands K legs i tR tL j k).map fun x =>
    (x.1.map (sRotSideOf Cat ws), x.2.1.map (sRotSideOf Cat ws), x.2.2.1.map (symSeam Cat ws), x.2.2.2.1, x.2.2.2.2)

/-- **The disc of the map of a rotated form with the seams**, symbolically, from the symbolic disc of the map of the
form. -/
noncomputable def sRotMapDiscS (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (dJ : Option (SDisc P))
    (i tR tL j k : ℕ) : Option (SDisc P) :=
  dJ.bind fun Δ => (rotMapDataS Cat ws leg cands K legs i tR tL j k).map fun d =>
    sRotDiscS Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 Δ

end Defs

section Parts

variable {P : PlusData}

/-- **The symbolic parts of the map of a rotated form with the seams**: the disc of the map. -/
noncomputable def sRotMapPartsS (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
    (legs : ℕ → Option (List Item × List Item)) (_G : List ℕ)
    (senv : ℕ → SNodeParts P) (i : ℕ) (tR tL j k : ℕ) : SNodeParts P :=
  match sRotMapDiscS Cat ws leg cands K legs (senv j).disc i tR tL j k with
  | some Δ => ⟨some Δ, some (.disc Δ .nil), none⟩
  | none => sNone

/-- **The symbolic parts of one node with the seams**: those of `sNodeParts`, except at the maps of rotated forms. -/
noncomputable def sNodePartsS (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (senv : ℕ → SNodeParts P) (i : ℕ) : ENode → SNodeParts P
  | .rotMap tR tL j k => sRotMapPartsS Cat K ws leg cands legs G senv i tR tL j k
  | e => sNodeParts Cat K ws leg legs G senv i e

theorem sNodePartsS_of_ne (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (senv : ℕ → SNodeParts P) (i : ℕ) (e : ENode) (he : ∀ tR tL j k, e ≠ .rotMap tR tL j k) :
    sNodePartsS Cat K ws leg cands legs G senv i e = sNodeParts Cat K ws leg legs G senv i e := by
  cases e with
  | rotMap tR tL j k => exact absurd rfl (he tR tL j k)
  | _ => rfl

end Parts

/-! ## The data -/

section Data

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

/-- **The disc of the map of a rotated form with the seams is the disc `rotDisc'` of its data.** -/
theorem rotMapDisc'_eq (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (dJ : Option (Disc Letter (Piece P)))
    (i tR tL j k : ℕ) :
    rotMapDisc' Cat ws leg cands K legs dJ i tR tL j k =
      dJ.bind fun d => (rotSeamData Cat ws leg cands K legs i tR tL j k).map fun x =>
        rotDisc' Cat ws x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 d := by
  cases dJ with
  | none => simp only [rotMapDisc', Option.bind_none]
  | some d =>
      simp only [rotMapDisc', rotSeamData, Option.bind_some]
      rcases legs tR with _ | lR
      · rfl
      rcases legs tL with _ | lL
      · rfl
      rcases legs j with _ | lJ
      · rfl
      simp only []
      rcases splitItems ws k lJ.2 with _ | cJ <;>
        rcases splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with _ | cR <;>
        rcases splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with _ | cL <;>
        rcases splitItems ws k lL.2 with _ | cLt <;> rcases splitItems ws k lR.2 with _ | cRt <;>
        try rfl
      simp only []
      split_ifs
      · rcases rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
            (itemsWord ws cR.1) (itemsWord ws cRt.2) with _ | oR <;>
          rcases rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
            (itemsWord ws cL.1) (itemsWord ws cLt.2) with _ | oL <;> try rfl
        simp only [Option.map_map]
        rfl
      · rfl

/-- **The inclusion and the adjoint at a seam are read as a side.** -/
theorem seamSide_rel {i ji ja m : ℕ} {D : List (ℕ × Bool)} {o : Option (RotSide P)} {p : Option (RotSide P)}
    (h : seamSide Cat ws leg cands i ji ja m D o = some p) : SRotSideRel Cat ws (p.map (sRotSideOf Cat ws)) p := by
  cases o with
  | none => cases h; trivial
  | some sp =>
      simp only [seamSide, Option.map_eq_some_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      simp only [seamAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
      obtain ⟨c, -, a, -, e, -, rfl⟩ := hq
      exact ⟨rfl, sPieceOf_rep rfl (fun x hx => Cat.wl_listed c x hx) (rotColourPair_listed _),
        sPieceOf_rep rfl (rotColourPair_listed _) (fun x hx => Cat.wl_listed c x hx)⟩

/-- **A symbolic seam spells a seam**: the two sides at the seam, each spelled. -/
def SSeamRel (Cat : PlusCatalogue P) (ws : WordProgram) (x : SSeam P) (y : Option (RotSide P) × Option (RotSide P)) :
    Prop :=
  SRotSideRel Cat ws x.1 y.1 ∧ SRotSideRel Cat ws x.2 y.2

theorem seamsOf_rel {i : ℕ} {oR oL : Option (RotSide P)} {D : List (ℕ × Bool)} :
    ∀ (m n : ℕ) {ss : List (Option (RotSide P) × Option (RotSide P))},
      seamsOf Cat ws leg cands i oR oL D m n = some ss → List.Forall₂ (SSeamRel Cat ws) (ss.map (symSeam Cat ws)) ss
  | _, 0, ss, h => by cases h; exact List.Forall₂.nil
  | m, n + 1, ss, h => by
      simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨pR, hR, pL, hL, ss', hs, rfl⟩ := h
      exact List.Forall₂.cons ⟨seamSide_rel leg cands hR, seamSide_rel leg cands hL⟩ (seamsOf_rel (m + 1) n hs)

/-- **Where the data of the disc with the seams is defined**, its sides are read from their strings and its seams are
spelled. -/
theorem rotSeamData_spec {K : RecordKit} {legs : ℕ → Option (List Item × List Item)} {i tR tL j k : ℕ}
    {x : Option (RotSide P) × Option (RotSide P) × List (Option (RotSide P) × Option (RotSide P)) × List Item ×
      List Item}
    (h : rotSeamData Cat ws leg cands K legs i tR tL j k = some x) :
    SRotSideRel Cat ws (x.1.map (sRotSideOf Cat ws)) x.1 ∧ SRotSideRel Cat ws (x.2.1.map (sRotSideOf Cat ws)) x.2.1 ∧
      List.Forall₂ (SSeamRel Cat ws) (x.2.2.1.map (symSeam Cat ws)) x.2.2.1 := by
  unfold rotSeamData at h
  split at h
  · split at h
    · split_ifs at h
      split at h
      · rename_i oR oL g1 g2
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ss, hss, rfl⟩ := h
        exact ⟨sideRel_of_spec leg (rotSidePieces_spec Cat ws leg g1),
          sideRel_of_spec leg (rotSidePieces_spec Cat ws leg g2), seamsOf_rel leg cands _ _ hss⟩
      · cases h
    · cases h
  · cases h

end Data

/-! ## The symbolic disc spells the disc -/

section Rel

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem sSeamAdjR_rel {sL so : Option (SRotSide P)} {oL o : Option (RotSide P)}
    (hL : SRotSideRel Cat ws sL oL) (h0 : SRotSideRel Cat ws so o) {Δs : SDisc P} {Δ : Disc Letter (Piece P)}
    (h : DRel Cat ws Δs Δ) : DRel Cat ws (sSeamAdjR Cat ws sL so Δs) (seamAdjR Cat oL o Δ) := by
  cases so <;> cases o
  · exact h
  · exact h0.elim
  · exact h0.elim
  · exact ⟨by rw [sSpellW_append, spellW_sRotSideColours hL, h0.1, spellW_sLets Cat ws _ (rotColourPair_listed _)],
      ⟨h0.2.2, spellW_sRotSideColours hL⟩, h, trivial⟩

theorem sSeamInclR_rel {sL so : Option (SRotSide P)} {oL o : Option (RotSide P)}
    (hL : SRotSideRel Cat ws sL oL) (h0 : SRotSideRel Cat ws so o) {Δs : SDisc P} {Δ : Disc Letter (Piece P)}
    (h : DRel Cat ws Δs Δ) : DRel Cat ws (sSeamInclR Cat ws sL so Δs) (seamInclR Cat oL o Δ) := by
  cases so <;> cases o
  · exact h
  · exact h0.elim
  · exact h0.elim
  · exact ⟨by rw [sSpellW_append, spellW_sRotSideColours hL, h0.2.1.1.2.1],
      ⟨h0.2.1, spellW_sRotSideColours hL⟩, h, trivial⟩

theorem sSeamDisc_rel {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) {x : SSeam P}
    {y : Option (RotSide P) × Option (RotSide P)} (hx : SSeamRel Cat ws x y) {Δs : SDisc P} {Δ : Disc Letter (Piece P)}
    (h : DRel Cat ws Δs Δ) : DRel Cat ws (sSeamDisc Cat ws sR sL x Δs) (seamDisc Cat oR oL y Δ) :=
  sAdjL_rel hR hx.2 (sInclL_rel hR hx.2 (sSeamAdjR_rel hL hx.1 (sSeamInclR_rel hL hx.1 h)))

theorem sRotWrap_rel {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) (q : ℕ × Bool) {Δs : SDisc P}
    {Δ : Disc Letter (Piece P)} (h : DRel Cat ws Δs Δ) :
    DRel Cat ws (sRotWrap Cat ws sR sL q Δs) (rotWrap Cat ws oR oL q Δ) :=
  ⟨by rw [sSpellW_append, spellW_sRotSideColours hR, spellW_sRotSideColours hL],
    (rfl : spellW Cat ws [q] = Cat.pws ws [q]), sRotChi_rel q hR hL, h⟩

theorem seamRel_headD {sss : List (SSeam P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
    (h : List.Forall₂ (SSeamRel Cat ws) sss ss) : SSeamRel Cat ws (sss.headD (none, none)) (ss.headD (none, none)) := by
  cases h with
  | nil => exact ⟨trivial, trivial⟩
  | cons hab _ => exact hab

theorem sRotWrapsS_rel {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) :
    ∀ (D : List (ℕ × Bool)) {sss : List (SSeam P)} {ss : List (Option (RotSide P) × Option (RotSide P))},
      List.Forall₂ (SSeamRel Cat ws) sss ss → ∀ {Δs : SDisc P} {Δ : Disc Letter (Piece P)}, DRel Cat ws Δs Δ →
        DRel Cat ws (sRotWrapsS Cat ws sR sL sss D Δs) (rotWraps' Cat ws oR oL ss D Δ)
  | [], _, _, _, _, _, h => h
  | [q], _, _, _, _, _, h => sRotWrap_rel hR hL q h
  | q :: q' :: rest, _, _, hs, _, _, h =>
      sRotWrap_rel hR hL q (sSeamDisc_rel hR hL (seamRel_headD hs)
        (sRotWrapsS_rel hR hL (q' :: rest) (sdisc_forall₂_tail' hs) h))

theorem sRotDiscS_rel {sR sL : Option (SRotSide P)} {oR oL : Option (RotSide P)}
    (hR : SRotSideRel Cat ws sR oR) (hL : SRotSideRel Cat ws sL oL) {sss : List (SSeam P)}
    {ss : List (Option (RotSide P) × Option (RotSide P))} (hs : List.Forall₂ (SSeamRel Cat ws) sss ss)
    (c₁ c₂ : List Item) {Δs : SDisc P} {Δ : Disc Letter (Piece P)} (h : DRel Cat ws Δs Δ) :
    DRel Cat ws (sRotDiscS Cat ws sR sL sss c₁ c₂ Δs) (rotDisc' Cat ws oR oL ss c₁ c₂ Δ) :=
  ⟨sInclR_rel hR hL (sInclL_rel hR hL (sRotWrapsS_rel hR hL _ hs (sAdjL_rel hR hL (sAdjR_rel hR hL h)))),
    rfl, pws_dualPorts (Cat := Cat) (ws := ws) _, by rw [sSpellW_append]; rfl,
    ⟨rfl, by
      show spellW Cat ws (sPorts (dualPorts (Cat.ports ws c₁)) ++ sPorts (Cat.ports ws c₁)) = _
      rw [sSpellW_append, spellW_sPorts, spellW_sPorts, pws_dualPorts], rfl, (fun e he => by cases he),
      fun _ => .rotate (Cat.ports ws c₁)⟩⟩

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

theorem sRotMapDiscS_rel (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) {sdJ : Option (SDisc P)}
    {dJ : Option (Disc Letter (Piece P))} (hJ : SOptRel (DRel Cat ws) sdJ dJ) (i tR tL j k : ℕ) :
    SOptRel (DRel Cat ws) (sRotMapDiscS Cat ws leg cands K legs sdJ i tR tL j k)
      (rotMapDisc' Cat ws leg cands K legs dJ i tR tL j k) := by
  rw [rotMapDisc'_eq]
  unfold sRotMapDiscS rotMapDataS
  cases sdJ <;> cases dJ
  · trivial
  · exact hJ.elim
  · exact hJ.elim
  rename_i sd d
  simp only [Option.bind_some, Option.map_map]
  rcases hx : rotSeamData Cat ws leg cands K legs i tR tL j k with _ | x
  · trivial
  · obtain ⟨hR, hL, hs⟩ := rotSeamData_spec leg cands hx
    exact sRotDiscS_rel hR hL hs _ _ hJ

/-- **The symbolic parts of the map of a rotated form with the seams spell the parts of the node.** -/
theorem sRotMapPartsS_rel (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (senv : ℕ → SNodeParts P) (env : ℕ → NodeParts P) (henv : ∀ j, NPRel Cat ws (senv j) (env j))
    (i tR tL j k : ℕ) :
    NPRel Cat ws (sRotMapPartsS Cat K ws leg cands legs G senv i tR tL j k)
      (nodePartsWith Cat ws leg K legs G (rotMapDisc' Cat ws leg cands K legs) env i (.rotMap tR tL j k)) := by
  unfold sRotMapPartsS
  rw [nodePartsWith_rotMap]
  have h := sRotMapDiscS_rel (Cat := Cat) (ws := ws) leg cands K legs (henv j).1 i tR tL j k
  revert h
  cases sRotMapDiscS Cat ws leg cands K legs (senv j).disc i tR tL j k <;>
    cases rotMapDisc' Cat ws leg cands K legs (env j).disc i tR tL j k <;> intro h
  · exact ⟨trivial, trivial, trivial⟩
  · exact h.elim
  · exact h.elim
  · exact ⟨h, ⟨h, trivial⟩, trivial⟩

end Rel

/-! ## The family with the seams -/

section Family

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
  {cands : Bool → List Letter} {K : RecordKit} {legs : ℕ → Option (List Item × List Item)} {G : List ℕ}

variable (Cat ws leg K legs G) in
/-- **A symbolic step spells the parts of the nodes with the rule `rmd`** at the maps of rotated forms. -/
def StepSpellsWith (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (sstep : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P) : Prop :=
  ∀ (senv : ℕ → SNodeParts P) (env : ℕ → NodeParts P) (i : ℕ) (e : ENode),
    (∀ j, NPRel Cat ws (senv j) (env j)) → NPRel Cat ws (sstep senv i e) (nodePartsWith Cat ws leg K legs G rmd env i e)

/-- **The symbolic parts of all nodes spell the parts of all nodes with the rule `rmd`.** -/
theorem sPartsFrom_relWith {rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P))}
    {sstep : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P} (hstep : StepSpellsWith Cat ws leg K legs G rmd sstep) :
    ∀ (i : ℕ) (sacc : List (SNodeParts P)) (acc : List (NodeParts P)) (es : List ENode),
      List.Forall₂ (NPRel Cat ws) sacc acc →
      List.Forall₂ (NPRel Cat ws) (sPartsFrom sstep i sacc es) (partsFromWith Cat ws leg K legs G rmd i acc es)
  | _, _, _, [], h => h
  | i, sacc, acc, e :: rest, h => by
      rw [sPartsFrom, partsFromWith]
      exact sPartsFrom_relWith hstep (i + 1) _ _ rest
        (sdisc_forall₂_append' h (List.Forall₂.cons (hstep _ _ i e (npRel_getD h)) List.Forall₂.nil))

variable (Cat K ws leg cands legs G) in
/-- **The symbolic step with the seams spells the parts of every node with the seams.** -/
theorem sNodePartsS_spells :
    StepSpellsWith Cat ws leg K legs G (rotMapDisc' Cat ws leg cands K legs) (sNodePartsS Cat K ws leg cands legs G) := by
  intro senv env i e henv
  by_cases he : ∃ tR tL j k, e = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := he
    exact sRotMapPartsS_rel leg cands K legs G senv env henv i tR tL j k
  · push Not at he
    rw [sNodePartsS_of_ne Cat K ws leg cands legs G senv i e he, nodePartsWith_of_ne Cat ws leg K legs G _ env i e he]
    exact sNodeParts_spells ws leg legs G senv env i e trivial henv

variable (Cat K leg cands) in
/-- **The symbolic disc of every node with the seams spells its disc with the seams.** -/
theorem sDiscAt_discAt'_rel (r : Record) (i : ℕ) :
    SOptRel (DRel Cat r.program)
      (sDiscAt (sNodePartsS Cat K r.program leg cands (r.exprLegs K) (Record.gapPlan Cat K r)) r i)
      (Record.discAt' Cat leg cands K r i) :=
  (npRel_getD (sPartsFrom_relWith (sNodePartsS_spells Cat r.program leg cands K (r.exprLegs K) (Record.gapPlan Cat K r))
    0 [] [] r.exprs List.Forall₂.nil) i).1

end Family

end SymPlGH.Paper.Section14Record
