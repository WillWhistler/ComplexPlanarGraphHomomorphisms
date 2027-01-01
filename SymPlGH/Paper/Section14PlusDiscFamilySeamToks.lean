module

public import SymPlGH.Paper.Section14PlusDiscFamilySeamSym
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapCount

/-!
# The tokens of the disc of the map of a rotated form with the seams (Lemma 14.36)

As for the disc without the seams (`tdOf_sRotDisc`), the tokens of the disc of the map of a rotated form with the seams
are those of the disc of the map of the form inside fixed tokens (`tdOf_sRotDiscS`, `rotDiscTS`): the inclusion and the
adjoint at a seam are constructions (C1) round one disc (`seamTS`). So the measures of the parts of the node are at most
an own part and those of the parts of the map of the form (`rotMapS_countSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The tokens of the constructions -/

/-- The adjoint of the inclusion at a seam of the right side, on tokens. -/
def seamAdjRT (sL so : Option (SRotSide P)) (td : TD P) : TD P :=
  match so with
  | none => td
  | some sp => localT (sLets Cat ws (colourPair Cat sp.side) ++ sRotSideColours Cat ws sL)
      (.tensor (.atom sp.adj) (.ident (sRotSideColours Cat ws sL))) td

/-- The inclusion at a seam of the right side, on tokens. -/
def seamInclRT (sL so : Option (SRotSide P)) (td : TD P) : TD P :=
  match so with
  | none => td
  | some sp => localT (sp.incl.src ++ sRotSideColours Cat ws sL)
      (.tensor (.atom sp.incl) (.ident (sRotSideColours Cat ws sL))) td

/-- **A seam**, on tokens. -/
def seamTS (sR sL : Option (SRotSide P)) (ss : SSeam P) (td : TD P) : TD P :=
  adjLT Cat ws sR ss.2 (inclLT Cat ws sR ss.2 (seamAdjRT Cat ws sL ss.1 (seamInclRT Cat ws sL ss.1 td)))

/-- The wrap by the port `q`, on tokens. -/
def wrapOneT (sR sL : Option (SRotSide P)) (q : ℕ × Bool) (td : TD P) : TD P :=
  wrapT Cat ws (sRotSideColours Cat ws sR ++ sRotSideColours Cat ws sL) [q] (sRotChi Cat ws sR sL q) td

/-- **The wraps by a list of ports with the seams between them**, on tokens. -/
def wrapsTS (sR sL : Option (SRotSide P)) : List (SSeam P) → List (ℕ × Bool) → TD P → TD P
  | _, [], td => td
  | _, [q], td => wrapOneT Cat ws sR sL q td
  | ss, q :: q' :: rest, td =>
      wrapOneT Cat ws sR sL q (seamTS Cat ws sR sL (ss.headD (none, none)) (wrapsTS sR sL ss.tail (q' :: rest) td))

/-- **The tokens of the disc of the map of a rotated form with the seams**, from the tokens of the disc of the map of
the form. -/
def rotDiscTS (sR sL : Option (SRotSide P)) (ss : List (SSeam P)) (c₁ c₂ : List Item) (td : TD P) : TD P :=
  pairT Cat ws (rotDPort Cat ws sR sL) [] (dualPorts (Cat.ports ws c₁)) (Cat.ports ws c₂ ++ Cat.ports ws c₁)
    (sRotPairPiece Cat ws c₁)
    (inclRT sR sL (inclLT Cat ws sR sL (wrapsTS Cat ws sR sL ss (rotPorts Cat ws c₁)
      (adjLT Cat ws sR sL (adjRT Cat ws sR sL td)))))

variable {Cat ws}

theorem tdOf_sSeamAdjR (sL so : Option (SRotSide P)) (Δ : SDisc P) :
    tdOf Cat ws (sSeamAdjR Cat ws sL so Δ) = seamAdjRT Cat ws sL so (tdOf Cat ws Δ) := by
  cases so
  · rfl
  · exact tdOf_local _ _ _

theorem tdOf_sSeamInclR (sL so : Option (SRotSide P)) (Δ : SDisc P) :
    tdOf Cat ws (sSeamInclR Cat ws sL so Δ) = seamInclRT Cat ws sL so (tdOf Cat ws Δ) := by
  cases so
  · rfl
  · exact tdOf_local _ _ _

theorem tdOf_sSeamDisc (sR sL : Option (SRotSide P)) (ss : SSeam P) (Δ : SDisc P) :
    tdOf Cat ws (sSeamDisc Cat ws sR sL ss Δ) = seamTS Cat ws sR sL ss (tdOf Cat ws Δ) := by
  rw [sSeamDisc, tdOf_sAdjL, tdOf_sInclL, tdOf_sSeamAdjR, tdOf_sSeamInclR]
  rfl

theorem tdOf_sRotWrap (sR sL : Option (SRotSide P)) (q : ℕ × Bool) (Δ : SDisc P) :
    tdOf Cat ws (sRotWrap Cat ws sR sL q Δ) = wrapOneT Cat ws sR sL q (tdOf Cat ws Δ) :=
  tdOf_wrap _ _ _ _

theorem tdOf_sRotWrapsS (sR sL : Option (SRotSide P)) :
    ∀ (ss : List (SSeam P)) (D : List (ℕ × Bool)) (Δ : SDisc P),
      tdOf Cat ws (sRotWrapsS Cat ws sR sL ss D Δ) = wrapsTS Cat ws sR sL ss D (tdOf Cat ws Δ)
  | _, [], _ => rfl
  | _, [q], Δ => tdOf_sRotWrap sR sL q Δ
  | ss, q :: q' :: rest, Δ => by
      rw [sRotWrapsS, wrapsTS, tdOf_sRotWrap, tdOf_sSeamDisc, tdOf_sRotWrapsS sR sL ss.tail (q' :: rest) Δ]

theorem port_sRotWrapsS (sR sL : Option (SRotSide P)) (ss : List (SSeam P)) :
    ∀ (D : List (ℕ × Bool)) (Δ : SDisc P), D ≠ [] →
      (sRotWrapsS Cat ws sR sL ss D Δ).port = sRotSideColours Cat ws sR ++ sRotSideColours Cat ws sL
  | [], _, h => (h rfl).elim
  | [_], _, _ => rfl
  | _ :: _ :: _, _, _ => rfl

theorem port_rotDS (sR sL : Option (SRotSide P)) (ss : List (SSeam P)) (c₁ : List Item) (Δ : SDisc P) :
    (sInclR sR sL (sInclL Cat ws sR sL (sRotWrapsS Cat ws sR sL ss (rotPorts Cat ws c₁) Δ))).port =
      rotDPort Cat ws sR sL := by
  cases sR <;> cases sL
  · exact port_sRotWrapsS _ _ _ _ _ (rotPortsList_ne_nil c₁)
  · rfl
  · rfl
  · rfl

/-- **The tokens of the disc of the map of a rotated form with the seams** are those of the disc of the map of the
form inside fixed tokens. -/
theorem tdOf_sRotDiscS (sR sL : Option (SRotSide P)) (ss : List (SSeam P)) (c₁ c₂ : List Item) (Δ : SDisc P) :
    tdOf Cat ws (sRotDiscS Cat ws sR sL ss c₁ c₂ Δ) = rotDiscTS Cat ws sR sL ss c₁ c₂ (tdOf Cat ws Δ) := by
  rw [sRotDiscS, tdOf_pairing, port_rotDS, tdOf_sInclR, tdOf_sInclL, tdOf_sRotWrapsS, tdOf_sAdjL, tdOf_sAdjR]
  rfl

/-! ## The fixed tokens do not depend on the disc inside -/

theorem frames_optLocal {α : Type} (o : Option α) (F : α → TD P → TD P) (hF : ∀ a, Frames (F a)) :
    Frames (fun td => match o with | none => td | some a => F a td) := by
  cases o
  · exact frames_id
  · exact hF _

theorem frames_seamAdjRT (sL so : Option (SRotSide P)) : Frames (seamAdjRT Cat ws sL so) := by
  cases so
  · exact frames_id
  · exact frames_localT _ _

theorem frames_seamInclRT (sL so : Option (SRotSide P)) : Frames (seamInclRT Cat ws sL so) := by
  cases so
  · exact frames_id
  · exact frames_localT _ _

theorem frames_adjLT (sR sL : Option (SRotSide P)) : Frames (adjLT Cat ws sR sL) := by
  cases sL
  · exact frames_id
  · exact frames_localT _ _

theorem frames_inclLT (sR sL : Option (SRotSide P)) : Frames (inclLT Cat ws sR sL) := by
  cases sL
  · exact frames_id
  · exact frames_localT _ _

theorem frames_adjRT (sR sL : Option (SRotSide P)) : Frames (adjRT Cat ws sR sL) := by
  cases sR
  · exact frames_id
  · exact frames_localT _ _

theorem frames_inclRT (sR sL : Option (SRotSide P)) : Frames (inclRT (P := P) sR sL) := by
  cases sR
  · exact frames_id
  · exact frames_localT _ _

theorem frames_seamTS (sR sL : Option (SRotSide P)) (ss : SSeam P) : Frames (seamTS Cat ws sR sL ss) := by
  have e : seamTS Cat ws sR sL ss = adjLT Cat ws sR ss.2 ∘ inclLT Cat ws sR ss.2 ∘ seamAdjRT Cat ws sL ss.1 ∘
      seamInclRT Cat ws sL ss.1 := by
    funext td; rfl
  rw [e]
  exact frames_comp (frames_adjLT _ _) (frames_comp (frames_inclLT _ _)
    (frames_comp (frames_seamAdjRT _ _) (frames_seamInclRT _ _)))

theorem frames_wrapOneT (sR sL : Option (SRotSide P)) (q : ℕ × Bool) : Frames (wrapOneT Cat ws sR sL q) :=
  frames_wrapT _ _ _

theorem frames_wrapsTS (sR sL : Option (SRotSide P)) :
    ∀ (ss : List (SSeam P)) (D : List (ℕ × Bool)), Frames (wrapsTS Cat ws sR sL ss D)
  | _, [] => frames_id
  | _, [q] => frames_wrapOneT sR sL q
  | ss, q :: q' :: rest => by
      have e : wrapsTS Cat ws sR sL ss (q :: q' :: rest) = wrapOneT Cat ws sR sL q ∘
          seamTS Cat ws sR sL (ss.headD (none, none)) ∘ wrapsTS Cat ws sR sL ss.tail (q' :: rest) := by
        funext td; rfl
      rw [e]
      exact frames_comp (frames_wrapOneT _ _ _) (frames_comp (frames_seamTS _ _ _) (frames_wrapsTS sR sL _ _))

theorem frames_rotDiscTS (sR sL : Option (SRotSide P)) (ss : List (SSeam P)) (c₁ c₂ : List Item) :
    Frames (rotDiscTS Cat ws sR sL ss c₁ c₂) := by
  have e : rotDiscTS Cat ws sR sL ss c₁ c₂ =
      pairT Cat ws (rotDPort Cat ws sR sL) [] (dualPorts (Cat.ports ws c₁)) (Cat.ports ws c₂ ++ Cat.ports ws c₁)
        (sRotPairPiece Cat ws c₁) ∘ inclRT sR sL ∘ inclLT Cat ws sR sL ∘ wrapsTS Cat ws sR sL ss (rotPorts Cat ws c₁) ∘
        adjLT Cat ws sR sL ∘ adjRT Cat ws sR sL := by
    funext td; rfl
  rw [e]
  exact frames_comp (frames_pairT _ _ _ _ _) (frames_comp (frames_inclRT _ _) (frames_comp (frames_inclLT _ _)
    (frames_comp (frames_wrapsTS _ _ _ _) (frames_comp (frames_adjLT _ _) (frames_adjRT _ _)))))

/-! ## The measures of the parts -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

theorem sRotMapDiscS_eq (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (dJ : Option (SDisc P))
    (i tR tL j k : ℕ) :
    sRotMapDiscS Cat ws leg cands K legs dJ i tR tL j k =
      dJ.bind fun Δ => (rotMapDataS Cat ws leg cands K legs i tR tL j k).map fun d =>
        sRotDiscS Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 Δ := rfl

theorem measure_rotDiscS (sR sL : Option (SRotSide P)) (ss : List (SSeam P)) (c₁ c₂ : List Item) (Δ : SDisc P) :
    partsMeasure Cat ws ⟨some (sRotDiscS Cat ws sR sL ss c₁ c₂ Δ), some (.disc (sRotDiscS Cat ws sR sL ss c₁ c₂ Δ) .nil),
        none⟩ ≤
      partsMeasure Cat ws ⟨some (sRotDiscS Cat ws sR sL ss c₁ c₂ dummyDisc),
        some (.disc (sRotDiscS Cat ws sR sL ss c₁ c₂ dummyDisc) .nil), none⟩ +
        tokSize0 (some (Disc.stoks Cat ws Δ)) := by
  have hF := frames_rotDiscTS (Cat := Cat) (ws := ws) sR sL ss c₁ c₂
  have hd := frame_size hF (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
  have hb := frame_size (frames_body hF) (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
  have e1 : ∀ D : SDisc P, Disc.stoks Cat ws (sRotDiscS Cat ws sR sL ss c₁ c₂ D) =
      (rotDiscTS Cat ws sR sL ss c₁ c₂ (tdOf Cat ws D)).1 :=
    fun D => congrArg Prod.fst (tdOf_sRotDiscS sR sL ss c₁ c₂ D)
  have e2 : ∀ D : SDisc P, Body.stoks Cat ws (.disc (sRotDiscS Cat ws sR sL ss c₁ c₂ D) .nil) =
      tokBodyDisc :: ((rotDiscTS Cat ws sR sL ss c₁ c₂ (tdOf Cat ws D)).1 ++ [tokBodyNil]) := by
    intro D; rw [← e1]; rfl
  simp only [partsMeasure, Option.map_some, Option.map_none, tokSize0_some, e1, e2]
  simp only [tokSize0, Option.map_none, optionBitEncoding_size_none]
  simp only [tdOf] at hd hb ⊢
  simp only [max_def]
  split_ifs <;> omega

/-- **The number of tokens of the parts of the map of a rotated form with the seams is at most an own part and that
of the parts of the map of the form.** -/
theorem sRotMapPartsS_count (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsCount Cat ws (sRotMapPartsS Cat K ws leg cands legs G senv i tR tL j k) ≤
      partsCount Cat ws (sRotMapPartsS Cat K ws leg cands legs G (fun _ => dummyParts) i tR tL j k) +
        partsCount Cat ws (senv j) := by
  simp only [sRotMapPartsS, sRotMapDiscS_eq]
  rcases hd : (senv j).disc with _ | Δ
  · simp only [Option.bind_none]
    simp [partsCount, sNone, tokCount]
  · simp only [Option.bind_some, dummyParts]
    rcases rotMapDataS Cat ws leg cands K legs i tR tL j k with _ | d
    · simp [partsCount, sNone, tokCount]
    · simp only [Option.map_some]
      have hF := frames_rotDiscTS (Cat := Cat) (ws := ws) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
      have hc := frame_count hF (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
      have e1 : ∀ D : SDisc P, Disc.stoks Cat ws (sRotDiscS Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 D) =
          (rotDiscTS Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 (tdOf Cat ws D)).1 :=
        fun D => congrArg Prod.fst (tdOf_sRotDiscS _ _ _ _ _ D)
      have hj : (Disc.stoks Cat ws Δ).length ≤ partsCount Cat ws (senv j) := by
        simp only [partsCount, hd, Option.map_some, tokCount, Option.getD_some]
        exact le_max_left _ _
      generalize partsCount Cat ws (senv j) = E at hj ⊢
      simp only [partsCount, tokCount, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
        Body.stoks, e1, List.length_cons, List.length_append, List.length_nil]
      simp only [tdOf] at hc ⊢
      simp only [max_def]
      split_ifs <;> omega

/-- **The largest token of the parts of the map of a rotated form with the seams is at most an own part and that of
the parts of the map of the form.** -/
theorem sRotMapPartsS_pay (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsPay Cat ws (sRotMapPartsS Cat K ws leg cands legs G senv i tR tL j k) ≤
      partsPay Cat ws (sRotMapPartsS Cat K ws leg cands legs G (fun _ => dummyParts) i tR tL j k) +
        partsPay Cat ws (senv j) := by
  simp only [sRotMapPartsS, sRotMapDiscS_eq]
  rcases hd : (senv j).disc with _ | Δ
  · simp only [Option.bind_none]
    simp [partsPay, sNone, payMax]
  · simp only [Option.bind_some, dummyParts]
    rcases rotMapDataS Cat ws leg cands K legs i tR tL j k with _ | d
    · simp [partsPay, sNone, payMax]
    · simp only [Option.map_some]
      have hF := frames_rotDiscTS (Cat := Cat) (ws := ws) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
      have hd1 := frame_mxz hF (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
      have hb1 := frame_mxz (frames_body hF) (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
      dsimp only at hb1
      have e1 : ∀ D : SDisc P, Disc.stoks Cat ws (sRotDiscS Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 D) =
          (rotDiscTS Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 (tdOf Cat ws D)).1 :=
        fun D => congrArg Prod.fst (tdOf_sRotDiscS _ _ _ _ _ D)
      have e2 : ∀ D : SDisc P, Body.stoks Cat ws (.disc (sRotDiscS Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 D) .nil) =
          tokBodyDisc :: ((rotDiscTS Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 (tdOf Cat ws D)).1 ++ [tokBodyNil]) := by
        intro D; rw [← e1]; rfl
      have hj : mxz (tdOf Cat ws Δ).1 ≤ partsPay Cat ws (senv j) := by
        simp only [partsPay, hd, Option.map_some, tdOf, mxz_eq_payMax]
        exact le_max_left _ _
      generalize partsPay Cat ws (senv j) = E at hj ⊢
      simp only [partsPay, Option.map_some, Option.map_none, e1, e2, ← mxz_eq_payMax]
      have hn : payMax (none : Option (List (DTok P))) = 0 := rfl
      rw [hn]
      simp only [max_def]
      split_ifs <;> omega

/-- The parts of the map of a rotated form with the seams have no local tensor in their port. -/
theorem sRotMapPartsS_port (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsPort (sRotMapPartsS Cat K ws leg cands legs G senv i tR tL j k) = 0 := by
  unfold sRotMapPartsS
  split <;> rfl

/-! ## The size specification -/

variable (Cat) (K : RecordKit)

theorem sRotMapPartsS_dummyL (c : SDiscCtx) (G : List ℕ) (i tR tL j k : ℕ) (hj : j < c.2.1.length) :
    sRotMapPartsS Cat K c.1.program leg cands c.legs G (senvL c) i tR tL j k =
      sRotMapPartsS Cat K c.1.program leg cands c.legs G (fun _ => dummyParts) i tR tL j k := by
  simp [sRotMapPartsS, senvL, hj]

theorem sRotMapPartsS_off (c : SDiscCtx) (G : List ℕ) (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ)
    (hj : c.2.1.length ≤ j) : sRotMapPartsS Cat K c.1.program leg cands c.legs G senv i tR tL j k = sNone := by
  have hl : c.legs j = none := by
    simp only [SDiscCtx.legs]; rw [List.getD_eq_default _ _ hj]
  unfold sRotMapPartsS
  rw [sRotMapDiscS_eq]
  rcases (senv j).disc with _ | Δ
  · rfl
  · simp [rotMapDataS, rotSeamData, hl]

theorem sRotMapPartsS_countL (c : SDiscCtx) (G : List ℕ) (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsCount Cat c.1.program (sRotMapPartsS Cat K c.1.program leg cands c.legs G senv i tR tL j k) ≤
      partsCount Cat c.1.program (sRotMapPartsS Cat K c.1.program leg cands c.legs G (senvL c) i tR tL j k) +
        partsCount Cat c.1.program (senv j) := by
  by_cases hj : j < c.2.1.length
  · rw [sRotMapPartsS_dummyL Cat leg cands K c G i tR tL j k hj]
    exact sRotMapPartsS_count leg cands K c.legs G senv i tR tL j k
  · rw [sRotMapPartsS_off Cat leg cands K c G senv i tR tL j k (by omega)]
    simp [partsCount, sNone, tokCount]

theorem sRotMapPartsS_payL (c : SDiscCtx) (G : List ℕ) (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsPay Cat c.1.program (sRotMapPartsS Cat K c.1.program leg cands c.legs G senv i tR tL j k) ≤
      partsPay Cat c.1.program (sRotMapPartsS Cat K c.1.program leg cands c.legs G (senvL c) i tR tL j k) +
        partsPay Cat c.1.program (senv j) := by
  by_cases hj : j < c.2.1.length
  · rw [sRotMapPartsS_dummyL Cat leg cands K c G i tR tL j k hj]
    exact sRotMapPartsS_pay leg cands K c.legs G senv i tR tL j k
  · rw [sRotMapPartsS_off Cat leg cands K c G senv i tR tL j k (by omega)]
    simp [partsPay, sNone, payMax]

/-- **The size specification of the map of a rotated form with the seams**: for every step whose parts at
`.rotMap tR tL j k` are those of `sRotMapPartsS`. -/
theorem rotMapS_countSpec (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)
    (hstep : ∀ ws leg legs G senv i tR tL j k, sstep ws leg legs G senv i (.rotMap tR tL j k) =
      sRotMapPartsS Cat K ws leg cands legs G senv i tR tL j k) (tR tL j k : ℕ) :
    StepCountSpec Cat legOf sstep (ownD Cat legOf sstep) (.rotMap tR tL j k) := by
  intro c senv i _
  have hr : (ENode.rotMap tR tL j k).refs = [tR, tL, j] := rfl
  simp only [ownD, hr, hstep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  refine ⟨?_, ?_, ?_⟩
  · have := sRotMapPartsS_countL Cat (legOf c.1) cands K c c.2.2.1 senv i tR tL j k
    have h1 := le_max_left (partsCount Cat c.1.program
      (sRotMapPartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1 (senvL c) i tR tL j k))
      (max (partsPort (sRotMapPartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1 (senvL c) i tR tL j k))
        (partsPay Cat c.1.program
          (sRotMapPartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1 (senvL c) i tR tL j k)))
    omega
  · rw [sRotMapPartsS_port]; omega
  · have := sRotMapPartsS_payL Cat (legOf c.1) cands K c c.2.2.1 senv i tR tL j k
    have h1 : partsPay Cat c.1.program
        (sRotMapPartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1 (senvL c) i tR tL j k) ≤
        max (partsCount Cat c.1.program
          (sRotMapPartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1 (senvL c) i tR tL j k))
          (max (partsPort (sRotMapPartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1 (senvL c) i tR tL j k))
            (partsPay Cat c.1.program
              (sRotMapPartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1 (senvL c) i tR tL j k))) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    omega

end SymPlGH.Paper.Section14Record
