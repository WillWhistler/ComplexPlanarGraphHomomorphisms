module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMap
public import SymPlGH.Paper.Section14PlusDiscFamilyFold

/-!
# The tokens of the disc of the map of a rotated form (Lemma 14.36)

The tokens of a symbolic disc with the length of its spelled front (`tdOf`). Each construction round a disc changes
them by fixed tokens before and after (`localT`, `wrapT`, `pairT`), so the tokens of the disc of the map of a rotated
form are those of the disc of the map of the form inside fixed tokens (`tdOf_sRotDisc`, `rotDiscT`). With the lengths
of the fronts forgotten, the fixed tokens do not depend on the disc inside (`zeroToks_rotDiscT`); so the measure of the
parts of the node is at most an own part and the measure of the parts of the map of the form (`sRotMapParts_measure`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Tokens with the length of the front -/

/-- Tokens with the length of the spelled front. -/
abbrev TD (P : PlusData) : Type := List (DTok P) × ℕ

/-- **The tokens of a symbolic disc with the length of its spelled front.** -/
def tdOf (Δ : SDisc P) : TD P := (Disc.stoks Cat ws Δ, sFrontLen Cat ws Δ)

/-- The token of a construction (C1) before its discs. -/
def tokBodyDisc : DTok P := (7, [], none, [], 0)

/-- The token of the end of a construction (C1). -/
def tokBodyNil : DTok P := (6, [], none, [], 0)

/-- **A construction (C1) with a local tensor in its port round one disc**, on tokens. -/
def localT (p : List SItem) (l : STerm P) (td : TD P) : TD P :=
  ((1, [p], none, sTermLocals l, td.2) :: (Term.stoks l ++ (tokBodyDisc :: (td.1 ++ [tokBodyNil]))), td.2)

/-- **A wrap round a disc**, on tokens. -/
def wrapT (p X : List SItem) (chi : STerm P) (td : TD P) : TD P :=
  ((2, [p, X], none, [], sWLen Cat ws X + (td.2 + sWLen Cat ws X)) :: (Term.stoks chi ++ td.1),
    sWLen Cat ws X + (td.2 + sWLen Cat ws X))

/-- **A pairing in the front of a disc**, the port of the disc given, on tokens. -/
def pairT (dp L Y R : List SItem) (a : SPiece P) (td : TD P) : TD P :=
  ((4, [dp, L, Y, R], some a, [], sWLen Cat ws L + sWLen Cat ws R) :: td.1, sWLen Cat ws L + sWLen Cat ws R)

variable {Cat ws}

theorem tdOf_local (p : List SItem) (l : STerm P) (Δ : SDisc P) :
    tdOf Cat ws (.local p (some l) (.disc Δ .nil)) = localT p l (tdOf Cat ws Δ) := by
  simp [tdOf, localT, Disc.stoks, Body.stoks, sFrontLen, sBodyFrontLen, tokBodyDisc, tokBodyNil]

theorem tdOf_wrap (p X : List SItem) (chi : STerm P) (Δ : SDisc P) :
    tdOf Cat ws (.wrap p X chi Δ) = wrapT Cat ws p X chi (tdOf Cat ws Δ) := by
  simp [tdOf, wrapT, Disc.stoks, sFrontLen]

theorem tdOf_pairing (d : SDisc P) (L Y R : List SItem) (a : SPiece P) :
    tdOf Cat ws (.pairing d L Y R a) = pairT Cat ws d.port L Y R a (tdOf Cat ws d) := by
  simp [tdOf, pairT, Disc.stoks, sFrontLen]

/-! ## The constructions of the disc of the map of a rotated form -/

variable (Cat ws)

/-- The adjoint of the inclusion of the right side, on tokens. -/
def adjRT (sR sL : Option (SRotSide P)) (td : TD P) : TD P :=
  match sR with
  | none => td
  | some sp => localT (sLets Cat ws (colourPair Cat sp.side) ++ sSideTgt sL) (.tensor (.atom sp.adj) (.ident (sSideTgt sL))) td

/-- The adjoint of the inclusion of the left side, on tokens. -/
def adjLT (sR sL : Option (SRotSide P)) (td : TD P) : TD P :=
  match sL with
  | none => td
  | some sp => localT (sRotSideColours Cat ws sR ++ sLets Cat ws (colourPair Cat sp.side))
      (.tensor (.ident (sRotSideColours Cat ws sR)) (.atom sp.adj)) td

/-- The inclusion of the left side, on tokens. -/
def inclLT (sR sL : Option (SRotSide P)) (td : TD P) : TD P :=
  match sL with
  | none => td
  | some sp => localT (sRotSideColours Cat ws sR ++ sp.incl.src) (.tensor (.ident (sRotSideColours Cat ws sR)) (.atom sp.incl)) td

/-- The inclusion of the right side, on tokens. -/
def inclRT (sR sL : Option (SRotSide P)) (td : TD P) : TD P :=
  match sR with
  | none => td
  | some sp => localT (sp.incl.src ++ sSideSrc sL) (.tensor (.atom sp.incl) (.ident (sSideSrc sL))) td

/-- The wraps by a list of ports, on tokens. -/
def wrapsT (sR sL : Option (SRotSide P)) (D : List (ℕ × Bool)) (td : TD P) : TD P :=
  D.foldr (fun q td => wrapT Cat ws (sRotSideColours Cat ws sR ++ sRotSideColours Cat ws sL) [q] (sRotChi Cat ws sR sL q) td) td

/-- **The port of the disc inside the pairing** of the disc of the map of a rotated form. -/
def rotDPort (sR sL : Option (SRotSide P)) : List SItem :=
  match sR, sL with
  | some sp, _ => sp.incl.src ++ sSideSrc sL
  | none, some sp => sRotSideColours Cat ws none ++ sp.incl.src
  | none, none => sRotSideColours Cat ws none ++ sRotSideColours Cat ws none

/-- **The tokens of the disc of the map of a rotated form**, from the tokens of the disc of the map of the form. -/
def rotDiscT (sR sL : Option (SRotSide P)) (c₁ c₂ : List Item) (td : TD P) : TD P :=
  pairT Cat ws (rotDPort Cat ws sR sL) [] (dualPorts (Cat.ports ws c₁)) (Cat.ports ws c₂ ++ Cat.ports ws c₁)
    (sRotPairPiece Cat ws c₁)
    (inclRT sR sL (inclLT Cat ws sR sL (wrapsT Cat ws sR sL (rotPorts Cat ws c₁)
      (adjLT Cat ws sR sL (adjRT Cat ws sR sL td)))))

variable {Cat ws}

theorem tdOf_sAdjR (sR sL : Option (SRotSide P)) (Δ : SDisc P) :
    tdOf Cat ws (sAdjR Cat ws sR sL Δ) = adjRT Cat ws sR sL (tdOf Cat ws Δ) := by
  cases sR
  · rfl
  · exact tdOf_local _ _ _

theorem tdOf_sAdjL (sR sL : Option (SRotSide P)) (Δ : SDisc P) :
    tdOf Cat ws (sAdjL Cat ws sR sL Δ) = adjLT Cat ws sR sL (tdOf Cat ws Δ) := by
  cases sL
  · rfl
  · exact tdOf_local _ _ _

theorem tdOf_sInclL (sR sL : Option (SRotSide P)) (Δ : SDisc P) :
    tdOf Cat ws (sInclL Cat ws sR sL Δ) = inclLT Cat ws sR sL (tdOf Cat ws Δ) := by
  cases sL
  · rfl
  · exact tdOf_local _ _ _

theorem tdOf_sInclR (sR sL : Option (SRotSide P)) (Δ : SDisc P) :
    tdOf Cat ws (sInclR sR sL Δ) = inclRT sR sL (tdOf Cat ws Δ) := by
  cases sR
  · rfl
  · exact tdOf_local _ _ _

theorem tdOf_sRotWraps (sR sL : Option (SRotSide P)) :
    ∀ (D : List (ℕ × Bool)) (Δ : SDisc P), tdOf Cat ws (sRotWraps Cat ws sR sL D Δ) = wrapsT Cat ws sR sL D (tdOf Cat ws Δ)
  | [], _ => rfl
  | q :: D, Δ => by
      rw [sRotWraps, wrapsT, List.foldr_cons, List.foldr_cons, ← sRotWraps, ← wrapsT, tdOf_wrap, tdOf_sRotWraps sR sL D Δ]

theorem rotPortsList_ne_nil (c₁ : List Item) : rotPorts Cat ws c₁ ≠ [] := by
  unfold rotPorts
  split <;> simp_all

theorem port_sRotWraps (sR sL : Option (SRotSide P)) :
    ∀ (D : List (ℕ × Bool)) (Δ : SDisc P), D ≠ [] →
      (sRotWraps Cat ws sR sL D Δ).port = sRotSideColours Cat ws sR ++ sRotSideColours Cat ws sL
  | [], _, h => (h rfl).elim
  | q :: D, Δ, _ => rfl

theorem port_rotD (sR sL : Option (SRotSide P)) (c₁ : List Item) (Δ : SDisc P) :
    (sInclR sR sL (sInclL Cat ws sR sL (sRotWraps Cat ws sR sL (rotPorts Cat ws c₁) Δ))).port = rotDPort Cat ws sR sL := by
  cases sR <;> cases sL
  · exact port_sRotWraps _ _ _ _ (rotPortsList_ne_nil c₁)
  · rfl
  · rfl
  · rfl

/-- **The tokens of the disc of the map of a rotated form** are those of the disc of the map of the form inside fixed
tokens. -/
theorem tdOf_sRotDisc (sR sL : Option (SRotSide P)) (c₁ c₂ : List Item) (Δ : SDisc P) :
    tdOf Cat ws (sRotDisc Cat ws sR sL c₁ c₂ Δ) = rotDiscT Cat ws sR sL c₁ c₂ (tdOf Cat ws Δ) := by
  rw [sRotDisc, tdOf_pairing, port_rotD, tdOf_sInclR, tdOf_sInclL, tdOf_sRotWraps, tdOf_sAdjL, tdOf_sAdjR]
  rfl

/-! ## The fixed tokens do not depend on the disc inside -/

/-- Tokens with the lengths of the fronts forgotten. -/
def zeroToks (t : List (DTok P)) : List (DTok P) := t.map zeroLen

/-- **A change of tokens by fixed tokens before and after**, the lengths of the fronts forgotten. -/
def Frames (F : TD P → TD P) : Prop :=
  ∃ pre post : List (DTok P), ∀ td : TD P, zeroToks (F td).1 = pre ++ zeroToks td.1 ++ post

theorem frames_id : Frames (P := P) id := ⟨[], [], fun td => by simp⟩

theorem frames_comp {F G : TD P → TD P} (hF : Frames F) (hG : Frames G) : Frames (F ∘ G) := by
  obtain ⟨a, b, hf⟩ := hF
  obtain ⟨c, d, hg⟩ := hG
  exact ⟨a ++ c, d ++ b, fun td => by simp only [Function.comp_apply, hf, hg, List.append_assoc]⟩

theorem frames_localT (p : List SItem) (l : STerm P) : Frames (localT p l) :=
  ⟨zeroLen (1, [p], none, sTermLocals l, 0) :: zeroToks (Term.stoks l ++ [tokBodyDisc]), [zeroLen tokBodyNil],
    fun td => by simp [localT, zeroToks, zeroLen]⟩

theorem frames_wrapT (p X : List SItem) (chi : STerm P) : Frames (wrapT Cat ws p X chi) :=
  ⟨zeroLen (2, [p, X], none, [], 0) :: zeroToks (Term.stoks chi), [], fun td => by simp [wrapT, zeroToks, zeroLen]⟩

theorem frames_pairT (dp L Y R : List SItem) (a : SPiece P) : Frames (pairT Cat ws dp L Y R a) :=
  ⟨[zeroLen (4, [dp, L, Y, R], some a, [], 0)], [], fun td => by simp [pairT, zeroToks, zeroLen]⟩

theorem frames_wrapsT (sR sL : Option (SRotSide P)) : ∀ D : List (ℕ × Bool), Frames (wrapsT Cat ws sR sL D)
  | [] => frames_id
  | q :: D => by
      have e : wrapsT Cat ws sR sL (q :: D) =
          wrapT Cat ws (sRotSideColours Cat ws sR ++ sRotSideColours Cat ws sL) [q] (sRotChi Cat ws sR sL q) ∘
            wrapsT Cat ws sR sL D := by
        funext td; rfl
      rw [e]
      exact frames_comp (frames_wrapT _ _ _) (frames_wrapsT sR sL D)

theorem frames_rotDiscT (sR sL : Option (SRotSide P)) (c₁ c₂ : List Item) : Frames (rotDiscT Cat ws sR sL c₁ c₂) := by
  have e : rotDiscT Cat ws sR sL c₁ c₂ =
      pairT Cat ws (rotDPort Cat ws sR sL) [] (dualPorts (Cat.ports ws c₁)) (Cat.ports ws c₂ ++ Cat.ports ws c₁)
        (sRotPairPiece Cat ws c₁) ∘ inclRT sR sL ∘ inclLT Cat ws sR sL ∘ wrapsT Cat ws sR sL (rotPorts Cat ws c₁) ∘
        adjLT Cat ws sR sL ∘ adjRT Cat ws sR sL := by
    funext td; rfl
  rw [e]
  refine frames_comp (frames_pairT _ _ _ _ _) (frames_comp ?_ (frames_comp ?_ (frames_comp (frames_wrapsT _ _ _)
    (frames_comp ?_ ?_))))
  · cases sR
    · exact frames_id
    · exact frames_localT _ _
  · cases sL
    · exact frames_id
    · exact frames_localT _ _
  · cases sL
    · exact frames_id
    · exact frames_localT _ _
  · cases sR
    · exact frames_id
    · exact frames_localT _ _

/-! ## The data of the disc of the map of a rotated form -/

variable (Cat ws) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The data of the disc of the map of a rotated form** besides the disc of the map of the form: the two sides and
the two parts of the target items of the map of the form. -/
def rotMapData (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (tR tL j k i : ℕ) :
    Option (Option (SRotSide P) × Option (SRotSide P) × List Item × List Item) :=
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
            | some oR, some oL => some (oR.map (sRotSideOf Cat ws), oL.map (sRotSideOf Cat ws), cJ.1, cJ.2)
            | _, _ => none
          else none
      | _, _, _, _, _ => none
  | _, _, _ => none

variable {Cat ws}

theorem sRotMapDisc_eq (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (dJ : Option (SDisc P))
    (i tR tL j k : ℕ) :
    sRotMapDisc Cat ws leg K legs dJ i tR tL j k =
      dJ.bind fun Δ => (rotMapData Cat ws leg K legs tR tL j k i).map fun d => sRotDisc Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2 Δ := by
  cases dJ with
  | none => simp only [sRotMapDisc, Option.bind_none]
  | some Δ =>
      simp only [sRotMapDisc, rotMapData, Option.bind_some]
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
            (itemsWord ws cL.1) (itemsWord ws cLt.2) with _ | oL <;> rfl
      · rfl

/-! ## The measure of the parts -/

/-- The size of a list of tokens. -/
abbrev LS (t : List (DTok P)) : ℕ := (dtoksBits P).size t

theorem ls_mid (pre x post y : List (DTok P)) : LS (pre ++ x ++ post) + LS y = LS (pre ++ y ++ post) + LS x := by
  have h1 := listBitEncoding_size_append (dtokBits P) (pre ++ x) post
  have h2 := listBitEncoding_size_append (dtokBits P) pre x
  have h3 := listBitEncoding_size_append (dtokBits P) (pre ++ y) post
  have h4 := listBitEncoding_size_append (dtokBits P) pre y
  simp only [LS, dtoksBits]
  omega

/-- The disc put in the place of the disc of the map of the form to measure the rest. -/
def dummyDisc : SDisc P := .bend []

/-- The parts of a node with the dummy disc. -/
def dummyParts : SNodeParts P := ⟨some dummyDisc, none, none⟩

theorem tokSize0_some (t : List (DTok P)) : tokSize0 (some t) = LS (zeroToks t) + 1 := by
  simp [tokSize0, zeroToks, LS]

theorem frame_size {F : TD P → TD P} (hF : Frames F) (td td0 : TD P) :
    LS (zeroToks (F td).1) + LS (zeroToks td0.1) = LS (zeroToks (F td0).1) + LS (zeroToks td.1) := by
  obtain ⟨pre, post, h⟩ := hF
  rw [h, h]
  exact ls_mid _ _ _ _

theorem frames_body {F : TD P → TD P} (hF : Frames F) :
    Frames (fun td : TD P => (tokBodyDisc :: ((F td).1 ++ [tokBodyNil]), (F td).2)) := by
  obtain ⟨pre, post, h⟩ := hF
  exact ⟨zeroLen tokBodyDisc :: pre, post ++ [zeroLen tokBodyNil], fun td => by
    simp only [zeroToks, List.map_cons, List.map_append] at h ⊢
    rw [h]; simp⟩

theorem measure_rotDisc (sR sL : Option (SRotSide P)) (c₁ c₂ : List Item) (Δ : SDisc P) :
    partsMeasure Cat ws ⟨some (sRotDisc Cat ws sR sL c₁ c₂ Δ), some (.disc (sRotDisc Cat ws sR sL c₁ c₂ Δ) .nil), none⟩ ≤
      partsMeasure Cat ws ⟨some (sRotDisc Cat ws sR sL c₁ c₂ dummyDisc),
        some (.disc (sRotDisc Cat ws sR sL c₁ c₂ dummyDisc) .nil), none⟩ + tokSize0 (some (Disc.stoks Cat ws Δ)) := by
  have hF := frames_rotDiscT (Cat := Cat) (ws := ws) sR sL c₁ c₂
  have hd := frame_size hF (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
  have hb := frame_size (frames_body hF) (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
  have e1 : ∀ D : SDisc P, Disc.stoks Cat ws (sRotDisc Cat ws sR sL c₁ c₂ D) = (rotDiscT Cat ws sR sL c₁ c₂ (tdOf Cat ws D)).1 :=
    fun D => congrArg Prod.fst (tdOf_sRotDisc sR sL c₁ c₂ D)
  have e2 : ∀ D : SDisc P, Body.stoks Cat ws (.disc (sRotDisc Cat ws sR sL c₁ c₂ D) .nil) =
      tokBodyDisc :: ((rotDiscT Cat ws sR sL c₁ c₂ (tdOf Cat ws D)).1 ++ [tokBodyNil]) := by
    intro D; rw [← e1]; rfl
  simp only [partsMeasure, Option.map_some, Option.map_none, tokSize0_some, e1, e2]
  simp only [tokSize0, Option.map_none, optionBitEncoding_size_none]
  simp only [tdOf] at hd hb ⊢
  simp only [max_def]
  split_ifs <;> omega

/-- **The measure of the parts of the map of a rotated form is at most an own part and the measure of the parts of the
map of the form.** -/
theorem sRotMapParts_measure (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsMeasure Cat ws (sRotMapParts Cat K ws leg legs G senv i tR tL j k) ≤
      partsMeasure Cat ws (sRotMapParts Cat K ws leg legs G (fun _ => dummyParts) i tR tL j k) +
        partsMeasure Cat ws (senv j) := by
  simp only [sRotMapParts, sRotMapDisc_eq]
  rcases hd : (senv j).disc with _ | Δ
  · simp only [Option.bind_none]
    have : partsMeasure Cat ws (sNone (P := P)) ≤
        partsMeasure Cat ws (match (some dummyDisc).bind fun Δ => (rotMapData Cat ws leg K legs tR tL j k i).map
          fun d => sRotDisc Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2 Δ with
          | some Δ => ⟨some Δ, some (.disc Δ .nil), none⟩
          | none => sNone) := by
      simp only [partsMeasure, sNone]
      split <;> simp [tokSize0]
    exact le_trans this (Nat.le_add_right _ _)
  · simp only [Option.bind_some, dummyParts]
    rcases rotMapData Cat ws leg K legs tR tL j k i with _ | d
    · exact Nat.le_add_right _ _
    · simp only [Option.map_some]
      refine le_trans (measure_rotDisc d.1 d.2.1 d.2.2.1 d.2.2.2 Δ) (Nat.add_le_add_left ?_ _)
      simp only [partsMeasure, hd, Option.map_some]
      exact le_max_left _ _

/-! ## The number of tokens and the largest token -/

/-- The largest token of a list, the lengths of the fronts forgotten. -/
def mxz (t : List (DTok P)) : ℕ := ((zeroToks t).map fun x => (dtokBits P).size x).foldr max 0

theorem foldr_max_append (a b : List ℕ) : (a ++ b).foldr max 0 = max (a.foldr max 0) (b.foldr max 0) := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih, max_assoc]

theorem zeroLen_zeroLen (x : DTok P) : zeroLen (zeroLen x) = zeroLen x := rfl

theorem zeroToks_zeroToks (t : List (DTok P)) : zeroToks (zeroToks t) = zeroToks t := by
  simp [zeroToks, Function.comp_def, zeroLen_zeroLen]

theorem mxz_eq_payMax (t : List (DTok P)) : mxz t = payMax (some t) := by
  simp [mxz, payMax, zeroToks, List.map_map, Function.comp_def]

theorem frame_count {F : TD P → TD P} (hF : Frames F) (td td0 : TD P) :
    (F td).1.length + td0.1.length = (F td0).1.length + td.1.length := by
  obtain ⟨pre, post, h⟩ := hF
  have h1 := congrArg List.length (h td)
  have h2 := congrArg List.length (h td0)
  simp only [zeroToks, List.length_map, List.length_append] at h1 h2
  omega

theorem frame_mxz {F : TD P → TD P} (hF : Frames F) (td td0 : TD P) :
    mxz (F td).1 ≤ mxz (F td0).1 + mxz td.1 := by
  obtain ⟨pre, post, h⟩ := hF
  have e : ∀ t, mxz (F t).1 = max (((zeroToks pre).map fun x => (dtokBits P).size x).foldr max 0)
      (max (mxz t.1) (((zeroToks post).map fun x => (dtokBits P).size x).foldr max 0)) := by
    intro t
    have := congrArg zeroToks (h t)
    rw [zeroToks_zeroToks] at this
    simp only [mxz]
    rw [this]
    simp only [zeroToks, List.map_append, foldr_max_append]
    simp only [List.map_map, Function.comp_def, zeroLen_zeroLen]
    exact max_assoc _ _ _
  rw [e, e]
  omega

/-- **The number of tokens of the parts of the map of a rotated form is at most an own part and that of the parts of
the map of the form.** -/
theorem sRotMapParts_count (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsCount Cat ws (sRotMapParts Cat K ws leg legs G senv i tR tL j k) ≤
      partsCount Cat ws (sRotMapParts Cat K ws leg legs G (fun _ => dummyParts) i tR tL j k) +
        partsCount Cat ws (senv j) := by
  simp only [sRotMapParts, sRotMapDisc_eq]
  rcases hd : (senv j).disc with _ | Δ
  · simp only [Option.bind_none]
    simp [partsCount, sNone, tokCount]
  · simp only [Option.bind_some, dummyParts]
    rcases rotMapData Cat ws leg K legs tR tL j k i with _ | d
    · simp [partsCount, sNone, tokCount]
    · simp only [Option.map_some]
      have hF := frames_rotDiscT (Cat := Cat) (ws := ws) d.1 d.2.1 d.2.2.1 d.2.2.2
      have hc := frame_count hF (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
      have e1 : ∀ D : SDisc P, Disc.stoks Cat ws (sRotDisc Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2 D) =
          (rotDiscT Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2 (tdOf Cat ws D)).1 :=
        fun D => congrArg Prod.fst (tdOf_sRotDisc _ _ _ _ D)
      have hj : (Disc.stoks Cat ws Δ).length ≤ partsCount Cat ws (senv j) := by
        simp only [partsCount, hd, Option.map_some, tokCount, Option.getD_some]
        exact le_max_left _ _
      generalize partsCount Cat ws (senv j) = E at hj ⊢
      simp only [partsCount, tokCount, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
        Body.stoks, e1, List.length_cons, List.length_append, List.length_nil]
      simp only [tdOf] at hc ⊢
      simp only [max_def]
      split_ifs <;> omega

/-- **The largest token of the parts of the map of a rotated form is at most an own part and that of the parts of the
map of the form.** -/
theorem sRotMapParts_pay (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsPay Cat ws (sRotMapParts Cat K ws leg legs G senv i tR tL j k) ≤
      partsPay Cat ws (sRotMapParts Cat K ws leg legs G (fun _ => dummyParts) i tR tL j k) +
        partsPay Cat ws (senv j) := by
  simp only [sRotMapParts, sRotMapDisc_eq]
  rcases hd : (senv j).disc with _ | Δ
  · simp only [Option.bind_none]
    simp [partsPay, sNone, payMax]
  · simp only [Option.bind_some, dummyParts]
    rcases rotMapData Cat ws leg K legs tR tL j k i with _ | d
    · simp [partsPay, sNone, payMax]
    · simp only [Option.map_some]
      have hF := frames_rotDiscT (Cat := Cat) (ws := ws) d.1 d.2.1 d.2.2.1 d.2.2.2
      have hd1 := frame_mxz hF (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
      have hb1 := frame_mxz (frames_body hF) (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
      dsimp only at hb1
      have e1 : ∀ D : SDisc P, Disc.stoks Cat ws (sRotDisc Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2 D) =
          (rotDiscT Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2 (tdOf Cat ws D)).1 :=
        fun D => congrArg Prod.fst (tdOf_sRotDisc _ _ _ _ D)
      have e2 : ∀ D : SDisc P, Body.stoks Cat ws (.disc (sRotDisc Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2 D) .nil) =
          tokBodyDisc :: ((rotDiscT Cat ws d.1 d.2.1 d.2.2.1 d.2.2.2 (tdOf Cat ws D)).1 ++ [tokBodyNil]) := by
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

/-- The parts of the map of a rotated form have no local tensor in their port. -/
theorem sRotMapParts_port (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsPort (sRotMapParts Cat K ws leg legs G senv i tR tL j k) = 0 := by
  unfold sRotMapParts
  split <;> rfl

end SymPlGH.Paper.Section14Record
