module

public import SymPlGH.Paper.Section14PlusRotRegroupCore
public import SymPlGH.Paper.Section14PlusRotRegroupPlusSeams
public import SymPlGH.Paper.Section14PlusRotRunShapes
public import SymPlGH.Paper.Section14PlusRunRecordFacts
public import SymPlGH.Paper.Section14PlusRotSideChainProof

/-!
# The conditions of the regrouping at the expansion (proof of Lemma 14.36, with Lemma 14.43)

At a map of a rotated form of a record, read with the legs of the discs, at the data of the summed terms of the
expansion (`plusPTData`):

* a side that is a map `β` has one wire in its source and in its target, so the strings of its items are those of its
  inclusion and its adjoint, all listed (`side_words`); its inclusion and its adjoint have their keys, their words, are
  right-linear, commute with the left action and keep the permutation of their words (`side_plus`);
* the ports of the first items of the target of the map are not empty, so the ports wrapped are the dual ports
  (`rotPorts_eq_dualPorts`), the cups agree, and the cap of the leaves of a string is its cap (`deq_capLeaves_plus`);
* so the conditions of the regrouping hold (`rotRegroupHyps_plus`), as do the words round the disc of the map
  (`rotInFacts_plus`), and the disc with the seams agrees with its regrouping for every disc of the map and all keys
  (`rotRegroup_plus`, and `rotRegroup_run` at the closed record of an outcome of the run).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem dualPorts_dualPorts (l : List (ℕ × Bool)) : dualPorts (dualPorts l) = l := by
  simp [dualPorts, List.map_reverse, Function.comp_def]

variable {Cat ws}

theorem outWord_of_eq {c : CExpr P.R.signature} {V V' : List (Fin P.R.letters)} (h : OutWord Cat ws c V)
    (e : V = V') : OutWord Cat ws c V' := e ▸ h

/-- **The strings of the items of a side**: those of its inclusion and its adjoint, all listed. -/
theorem side_words {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit} {i ji ja : ℕ} {Yf : Word}
    {lS lT : List Item} {o : Option (RotSide P)}
    (hS : SideSpec Cat ws leg K i ji ja Yf (itemsWord ws lS) (itemsWord ws lT) o)
    (hw : (∀ sp, o = some sp → ∃ a b, lS = [.wire a] ∧ lT = [.wire b]) ∧ (o = none → lS = [] ∧ lT = [])) :
    Cat.Listed (rotSideColours Cat o) ∧ Cat.Listed (sideSrc o) ∧ Cat.Listed (sideTgt o) ∧
      lw (P := P) (Cat.pws ws (Cat.ports ws lS)) = lw (sideSrc o) ∧
      lw (P := P) (Cat.pws ws (Cat.ports ws lT)) = lw (sideTgt o) := by
  rcases o with _ | sp
  · obtain ⟨rfl, rfl⟩ := hw.2 rfl
    simp [rotSideColours, sideSrc, sideTgt, PlusCatalogue.ports, PlusCatalogue.pws]
  · obtain ⟨a', b', rfl, rfl⟩ := hw.1 sp rfl
    obtain ⟨a, b, N, x, y, hu, hv, -, -, -, -, -, -, -, -, rfl⟩ := hS
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, Item.word, List.append_nil, List.cons.injEq,
      and_true] at hu hv
    subst hu hv
    have hla : Cat.Listed (Cat.wl a') := fun x hx => Cat.wl_listed a' x hx
    have hlb : Cat.Listed (Cat.wl b') := fun x hx => Cat.wl_listed b' x hx
    have e : ∀ c, Cat.ports ws [Item.wire c] = leafPorts Cat ws (Cat.wl c) := fun c => by
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, leafPorts]
    refine ⟨listed_colourPair Cat _, hla, hlb, ?_, ?_⟩
    · rw [e, pws_leafPorts _ hla]; rfl
    · rw [e, pws_leafPorts _ hlb]; rfl

end Generic

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

/-- **The cap of the leaves of the string of a list of ports is its cap** at the expansion, under the hypotheses on
the pieces. -/
theorem deq_capLeaves_plus (Cat : PlusCatalogue (plusDataAt X R ex)) {ws : WordProgram} {dimE : ℕ → ℕ}
    (h : PieceHyps Cat ws dimE) (ps : List (ℕ × Bool)) :
    DEq (plusPTData X R ex) (plusDataAt X R ex).X (Cat.plusProgram ws) (Cat.capPorts ws ps) []
      (Cat.capPorts ws (leafPorts Cat ws (Cat.pws ws ps))) [] := by
  have hl := h.listed
  have hL : Cat.Listed (Cat.pws ws ps) := h.pws ps
  have c1 := cden_capPorts h ps
  have c2 := cden_capPorts h (leafPorts Cat ws (Cat.pws ws ps))
  rw [pws_leafPorts _ hL] at c2
  have hF := freeOK_plus_of_cden (plusVarCount_capPorts Cat ws _) (plusVarCount_capPorts Cat ws _) c1 c2
  obtain ⟨E, ps₁, hE⟩ := PlusCatalogue.typed_capPorts hl ps
  obtain ⟨E', ps₂, hE'⟩ := PlusCatalogue.typed_capPorts hl (leafPorts Cat ws (Cat.pws ws ps))
  obtain ⟨hu, hv, hval⟩ := hF.2.2 _ _ _ _ _ _ _ _ hE hE'
  exact deq_free hE hE' hu hv hval

end Plus

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (K : RecordKit) {r : Record}

set_option hygiene false in
local notation "𝐃𝐭" => plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐏" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐂" => concreteCat X
set_option hygiene false in
local notation "𝐋𝐠" => Record.discLeg (concreteCat X) K r

set_option maxHeartbeats 4000000 in
/-- **The inclusion and the adjoint of a side that is a map `β`** at a map of a rotated form, with the keys of the
disc (`rotSideInclKeys`, `rotSideAdjKeys`): their keys fit, they have their words, are right-linear, commute with the
left action and keep the permutation of their words, at the expansion. -/
theorem side_plus {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) {ji ja : ℕ} (hji : ji < 2)
    (hja : 2 ≤ ja) {Yf uS uT : Word} {sp : RotSide 𝐏} (hS : SideSpec 𝐂 r.program 𝐋𝐠 K i ji ja Yf uS uT (some sp))
    (s : Bool) (n : ℕ) :
    KOk (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr (rotSideInclKeys 𝐋𝐠 i ji s n (some sp)) ∧
      Words (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr (lw sp.incl.src) (lw (rotSideColours 𝐂 (some sp))) ∧
      RLc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr (rotSideInclKeys 𝐋𝐠 i ji s n (some sp)) ∧
      LCc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr (rotSideInclKeys 𝐋𝐠 i ji s n (some sp)) ∧
      UTc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr ∧
      KOk (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr (rotSideAdjKeys 𝐋𝐠 i ja (some sp)) ∧
      Words (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr (lw (rotSideColours 𝐂 (some sp))) (lw sp.adj.tgt) ∧
      RLc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr (rotSideAdjKeys 𝐋𝐠 i ja (some sp)) ∧
      LCc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr (rotSideAdjKeys 𝐋𝐠 i ja (some sp)) ∧
      UTc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr := by
  have he := exprs_of_getD hi
  obtain ⟨kc, ka⟩ := side_keyedL 𝐂 hi hji hja hS s n
  have kI : KOk (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr (rotSideInclKeys 𝐋𝐠 i ji s n (some sp)) :=
    kOk_of_count (by rw [plusVarCount_eq_length]; simpa [sideLeaves] using kc.1.symm)
  have kA : KOk (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr (rotSideAdjKeys 𝐋𝐠 i ja (some sp)) :=
    kOk_of_count (by rw [plusVarCount_eq_length]; simpa [sideLeaves] using ka.1.symm)
  have SP := sidePieces_plus K he hji hja hS
  have l2 := SP.2.1 _ kI
  have l1 := SP.2.2.2.2.1 _ kA
  obtain ⟨-, rI, lI⟩ := SP.1 _ l2
  obtain ⟨-, rA, lA⟩ := SP.2.2.2.1 _ l1
  obtain ⟨a, b, N, x, y, -, -, -, -, hwa, -, -, hwb, hx, hy, rfl⟩ := hS
  have wI := (inclOcc_plus K he hji hwa hx _ l2).2.1
  have wA := (adjOcc_plus K he hja hwb hy _ l1).2.1
  refine ⟨kI, Section14Composite.Words.of_eq wI (by simp [hwa]) rfl, rI, lI, SP.2.2.1, kA,
    Section14Composite.Words.of_eq wA rfl (by simp [hwb]), rA, lA,
    SP.2.2.2.2.2⟩

set_option maxHeartbeats 4000000 in
/-- **The conditions of the regrouping at the expansion** (`RotRegroupHyps`) at a map of a rotated form of a record,
read with the legs of the discs, for every choice of the data that define the disc with the seams, with keys of the
disc of the map as many as its variables and the disc of the map starting at the targets of the sides. -/
theorem rotRegroupHyps_plus {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) {dimE : ℕ → ℕ}
    (hP : PieceHyps 𝐂 r.program dimE) (hrs : r.RotSides) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    (hrot : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (cands : Bool → List Letter) (jA jI : Bool → ℕ → ℕ) (dJ : Disc Letter (Section14Composite.Piece 𝐏))
    (dk : List PlusVarKey) (lR lL lJ cJ cR cL cLt cRt : List Item × List Item) (oR oL : Option (RotSide 𝐏))
    (ss : List (Option (RotSide 𝐏) × Option (RotSide 𝐏)))
    (hdk : dk.length = plusVarCount (flatten 𝐂 r.program (dJ.term (plusKinds 𝐂 r.program))))
    (hin : InWord (Cat := 𝐂) (ws := r.program) (flatten 𝐂 r.program (dJ.term (plusKinds 𝐂 r.program)))
      (lw (sideTgt oR ++ sideTgt oL)))
    (e1 : r.exprLegs K tR = some lR) (e2 : r.exprLegs K tL = some lL) (e3 : r.exprLegs K j = some lJ)
    (f1 : splitItems r.program k lJ.2 = some cJ)
    (f2 : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR)
    (f3 : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL)
    (f4 : splitItems r.program k lL.2 = some cLt) (f5 : splitItems r.program k lR.2 = some cRt)
    (hn : cJ.1.all (itemIsNode r.program) = true)
    (hoR : rotSidePieces 𝐂 r.program 𝐋𝐠 K i 0 3
      (WordNode.dualWord ((𝐂).pws r.program ((𝐂).ports r.program cJ.1))) (itemsWord r.program cR.1)
      (itemsWord r.program cRt.2) = some oR)
    (hoL : rotSidePieces 𝐂 r.program 𝐋𝐠 K i 1 2
      (WordNode.dualWord ((𝐂).pws r.program ((𝐂).ports r.program cJ.1))) (itemsWord r.program cL.1)
      (itemsWord r.program cLt.2) = some oL)
    (hss : seamsOf 𝐂 r.program 𝐋𝐠 cands i oR oL (rotPorts 𝐂 r.program cJ.1) 1
      ((rotPorts 𝐂 r.program cJ.1).length - 1) = some ss) :
    RotRegroupHyps 𝐂 r.program 𝐃𝐭 oR oL ss cJ.1 cJ.2 cR cL cLt dJ
      (rotSideInclKeys 𝐋𝐠 i 0 true ((𝐂).ports r.program cJ.1).length oR)
      (rotSideInclKeys 𝐋𝐠 i 1 false ((𝐂).ports r.program cJ.1).length oL)
      (rotSideAdjKeys 𝐋𝐠 i 2 oL) (rotSideAdjKeys 𝐋𝐠 i 3 oR) dk
      (seamKA i jA true) (seamKI i jI true) (seamKA i jA false) (seamKI i jI false) := by
  have he := exprs_of_getD hi
  have hnode : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt := ⟨hi, lR, lL, lJ, e1, e2, e3, f1, f2, f3, f4, f5, hn⟩
  have sR := rotSidePieces_spec 𝐂 r.program 𝐋𝐠 hoR
  have sL := rotSidePieces_spec 𝐂 r.program 𝐋𝐠 hoL
  have hwire := rotSide_wire 𝐂 K hrs hne hrot cJ cR cL cLt cRt hnode oR oL sR sL
  have hpne := rotNodeAt_ports_ne_nil 𝐂 K hrs hne hnode
  obtain ⟨aR, -, -, wSR, -⟩ := side_words sR hwire.1
  obtain ⟨aL, sLl, tLl, wSL, wTL⟩ := side_words sL hwire.2
  obtain ⟨-, hcons⟩ := seamsOf_length_sides 𝐂 r.program 𝐋𝐠 cands i oR oL _ _ 1 ss hss
  have hQ := rotPorts_eq_dualPorts 𝐂 r.program hpne
  exact
    { passLeft := (plusPTData_readerLaws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).passLeft
      cups := cupsOK_plus 𝐂 r.program hP.listed
      wraps := wrapsOK_plus K he hP cands hn oR oL hss _ _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      listAR := aR
      listAL := aL
      listSL := sLl
      listTL := tLl
      inclR := fun sp hsp => by
        subst hsp
        obtain ⟨k1, w1, r1, -⟩ := side_plus K hi (by decide) (by decide) sR true ((𝐂).ports r.program cJ.1).length
        exact ⟨k1, w1, r1⟩
      inclL := fun sp hsp => by
        subst hsp
        obtain ⟨k1, w1, r1, l1, u1, -⟩ := side_plus K hi (by decide) (by decide) sL false
          ((𝐂).ports r.program cJ.1).length
        exact ⟨k1, w1, r1, l1, u1⟩
      adjL := fun sp hsp => by
        subst hsp
        obtain ⟨-, -, -, -, -, k1, w1, -, l1, u1⟩ := side_plus K hi (by decide) (by decide) sL false 0
        exact ⟨k1, w1, l1, u1⟩
      adjR := fun sp hsp => by
        subst hsp
        obtain ⟨-, -, -, -, -, k1, w1, -⟩ := side_plus K hi (by decide) (by decide) sR true 0
        exact ⟨k1, inWord_of_words w1⟩
      mapK := kOk_of_count hdk
      mapIn := hin
      chainL := chainL_plus K he cands cJ.1 oR oL hss _ _ (fun _ => ⟨rfl, rfl⟩)
      chainR := chainR_plus K he cands cJ.1 oR oL hss _ _ (fun _ => ⟨rfl, rfl⟩)
      noneL := fun hL => ⟨fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact (hcons y hy).2.mpr hL, fun q _ => hP.pws [q]⟩
      noneR := fun hR => ⟨fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact (hcons y hy).1.mpr hR, fun q _ => hP.pws [q]⟩
      wordQp := by rw [hQ]
      wordPp := by rw [hQ, dualPorts_dualPorts]
      wordNR := wSR
      wordNRL := by
        rw [← wSR, ← wSL]
        simp [PlusCatalogue.ports, PlusCatalogue.pws, List.flatMap_append]
      wordML := wTL
      wordR2 := by
        rw [hQ, dualPorts_dualPorts]
        simp [PlusCatalogue.pws, List.flatMap_append]
      wordRt := by
        rw [hQ, dualPorts_dualPorts]
        simp
      listRt := PlusCatalogue.listed_append.mpr ⟨hP.pws _, hP.pws _⟩
      ecups := by
        rw [hQ]
        exact DEq.refl _ _
      ecap := deq_capLeaves_plus 𝐂 hP _ }

set_option maxHeartbeats 4000000 in
/-- **The words round the disc of the map of a rotated form at the expansion** (`RotInFacts`). -/
theorem rotInFacts_plus {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) {dimE : ℕ → ℕ}
    (hP : PieceHyps 𝐂 r.program dimE) (hrs : r.RotSides) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    (hrot : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (cands : Bool → List Letter) (lR lL lJ cJ cR cL cLt cRt : List Item × List Item) (oR oL : Option (RotSide 𝐏))
    (ss : List (Option (RotSide 𝐏) × Option (RotSide 𝐏)))
    (e1 : r.exprLegs K tR = some lR) (e2 : r.exprLegs K tL = some lL) (e3 : r.exprLegs K j = some lJ)
    (f1 : splitItems r.program k lJ.2 = some cJ)
    (f2 : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR)
    (f3 : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL)
    (f4 : splitItems r.program k lL.2 = some cLt) (f5 : splitItems r.program k lR.2 = some cRt)
    (hn : cJ.1.all (itemIsNode r.program) = true)
    (hoR : rotSidePieces 𝐂 r.program 𝐋𝐠 K i 0 3
      (WordNode.dualWord ((𝐂).pws r.program ((𝐂).ports r.program cJ.1))) (itemsWord r.program cR.1)
      (itemsWord r.program cRt.2) = some oR)
    (hoL : rotSidePieces 𝐂 r.program 𝐋𝐠 K i 1 2
      (WordNode.dualWord ((𝐂).pws r.program ((𝐂).ports r.program cJ.1))) (itemsWord r.program cL.1)
      (itemsWord r.program cLt.2) = some oL)
    (hss : seamsOf 𝐂 r.program 𝐋𝐠 cands i oR oL (rotPorts 𝐂 r.program cJ.1) 1
      ((rotPorts 𝐂 r.program cJ.1).length - 1) = some ss) :
    RotInFacts 𝐂 r oR oL ss cJ.1 cLt := by
  have he := exprs_of_getD hi
  have hnode : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt := ⟨hi, lR, lL, lJ, e1, e2, e3, f1, f2, f3, f4, f5, hn⟩
  have sR := rotSidePieces_spec 𝐂 r.program 𝐋𝐠 hoR
  have sL := rotSidePieces_spec 𝐂 r.program 𝐋𝐠 hoL
  have hwire := rotSide_wire 𝐂 K hrs hne hrot cJ cR cL cLt cRt hnode oR oL sR sL
  have hpne := rotNodeAt_ports_ne_nil 𝐂 K hrs hne hnode
  obtain ⟨aR, -, -, -, -⟩ := side_words sR hwire.1
  obtain ⟨-, -, tLl, -, wTL⟩ := side_words sL hwire.2
  obtain ⟨-, hcons⟩ := seamsOf_length_sides 𝐂 r.program 𝐋𝐠 cands i oR oL _ _ 1 ss hss
  have hQ := rotPorts_eq_dualPorts 𝐂 r.program hpne
  have outR : ∀ sp, oR = some sp → OutWord 𝐂 r.program sp.adj.expr (lw sp.adj.tgt) := by
    rintro sp rfl
    exact outWord_of_words (side_plus K hi (by decide) (by decide) sR true 0).2.2.2.2.2.2.1
  refine
    { listAR := aR
      listTL := tLl
      outR := outR
      outL := fun sp hsp => by
        subst hsp
        exact outWord_of_words (side_plus K hi (by decide) (by decide) sL false 0).2.2.2.2.2.2.1
      noneNN := fun hR hL => ⟨fun x hx => Prod.ext ((hcons x hx).1.mpr hR) ((hcons x hx).2.mpr hL),
        fun q _ => hP.pws [q]⟩
      sideR := ?_
      wordML := wTL }
  rcases oR with _ | sp
  · exact outWord_of_eq (outWord_of_words (words_idPortsP 𝐂 r.program _)) (by simp [sideTgt])
  · have hc := (chainR_plus K he cands cJ.1 _ oL hss (seamKA i seamCtrA true) (seamKI i seamCtrI true)
      (fun _ => ⟨rfl, rfl⟩) sp rfl).1
    have h := outWord_rotChainE sp.side sp.adj (outR sp rfl) sp.incl _ _ hc (rotPorts_ne_nil 𝐂 r.program cJ.1)
    exact outWord_of_eq h (by rw [hQ]; rfl)

set_option maxHeartbeats 4000000 in
/-- **The regrouping at a map of a rotated form of a record at the expansion** (Lemma 14.43, the disc of the map of a
form), read with the legs of the discs: for every disc of the map and all keys, the summed terms at the unit of the disc
with the seams and of its regrouping agree. -/
theorem rotRegroup_plus {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) {dimE : ℕ → ℕ}
    (hP : PieceHyps 𝐂 r.program dimE) (hrs : r.RotSides) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    (hrot : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (cands : Bool → List Letter) (jA jI : Bool → ℕ → ℕ) :
    ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece 𝐏)) (dk : List PlusVarKey) (c : CExpr (𝐏).R.signature),
      rotMapDisc' 𝐂 r.program 𝐋𝐠 cands K (r.exprLegs K) (some dJ) i tR tL j k = some Δ' →
      rotMapRegrouped 𝐂 r.program 𝐋𝐠 cands K (r.exprLegs K) (some dJ) i tR tL j k = some c →
      ∀ ρ α,
        (𝐃𝐭).denC (𝐏).X ((𝐂).plusProgram r.program) ρ (flatten 𝐂 r.program (Δ'.term (plusKinds 𝐂 r.program))) α
            (rotDiscKeysS 𝐂 r.program 𝐋𝐠 K (r.exprLegs K) jA jI i tR tL j k dk) =
          (𝐃𝐭).denC (𝐏).X ((𝐂).plusProgram r.program) ρ c α
            (rotRegroupedKeys 𝐂 r.program 𝐋𝐠 K (r.exprLegs K) jA jI i tR tL j k dk) :=
  rotRegroup_core 𝐂 K r 𝐃𝐭 cands jA jI hi
    (fun dJ dk lR lL lJ cJ cR cL cLt cRt oR oL ss hdk hin e1 e2 e3 f1 f2 f3 f4 f5 hn hoR hoL hss =>
      rotRegroupHyps_plus K hi hP hrs hne hrot cands jA jI dJ dk lR lL lJ cJ cR cL cLt cRt oR oL ss hdk hin
        e1 e2 e3 f1 f2 f3 f4 f5 hn hoR hoL hss)
    (fun lR lL lJ cJ cR cL cLt cRt oR oL ss e1 e2 e3 f1 f2 f3 f4 f5 hn hoR hoL hss =>
      rotInFacts_plus K hi hP hrs hne hrot cands lR lL lJ cJ cR cL cLt cRt oR oL ss e1 e2 e3 f1 f2 f3 f4 f5 hn hoR
        hoL hss)

end Kit

section Run

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
/-- The kit of the record. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
set_option hygiene false in
/-- The legs of the discs. -/
local notation "𝐥𝐠" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
/-- The keys of the maps of rotated forms in the disc with the seams. -/
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI

set_option maxHeartbeats 4000000 in
/-- **The regrouping at every map of a rotated form of the closed record of an outcome of the run** (the input `hRG`
of the step of the simulation at the maps of rotated forms, Lemma 14.36 with Lemma 14.43). -/
theorem rotRegroup_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∀ i tR tL j k, r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
      ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
        (dk : List PlusVarKey) (c : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature),
      rotMapDisc' (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) 𝐊 (r.exprLegs 𝐊) (some dJ) i tR tL j k = some Δ' →
      rotMapRegrouped (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) 𝐊 (r.exprLegs 𝐊) (some dJ) i tR tL j k = some c →
      ∀ ρ α,
        (plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (flatten (concreteCat X) r.program (Δ'.term (plusKinds (concreteCat X) r.program))) α
            (𝐫𝐃 i tR tL j k dk) =
          (plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ c α
            (rotRegroupedKeys (concreteCat X) r.program 𝐥𝐠 𝐊 (r.exprLegs 𝐊) seamCtrA seamCtrI i tR tL j k dk) := by
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  intro i tR tL j k hi
  exact rotRegroup_plus 𝐊 hi hF.value.pieces hF.value.rots hinv.wordsNonempty
    (fun W w => recordTransport_inv_shape X W w) (plusSeamCands X) seamCtrA seamCtrI

end Run

end SymPlGH.Paper.Section14Composite
