module

public import SymPlGH.Paper.Section14CompositeNodesValid
public import SymPlGH.Paper.Section14RecordPlusValueSides
public import SymPlGH.Paper.Section14RecordPlusValueRot
public import SymPlGH.Paper.Section14RecordPlusValue

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value of the disc of the map of a rotated form, at a node (Section 14.10, Lemma 14.43, 'The map of a form')

A side of the rotation reads its two maps `β`: the identity for the identity of the string of a node, and the
inclusion, the crossings of the colour and the dual colour with the string, and the adjoint of the inclusion for the
inverse map `β` past a wire spelled as a dual bank current (`side_reads`, by the laws `KitAtBent` and `KitBetaLaw`).
The term of the disc of the node `.rotMap tR tL j k` then has a value that the node reads with its scalar
(`rotMap_value`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record}

/-- **The laws of the kit for the discs of the rotated forms**: the map `β` through the crossings of the colour
(`KitBetaLaw`), the crossings with a concatenation of old strings (`CrossAppendLaw`), and the colour wires are the
undualled colour letters. -/
def RotLaws (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit) : Prop :=
  KitBetaLaw Cat dimE K ∧ CrossAppendLaw Cat dimE (OldWord Cat) ∧ ∀ s, (Cat.colour s).2 = false

/-- **A side of a rotation reads its map `β`** through the inclusion, the crossings and the adjoint, for the string
`Yf` of the node `p` that it passes. -/
theorem side_reads (H : ValueHyps Cat dimE K wk m leg r) (hβ : KitBetaLaw Cat dimE K)
    (hcol : ∀ s, (Cat.colour s).2 = false) {i t k p : ℕ} (ht : t < r.exprs.length)
    (hk : (r.program.word p).length = k)
    (hside : r.exprs[t]? = some (.ident p) ∨ ∃ w, r.exprs[t]? = some (.transport p w true))
    {lt : List Item × List Item} (hlt : r.exprLegs K t = some lt) {cS cT : List Item × List Item}
    (hcS : splitItems r.program ((itemsWord r.program lt.1).length - k) lt.1 = some cS)
    (hcT : splitItems r.program k lt.2 = some cT) {ji ja : ℕ} {o : Option (RotSide P)}
    (hspec : SideSpec Cat r.program leg K i ji ja (Cat.flatW (r.program.word p)) (itemsWord r.program cS.1)
      (itemsWord r.program cT.2) o) :
    (nodeValue K r t).ReadsN dimE wk 1 (betaV dimE (Cat.flatW (r.program.word p))
      (inclV (pieceVal (Cat.plusProgram r.program)) o) (sideCrossV Cat dimE o (Cat.flatW (r.program.word p)))
      (adjV (pieceVal (Cat.plusProgram r.program)) o)) := by
  have KD := H.laws.dims
  have hP := H.pieces
  have hV := nodeValue_eq K r t ht
  have hL := exprLegs_eq K r t ht
  rw [hlt] at hL
  set Y := Cat.flatW (r.program.word p) with hY
  have hYe : Y = expandW wk (r.program.word p) := flatW_eq KD.wl _
  rcases hside with he | ⟨w, he⟩
  · -- the identity of the string of `p`
    have he' : r.exprs[t] = .ident p := by rw [List.getElem?_eq_getElem ht] at he; exact Option.some.inj he
    rw [he'] at hL hV
    simp only [ENode.legs, Option.some.injEq] at hL
    subst hL
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, hk, Nat.sub_self,
      splitItems_zero] at hcS
    cases hcS
    cases o with
    | some sp =>
        obtain ⟨a, -, -, -, -, h1, -⟩ := hspec
        simp [itemsWord] at h1
    | none =>
        rw [hV]
        simp only [ENode.value]
        refine (readsN_idOn (dimE := dimE) (wk := wk) (r.program.word p)).of_eqOn_datum ?_
        rw [← hYe]
        refine NVal.EqOn.symm ?_
        simp only [betaV, inclV, adjV, sideCrossV]
        refine (NVal.EqOn.comp (NVal.unit_tensor_eqOn _) (NVal.EqOn.comp (NVal.EqOn.refl _)
          (NVal.tensor_unit_eqOn _) (by simp [NVal.tensor, NVal.idOn])) (by simp [NVal.tensor, NVal.idOn, NVal.comp])).trans ?_
        exact (NVal.EqOn.comp (NVal.EqOn.refl _) (comp_idOn_left' (NVal.idOn Y) rfl) rfl).trans
          (comp_idOn_left' _ rfl)
  · -- the inverse map `β` of the string of `p` past the wire `w`
    have he' : r.exprs[t] = .transport p w true := by
      rw [List.getElem?_eq_getElem ht] at he; exact Option.some.inj he
    rw [he'] at hL hV
    simp only [ENode.value] at hV
    obtain ⟨hsrc, -⟩ := H.laws.transport (r.program.word p) w true
    simp only [↓reduceIte] at hsrc
    simp only [ENode.legs, Option.some.injEq] at hL
    subst hL
    have hS1 : kitItems r.program p false (K.transport (r.program.word p) w true).src =
        [Item.wire (K.wire w), Item.node p false] := by
      rw [hsrc]; simp [kitItems]
    simp only [Bool.not_true] at hcS hcT
    rw [hS1] at hcS
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, hk, List.length_cons,
      List.singleton_append, Nat.add_sub_cancel_left, splitItems, one_ne_zero, ↓reduceIte, List.length_singleton,
      le_refl, Nat.sub_self, splitItems_zero, Option.map_some] at hcS
    cases hcS
    cases o with
    | none =>
        obtain ⟨h1, -⟩ := hspec
        simp [itemsWord, Item.word] at h1
    | some sp =>
    obtain ⟨a, b, N, x, y, ha, hb, -, -, hN, hbk, hrt, -, hx, hy, rfl⟩ := hspec
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, List.cons.injEq,
      and_true] at ha
    subst ha
    have hin : (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome := by
      cases hk' : Cat.inclusion (Cat.side (K.wire w)) (K.wire w) with
      | none => simp [PlusCatalogue.occAt, hk'] at hx
      | some _ => rfl
    obtain ⟨hsrcB, nn, hnn, htgtB, hRB⟩ := H.laws.bent (r.program.word p) w N hin hN hbk hrt
    -- the wire of the target
    have hT1 := splitItems_words r.program hcT
    have hbn : b = nn := by
      have e : itemsWord r.program cT.2 = [nn] := by
        rw [hT1.2]
        have : itemsWord r.program (kitItems r.program p true (K.transport (r.program.word p) w true).tgt) =
            r.program.word p ++ [nn] := by
          rw [htgtB]; simp [kitItems, itemsWord, Item.word, hk]
        rw [this, ← hk]; simp
      rw [e] at hb
      exact (List.cons.inj hb).1.symm
    subst hbn
    have hβ' := hβ (r.program.word p) w N hin hN hbk hrt b htgtB
    -- the transport reads its bent table
    have R0 : (K.transport (r.program.word p) w true).ReadsN dimE wk 1
        (currentBendV dimE (Cat.transV (Cat.flatW (r.program.word p))
          (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) N)) (Cat.flatW (r.program.word p)) N
          (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) N)) := by
      refine ⟨?_, ?_, hRB⟩
      · rw [currentBendV_src, hsrcB, ← flatW_eq KD.wl]
        simp [PlusCatalogue.flatW, hN]
      · rw [currentBendV_tgt, htgtB, ← flatW_eq KD.wl, flatW_append]
        simp [PlusCatalogue.flatW, hnn]
    rw [hV]
    refine R0.of_eqOn_datum (hβ'.symm.trans ?_)
    -- the composite through the crossings is the map `β` of the side
    have hwI := fun kk e => Cat.inclusion_words (Cat.side (K.wire w)) (K.wire w) kk e
    obtain ⟨ki, hki, hdi⟩ := cden_occAt hP H.legs i ji hx
      (fun kk e => ⟨(hwI kk e).1, by rw [(hwI kk e).2]; simp [colourPair, PlusCatalogue.colourLetter]⟩) (hP.wlListed _)
      (by simp [colourPair, Cat.colourLetter_mem])
    have hwA := fun kk e => Cat.inclusionAdj_words (Cat.side (K.wire w)) b kk e
    obtain ⟨ka, hka, hda⟩ := cden_occAt hP H.legs i ja hy
      (fun kk e => ⟨by rw [(hwA kk e).1]; simp [colourPair, PlusCatalogue.colourLetter], (hwA kk e).2⟩)
      (by simp [colourPair, Cat.colourLetter_mem]) (hP.wlListed _)
    have hvl := pieceVal_ok Cat r.program hP
    have eI : NVal.EqOn dimE (pieceVal (Cat.plusProgram r.program)
        (⟨.local, x, Cat.wl (K.wire w), colourPair Cat (Cat.side (K.wire w))⟩ : Piece P))
        (optVal (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)) (Cat.wl (K.wire w))
          [Cat.colourLetter (Cat.side (K.wire w)) true, Cat.colourLetter (Cat.side (K.wire w)) false]) := by
      rw [hki]
      exact hvl _ _ ⟨hdi, rfl, rfl, hP.wlListed _, by simp [colourPair, Cat.colourLetter_mem]⟩
    have eA : NVal.EqOn dimE (pieceVal (Cat.plusProgram r.program)
        (⟨.local, y, colourPair Cat (Cat.side (K.wire w)), Cat.wl b⟩ : Piece P))
        (optVal (Cat.inclusionAdj (Cat.side (K.wire w)) b)
          [Cat.colourLetter (Cat.side (K.wire w)) true, Cat.colourLetter (Cat.side (K.wire w)) false] (Cat.wl b)) := by
      rw [hka]
      exact hvl _ _ ⟨hda, rfl, rfl, by simp [colourPair, Cat.colourLetter_mem], hP.wlListed _⟩
    have hv := kindsVal_pieceVal (pw := Cat.plusProgram r.program) Cat r.program
    have pks : ∀ a : Piece P, (plusKinds Cat r.program).src a = a.src := fun _ => rfl
    have pkt : ∀ a : Piece P, (plusKinds Cat r.program).tgt a = a.tgt := fun _ => rfl
    have cdS := crossDualV_src' Cat dimE hcol (Cat.side (K.wire w)) Y
    have cdT := crossDualV_tgt' Cat dimE hcol (Cat.side (K.wire w)) Y
    have crS := crossRight1V_src (Cat := Cat) (dimE := dimE) (Cat.side (K.wire w)) false Y
    have crT := crossRight1V_tgt (Cat := Cat) (dimE := dimE) (Cat.side (K.wire w)) false Y
    have aS : (pieceVal (Cat.plusProgram r.program)
        (⟨.local, y, colourPair Cat (Cat.side (K.wire w)), Cat.wl b⟩ : Piece P)).src =
        colourPair Cat (Cat.side (K.wire w)) := hv.src _
    have aT : (pieceVal (Cat.plusProgram r.program)
        (⟨.local, y, colourPair Cat (Cat.side (K.wire w)), Cat.wl b⟩ : Piece P)).tgt = Cat.wl b := hv.tgt _
    have iT : (pieceVal (Cat.plusProgram r.program)
        (⟨.local, x, Cat.wl (K.wire w), colourPair Cat (Cat.side (K.wire w))⟩ : Piece P)).tgt =
        colourPair Cat (Cat.side (K.wire w)) := hv.tgt _
    show NVal.EqOn dimE (Cat.betaInvRV dimE Y (K.wire w) b) (betaV dimE Y _
      (pairCrossV dimE [Cat.colourLetter (Cat.side (K.wire w)) true] [Cat.colourLetter (Cat.side (K.wire w)) false]
        (Cat.crossDualV dimE (Cat.side (K.wire w)) Y) (Cat.crossRight1V dimE (Cat.side (K.wire w)) false Y)) _)
    unfold PlusCatalogue.betaInvRV betaV pairCrossV
    refine NVal.EqOn.symm (NVal.EqOn.comp (NVal.EqOn.tensor eI (NVal.EqOn.refl _)) ?_ ?_)
    · refine (NVal.comp_assoc_eqOn _ _ _ (by simp [NVal.tensor, NVal.idOn, NVal.comp, inclV, adjV, hv.src, hv.tgt, pks, pkt, crS, crT, cdS, cdT, colourPair])
        (by simp [NVal.tensor, NVal.idOn, NVal.comp, inclV, adjV, hv.src, hv.tgt, pks, pkt, crS, crT, cdS, cdT, colourPair])).trans ?_
      refine NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.comp (NVal.EqOn.refl _)
        (NVal.EqOn.tensor (NVal.EqOn.refl _) eA) (by simp [NVal.tensor, NVal.idOn, NVal.comp, inclV, adjV, hv.src, hv.tgt, pks, pkt, crS, crT, cdS, cdT, colourPair]))
        (by simp [NVal.tensor, NVal.idOn, NVal.comp, inclV, adjV, hv.src, hv.tgt, pks, pkt, crS, crT, cdS, cdT, colourPair])
    · simp [NVal.tensor, NVal.idOn, NVal.comp, inclV, adjV, hv.src, hv.tgt, pks, pkt, crS, crT, cdS, cdT, colourPair]

section Den

variable (Cat) {ws : WordProgram}

/-- The parts of a side denote values. -/
def SideDen : Option (RotSide P) → Prop
  | none => True
  | some sp => (∃ N, PieceDen (Cat := Cat) (ws := ws) sp.incl N) ∧ (∃ N, PieceDen (Cat := Cat) (ws := ws) sp.adj N)

theorem listed_rotSideColours : ∀ o : Option (RotSide P), Cat.Listed (rotSideColours Cat o)
  | none => fun a ha => by simp [rotSideColours] at ha
  | some sp => by simp [rotSideColours, colourPair, Cat.colourLetter_mem]

variable {Cat}

theorem termDen_layer {p : Word} {t : Term Letter (Piece P)} {Δ : Disc Letter (Piece P)}
    (ht : TermDen (Cat := Cat) (ws := ws) t) (hΔ : TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) Δ)) :
    TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) (.local p (some t) (.disc Δ .nil))) :=
  termDen_comp ht (termDen_tensor hΔ (termDen_ident (by simp)))

theorem termDen_sideChi (h : PieceHyps Cat ws dimE) {q : ℕ × Bool} (hq : Cat.PortOK ws q) :
    ∀ o : Option (RotSide P), TermDen (Cat := Cat) (ws := ws) (sideChi Cat ws q o)
  | none => termDen_ident (h.pws _)
  | some sp => termDen_comp (termDen_tensor (termDen_ident (listed_colour sp.side true))
      (termDen_atom (pieceDen_crossPiece h sp.side hq)))
      (termDen_tensor (termDen_atom (pieceDen_crossDual h sp.side hq)) (termDen_ident (listed_colour sp.side false)))

theorem termDen_rotWraps (h : PieceHyps Cat ws dimE) (oR oL : Option (RotSide P)) (A : Disc Letter (Piece P))
    (hA : TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) A)) :
    ∀ D : List (ℕ × Bool), (∀ q ∈ D, Cat.PortOK ws q) →
      TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) (rotWraps Cat ws oR oL D A))
  | [], _ => hA
  | q :: D, hD => by
      have ih := termDen_rotWraps h oR oL A hA D fun r hr => hD r (List.mem_cons_of_mem _ hr)
      have hq := hD q List.mem_cons_self
      simp only [rotWraps, List.foldr_cons] at ih ⊢
      have lX : Cat.Listed (Cat.pws ws [q]) := h.pws _
      have lXd : Cat.Listed (dualStr (plusKinds Cat ws) (Cat.pws ws [q])) := by
        rw [dualStr_eq]; exact listed_dual_of lX
      have lC := (listed_rotSideColours Cat oR)
      have lC' := (listed_rotSideColours Cat oL)
      exact termDen_comp (termDen_tensor (termDen_ident (by simp [lC, lC'])) (termDen_atom (pieceDen_cup h lX)))
        (termDen_comp (termDen_tensor (termDen_comp (termDen_tensor (termDen_ident lC) (termDen_sideChi h hq oL))
          (termDen_tensor (termDen_sideChi h hq oR) (termDen_ident lC'))) (termDen_ident lXd))
          (termDen_tensor (termDen_ident lX) (termDen_tensor ih (termDen_ident lXd))))

/-- **The parts of the disc of a rotated form denote values.** -/
theorem termDen_rotDisc (h : PieceHyps Cat ws dimE) (oR oL : Option (RotSide P)) (hR : SideDen Cat (ws := ws) oR)
    (hL : SideDen Cat (ws := ws) oL) (lRs : Cat.Listed (sideSrc oR)) (lLs : Cat.Listed (sideSrc oL))
    (lLt : Cat.Listed (sideTgt oL)) (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P))
    (hJ : TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) dJ))
    (hq : ∀ q ∈ rotPorts Cat ws c₁, Cat.PortOK ws q) :
    TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) (rotDisc Cat ws oR oL c₁ c₂ dJ)) := by
  have hcp := cden_capPorts h (leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁)))
  rw [pws_leafPorts _ (h.pws _)] at hcp
  have hpp : ∃ N, PieceDen (Cat := Cat) (ws := ws) (⟨.pairing, Cat.capPorts ws (leafPorts Cat ws (Cat.pws ws
      (Cat.ports ws c₁))), WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) ++ Cat.pws ws (Cat.ports ws c₁), []⟩ :
      Piece P) N :=
    ⟨_, hcp, by simp [NVal.capOf], rfl, by simp [listed_dual_of (h.pws _), h.pws _], by simp⟩
  have tR : TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) (adjR Cat oR oL dJ)) := by
    cases oR with
    | none => exact hJ
    | some sp => exact termDen_layer (termDen_tensor (termDen_atom hR.2.choose_spec) (termDen_ident lLt)) hJ
  have tL : TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) (adjL Cat oR oL (adjR Cat oR oL dJ))) := by
    cases oL with
    | none => exact tR
    | some sp => exact termDen_layer (termDen_tensor (termDen_ident (listed_rotSideColours Cat oR))
        (termDen_atom hL.2.choose_spec)) tR
  have tW := termDen_rotWraps h oR oL _ tL (rotPorts Cat ws c₁) hq
  have tI : TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) (inclL Cat oR oL
      (rotWraps Cat ws oR oL (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ))))) := by
    cases oL with
    | none => exact tW
    | some sp => exact termDen_layer (termDen_tensor (termDen_ident (listed_rotSideColours Cat oR))
        (termDen_atom hL.1.choose_spec)) tW
  have tO : TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) (inclR oR oL (inclL Cat oR oL
      (rotWraps Cat ws oR oL (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ)))))) := by
    cases oR with
    | none => exact tI
    | some sp => exact termDen_layer (termDen_tensor (termDen_atom hR.1.choose_spec) (termDen_ident lLs)) tI
  exact termDen_comp tO (termDen_tensor (termDen_ident (by simp)) (termDen_tensor (termDen_atom hpp.choose_spec)
    (termDen_ident (by simp [h.pws _]))))

end Den

theorem portOK_rotPorts {ws : WordProgram} (h : PieceHyps Cat ws dimE) (c₁ : List Item)
    (hall : c₁.all (itemIsNode ws) = true) : ∀ q ∈ rotPorts Cat ws c₁, Cat.PortOK ws q := by
  intro q hq
  rcases hD0 : dualPorts (Cat.ports ws c₁) with _ | ⟨q0, D0⟩
  · simp only [rotPorts, hD0, List.mem_singleton] at hq
    subst hq
    refine ⟨by simp only [PlusCatalogue.emptyAddr, PlusCatalogue.n1]; omega, fun a ha => ?_⟩
    rw [word_emptyPort] at ha
    cases ha
  · simp only [rotPorts, hD0] at hq
    rw [← hD0] at hq
    simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
    obtain ⟨p', hp', rfl⟩ := hq
    simp only [PlusCatalogue.ports, List.mem_flatMap] at hp'
    obtain ⟨it, hit, hp'⟩ := hp'
    have hn := List.all_eq_true.mp hall it hit
    cases it with
    | node i b =>
        simp only [itemIsNode, decide_eq_true_eq] at hn
        simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hp'
        subst hp'
        exact h.portOK_flat hn _
    | wire a => simp [itemIsNode] at hn

theorem sideSpec_den (H : ValueHyps Cat dimE K wk m leg r) {i ji ja : ℕ} {Yf uS uT : Word} {o : Option (RotSide P)}
    (hs : SideSpec Cat r.program leg K i ji ja Yf uS uT o) : SideDen Cat (ws := r.program) o := by
  have hP := H.pieces
  cases o with
  | none => trivial
  | some sp =>
      obtain ⟨a, b, N, x, y, -, -, -, -, -, -, -, -, hx, hy, rfl⟩ := hs
      have hwI := fun kk e => Cat.inclusion_words (Cat.side a) a kk e
      obtain ⟨ki, -, hdi⟩ := cden_occAt hP H.legs i ji hx
        (fun kk e => ⟨(hwI kk e).1, by rw [(hwI kk e).2]; simp [colourPair, PlusCatalogue.colourLetter]⟩) (hP.wlListed _)
        (by simp [colourPair, Cat.colourLetter_mem])
      have hwA := fun kk e => Cat.inclusionAdj_words (Cat.side a) b kk e
      obtain ⟨ka, -, hda⟩ := cden_occAt hP H.legs i ja hy
        (fun kk e => ⟨by rw [(hwA kk e).1]; simp [colourPair, PlusCatalogue.colourLetter], (hwA kk e).2⟩)
        (by simp [colourPair, Cat.colourLetter_mem]) (hP.wlListed _)
      exact ⟨⟨_, hdi, rfl, rfl, hP.wlListed _, by simp [colourPair, Cat.colourLetter_mem]⟩,
        ⟨_, hda, rfl, rfl, by simp [colourPair, Cat.colourLetter_mem], hP.wlListed _⟩⟩

/-- **The value of the disc of a rotated form** (Lemma 14.43, 'The map of a form'): for a well-typed record with the
laws of the kit, the laws `KitBetaLaw` and `CrossAppendLaw`, colour letters of the undualled colour, and items without
colour letters, where the disc of the map `j` of the form denotes its value, the parts of the disc of the node
`.rotMap tR tL j k` denote values and its term has a value that the node reads with its scalar. -/
theorem rotMap_value (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hβ : KitBetaLaw Cat dimE K)
    (hX : CrossAppendLaw Cat dimE (OldWord Cat)) (hcol : ∀ s, (Cat.colour s).2 = false)
    {i tR tL j k : ℕ} (hi : i < r.exprs.length) (he : r.exprs[i] = .rotMap tR tL j k)
    {dJ : Option (Disc Letter (Piece P))}
    (hJ : ∀ S T, r.exprLegs K j = some (S, T) → ∀ Δ, dJ = some Δ →
      Δ.Valid (plusKinds Cat r.program) ∧ Δ.port = discLetters Cat r.program S ∧
      Disc.front (plusKinds Cat r.program) Δ = discLetters Cat r.program T ∧
      ∀ c₁ c₂, T = c₁ ++ c₂ → Δ.Placeable (plusKinds Cat r.program) (discLetters Cat r.program c₁).length)
    (hJv : ∀ Δ, dJ = some Δ → TermDen (Cat := Cat) (ws := r.program) (Disc.term (plusKinds Cat r.program) Δ) ∧
      (nodeValue K r j).ReadsN dimE wk (r.scaleBelow K j)
        (Term.val dimE (pieceVal (Cat.plusProgram r.program)) (Disc.term (plusKinds Cat r.program) Δ))) :
    ∀ Δ, rotMapDisc Cat r.program leg K (r.exprLegs K) dJ i tR tL j k = some Δ →
      TermDen (Cat := Cat) (ws := r.program) (Disc.term (plusKinds Cat r.program) Δ) ∧
      (nodeValue K r i).ReadsN dimE wk (r.scaleBelow K i)
        (Term.val dimE (pieceVal (Cat.plusProgram r.program)) (Disc.term (plusKinds Cat r.program) Δ)) := by
  intro Δ hΔ
  have KD := H.laws.dims
  have hP := H.pieces
  obtain ⟨src, tgt, hLi, hws, hwt, hin⟩ := H.typed i hi
  obtain ⟨xR, xL, xJ, cJ, cR, cL, cLt, cRt, hR, hL', hJl, hxR, hxL, hxJ, hcJ, hcR, hc_l, hcLt, hcRt,
    ⟨t1', t2', t3', t4', t5', t6'⟩, rfl, rfl⟩ := rotMap_legs_disc K r hi he hLi
  obtain ⟨dJ', lR, lL, lJ, cJ', cR', cL', cLt', cRt', oR, oL, rfl, e2, e3, e4, f1, f2, f3, f4, f5, hall, sR, sL, rfl⟩ :=
    rotMapDisc_eq_some Cat r.program leg hΔ
  rw [hxR, Option.some.injEq] at e2
  rw [hxL, Option.some.injEq] at e3
  rw [hxJ, Option.some.injEq] at e4
  subst e2 e3 e4
  rw [hcJ, Option.some.injEq] at f1
  rw [hcR, Option.some.injEq] at f2
  rw [hc_l, Option.some.injEq] at f3
  rw [hcLt, Option.some.injEq] at f4
  rw [hcRt, Option.some.injEq] at f5
  subst f1 f2 f3 f4 f5
  obtain ⟨tdJ, rdJ⟩ := hJv dJ' rfl
  have he' : r.exprs[i]? = some (.rotMap tR tL j k) := by rw [List.getElem?_eq_getElem hi, he]
  obtain ⟨⟨-, pR, -, hkR, hsdR⟩, ⟨-, pL, -, hkL, hsdL⟩⟩ := H.rots i tR tL j k he'
  have hET := H.exprTyped i hi
  rw [he] at hET
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hET
  obtain ⟨wR1, -⟩ := rotSide_words H (t := tR) (by omega) hkR hsdR
  obtain ⟨-, wL2⟩ := rotSide_words H (t := tL) (by omega) hkL hsdL
  obtain ⟨sJ, tJ', hLJ, hsJ, htJ, hinJ⟩ := H.typed j (by omega)
  rw [hLJ, Option.some.injEq] at hxJ
  subst hxJ
  have wJ := splitItems_words _ hcJ
  have hJ1 : WordNode.dualWord (itemsWord r.program cJ.1) = r.program.word pR := by
    rw [wJ.1, htJ, t6, Section14Record.dualWord_dualWord, wR1]
  have hpLR : r.program.word pL = r.program.word pR := by rw [← wL2, t4, wR1]
  have hLe : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) →
      Cat.pws r.program (Cat.ports r.program l) = Cat.flatW (itemsWord r.program l) :=
    pws_ports hP KD.wl
  have sJ0 := splitItems_spec _ _ _ _ hcJ
  simp only at sJ0
  have inJ1 : ∀ it ∈ cJ.1, it.InProgram r.program := fun it h => hinJ it (by rw [sJ0.1]; simp [h])
  have inJ2 : ∀ it ∈ cJ.2, it.InProgram r.program := fun it h => hinJ it (by rw [sJ0.1]; simp [h])
  set Yf := Cat.flatW (r.program.word pR) with hYfd
  have hYf : WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)) = Yf := by
    rw [hLe _ inJ1, ← flatW_dual KD.wl, hJ1]
  rw [hYf] at sR sL
  have rR := side_reads H hβ hcol (t := tR) (by omega) hkR hsdR hxR hcR hcRt sR
  have rL := side_reads H hβ hcol (t := tL) (by omega) hkL hsdL hxL hc_l hcLt (by rw [hpLR]; exact sL)
  rw [hpLR] at rL
  obtain ⟨okR, wiR, sRs, sRt⟩ := sR.ok
  obtain ⟨okL, wiL, sLs, sLt⟩ := sL.ok
  -- the ports of the wraps
  obtain ⟨q₀, D, hD⟩ := List.exists_cons_of_ne_nil (rotPorts_ne_nil Cat r.program cJ.1)
  have hports := portOK_rotPorts hP cJ.1 hall
  have hq : ∀ q ∈ q₀ :: D, Cat.PortOK r.program q ∧ OldWord Cat (Cat.pws r.program [q]) := fun q hq' =>
    ⟨hports q (hD ▸ hq'), fun a ha => (hports q (hD ▸ hq')).2 a (by rwa [pws_single] at ha)⟩
  have hYd : Cat.pws r.program (q₀ :: D) = Yf := by rw [← hD, pws_rotPorts, hYf]
  -- the source of the disc of the map
  have iwa : ∀ a b : List Item, itemsWord r.program (a ++ b) = itemsWord r.program a ++ itemsWord r.program b :=
    fun a b => by simp [itemsWord]
  obtain ⟨sRt0, -⟩ := splitItems_spec r.program k xR.2 cRt hcRt
  have hJw : itemsWord r.program sJ = itemsWord r.program cRt.2 ++ itemsWord r.program cLt.2 := by
    have := t3'
    rw [sRt0, iwa, t6', List.append_assoc] at this
    exact (List.append_cancel_left this).symm
  have hT : (Term.val dimE (pieceVal (Cat.plusProgram r.program)) (Disc.term (plusKinds Cat r.program) dJ')).src =
      sideTgt oR ++ sideTgt oL := by
    rw [rdJ.1, ← hsJ, ← flatW_eq KD.wl, hJw, flatW_append, ← sRt, ← sLt]
  have hv := kindsVal_pieceVal (pw := Cat.plusProgram r.program) Cat r.program
  have inner := rotInner_val Cat dimE r.program hP hv (pieceVal_ok Cat r.program hP) hcol hX oR oL okR okL q₀ D hq dJ' hT
  rw [hYd] at inner
  -- the parts denote values
  refine ⟨termDen_rotDisc hP oR oL (sideSpec_den H sR) (sideSpec_den H sL) ?_ ?_ ?_ cJ.1 cJ.2 dJ' tdJ hports, ?_⟩
  · cases oR with
    | none => simp [sideSrc]
    | some sp => obtain ⟨a, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := sR; exact hP.wlListed _
  · cases oL with
    | none => simp [sideSrc]
    | some sp => obtain ⟨a, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := sL; exact hP.wlListed _
  · cases oL with
    | none => simp [sideTgt]
    | some sp => obtain ⟨-, b, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := sL; exact hP.wlListed _
  -- the kit side
  have hV := nodeValue_eq K r i hi
  have hS : r.scaleBelow K i = _ := congrArg (fun l => (l.map K.const).prod) (scalarsBelow_eq r i hi)
  rw [he] at hV hS
  have scale1 : ∀ {t p : ℕ}, t < r.exprs.length →
      (r.exprs[t]? = some (.ident p) ∨ ∃ w, r.exprs[t]? = some (.transport p w true)) →
      r.scaleBelow K t = 1 := by
    intro t p ht hsd
    unfold Record.scaleBelow
    rw [scalarsBelow_eq r t ht]
    rcases hsd with e | ⟨w, e⟩ <;> rw [List.getElem?_eq_getElem ht, Option.some.injEq] at e <;>
      rw [e] <;> simp [ENode.scalars]
  have hk : ((nodeValue K r tR).tgt.take k).length = k := t2
  have hLs : (nodeValue K r tL).src = (nodeValue K r tL).src.take ((nodeValue K r tL).src.length - k) ++
      (nodeValue K r tR).tgt.take k := by
    rw [← t4, List.take_append_drop]
  have hGs : ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++ (nodeValue K r tL).src) =
      ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++
        (nodeValue K r tL).src.take ((nodeValue K r tL).src.length - k)) ++ (nodeValue K r tR).tgt.take k := by
    conv_lhs => rw [hLs]
    simp
  have hGt : (nodeValue K r tR).tgt ++ (nodeValue K r tL).tgt.drop k =
      (nodeValue K r tR).tgt.take k ++ (nodeValue K r j).src := by
    rw [← t5, ← List.append_assoc, List.take_append_drop]
  have hJt : (nodeValue K r j).tgt =
      WordNode.dualWord ((nodeValue K r tR).tgt.take k) ++ (nodeValue K r j).tgt.drop k := by
    rw [← t6, List.take_append_drop]
  have rG := readsN_comp (by simp [NVal.tensor, NVal.idOn, t1])
    (readsN_tensor (readsN_idOn (dimE := dimE) (wk := wk)
      ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k))) rL)
    (readsN_tensor rR (readsN_idOn (dimE := dimE) (wk := wk) ((nodeValue K r tL).tgt.drop k)))
  have rd := readsN_comp (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, hGs])
    (readsN_tensor (readsN_idOn (dimE := dimE) (wk := wk)
      ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++
        (nodeValue K r tL).src.take ((nodeValue K r tL).src.length - k)))
      (readsN_cupOf (dimE := dimE) (wk := wk) ((nodeValue K r tR).tgt.take k)))
    (readsN_comp (by simp [NVal.tensor, NVal.idOn, NVal.comp, hGt])
      (readsN_tensor rG (readsN_idOn (dimE := dimE) (wk := wk)
        (WordNode.dualWord ((nodeValue K r tR).tgt.take k))))
      (readsN_comp (by
          simp only [NVal.tensor, NVal.idOn, NVal.capOf, Section14Record.dualWord_dualWord]
          conv_lhs => rw [hJt]
          simp)
        (readsN_tensor (readsN_idOn (dimE := dimE) (wk := wk) ((nodeValue K r tR).tgt.take k))
          (readsN_tensor rdJ (readsN_idOn (dimE := dimE) (wk := wk)
            (WordNode.dualWord ((nodeValue K r tR).tgt.take k)))))
        (readsN_tensor (readsN_capOf (dimE := dimE) (wk := wk)
            (WordNode.dualWord ((nodeValue K r tR).tgt.take k)))
          (readsN_idOn (dimE := dimE) (wk := wk)
            ((nodeValue K r j).tgt.drop k ++ WordNode.dualWord ((nodeValue K r tR).tgt.take k))))))
  have eq := rotOut_eqOn (wholeDim dimE wk)
    (NVal.comp (wholeDim dimE wk)
      (NVal.tensor (NVal.idOn ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k))) (nodeValue K r tL))
      (NVal.tensor (nodeValue K r tR) (NVal.idOn ((nodeValue K r tL).tgt.drop k)))) (nodeValue K r j)
    ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++
      (nodeValue K r tL).src.take ((nodeValue K r tL).src.length - k))
    ((nodeValue K r tR).tgt.take k) (nodeValue K r j).src ((nodeValue K r j).tgt.drop k)
    (by simp [NVal.comp, NVal.tensor, NVal.idOn, hGs]) (by simp [NVal.comp, NVal.tensor, NVal.idOn, hGt]) rfl hJt
  rw [hV]
  simp only [ENode.value, if_pos hR, if_pos hL', if_pos hJl]
  rw [KD.dim]
  have hrot := rd.of_eqOn eq
  rw [hk] at hrot
  refine (hrot.of_eqOn_datum ?_).scale_eq ?_
  · -- the words of the kit, expanded
    obtain ⟨sR', tR'', hLR, hsR, htR, -⟩ := H.typed tR (by omega)
    obtain ⟨sL', tL'', hLL, hsL, htL, -⟩ := H.typed tL (by omega)
    rw [hLR, Option.some.injEq] at hxR
    rw [hLL, Option.some.injEq] at hxL
    subst hxR hxL
    have wR := splitItems_words _ hcR
    have wL := splitItems_words _ hc_l
    have wLt := splitItems_words _ hcLt
    simp only at wR wL wLt wJ
    rw [hsR] at wR
    rw [hsL] at wL
    rw [htL] at wLt
    rw [htJ] at wJ
    have ewR : expandW wk ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k)) = sideSrc oR := by
      rw [← wR.1, ← flatW_eq KD.wl, sRs]
    have ewL : expandW wk ((nodeValue K r tL).src.take ((nodeValue K r tL).src.length - k)) = sideSrc oL := by
      rw [← wL.1, ← flatW_eq KD.wl, sLs]
    have ewQ : expandW wk ((nodeValue K r tR).tgt.take k) = Yf := by rw [wR1, ← flatW_eq KD.wl]
    have ewdQ : expandW wk (WordNode.dualWord ((nodeValue K r tR).tgt.take k)) = WordNode.dualWord Yf := by
      rw [expandW_dual, ewQ]
    have ewA : expandW wk ((nodeValue K r tL).tgt.drop k) = sideTgt oL := by
      rw [← wLt.2, ← flatW_eq KD.wl, sLt]
    have hc1 : Cat.pws r.program (Cat.ports r.program cJ.1) = WordNode.dualWord Yf := by
      rw [← hYf, dualWord_dualWord_disc]
    have ewJ : expandW wk ((nodeValue K r j).tgt.drop k) = Cat.pws r.program (Cat.ports r.program cJ.2) := by
      rw [← wJ.2, ← flatW_eq KD.wl, hLe _ inJ2]
    simp only [expandW_app, ewR, ewL, ewQ, ewdQ, ewA, ewJ]
    set T := Term.val dimE (pieceVal (Cat.plusProgram r.program)) (Disc.term (plusKinds Cat r.program) dJ') with hTd
    set G := rotPairG Cat dimE (pieceVal (Cat.plusProgram r.program)) oR oL Yf with hG
    set pp : Piece P := ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program
      (Cat.pws r.program (Cat.ports r.program cJ.1))), WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)) ++
        Cat.pws r.program (Cat.ports r.program cJ.1), []⟩ with hpp
    set R' := Cat.pws r.program (Cat.ports r.program cJ.2) ++ Cat.pws r.program (Cat.ports r.program cJ.1) with hR'
    set Pv := NVal.tensor (NVal.idOn []) (NVal.tensor (pieceVal (Cat.plusProgram r.program) pp) (NVal.idOn R')) with hPv
    have hcp := cden_capPorts hP (leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program cJ.1)))
    rw [pws_leafPorts _ (hP.pws _)] at hcp
    have epp : NVal.EqOn dimE (pieceVal (Cat.plusProgram r.program) pp)
        (NVal.capOf (Cat.pws r.program (Cat.ports r.program cJ.1))) :=
      pieceVal_ok Cat r.program hP _ _ ⟨hcp, by simp [hpp, NVal.capOf], rfl,
        by simp [hpp, hP.pws _, listed_dual_of (hP.pws _)], by simp [hpp]⟩
    rw [hc1] at epp hR'
    have ePv : NVal.EqOn dimE Pv (NVal.tensor (NVal.capOf (WordNode.dualWord Yf))
        (NVal.idOn (Cat.pws r.program (Cat.ports r.program cJ.2) ++ WordNode.dualWord Yf))) := by
      rw [hPv, hR']
      exact (NVal.unit_tensor_eqOn _).trans (NVal.EqOn.tensor epp (NVal.EqOn.refl _))
    have hTt : T.tgt = WordNode.dualWord Yf ++ Cat.pws r.program (Cat.ports r.program cJ.2) := by
      rw [rdJ.2.1, hJt, expandW_app, ewdQ, ewJ]
    have hGs : G.src = (sideSrc oR ++ sideSrc oL) ++ Yf := by
      simp [hG, rotPairG, betaV, NVal.comp, NVal.tensor, NVal.idOn, inclV_src Cat r.program hv]
    have hGt : G.tgt = Yf ++ T.src := by
      simp [hG, rotPairG, betaV, NVal.comp, NVal.tensor, NVal.idOn, adjV_tgt Cat r.program hv, hT]
    have hdisc : Term.val dimE (pieceVal (Cat.plusProgram r.program))
        (Disc.term (plusKinds Cat r.program) (rotDisc Cat r.program oR oL cJ.1 cJ.2 dJ')) =
        NVal.comp dimE (Term.val dimE (pieceVal (Cat.plusProgram r.program)) (Disc.term (plusKinds Cat r.program)
          (inclR oR oL (inclL Cat oR oL (rotWraps Cat r.program oR oL (rotPorts Cat r.program cJ.1)
            (adjL Cat oR oL (adjR Cat oR oL dJ'))))))) Pv := rfl
    rw [hdisc, hD]
    have ppS : (pieceVal (Cat.plusProgram r.program) pp).src =
        WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)) ++
          Cat.pws r.program (Cat.ports r.program cJ.1) := hv.src pp
    have hPs : Pv.src = Yf ++ WordNode.dualWord Yf ++ (Cat.pws r.program (Cat.ports r.program cJ.2) ++
        WordNode.dualWord Yf) := by
      simp [hPv, NVal.tensor, NVal.idOn, ppS, hR', hc1, dualWord_dualWord_disc]
    refine NVal.EqOn.symm ((NVal.EqOn.comp inner (NVal.EqOn.refl Pv) ?_).trans ?_)
    · rw [inner.2.1, rotBendV_tgt, hPs]; simp [NVal.tensor, NVal.idOn, NVal.comp, hTt, hGt]
    unfold rotBendV
    have hYT : (NVal.tensor (NVal.idOn Yf) T).src = Yf ++ T.src := rfl
    refine (NVal.comp_assoc_eqOn _ _ Pv (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, hGs])
      (by simp [NVal.tensor, NVal.idOn, NVal.comp, hTt, hPs, hGt])).trans ?_
    refine NVal.EqOn.comp (NVal.EqOn.refl _) ?_ (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, hGs])
    refine (NVal.EqOn.comp (tensor_comp_idOn_eqOn G _ _ (by simp [NVal.tensor, NVal.idOn, hGt])) (NVal.EqOn.refl Pv)
      (by simp [NVal.tensor, NVal.idOn, NVal.comp, hTt, hPs, hGt])).trans ?_
    refine (NVal.comp_assoc_eqOn _ _ Pv (by simp [NVal.tensor, NVal.idOn, hGt])
      (by rw [hPs]; simp [NVal.tensor, NVal.idOn, NVal.comp, hTt])).trans ?_
    refine NVal.EqOn.comp (NVal.EqOn.refl _) ?_ (by simp [NVal.tensor, NVal.idOn, NVal.comp, hGt])
    rw [NVal.tensor_assoc_eq]
    exact NVal.EqOn.comp (NVal.EqOn.refl _) ePv
      (by rw [hPs]; simp [NVal.tensor, NVal.idOn, hTt])
  · rw [hS]
    simp only [ENode.scalars, if_pos hR, if_pos hL', if_pos hJl, List.map_append, List.prod_append]
    have e1 := scale1 (t := tR) (by omega) hsdR
    have e2 := scale1 (t := tL) (by omega) hsdL
    unfold Record.scaleBelow at e1 e2 ⊢
    rw [e1, e2]
    ring

end SymPlGH.Paper.Section14Composite
