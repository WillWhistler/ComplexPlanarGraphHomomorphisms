module

public import SymPlGH.Paper.Section14PlusDiscRotSidesAt

/-!
# The facts of the layer of the sides for the half of the ports (Section 14.10, Lemma 14.47)

At a node of the map of a rotated form, the layer of the sides `G` of the expansion (as `nodePlus` writes it) has no
occurrence, reads the sources of the sides and then the `n` letters of the dual ports along its source, the `n` port
letters and then the targets of the sides (as many as the letters of the source of the map of the form) along its
target, and, where the letter map reads the entries of the sides and the seams, sends its `j`-th port letter on both
sides to the cup letter `rotCupImage j` (`rotSides_portFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)

variable {ws} in
/-- **The images read along the identities of the sources of the sides and along the layer of the sides.** -/
theorem rotSides_imgLists {D : List (ℕ × Bool)} (hD : D ≠ []) {sR sL : Option (ℕ × ℕ)}
    (hR : RotSideWordsOK Cat ws D sR) (hL : RotSideWordsOK Cat ws D sL) {cT : CExpr P.R.signature}
    {o oB iS vS iG vG : ℕ} (hS : PosAt cT (sidesSrcE Cat ws sR sL) o iS vS)
    (hG : PosAt cT (layerE Cat ws D sR sL) oB iG vG) (hoB : o + leafCount (sidesSrcE Cat ws sR sL) ≤ oB)
    (pI : ℕ → ℕ → ℕ × ℕ) (sIR sIL : ℕ → ℕ × ℕ) :
    (runTgt (𝑊) (sidesSrcE Cat ws sR sL) o).map (fun x => rotSidesImg Cat ws pI sIR sIL D sR sL o oB x.1) =
        srcWO sIR sR ++ srcWO sIL sL ∧
      (runSrc (𝑊) (layerE Cat ws D sR sL) oB).map (fun x => rotSidesImg Cat ws pI sIR sIL D sR sL o oB x.1) =
        srcWO sIR sR ++ srcWO sIL sL ++ sidePortW Cat ws pI 0 D ∧
      (runTgt (𝑊) (layerE Cat ws D sR sL) oB).map (fun x => rotSidesImg Cat ws pI sIR sIL D sR sL o oB x.1) =
        sidePortW Cat ws pI 0 D ++ tgtWO sIR D.length sR ++ tgtWO sIL D.length sL := by
  have h0 := PieceImg.idPorts Cat (passes := fun _ _ _ _ => False)
    (img := rotSidesImg Cat ws pI sIR sIL D sR sL o oB)
    (pI := fun t _ => (srcWO sIR sR ++ srcWO sIL sL).getD t (sIR 0))
    (srcPortsO Cat ws sR ++ srcPortsO Cat ws sL) 0 o hS (fun x h1 h2 => by
      have : leafCount (sidesSrcE Cat ws sR sL) =
          leafCount (Cat.idPorts ws (srcPortsO Cat ws sR ++ srcPortsO Cat ws sL)) := rfl
      simp only [rotSidesImg, sideIdImg]
      rw [if_pos (by omega)]
      simp)
  rw [sidesSrc_img Cat (sideOK_src Cat hR) (sideOK_src Cat hL)] at h0
  have h1 := PieceImg.layer Cat (passes := fun _ _ _ _ => False) (img := rotSidesImg Cat ws pI sIR sIL D sR sL o oB)
    (pI := pI) (sIR := sIR) (sIL := sIL) (fun _ _ _ _ h => h.elim) hD sR sL oB hG hR hL
    (fun x h1 h2 => by simp only [rotSidesImg]; rw [if_neg (by omega)])
  exact ⟨h0.tgt, h1.src.trans (by simp), h1.tgt.trans (by simp)⟩

variable {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {cT : CExpr P.R.signature} {X : CompressedExpansion P.R.signature}

variable {Cat ws} in
/-- **The facts of the layer of the sides for the half of the ports**, at the node's data (the pieces of `nodePlus`):
no occurrence, the two widths, and the images of the port letters on both sides at the cup letters of the wraps. -/
theorem rotSides_portFacts
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF ws L M = Cat.trW (Cat.pws ws L) M)
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit} {i : ℕ}
    {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))} {dJ : Disc Letter (Piece P)}
    {cJ cR cL cLt cRt : List Item × List Item}
    (hR : SideSpec Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
      (itemsWord ws cRt.2) oR)
    (hL : SideSpec Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
      (itemsWord ws cLt.2) oL)
    (hwR : RotSideWires oR cR.1 cRt.2) (hwL : RotSideWires oL cL.1 cLt.2)
    (hne : dualPorts (Cat.ports ws cJ.1) ≠ [])
    (hRok : RotSideWordsOK Cat ws (dualPorts (Cat.ports ws cJ.1)) (sideCurs oR))
    (hLok : RotSideWordsOK Cat ws (dualPorts (Cat.ports ws cJ.1)) (sideCurs oL))
    {xR xL xJ : CExpr P.R.signature} {o iT vb oD : ℕ}
    (hpos : PosAt cT (Cat.rotMapE ws xJ
      (.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
          (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cL.1 cLt.2 xL))
        (.tensor (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cR.1 cRt.2 xR)
          (Cat.idPorts ws (Cat.ports ws cLt.2))))
      (Cat.ports ws (cR.1 ++ cL.1)) (Cat.ports ws cJ.1) (Cat.ports ws cJ.2)) o iT vb)
    (hTy : LetTyped X (𝑊) (Cat.rotMapE ws xJ
      (.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
          (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cL.1 cLt.2 xL))
        (.tensor (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cR.1 cRt.2 xR)
          (Cat.idPorts ws (Cat.ports ws cLt.2))))
      (Cat.ports ws (cR.1 ++ cL.1)) (Cat.ports ws cJ.1) (Cat.ports ws cJ.2)))
    (hread : ∀ e ∈ rotSidesEntries Cat ws oR oL ss cJ cR cL cLt cRt o, ∀ x y,
      letterAtEntry (𝑊) (𝐅 (rotDisc' Cat ws oR oL ss cJ.1 cJ.2 dJ)) extMapOne e x = some y → U x →
        lm x = (oD + y.1, y.2)) :
    let G : CExpr P.R.signature := .comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
          (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cL.1 cLt.2 xL))
        (.tensor (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cR.1 cRt.2 xR)
          (Cat.idPorts ws (Cat.ports ws cLt.2)))
    let S : CExpr P.R.signature := Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1))
    let oB := o + leafCount (CExpr.tensor S (Cat.cupPorts ws (dualPorts (Cat.ports ws cJ.1))))
    let n := (portLens (𝑊) (Cat.ports ws cJ.1)).sum
    Occless G ∧
    (runSrc (𝑊) G oB).length = (runTgt (𝑊) S o).length + n ∧
    (runTgt (𝑊) G oB).length = n + (runSrc (𝑊) xJ (oB + leafCount (CExpr.tensor G (Cat.idPorts ws (Cat.ports ws cJ.1))) +
      leafCount (Cat.idPorts ws (dualPorts (Cat.ports ws cJ.1))))).length ∧
    (∀ j x, j < n → ((runSrc (𝑊) G oB).map Prod.fst)[(runTgt (𝑊) S o).length + j]? = some x → U x →
      lm x = rotCupImage Cat ws oR oL ss dJ cJ.1 cJ.2 oD j) ∧
    (∀ j < n, ∀ x, ((runTgt (𝑊) G oB).map Prod.fst)[j]? = some x → U x →
      lm x = rotCupImage Cat ws oR oL ss dJ cJ.1 cJ.2 oD j) := by
  intro G S oB n
  obtain ⟨eS, eG⟩ := rotNode_layer_eq Cat htr xR xL hR hL hwR hwL
  unfold PlusCatalogue.rotMapE at hpos hTy
  have eG' : G = layerE Cat ws (dualPorts (Cat.ports ws cJ.1)) (sideCurs oR) (sideCurs oL) := eG
  have eS' : S = sidesSrcE Cat ws (sideCurs oR) (sideCurs oL) := eS
  have eB : oB = rotSidesLeafB Cat ws oR oL cJ o := by simp only [oB]; rw [eS']; rfl
  rw [eS, eG] at hpos hTy
  set D := dualPorts (Cat.ports ws cJ.1) with hDdef
  set E := 𝐅 (rotDisc' Cat ws oR oL ss cJ.1 cJ.2 dJ) with hE
  set pI := fun t u => readTarget E oD (rotSidesPI oR oL ss D.length t u) with hpI
  set sIR := fun m => readTarget E oD (rotSideSIR oR oL ss D.length m) with hsIR
  set sIL := fun m => readTarget E oD (rotSideSIL oR oL ss D.length m) with hsIL
  have hoB : o + leafCount (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL)) ≤ oB := by
    simp only [oB]; rw [eS', lc_tensor]; omega
  have hposG : PosAt cT (layerE Cat ws D (sideCurs oR) (sideCurs oL)) oB _ _ :=
    hpos.compR.compL.tens_l.of_eq (by simp only [oB]; rw [eS'])
  obtain ⟨lS, lGs, lGt⟩ := rotSides_imgLists Cat hne hRok hLok hpos.compL.tens_l hposG hoB pI sIR sIL
  have hn : n = (cupGroupLens (𝑊) D).sum := by rw [hDdef, cupGroupLens_dual_sum]
  have lenS : (runTgt (𝑊) S o).length = (srcWO sIR (sideCurs oR) ++ srcWO sIL (sideCurs oL)).length := by
    rw [eS', ← lS, List.length_map]
  have hread' := fun x hx hu => rotSidesImg_read Cat ws (c := E) (oD := oD) oR oL ss cJ cR cL cLt cRt o hread x hx hu
  have hLB : rotSidesLeafB Cat ws oR oL cJ o = oB := eB.symm
  rw [hLB] at hread'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eG']; exact occless_layerE Cat ws D _ _
  · rw [eG', lenS, hn, ← length_sidePortW Cat ws pI D 0]
    have := congrArg List.length lGs
    simp only [List.length_map, List.length_append] at this ⊢
    omega
  · -- the targets of the sides are as many as the letters of the source of the map of the form
    have hty := hTy.2.1.2.2
    have e := congrArg List.length hty
    simp only [outLettersC, inLettersC, List.length_append] at e
    have h1 := length_runTgt_outL (X := X) (ws := 𝑊) (layerE Cat ws D (sideCurs oR) (sideCurs oL)) 0
    have h2 := length_runTgt_outL (X := X) (ws := 𝑊) (Cat.idPorts ws (Cat.ports ws cJ.1)) 0
    have h3 := length_runSrc_inL (X := X) (ws := 𝑊) (Cat.idPorts ws D) 0
    have h4 := length_runSrc_inL (X := X) (ws := 𝑊) xJ 0
    have h5 := length_runSrc_inL (X := X) (ws := 𝑊) (Cat.idPorts ws (Cat.ports ws cJ.1)) 0
    rw [← h1, ← h2, ← h3, ← h4, ← h5] at e
    have hQ := length_runSrc_idPorts_sidePortW Cat ws (fun _ _ => (0 : ℕ)) D 0 0
    have hP : (runTgt (𝑊) (Cat.idPorts ws (Cat.ports ws cJ.1)) 0).length =
        (runSrc (𝑊) (Cat.idPorts ws (Cat.ports ws cJ.1)) 0).length := by rw [runSrc_idPortsR]
    rw [length_sidePortW] at hQ
    have hGo : (runTgt (𝑊) G oB).length =
        (runTgt (𝑊) (layerE Cat ws D (sideCurs oR) (sideCurs oL)) 0).length := by
      rw [eG', length_runTgt_outL (X := X) (ws := 𝑊) _ oB, length_runTgt_outL (X := X) (ws := 𝑊) _ 0]
    rw [hGo, length_runSrc_any (ws := 𝑊) xJ _ 0, hn]
    omega
  · intro j x hj hx hu
    rw [eG'] at hx
    rw [List.getElem?_map] at hx
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
    have hlet := runSrc_isLetter _ _ p (List.mem_of_getElem? hp)
    rw [hread' p.1 (Or.inr hlet) hu]
    have hi := img_at_of_map lGs hp
    rw [List.getElem?_append_right (by rw [lenS]; omega), lenS, Nat.add_sub_cancel_left,
      rotSidesPorts_img Cat oR oL ss E oD (by rw [← hn]; exact hj)] at hi
    exact (Option.some.inj hi).symm
  · intro j hj x hx hu
    rw [eG'] at hx
    rw [List.getElem?_map] at hx
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
    have hlet := runTgt_isLetter _ _ p (List.mem_of_getElem? hp)
    rw [hread' p.1 (Or.inr hlet) hu]
    have hi := img_at_of_map lGt hp
    have hjW : j < (sidePortW Cat ws pI 0 D).length := by rw [length_sidePortW, ← hn]; exact hj
    rw [List.append_assoc, List.getElem?_append_left hjW,
      rotSidesPorts_img Cat oR oL ss E oD (by rw [← hn]; exact hj)] at hi
    exact (Option.some.inj hi).symm

end SymPlGH.Paper.Section14Composite
