module

public import SymPlGH.Paper.Section14PlusDiscRotSidesPorts

/-!
# The half of the sides and the seams at the node of a map of a rotated form (Section 14.10, Lemma 14.47)

At a node of the map of a rotated form, with the letter map reading the entries of the sides and the seams at the
disc with the seams standing at the leaf `oD` of the disc text, the images of the sources of the sides are the reader
variables of the inclusions named by `rotInclLetter` (`rotSides_src_letters`), so the source clause comes from the
readers of the inclusions; with the bands from the adjoints into the disc of the map of the form and the simulation of
the map of the form, the half of the sides and the seams holds at the expansion of the node (`rotSidesHalf_at`).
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

variable (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ c₂ : List Item)
  (dJ : Disc Letter (Piece P))

local notation "𝐄" => 𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)

theorem leafCount_idPorts_leafPorts_one (w : Word) (hw : w.length ≤ 1) :
    leafCount (Cat.idPorts ws (leafPorts Cat ws w)) = 1 := by
  match w, hw with
  | [], _ => rfl
  | [_], _ => rfl

/-- **The images of the sources of the sides are the reader variables of the inclusions**, read at the disc. -/
theorem rotSides_src_letters (hr : ∀ r ∈ oR, RotInclForm Cat ws r) (hs : ∀ s ∈ oL, RotInclForm Cat ws s)
    (n oD : ℕ) : ∀ (j : ℕ) (e : ℕ × ℕ),
      (srcWO (fun m => readTarget 𝐄 oD (rotSideSIR oR oL ss n m)) (sideCurs oR) ++
        srcWO (fun m => readTarget 𝐄 oD (rotSideSIL oR oL ss n m)) (sideCurs oL))[j]? = some e →
      e = rotInclLetter oD oR j ∧ j < (sideSrc oR ++ sideSrc oL).length := by
  have hsrc1 : ∀ s ∈ oL, (sideSrc oL).length = 1 := by
    intro s hs'
    obtain ⟨a, -, he, -⟩ := hs s hs'
    cases oL with
    | none => cases hs'
    | some s' => cases hs'; simp [sideSrc, he]
  have hlsrc : leafCount (Cat.idPorts ws (leafPorts Cat ws (sideSrc oL))) = 1 := by
    apply leafCount_idPorts_leafPorts_one
    cases oL with
    | none => simp [sideSrc]
    | some s => rw [hsrc1 s rfl]
  intro j e he
  cases oR with
  | none =>
      cases oL with
      | none => simp [sideCurs, srcWO] at he
      | some s =>
          rcases j with _ | j
          · simp only [sideCurs, srcWO, Option.map_none, Option.map_some, List.nil_append,
              List.getElem?_cons_zero, Option.some.injEq] at he
            subst he
            refine ⟨?_, by obtain ⟨a', -, he'', -⟩ := hs s rfl; simp [sideSrc, he'']⟩
            simp only [rotSideSIL, if_true, readTarget, rotInclLetter]
            simp [rotDisc', inclR, inclL, Disc.term, Body.term, flatten, compressedBase, rotSideColours, leafPorts,
              PlusCatalogue.idPorts, leafCount, inclPre]
          · simp [sideCurs, srcWO] at he
  | some r =>
      have hrl := (hr r rfl).leaves
      have hrs : (sideSrc (some r)).length = 1 := by
        obtain ⟨a, -, he', -⟩ := hr r rfl; simp [sideSrc, he']
      rcases j with _ | _ | j
      · have he0 : readTarget (𝐅 (rotDisc' Cat ws (some r) oL ss c₁ c₂ dJ)) oD (rotSideSIR (some r) oL ss n 0) = e := by
          cases oL <;> simpa [sideCurs, srcWO] using he
        subst he0
        refine ⟨?_, by simp [sideSrc] at hrs ⊢; omega⟩
        simp only [rotSideSIR, if_true, readTarget, rotInclLetter]
        simp [rotDisc', inclR, Disc.term, Body.term, flatten, compressedBase]
      · cases oL with
        | none => simp [sideCurs, srcWO] at he
        | some s =>
            have he1 : readTarget (𝐅 (rotDisc' Cat ws (some r) (some s) ss c₁ c₂ dJ)) oD (rotSideSIL (some r) (some s) ss n 0) = e := by
              simpa [sideCurs, srcWO] using he
            subst he1
            refine ⟨?_, by
              obtain ⟨a', -, he'', -⟩ := hs s rfl
              simp [sideSrc] at hrs ⊢; simp [hrs, he'']⟩
            simp only [rotSideSIL, if_true, readTarget, rotInclLetter]
            have hc : leafCount (Cat.idPorts ws (leafPorts Cat ws (rotSideColours Cat (some r)))) = 2 := by
              simp [rotSideColours, colourPair, leafPorts, PlusCatalogue.idPorts, leafCount]
            simp only [rotDisc', inclR, inclL, Disc.term, Body.term, flatten, compressedBase, inclPre,
              List.cons_append, List.nil_append, leafCount, hrl, hlsrc, hc]
            simp
      · cases oL <;> simp [sideCurs, srcWO] at he

/-! ## The widths of the layer of the sides -/

variable {ws} in
/-- **The widths of the layer of the sides**: the sources of the sides and the port letters, the port letters and the
targets of the sides. -/
theorem layerE_lengths {D : List (ℕ × Bool)} (hD : D ≠ []) {sR sL : Option (ℕ × ℕ)} (hR : RotSideWordsOK Cat ws D sR)
    (hL : RotSideWordsOK Cat ws D sL) :
    (runSrc (𝑊) (layerE Cat ws D sR sL) 0).length =
        (srcWO (fun _ => (0 : ℕ)) sR).length + (srcWO (fun _ => (0 : ℕ)) sL).length + (cupGroupLens (𝑊) D).sum ∧
      (runTgt (𝑊) (layerE Cat ws D sR sL) 0).length =
        (cupGroupLens (𝑊) D).sum + (tgtWO (fun _ => (0 : ℕ)) D.length sR).length +
          (tgtWO (fun _ => (0 : ℕ)) D.length sL).length := by
  have h := PieceImg.layer Cat (passes := fun _ _ _ _ => False) (cT := layerE Cat ws D sR sL)
    (img := layerImg Cat ws (fun _ _ => ((0 : ℕ), (0 : ℕ))) (fun _ => ((0 : ℕ), (0 : ℕ)))
      (fun _ => ((0 : ℕ), (0 : ℕ))) D sR sL 0)
    (pI := fun _ _ => ((0 : ℕ), (0 : ℕ))) (sIR := fun _ => ((0 : ℕ), (0 : ℕ))) (sIL := fun _ => ((0 : ℕ), (0 : ℕ)))
    (fun _ _ _ _ h => h.elim) hD sR sL 0 PosAt.refl hR hL (fun _ _ _ => rfl)
  have e1 := congrArg List.length h.src
  have e2 := congrArg List.length h.tgt
  simp only [List.length_map, List.length_append, length_sidePortW] at e1 e2
  refine ⟨?_, ?_⟩
  · rw [e1]; cases sR <;> cases sL <;> simp [srcWO]
  · rw [e2]; cases sR <;> cases sL <;> simp [tgtWO]

/-! ## The half at the node -/

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}

variable {Cat ws oR oL ss c₁ c₂ dJ} in
/-- **The half of the sides and the seams at the expansion of a node of the map of a rotated form.** The expansion
(`Cat.rotMapE`, its sides `G` as `nodePlus` writes them) stands at the leaf `o` of `cT`; the disc with the seams `𝐄`
stands at the leaf `oD` of `cD` with the right lift `lD`. The inputs: the sides read from the strings (`SideSpec`) with
their items (`RotSideWires`), the transport of the catalogue along the ports (`htr`), the words of the sides
(`RotSideWordsOK`), the letter map reading the entries of the sides and the seams (`hread`), the forms of the inclusions,
the simulation of the map of the form (`hJ`), the expansion typed by letters (`hTy`), and the bands from the adjoints
into the disc of the map of the form (`hadj`). -/
theorem rotSidesHalf_at (hact : ∀ t, act t 1 = 1)
    (hpass : ∀ l s t' j, passes l s t' j → 0 < j ∧ tableCont (𝑊) s (portWordAt (𝑊) s).length j = j - 1)
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF ws L M = Cat.trW (Cat.pws ws L) M)
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit} {i : ℕ}
    {cJ cR cL cLt cRt : List Item × List Item} (hcJ : cJ.1 = c₁)
    (hR : SideSpec Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) (itemsWord ws cR.1)
      (itemsWord ws cRt.2) oR)
    (hL : SideSpec Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) (itemsWord ws cL.1)
      (itemsWord ws cLt.2) oL)
    (hwR : RotSideWires oR cR.1 cRt.2) (hwL : RotSideWires oL cL.1 cLt.2)
    (hne : dualPorts (Cat.ports ws c₁) ≠ [])
    (hRok : RotSideWordsOK Cat ws (dualPorts (Cat.ports ws c₁)) (sideCurs oR))
    (hLok : RotSideWordsOK Cat ws (dualPorts (Cat.ports ws c₁)) (sideCurs oL))
    {xR xL xJ : CExpr P.R.signature} {o iT vb oD iD vbD : ℕ} {l lD : H}
    (hpos : PosAt cT (Cat.rotMapE ws xJ
      (.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
          (Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cL.1 cLt.2 xL))
        (.tensor (Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cR.1 cRt.2 xR) (Cat.idPorts ws (Cat.ports ws cLt.2))))
      (Cat.ports ws (cR.1 ++ cL.1)) (Cat.ports ws c₁) (Cat.ports ws c₂)) o iT vb)
    (hTy : LetTyped X (𝑊) (Cat.rotMapE ws xJ
      (.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
          (Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cL.1 cLt.2 xL))
        (.tensor (Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cR.1 cRt.2 xR) (Cat.idPorts ws (Cat.ports ws cLt.2))))
      (Cat.ports ws (cR.1 ++ cL.1)) (Cat.ports ws c₁) (Cat.ports ws c₂)))
    (hread : ∀ e ∈ rotSidesEntries Cat ws oR oL ss cJ cR cL cLt cRt o, ∀ x y,
      letterAtEntry (𝑊) 𝐄 extMapOne e x = some y → U x → lm x = (oD + y.1, y.2))
    (hp : PosAtL outP 1 cD 𝐄 oD iD vbD lD)
    (hr : ∀ r ∈ oR, RotInclForm Cat ws r) (hs : ∀ s ∈ oL, RotInclForm Cat ws s) (hlisted : Cat.Listed (sideSrc oL))
    {dJ' : CExpr P.R.signature} {oJD vbJD : ℕ} {lJD : H}
    (hJ : NodeSim T code act inProgram outP X (𝑊) passes lm U cT cD yT yD xJ dJ'
      (o + leafCount (CExpr.tensor (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1)))
          (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁)))) +
        leafCount (CExpr.tensor (layerE Cat ws (dualPorts (Cat.ports ws c₁)) (sideCurs oR) (sideCurs oL))
          (Cat.idPorts ws (Cat.ports ws c₁))) + leafCount (Cat.idPorts ws (dualPorts (Cat.ports ws c₁)))) oJD
      (vb + nVars (CExpr.tensor (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1)))
          (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁)))) +
        nVars (CExpr.tensor (layerE Cat ws (dualPorts (Cat.ports ws c₁)) (sideCurs oR) (sideCurs oL))
          (Cat.idPorts ws (Cat.ports ws c₁))) + nVars (Cat.idPorts ws (dualPorts (Cat.ports ws c₁)))) vbJD
      (permLift (outP (Cat.idPorts ws (Cat.ports ws c₁))) l) lJD)
    (hadj : ∀ (j : ℕ) (e z : ℕ × ℕ),
      (tgtWO (fun m => readTarget 𝐄 oD (rotSideSIR oR oL ss (dualPorts (Cat.ports ws c₁)).length m))
          (dualPorts (Cat.ports ws c₁)).length (sideCurs oR) ++
        tgtWO (fun m => readTarget 𝐄 oD (rotSideSIL oR oL ss (dualPorts (Cat.ports ws c₁)).length m))
          (dualPorts (Cat.ports ws c₁)).length (sideCurs oL))[j]? = some e →
      ((runSrc (𝑊) dJ' oJD)[j]?).map Prod.fst = some z →
      WireMove T code act inProgram outP X (𝑊) passes 1 cD yD e z
        (movesPerm (srcMoves T code act inProgram outP X (𝑊) lJD dJ' vbJD yD j))) :
    RotSidesHalf T code act inProgram outP X (𝑊) passes lm U cT cD yT yD
      (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1))) (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁)))
      (.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
          (Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cL.1 cLt.2 xL))
        (.tensor (Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cR.1 cRt.2 xR) (Cat.idPorts ws (Cat.ports ws cLt.2))))
      (Cat.idPorts ws (Cat.ports ws c₁)) (Cat.idPorts ws (dualPorts (Cat.ports ws c₁))) xJ
      (Cat.idPorts ws (Cat.ports ws c₁))
      (.tensor (Cat.capPorts ws (Cat.ports ws c₁)) (Cat.idPorts ws (Cat.ports ws c₂ ++ Cat.ports ws c₁)))
      𝐄 o vb oD vbD l lD := by
  obtain ⟨eS, eG⟩ := rotNode_layer_eq Cat htr xR xL hR hL hwR hwL
  unfold PlusCatalogue.rotMapE at hpos hTy
  rw [eS] at hpos hTy hJ ⊢
  rw [eG] at hpos hTy ⊢
  obtain ⟨c₁', c₂'⟩ := cJ
  dsimp only at hcJ
  subst c₁'
  set D := dualPorts (Cat.ports ws c₁) with hDdef
  -- the width of the source of the map of the form
  have hJlen : (runSrc (𝑊) xJ (o + leafCount (CExpr.tensor (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL))
        (Cat.cupPorts ws D)) + leafCount (CExpr.tensor (layerE Cat ws D (sideCurs oR) (sideCurs oL))
        (Cat.idPorts ws (Cat.ports ws c₁))) + leafCount (Cat.idPorts ws D))).length ≤
      (tgtWO (fun m => readTarget 𝐄 oD (rotSideSIR oR oL ss D.length m)) D.length (sideCurs oR) ++
        tgtWO (fun m => readTarget 𝐄 oD (rotSideSIL oR oL ss D.length m)) D.length (sideCurs oL)).length := by
    have hty := hTy.2.1.2.2
    have e := congrArg List.length hty
    simp only [outLettersC, inLettersC, List.length_append] at e
    have h1 := length_runTgt_outL (X := X) (ws := 𝑊) (layerE Cat ws D (sideCurs oR) (sideCurs oL)) 0
    have h2 := length_runTgt_outL (X := X) (ws := 𝑊) (Cat.idPorts ws (Cat.ports ws c₁)) 0
    have h3 := length_runSrc_inL (X := X) (ws := 𝑊) (Cat.idPorts ws D) 0
    have h4 := length_runSrc_inL (X := X) (ws := 𝑊) xJ 0
    have h5 := length_runSrc_inL (X := X) (ws := 𝑊) (Cat.idPorts ws (Cat.ports ws c₁)) 0
    rw [← h1, ← h2, ← h3, ← h4, ← h5] at e
    rw [length_runSrc_any (ws := 𝑊) xJ _ 0]
    have hQ := length_runSrc_idPorts_sidePortW Cat ws (fun _ _ => (0 : ℕ)) D 0 0
    have hP : (runTgt (𝑊) (Cat.idPorts ws (Cat.ports ws c₁)) 0).length =
        (runSrc (𝑊) (Cat.idPorts ws (Cat.ports ws c₁)) 0).length := by rw [runSrc_idPortsR]
    have hG := (layerE_lengths Cat hne hRok hLok).2
    rw [length_sidePortW] at hQ
    cases hc1 : sideCurs oR <;> cases hc2 : sideCurs oL <;>
      simp only [hc1, hc2, tgtWO, List.length_nil, List.length_singleton, List.length_append] at hG e ⊢ <;> omega
  refine rotSidesHalf_of_img Cat hact hpass hne hRok hLok (occFree_idPorts Cat ws _) (occFree_idPorts Cat ws _)
    hpos (fun x hx hu => rotSidesImg_read Cat ws oR oL ss (c₁, c₂') cR cL cLt cRt o hread x hx hu)
    (fun j e he => ?_) hJ.toS hJlen hadj
  obtain ⟨rfl, hj⟩ := rotSides_src_letters Cat ws oR oL ss c₁ c₂ dJ hr hs D.length oD j e he
  exact rotIncl_on (T := T) (code := code) (inProgram := inProgram) (X := X) (passes := passes) (y := yD)
    hact hp hr hs hlisted hj

end SymPlGH.Paper.Section14Composite
