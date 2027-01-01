module

public import SymPlGH.Paper.Section14PlusDiscRotSidesAt

/-!
# The half of the sides and the seams at the node, for any part of the disc text (Section 14.10, Lemma 14.47)

The half of the sides and the seams at the expansion of a node of the map of a rotated form (the pieces of
`nodePlus`), for any part `tD` of the disc text standing at the leaf `oD` (`rotSidesHalf_atG`): the letter map agrees
on the letters of the identities of the sources of the sides and of the layer of the sides with the images of given
port images `pI` and segment images `sIR`, `sIL`; the source places of `tD` are joined to the images of the sources of
the sides with move `1` (`RotInclSrc`); the images of the targets of the sides are joined to the source places of the
disc of the map of the form with its moves; and the map of the form is simulated by its disc. This is the form used
at the actual part of the disc after the insertions of cups, where the images are read at the actual part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}

/-- **The half of the sides and the seams at the expansion of a node of the map of a rotated form**, for a part `tD`
of the disc text and given images of the letters of the sides. -/
theorem rotSidesHalf_atG (hact : ∀ t, act t 1 = 1)
    (hpass : ∀ l s t' j, passes l s t' j → 0 < j ∧ tableCont (𝑊) s (portWordAt (𝑊) s).length j = j - 1)
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF ws L M = Cat.trW (Cat.pws ws L) M)
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit} {i : ℕ}
    {oR oL : Option (RotSide P)} {cJ cR cL cLt cRt : List Item × List Item}
    (hR : SideSpec Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
      (itemsWord ws cRt.2) oR)
    (hL : SideSpec Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
      (itemsWord ws cLt.2) oL)
    (hwR : RotSideWires oR cR.1 cRt.2) (hwL : RotSideWires oL cL.1 cLt.2)
    (hne : dualPorts (Cat.ports ws cJ.1) ≠ [])
    (hRok : RotSideWordsOK Cat ws (dualPorts (Cat.ports ws cJ.1)) (sideCurs oR))
    (hLok : RotSideWordsOK Cat ws (dualPorts (Cat.ports ws cJ.1)) (sideCurs oL))
    {xR xL xJ tD : CExpr P.R.signature} {o iT vb oD vbD : ℕ} {l lD : H}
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
    (pI : ℕ → ℕ → ℕ × ℕ) (sIR sIL : ℕ → ℕ × ℕ)
    (hlm : ∀ x : ℕ × ℕ, (IsLetterOf (𝑊) (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL)) o x ∨
      IsLetterOf (𝑊) (layerE Cat ws (dualPorts (Cat.ports ws cJ.1)) (sideCurs oR) (sideCurs oL))
        (rotSidesLeafB Cat ws oR oL cJ o) x) → U x →
      lm x = rotSidesImg Cat ws pI sIR sIL (dualPorts (Cat.ports ws cJ.1)) (sideCurs oR) (sideCurs oL) o
        (rotSidesLeafB Cat ws oR oL cJ o) x)
    (hsrc : ∀ (j : ℕ) (e : ℕ × ℕ), (srcWO sIR (sideCurs oR) ++ srcWO sIL (sideCurs oL))[j]? = some e →
      RotInclSrc T code act inProgram outP X (𝑊) passes cD yD lD tD oD vbD j e)
    {dJ' : CExpr P.R.signature} {oJD vbJD : ℕ} {lJD : H} {τ : ℕ → ℕ}
    (hJ : NodeSimS T code act inProgram outP X (𝑊) passes lm U cT cD yT yD τ xJ dJ'
      (o + leafCount (CExpr.tensor (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1)))
          (Cat.cupPorts ws (dualPorts (Cat.ports ws cJ.1)))) +
        leafCount (CExpr.tensor (layerE Cat ws (dualPorts (Cat.ports ws cJ.1)) (sideCurs oR) (sideCurs oL))
          (Cat.idPorts ws (Cat.ports ws cJ.1))) + leafCount (Cat.idPorts ws (dualPorts (Cat.ports ws cJ.1)))) oJD
      (vb + nVars (CExpr.tensor (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1)))
          (Cat.cupPorts ws (dualPorts (Cat.ports ws cJ.1)))) +
        nVars (CExpr.tensor (layerE Cat ws (dualPorts (Cat.ports ws cJ.1)) (sideCurs oR) (sideCurs oL))
          (Cat.idPorts ws (Cat.ports ws cJ.1))) + nVars (Cat.idPorts ws (dualPorts (Cat.ports ws cJ.1)))) vbJD
      (permLift (outP (Cat.idPorts ws (Cat.ports ws cJ.1))) l) lJD)
    (hadj : ∀ (j : ℕ) (e z : ℕ × ℕ),
      (tgtWO sIR (dualPorts (Cat.ports ws cJ.1)).length (sideCurs oR) ++
        tgtWO sIL (dualPorts (Cat.ports ws cJ.1)).length (sideCurs oL))[j]? = some e →
      ((runSrc (𝑊) dJ' oJD)[j]?).map Prod.fst = some z →
      WireMove T code act inProgram outP X (𝑊) passes 1 cD yD e z
        (movesPerm (srcMoves T code act inProgram outP X (𝑊) lJD dJ' vbJD yD j))) :
    RotSidesHalf T code act inProgram outP X (𝑊) passes lm U cT cD yT yD
      (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1))) (Cat.cupPorts ws (dualPorts (Cat.ports ws cJ.1)))
      (.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
          (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cL.1 cLt.2 xL))
        (.tensor (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cR.1 cRt.2 xR)
          (Cat.idPorts ws (Cat.ports ws cLt.2))))
      (Cat.idPorts ws (Cat.ports ws cJ.1)) (Cat.idPorts ws (dualPorts (Cat.ports ws cJ.1))) xJ
      (Cat.idPorts ws (Cat.ports ws cJ.1))
      (.tensor (Cat.capPorts ws (Cat.ports ws cJ.1)) (Cat.idPorts ws (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1)))
      tD o vb oD vbD l lD := by
  obtain ⟨eS, eG⟩ := rotNode_layer_eq Cat htr xR xL hR hL hwR hwL
  unfold PlusCatalogue.rotMapE at hpos hTy
  rw [eS] at hpos hTy hJ ⊢
  rw [eG] at hpos hTy ⊢
  set D := dualPorts (Cat.ports ws cJ.1) with hDdef
  have hJlen : (runSrc (𝑊) xJ (o + leafCount (CExpr.tensor (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL))
        (Cat.cupPorts ws D)) + leafCount (CExpr.tensor (layerE Cat ws D (sideCurs oR) (sideCurs oL))
        (Cat.idPorts ws (Cat.ports ws cJ.1))) + leafCount (Cat.idPorts ws D))).length ≤
      (tgtWO sIR D.length (sideCurs oR) ++ tgtWO sIL D.length (sideCurs oL)).length := by
    have hty := hTy.2.1.2.2
    have e := congrArg List.length hty
    simp only [outLettersC, inLettersC, List.length_append] at e
    have h1 := length_runTgt_outL (X := X) (ws := 𝑊) (layerE Cat ws D (sideCurs oR) (sideCurs oL)) 0
    have h2 := length_runTgt_outL (X := X) (ws := 𝑊) (Cat.idPorts ws (Cat.ports ws cJ.1)) 0
    have h3 := length_runSrc_inL (X := X) (ws := 𝑊) (Cat.idPorts ws D) 0
    have h4 := length_runSrc_inL (X := X) (ws := 𝑊) xJ 0
    have h5 := length_runSrc_inL (X := X) (ws := 𝑊) (Cat.idPorts ws (Cat.ports ws cJ.1)) 0
    rw [← h1, ← h2, ← h3, ← h4, ← h5] at e
    rw [length_runSrc_any (ws := 𝑊) xJ _ 0]
    have hQ := length_runSrc_idPorts_sidePortW Cat ws (fun _ _ => (0 : ℕ)) D 0 0
    have hP : (runTgt (𝑊) (Cat.idPorts ws (Cat.ports ws cJ.1)) 0).length =
        (runSrc (𝑊) (Cat.idPorts ws (Cat.ports ws cJ.1)) 0).length := by rw [runSrc_idPortsR]
    have hG := (layerE_lengths Cat hne hRok hLok).2
    rw [length_sidePortW] at hQ
    cases hc1 : sideCurs oR <;> cases hc2 : sideCurs oL <;>
      simp only [hc1, hc2, tgtWO, List.length_nil, List.length_singleton, List.length_append] at hG e ⊢ <;> omega
  exact rotSidesHalf_of_img Cat hact hpass hne hRok hLok (occFree_idPorts Cat ws _) (occFree_idPorts Cat ws _)
    hpos hlm hsrc hJ hJlen hadj

end SymPlGH.Paper.Section14Composite
