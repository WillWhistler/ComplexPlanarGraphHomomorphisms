module

public import SymPlGH.Paper.Section14PlusDiscRotSidesLayer
public import SymPlGH.Paper.Section14PlusDiscRotHalves
public import SymPlGH.Paper.Section14PlusDiscFamilyRotIncl
public import SymPlGH.Paper.Section14PlusDiscNodeSimS

/-!
# The half of the sides and the seams from the images of the letters (Section 14.10, Lemma 14.47)

At the expansion `(1_S ⊗ cup_Q) ; ((G ⊗ 1_P) ; ((1_Q ⊗ (x_J ⊗ 1_P)) ; D))` of the map of a rotated form, with `S` the
identities of the sources of the sides and `G` the layer of the sides (`layerE`), give the letters of `1_S` and `G`
their images (`rotSidesImg`): the port letter `u` of the port `t` the image `pI t u`, the segment `m` of the current of
the right (left) side the image `sIR m` (`sIL m`). When the letter map agrees with these images, the half of the sides
and the seams holds (`rotSidesHalf_of_img`) given, in the disc,

* at the source: the source place `j` of the disc joined with move `1` to the image of the source of the `j`-th side,
  no move on its way down (`RotInclSrc`, from the readers of the inclusions);
* at the map of the form: the image of the target of the `j`-th side joined to the source place `j` of the disc of the
  map of the form with the move of that place (from the bands of the adjoints);

and the simulation of the map of the form by its disc.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws

/-- The identities of the sources of the sides. -/
def sidesSrcE (sR sL : Option (ℕ × ℕ)) : CExpr P.R.signature :=
  Cat.idPorts ws (srcPortsO Cat ws sR ++ srcPortsO Cat ws sL)

/-- **The images of the letters of the identities of the sources of the sides and of the layer of the sides**, the
first at the leaf `o`, the second at the leaf `oB`. -/
def rotSidesImg {α : Type} (pI : ℕ → ℕ → α) (sIR sIL : ℕ → α) (D : List (ℕ × Bool)) (sR sL : Option (ℕ × ℕ))
    (o oB : ℕ) (x : ℕ × ℕ) : α :=
  if x.1 < oB then (srcWO sIR sR ++ srcWO sIL sL).getD (x.1 - o) (sIR 0)
  else layerImg Cat ws pI sIR sIL D sR sL oB x

theorem length_runSrc_idPorts_sidePortW (pI : ℕ → ℕ → ℕ × ℕ) :
    ∀ (ps : List (ℕ × Bool)) (t o : ℕ),
      (runSrc (𝑊) (Cat.idPorts ws ps) o).length = (sidePortW Cat ws pI t ps).length
  | [], t, o => by simp [PlusCatalogue.idPorts, runSrc, lettersAt, sidePortW, portWordAt_emptyLeaf Cat ws]
  | [p], t, o => by simp [PlusCatalogue.idPorts, runSrc, lettersAt, sidePortW]
  | p :: q :: ps, t, o => by
      have := length_runSrc_idPorts_sidePortW pI (q :: ps) (t + 1) (o + leafCount (CExpr.identity p : CExpr P.R.signature))
      change (runSrc (𝑊) (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) o).length = _
      rw [runSrc, List.length_append, sidePortW_cons, List.length_append, this]
      simp [runSrc, lettersAt]

theorem sideOccFree_cupPorts : ∀ ps : List (ℕ × Bool), OccFree (Cat.cupPorts ws ps) = true
  | [] => rfl
  | [_] => rfl
  | _ :: q :: ps => by
      simp only [PlusCatalogue.cupPorts, OccFree, sideOccFree_cupPorts (q :: ps), Bool.and_self]

variable {ws}

theorem sidesSrc_img {sR sL : Option (ℕ × ℕ)} {sIR sIL : ℕ → ℕ × ℕ}
    (hR : ∀ N M, sR = some (N, M) → (portWordAt (𝑊) (Cat.leafAddr ws (N, true), false)).length = 1)
    (hL : ∀ N M, sL = some (N, M) → (portWordAt (𝑊) (Cat.leafAddr ws (N, true), false)).length = 1) :
    sidePortW Cat ws (fun t _ => (srcWO sIR sR ++ srcWO sIL sL).getD t (sIR 0)) 0
      (srcPortsO Cat ws sR ++ srcPortsO Cat ws sL) = srcWO sIR sR ++ srcWO sIL sL := by
  cases sR with
  | none =>
      cases sL with
      | none => rfl
      | some nm => obtain ⟨N, M⟩ := nm; simp [srcPortsO, srcWO, sidePortW, hL N M rfl]
  | some nm =>
      obtain ⟨N, M⟩ := nm
      cases sL with
      | none => simp [srcPortsO, srcWO, sidePortW, hR N M rfl]
      | some nm' => obtain ⟨N', M'⟩ := nm'; simp [srcPortsO, srcWO, sidePortW, hR N M rfl, hL N' M' rfl]

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}

theorem img_at_of_map {l : List ((ℕ × ℕ) × Bool)} {w : List (ℕ × ℕ)} {img : ℕ × ℕ → ℕ × ℕ}
    (h : l.map (fun x => img x.1) = w) {k : ℕ} {x : (ℕ × ℕ) × Bool} (hx : l[k]? = some x) :
    w[k]? = some (img x.1) := by
  subst h; rw [List.getElem?_map, hx]; rfl

/-- **The half of the sides and the seams** at the expansion of the map of a rotated form whose sides are given by
their currents, from the images of the letters of `1_S` and `G`. -/
theorem rotSidesHalf_of_img (hact : ∀ t, act t 1 = 1)
    (hpass : ∀ l s t' j, passes l s t' j → 0 < j ∧ tableCont (𝑊) s (portWordAt (𝑊) s).length j = j - 1)
    {D : List (ℕ × Bool)} (hD : D ≠ []) {sR sL : Option (ℕ × ℕ)} (hR : RotSideWordsOK Cat ws D sR) (hL : RotSideWordsOK Cat ws D sL)
    {P₁ J Pp Dd tD : CExpr P.R.signature} (hP₁ : OccFree P₁ = true) (hPp : OccFree Pp = true)
    {o iT vb oD vbD : ℕ} {l lD : H} {pI : ℕ → ℕ → ℕ × ℕ} {sIR sIL : ℕ → ℕ × ℕ}
    (hpos : PosAt cT (.comp (.tensor (sidesSrcE Cat ws sR sL) (Cat.cupPorts ws D))
      (.comp (.tensor (layerE Cat ws D sR sL) P₁) (.comp (.tensor (Cat.idPorts ws D) (.tensor J Pp)) Dd))) o iT vb)
    (hlm : ∀ x : ℕ × ℕ, (IsLetterOf (𝑊) (sidesSrcE Cat ws sR sL) o x ∨
      IsLetterOf (𝑊) (layerE Cat ws D sR sL) (o + leafCount (CExpr.tensor (sidesSrcE Cat ws sR sL) (Cat.cupPorts ws D))) x) →
      U x → lm x = rotSidesImg Cat ws pI sIR sIL D sR sL o
        (o + leafCount (CExpr.tensor (sidesSrcE Cat ws sR sL) (Cat.cupPorts ws D))) x)
    (hsrc : ∀ (j : ℕ) (e : ℕ × ℕ), (srcWO sIR sR ++ srcWO sIL sL)[j]? = some e →
      RotInclSrc T code act inProgram outP X (𝑊) passes cD yD lD tD oD vbD j e)
    {dJ : CExpr P.R.signature} {oJD vbJD : ℕ} {lJD : H} {τ : ℕ → ℕ}
    (hJ : NodeSimS T code act inProgram outP X (𝑊) passes lm U cT cD yT yD τ J dJ
      (o + leafCount (CExpr.tensor (sidesSrcE Cat ws sR sL) (Cat.cupPorts ws D)) +
        leafCount (CExpr.tensor (layerE Cat ws D sR sL) P₁) + leafCount (Cat.idPorts ws D)) oJD
      (vb + nVars (CExpr.tensor (sidesSrcE Cat ws sR sL) (Cat.cupPorts ws D)) +
        nVars (CExpr.tensor (layerE Cat ws D sR sL) P₁) + nVars (Cat.idPorts ws D)) vbJD (permLift (outP Pp) l) lJD)
    (hJlen : (runSrc (𝑊) J (o + leafCount (CExpr.tensor (sidesSrcE Cat ws sR sL) (Cat.cupPorts ws D)) +
        leafCount (CExpr.tensor (layerE Cat ws D sR sL) P₁) + leafCount (Cat.idPorts ws D))).length ≤
      (tgtWO sIR D.length sR ++ tgtWO sIL D.length sL).length)
    (hadj : ∀ (j : ℕ) (e z : ℕ × ℕ), (tgtWO sIR D.length sR ++ tgtWO sIL D.length sL)[j]? = some e →
      ((runSrc (𝑊) dJ oJD)[j]?).map Prod.fst = some z →
      WireMove T code act inProgram outP X (𝑊) passes 1 cD yD e z
        (movesPerm (srcMoves T code act inProgram outP X (𝑊) lJD dJ vbJD yD j))) :
    RotSidesHalf T code act inProgram outP X (𝑊) passes lm U cT cD yT yD (sidesSrcE Cat ws sR sL)
      (Cat.cupPorts ws D) (layerE Cat ws D sR sL) P₁ (Cat.idPorts ws D) J Pp Dd tD o vb oD vbD l lD := by
  -- notation for the leaves
  set S := sidesSrcE Cat ws sR sL with hSdef
  set G := layerE Cat ws D sR sL with hGdef
  set oB := o + leafCount (CExpr.tensor S (Cat.cupPorts ws D)) with hoB
  set sW := srcWO sIR sR ++ srcWO sIL sL with hsW
  set tW := tgtWO sIR D.length sR ++ tgtWO sIL D.length sL with htW
  set W := sidePortW Cat ws pI 0 D with hW
  set img := rotSidesImg Cat ws pI sIR sIL D sR sL o oB with himg
  have hlcS : o + leafCount S ≤ oB := by simp only [hoB, lc_tensor]; omega
  have hSe : leafCount S = leafCount (Cat.idPorts ws (srcPortsO Cat ws sR ++ srcPortsO Cat ws sL)) := rfl
  -- the identities of the sources
  have hS : PieceImg (𝑊) passes cT img S o sW sW := by
    have h0 := PieceImg.idPorts Cat (passes := passes) (img := img) (pI := fun t _ => sW.getD t (sIR 0))
      (srcPortsO Cat ws sR ++ srcPortsO Cat ws sL) 0 o hpos.compL.tens_l (fun x h1 h2 => by
        simp only [himg, rotSidesImg, sideIdImg]
        rw [if_pos (by omega)]
        simp [hsW])
    rwa [sidesSrc_img Cat (sideOK_src Cat hR) (sideOK_src Cat hL)] at h0
  -- the layer of the sides
  have hG : PieceImg (𝑊) passes cT img G oB (sW ++ W) (W ++ tW) := by
    have h0 := PieceImg.layer Cat (img := img) (pI := pI) (sIR := sIR) (sIL := sIL) hpass hD sR sL oB
      hpos.compR.compL.tens_l hR hL (fun x h1 h2 => by
        simp only [himg, rotSidesImg]; rw [if_neg (by omega)])
    exact h0.congr (by simp [hsW, hW]) (by simp [htW, hW])
  have hlmS : ∀ x : ℕ × ℕ, IsLetterOf (𝑊) S o x → U x → lm x = img x :=
    fun x h hu => hlm x (Or.inl h) hu
  have hlmG : ∀ x : ℕ × ℕ, IsLetterOf (𝑊) G oB x → U x → lm x = img x :=
    fun x h hu => hlm x (Or.inr h) hu
  have hfS : OccFree S = true := occFree_idPorts Cat ws _
  have hfG : OccFree G = true := occFree_layerE Cat ws D sR sL
  have hfC : OccFree (Cat.cupPorts ws D) = true := sideOccFree_cupPorts Cat ws D
  refine ⟨TSideSim.ofPieceImgL hact hpass hpos.compL.tens_l hfS hS hlmS,
    TSideSim.ofPieceImgL hact hpass hpos.compR.compL.tens_l hfG hG hlmG, ?_, ?_, ?_⟩
  · -- the bands from the identities of the sources into the layer
    intro k a b hk ha hb hua hub
    rw [srcMoves, movesPerm_srcMoves_occFree T code act inProgram outP X (𝑊) hact _ (by simp [OccFree, hfG, hP₁])]
    apply WireMove.of_eq
    rw [List.getElem?_map] at ha hb
    obtain ⟨xa, hxa, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [runTgt, List.getElem?_append_left hk] at hxa
    have hkS : k < sW.length := by
      have := congrArg List.length hS.tgt; rw [List.length_map] at this; omega
    have hkG : k < (runSrc (𝑊) G oB).length := by
      have := congrArg List.length hG.src; rw [List.length_map, List.length_append] at this; omega
    rw [runSrc, runSrc, List.getElem?_append_left hkG] at hxb
    have ea := img_at_of_map hS.tgt hxa
    have eb := img_at_of_map hG.src hxb
    rw [List.getElem?_append_left hkS] at eb
    rw [hlmS _ (runTgt_isLetter S o xa (List.mem_of_getElem? hxa)) hua,
      hlmG _ (runSrc_isLetter G oB xb (List.mem_of_getElem? hxb)) hub]
    exact Option.some.inj (ea.symm.trans eb)
  · -- the bands from the layer into the source of the map of the form
    intro k a b hk1 hk2 ha hb hua hub
    rw [← hoB] at hk1 hk2 hb
    have hQW : (runSrc (𝑊) (Cat.idPorts ws D) (oB + leafCount (CExpr.tensor G P₁))).length = W.length :=
      length_runSrc_idPorts_sidePortW Cat ws pI D 0 _
    rw [List.getElem?_map] at ha hb
    obtain ⟨xa, hxa, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp hb
    have hGl : (runTgt (𝑊) G oB).length = W.length + tW.length := by
      have := congrArg List.length hG.tgt; rw [List.length_map, List.length_append] at this; exact this
    have hkG : k < (runTgt (𝑊) G oB).length := by omega
    rw [runTgt, List.getElem?_append_left hkG] at hxa
    have ea := img_at_of_map hG.tgt hxa
    rw [List.getElem?_append_right (by omega)] at ea
    set j := k - (runSrc (𝑊) (Cat.idPorts ws D) (oB + leafCount (CExpr.tensor G P₁))).length with hj
    rw [hQW] at hj
    rw [← hj] at ea
    -- the letter of the source of the map of the form
    rw [runSrc, runSrc, List.getElem?_append_right (by omega), runSrc,
      List.getElem?_append_left (by omega)] at hxb
    obtain ⟨z, hz, hwz, hmv⟩ := hJ.src _ xb hxb hub
    have hadj' := hadj _ _ z ea (by first | exact hz | (rw [← hz]) | (rw [← hz]; congr 2; omega))
    rw [hlmG _ (runTgt_isLetter G oB xa (List.mem_of_getElem? hxa)) hua]
    -- the move of the band
    have hiQ : inLen (𝑊) (Cat.idPorts ws D) ≤ k := by
      rw [← length_runSrc (ws := 𝑊) _ (oB + leafCount (CExpr.tensor G P₁))]; omega
    have hjJ : k - inLen (𝑊) (Cat.idPorts ws D) < inLen (𝑊) J := by
      rw [← length_runSrc (ws := 𝑊) _ (oB + leafCount (CExpr.tensor G P₁)),
        ← length_runSrc (ws := 𝑊) J (oB + leafCount (CExpr.tensor G P₁) + leafCount (Cat.idPorts ws D))]; omega
    rw [srcMoves, srcMoves_tensor_right l _ _ _ yT hiQ,
      movesPerm_srcMoves_tensor T code act inProgram outP X (𝑊) l J Pp _ yT _ hjJ, armMove,
      topCL_occFree code act inProgram outP hact Pp hPp, moveAtOpt_one, mul_one]
    have hkj : k - inLen (𝑊) (Cat.idPorts ws D) =
        k - (runSrc (𝑊) (Cat.idPorts ws D) (oB + leafCount (CExpr.tensor G P₁))).length := by
      rw [length_runSrc]
    rw [hkj, hmv]
    have hjj : k - (runSrc (𝑊) (Cat.idPorts ws D) (oB + leafCount (CExpr.tensor G P₁))).length = j := by
      rw [hj, hQW]
    rw [hjj]
    exact hadj'.trans_one_right hwz
  · -- the source of the node
    intro j x hx hu
    rw [runSrc, runSrc, runSrc_cupPorts, List.append_nil] at hx
    have ex := img_at_of_map hS.src hx
    obtain ⟨z, hz, hw, hm⟩ := hsrc j _ ex
    refine ⟨z, hz, ?_, ?_⟩
    · rw [hlmS _ (runSrc_isLetter S o x (List.mem_of_getElem? hx)) hu]; exact hw
    · rw [hm, srcMoves]
      exact movesPerm_srcMoves_occFree T code act inProgram outP X (𝑊) hact _ (by simp [OccFree, hfS, hfC]) _ _ _ _

end SymPlGH.Paper.Section14Record
