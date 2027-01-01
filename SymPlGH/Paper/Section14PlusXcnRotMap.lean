module

public import SymPlGH.Paper.Section14PlusXcnPack
public import SymPlGH.Paper.Section14PlusWrapCup
public import SymPlGH.Paper.Section14PlusC1CupDataPort
public import SymPlGH.Paper.Section14PlusDiscFamilyVarText
public import SymPlGH.Paper.Section14PlusDiscRotHext

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The letter of a port in a rotated map occurs at the cup of the corresponding wrap. -/
theorem xcn_rotPort_cov {α β : Type} (oR : Option α) (oL : Option β)
    (ss : List (Option (RotSide P) × Option (RotSide P))) (Qp Pp Rest : List (ℕ × Bool))
    (oCq oP₁ oQ oP oD oR' : ℕ) {t u : ℕ} (ht : t < Qp.length)
    (hu : u < (Cat.pws ws [Qp.getD t (0,false)]).length) :
    ∃ e ∈ rotPortEntries Cat ws oR oL ss Qp Pp Rest oCq oP₁ oQ oP oD oR',
      e.1 ++ e.2.2.1 = rotWrapPath oR oL ss t ++ [Step.compL, Step.tens_r] ∧ BandCov e (oCq + 2*t, 0+u) u := by
  set W := Cat.plusProgram ws
  let ls := cupGroupLens W Qp
  have ht' : t < ls.length := by simpa [ls,cupGroupLens] using ht
  have hu' : u < ls.getD t 0 := by
    rw [List.getD_eq_getElem _ _ ht] at hu
    rw [List.getD_eq_getElem _ _ ht']
    simpa [PlusCatalogue.pws,ls,cupGroupLens,W] using hu
  set g := (ls.take t).sum + u with hg
  have hgn : g < ls.sum := take_sum_add_lt_sum _ t u ht' hu'
  have hinv : cupGroupInv (cupGroupLens W Qp) oCq g = (oCq + 2*t,u) := cupGroupInv_port _ oCq t u ht' hu'
  have hflat : g < (Qp.flatMap (portWordAt W)).length := by
    simpa [ls,cupGroupLens,List.length_flatMap] using hgn
  obtain ⟨⟨hb1,hb2⟩,hidx,-⟩ := cupGroupInv_spec Cat ws W Qp oCq g hflat
  rw [hinv] at hb1 hb2 hidx
  have hsplit : lensSplit ls g = (t,u) := lensSplit_port _ t u ht' hu'
  have hmem := idxEntries_mem (o:=oCq) (nLeaves := leafCount (Cat.cupPorts ws Qp))
    (bound := ls.sum+1) (idx:= cupGroupIndex ls oCq) (tgt := rotCupKey oR oL ss ls)
    (x := (oCq+2*t,u)) (j:=g) hidx hb1 hb2 (by dsimp only; omega)
  refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hmem)))), ?_, Or.inr ?_⟩
  · simp [partL,rotCupKey,hsplit]
  · simp [partL,rotCupKey,hsplit]

variable (K : RecordKit) (r : Record)

/-- The nonempty port blocks have real cups. The extra port when the list is empty has no letters. -/
theorem xcn_rotMap_pack (oR oL : Option (RotSide P))
    (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ : List Item) (Rest : List (ℕ × Bool))
    (base oP₁ oQ oP oD oR' : ℕ) (es : List GeomEntry) (E S : List LetterEntry) (cs : List CupRow)
    (hc : ∀ t < (rotPorts Cat r.program c₁).length, BandT Cat K r (base + 2*t) 0
      (Cat.pws r.program [(rotPorts Cat r.program c₁).getD t (0,false)]))
    (h : CrossLetterPack Cat K r es E cs) :
    let p := rotInnerPath oR oL ss (rotPorts Cat r.program c₁).length
    CrossLetterPack Cat K r (rotMapE' Cat r.program oR oL ss c₁ base es)
      (rotPortEntries Cat r.program oR oL ss (dualPorts (Cat.ports r.program c₁))
        (Cat.ports r.program c₁) Rest base oP₁ oQ oP oD oR' ++ S ++ prefL p E)
      (cupPrefR p cs) := by
  intro p e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    replace ht := List.mem_range.mp ht
    right
    unfold CrossLetterBound
    dsimp only
    rw [bandKeyStart_ownKey]
    refine ⟨fun u hu => ?_, hc t ht⟩
    have hne := List.ne_nil_of_length_pos (Nat.zero_le u |>.trans_lt hu)
    have hv : rotPorts Cat r.program c₁ = dualPorts (Cat.ports r.program c₁) := by
      unfold rotPorts at ht hne ⊢
      cases hq : dualPorts (Cat.ports r.program c₁) with
      | nil =>
        rw [hq] at ht hne
        change t < 1 at ht
        have : t = 0 := by omega
        simp [this, PlusCatalogue.pws, word_emptyPort] at hne
      | cons => rfl
    rw [hv] at ht hu
    obtain ⟨v,hv,hp,hb⟩ := xcn_rotPort_cov Cat r.program oR oL ss _ (Cat.ports r.program c₁)
      Rest base oP₁ oQ oP oD oR' ht hu
    exact ⟨v,List.mem_append_left _ (List.mem_append_left _ hv),hp,hb⟩
  · exact ((h.pref p).mono (fun _ => List.mem_append_right _)) e he


private theorem xcn_rotMap_both {gs : List GeomEntry} {E : List LetterEntry} {cs : List CupRow}
    {Δ : Disc Letter (Piece P)} (h : CrossLetterPack Cat K r gs E cs) :
    (∀ d, (discParts Δ).disc = some d → CrossLetterPack Cat K r gs E cs) ∧
    (∀ b, (discParts Δ).body = some b → CrossLetterPack Cat K r (prefE [Step.tens_l] gs)
      (prefL [Step.tens_l] E) (cupPrefR [Step.tens_l] cs)) := ⟨fun _ _ => h, fun _ _ => h.pref _⟩

set_option maxHeartbeats 2400000 in
/-- A rotated map reads its new wraps at the cups of the dual ports, and the old wraps inside the seams. -/
theorem Record.xcn_rotMap (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
    {i o tR tL j k : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (h : Record.XcnAt Cat K r leg cands j
      (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)) :
    Record.XcnAt Cat K r leg cands i o := by
  obtain ⟨hi,he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hj,-⟩ := Record.childAt Cat K r hw he .rotMap
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_rotMap] at hP
  unfold Record.XcnAt
  split at hP
  · rename_i Δ hd
    obtain ⟨dJ,lR,lL,lJ,cJ,cR,cL,cLt,cRt,oR,oL,ss,hΔj,hR,hL,hJ,hcJ,hcR,hcL,hcLt,hcRt,hppR,hppL,hseams,rfl⟩ :=
      rotMapDisc'_eq_some' Cat r.program leg cands hd
    have hnodes : cJ.1.all (itemIsNode r.program) = true := by
      by_contra hx
      simp only [rotMapDisc', hΔj,hR,hL,hJ,hcJ,hcR,hcL,hcLt,hcRt,ite_eq_right hx, reduceCtorEq] at hd
    simp only [Record.envParts', ite_eq_left hj] at hΔj
    obtain ⟨xR,xL,hx⟩ := Record.xAt_rotMap hw he hR hL hJ hcJ hcR hcL hcLt hcRt hnodes
    have hoff : Record.childOff Cat K r i [Step.compL, Step.tens_r] o =
        o + max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length := by
      simp only [Record.childOff, hx, PlusCatalogue.rotMapE, compressedBase, leafCount_idPorts_max]
    have hc : ∀ t < (rotPorts Cat r.program cJ.1).length,
        BandT Cat K r (o + max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length + 2*t) 0
          (Cat.pws r.program [(rotPorts Cat r.program cJ.1).getD t (0,false)]) := by
      intro t ht
      rw [List.getD_eq_getElem _ _ ht]
      intro hne
      have hh := hw.rotMap_cup he hR hL hJ hcJ hcR hcL hnodes (List.getElem?_eq_getElem ht) hne
      exact ⟨_, _, hh.leaf, hh.below, fun u _ => by simp [PlusCatalogue.pws]⟩
    rw [hP, Record.wrapEs', Record.bandRows, Record.letterEs']
    simp only [dite_eq_left hi,he',Record.c1Ext,Record.rotExtLetterEs,he,Record.rotMapLetterEs,
      hR,hL,hJ,hcJ,hcR,hcL,hcLt,hcRt,hppR,hppL,hseams,dite_eq_left hj,hoff]
    apply xcn_rotMap_both
    exact xcn_rotMap_pack Cat K r oR oL ss cJ.1 _ _ _ _ _ _ _ _ _ _ _ hc (h.1 dJ hΔj)
  · rw [hP]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩


end SymPlGH.Paper.Section14Composite
