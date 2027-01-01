module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxFlip
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWReading

/-!
# The runs of the shaded doubled leaf: the start of the row before the box (Lemma
14.39(d))

The stretches on the two edges of the leaf are `I` and `J`: on the edge of `d` lies `I` for the leaf at `x` and `J`
for the leaf at `y`, on the edge of `L d` the other one (`Record.sl_stretch_sides`). The content of `W` after the two
rotations of the pipeline has its target items in blocks along the rotated reading `S_u B S_h ρ A`
(`Record.slRf₂_aligned`), so they are cut after the blocks of `S_u B`; the cups are placed at item boundaries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The stretches on the two edges of the leaf.** -/
theorem Record.sl_stretch_sides (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hFF : r.graph.F (r.graph.F d) = d) :
    (r.graph.slSide d = false →
      r.slBs d = stretchItemsOf (r.sbParts d).I ∧ r.slA d = stretchItemsOf (r.sbParts d).J) ∧
    (r.graph.slSide d = true →
      r.slBs d = stretchItemsOf (r.sbParts d).J ∧ r.slA d = stretchItemsOf (r.sbParts d).I) := by
  have hA : r.slA d = stretchItemsOf ((r.stretches.lookup (r.graph.F d)).getD []) := by
    unfold Record.slA; rw [hRL]
  have hBs : r.slBs d = stretchItemsOf ((r.stretches.lookup d).getD []) := rfl
  have hJ : (r.sbParts d).J = (r.stretches.lookup (r.graph.sbE₂ d)).getD [] := rfl
  have hI' : (r.sbParts d).I = (r.stretches.lookup (r.graph.sbE₁ d)).getD [] := rfl
  unfold DartCode.sbE₂ DartCode.sbE₁ at hJ hI'
  have hs : r.graph.slSide d = r.graph.shore.getD d false := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hs] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte] at hJ hI'
    rw [hA, hBs, hJ, hI']; exact ⟨rfl, rfl⟩
  · rw [hs] at h
    simp only [h, ↓reduceIte, hFF] at hJ hI'
    rw [hA, hBs, hJ, hI']; exact ⟨rfl, rfl⟩

theorem Record.pushExprs_eq_with' : ∀ (r : Record) (es : List ENode), r.pushExprs es = { r with exprs := r.exprs ++ es }
  | r, [] => by simp [Record.pushExprs]
  | r, e :: es => by
    rw [Record.pushExprs, Record.pushExprs_eq_with' (r.pushExpr e) es]
    simp [Record.pushExpr]

/-- The piece words of the string of `I` have as many letters as the items of `I`. -/
theorem Record.sbIPieces_letters (hI : RunInv K r) {ws : WordProgram}
    (hext : ∃ more, ws = (r.sbParts d).sI.2 ++ more) :
    (itemsWord ws (fwdItems (r.sbIPieces d))).length = sbItemsLen ws (stretchItemsOf (r.sbParts d).I) := by
  set l := stretchContour (r.sbParts d).I with hl
  have hlb : ∀ x ∈ l, x.1 < r.program.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
  have hF := pushAllPieces_forall₂ hI.backward l hlb (ws' := ws) hext
  obtain ⟨hpw, -⟩ := flatMap_word_of_forall₂ hF
  rw [itemsWord_fwdItems', Record.sbIPieces_eq]
  have e1 : ((pushAllPieces r.program l).map ws.word).flatten = (pushAllPieces r.program l).flatMap ws.word := by
    simp [List.flatMap]
  rw [e1, hpw]
  unfold itemsString sbItemsLen
  rw [List.length_flatMap, ← stretchZ_fst, hl, ← stretchZ_snd, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun z hzm => ?_
  obtain ⟨f, hf, hzf⟩ := List.mem_flatMap.mp hzm
  have hft : f.2 ∈ r.trees := r.mem_trees_lookup _ f hf
  have hndt : f.2.keys.Nodup := (List.nodup_flatMap.mp hI.keysNodup).1 _ hft
  obtain ⟨hnode, -⟩ := RTree.zitems_inv f.2 hndt z hzf
  simp only [Function.comp_apply, hnode]
  unfold crossWord; split <;> simp [dualWord_length]

theorem slItemFlag_fst (r : Record) (it : RItem) : (r.slItemFlag it).1 = it.node := by
  unfold Record.slItemFlag
  rcases it with ⟨k, _ | _ | _, p⟩ <;> rfl

section Align

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The content of `W` after the two rotations has its target items in blocks along `S_u B S_h ρ A`.** -/
theorem Record.slRf₂_aligned (hK : K.DetachedLocal) (hI : RunInv K r) (hWE : SLWEnds r d) {R : Record}
    (hT : R.WellTyped K) (hWN : ∀ p < R.program.length, R.program.word p ≠ [])
    (hR₂ : (r.slRf₂ ops d).1.Extends R) :
    ∃ ta, R.exprLegs K (r.slRf₂ ops d).2.node = some ([], ta) ∧
      SlLegsAligned R.program ta (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d) ∧
      ∀ it ∈ ta, it.InProgram r.program := by
  obtain ⟨Ms, hread, hMs⟩ := Record.slW_split hI hWE
  set f := r.slW d with hf
  obtain ⟨its, hl, hal⟩ := hI.contentItems f hWE.W_mem
  have hc : f.2.2 < r.exprs.length := Record.exprLegs_lt hl
  set rf₀ := r.slRf₀ d with hrf₀
  set rf₁ := slRotItems ops ((r.slY₀ d).map r.slItemFlag) rf₀ with hrf₁
  have hrf₂ : r.slRf₂ ops d = slRotItems ops ((r.slA d).map r.slItemFlag) rf₁ := rfl
  have hn₀ : rf₀.2.node = f.2.2 := Record.slFormOf_node r _
  -- the extensions
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hE₀ : r.Extends rf₀.1 := ⟨⟨ms, hms⟩, ⟨[], by simp [hrf₀, Record.slRf₀]⟩⟩
  have hE₁₂ : rf₁.1.Extends (r.slRf₂ ops d).1 := by rw [hrf₂]; exact slRotItems_extends ops _ _
  have hE₀₁ : rf₀.1.Extends rf₁.1 := slRotItems_extends ops _ _
  have hER : r.Extends R := (hE₀.trans' hE₀₁).trans' (hE₁₂.trans' hR₂)
  have hR₁ : rf₁.1.Extends R := hE₁₂.trans' hR₂
  have hlR : R.exprLegs K f.2.2 = some ([], its.flatten) := by
    rw [exprLegs_extend hK hER hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hc]; exact hl
  -- the blocks along the reading, on the program of `R`
  obtain ⟨mR, hmR⟩ := hER.program
  obtain ⟨sc, tc, hlc, -, -, hin⟩ := hI.typed f.2.2 hc
  rw [hl] at hlc
  cases hlc
  have hmem : ∀ it ∈ Record.faceReading f, it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨f, hWE.W_mem, (faceReading_mem_iff _ _).mp hit⟩
  have hal' : SlLegsAligned R.program its.flatten (Record.faceReading f) := by
    refine ⟨its, rfl, ?_⟩
    have key : ∀ (rd : List RItem) (bs : List (List Item)), (∀ it ∈ rd, it ∈ r.allItems) →
        (∀ b ∈ bs, ∀ it ∈ b, it.InProgram r.program) →
        List.Forall₂ (fun (it : RItem) (b : List Item) =>
          (itemsWord r.program b).length = (r.program.word it.node).length) rd bs →
        List.Forall₂ (fun (it : RItem) (b : List Item) =>
          (itemsWord R.program b).length = (R.program.word it.node).length) rd bs := by
      intro rd bs hrd hbs h2
      induction h2 with
      | nil => exact .nil
      | @cons a b rd' bs' hab _ ih =>
        refine .cons ?_ (ih (fun it hit => hrd it (List.mem_cons_of_mem _ hit))
          (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')))
        rw [hmR, itemsWord_append_prog _ _ _ (fun it hit => hbs b List.mem_cons_self it hit),
          word_prefix _ _ _ (Record.item_node_lt hI (hrd a List.mem_cons_self))]
        exact hab
    exact key _ _ hmem (fun b hb it hit => hin it (by simp; exact ⟨b, hb, hit⟩)) hal
  rw [hread] at hal'
  -- the two rotations
  have hfl : ∀ it, (r.slItemFlag it).1 = it.node := slItemFlag_fst r
  have hnY : ∀ it ∈ r.slY₀ d, it.node < rf₀.1.program.length := fun it hit => by
    have := Record.item_node_lt hI (hmem it (by rw [hread]; simp [hit]))
    show it.node < (r.slProgram d).length
    rw [hms, List.length_append]; omega
  obtain ⟨ta₁, hl₁, ha₁, hp₁⟩ := slRotItems_aligned ops hT hWN r.slItemFlag hfl (r.slY₀ d) (r.slA d ++ Ms) rf₀
    (by rw [← hrf₁]; exact hR₁) (by rw [hn₀]; exact hc) hnY its.flatten (by rw [hn₀]; exact hlR)
    (by simpa [List.append_assoc] using hal')
  have hnode₁ : rf₁.2.node < rf₁.1.exprs.length :=
    (slRotItems_scratchOK ops (forms₀ := []) _ rf₀ (by simp) (by simp) (by rw [hn₀]; exact hc)).2.2
  have hnA : ∀ it ∈ r.slA d, it.node < rf₁.1.program.length := fun it hit => by
    have := Record.item_node_lt hI (hmem it (by rw [hread]; simp [hit]))
    have h1 : (r.slProgram d).length ≤ rf₁.1.program.length := hE₀₁.programLength_le
    have h2 : r.program.length ≤ (r.slProgram d).length := by rw [hms, List.length_append]; omega
    omega
  obtain ⟨ta₂, hl₂, ha₂, hp₂⟩ := slRotItems_aligned ops hT hWN r.slItemFlag hfl (r.slA d) (Ms ++ r.slY₀ d) rf₁
    (by rw [← hrf₂]; exact hR₂) hnode₁ hnA ta₁ hl₁ (by simpa [List.append_assoc] using ha₁)
  refine ⟨ta₂, by rw [hrf₂]; exact hl₂, ?_, fun it hit => hin it (by
    simpa using (hp₂.trans hp₁).subset hit)⟩
  rw [hMs] at ha₂
  simpa [List.append_assoc] using ha₂

end Align

end SymPlGH.Paper.Section14Record
