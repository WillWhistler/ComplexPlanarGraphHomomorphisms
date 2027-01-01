module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesParts

/-!
# The merged content of the shaded bigon read on the legs (proof of Lemma 14.23)

The nodes of the strings of `I` and of the trees of the left side read, on the program after the move, the strings of
their contours (`Record.sb_word_sI`, `Record.sb_word_sLL`). The contents of the faces keep their values after the move
and have one letter for each leg of their readings (`Record.sb_contentMap_old`, `content_tgt_length`). So the content
of the merged face, at the legs `a₂ zJ zpy zLy^r a₁ zI zLx zpx^r b₂` labelled by `ℓ`, is the content of the second face
times the content of the first, each at its own reading, times the cup joining `zpx` to `zpy` and the cup joining `zLx`
to `zLy` (`Record.sb_merged_value`): the form of `bbMerge_value`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Strings on a grown program -/

theorem itemsString_grow (ws more : WordProgram) : ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 < ws.length) →
    itemsString (ws ++ more) l = itemsString ws l
  | [], _ => rfl
  | x :: l, h => by
    simp only [itemsString, List.flatMap_cons] at itemsString_grow ⊢
    rw [show crossWord (ws ++ more) x.1 x.2 = crossWord ws x.1 x.2 by
      simp only [crossWord]; rw [WordProgram.word_append ws more (h x List.mem_cons_self)]]
    rw [itemsString_grow ws more l fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem accWordS_grow (ws more : WordProgram) (o : Option ℕ) (h : ∀ P, o = some P → P < ws.length) :
    accWordS (ws ++ more) o = accWordS ws o := by
  cases o with
  | none => rfl
  | some P => exact WordProgram.word_append ws more (h P rfl)

theorem itemsString_nodes (ws : WordProgram) (ps : List ℕ) :
    itemsString ws (ps.map fun p => (p, false)) = ps.flatMap ws.word := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [itemsString, List.map_cons, List.flatMap_cons, crossWord] at ih ⊢
    simp only [Bool.false_eq_true, if_false, ih]

theorem pushAll_none_iff (ws : WordProgram) : ∀ l : List (ℕ × Bool), (pushAll ws l).1 = none → l = []
  | [], _ => rfl
  | _ :: _, h => by simp [pushAll] at h

theorem itemsString_append' (ws : WordProgram) (l₁ l₂ : List (ℕ × Bool)) :
    itemsString ws (l₁ ++ l₂) = itemsString ws l₁ ++ itemsString ws l₂ := by
  simp [itemsString, List.flatMap_append]

theorem stretchContour_lefts_cons (f : Bool × RTree) (fs : List (Bool × RTree)) (hf : f.1 = false) :
    stretchContour ((f :: fs).filter fun g => !g.1) = f.2.contour ++ stretchContour (fs.filter fun g => !g.1) := by
  simp [stretchContour, List.filter_cons, hf]

/-- **The strings of the nodes of the trees of the left side**, one after the other, are the string of their
contours. -/
theorem leftNodes_string {ws : WordProgram} (hB : Backward ws) : ∀ fs : List (Bool × RTree),
    (∀ f ∈ fs, f.2.NodesBelow ws.length) →
    ((leftNodes ws fs).1.filterMap id).flatMap (leftNodes ws fs).2.word =
      itemsString ws (stretchContour (fs.filter fun f => !f.1))
  | [], _ => by simp [leftNodes, stretchContour, itemsString]
  | f :: fs, hl => by
    by_cases hf : f.1 = true
    · have e : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      rw [e, leftNodes_string hB fs fun g hg => hl g (List.mem_cons_of_mem _ hg)]
      simp [hf]
    · have hf' : f.1 = false := by simpa using hf
      have hc := RTree.contour_below f.2 (hl f List.mem_cons_self)
      obtain ⟨⟨m₀, hm₀⟩, hB₀, hP₀, hw₀, -⟩ := pushAll_spec hB f.2.contour hc
      have hl' : ∀ g ∈ fs, g.2.NodesBelow (pushAll ws f.2.contour).2.length := fun g hg =>
        RTree.nodesBelow_le (by rw [hm₀]; simp) g.2 (hl g (List.mem_cons_of_mem _ hg))
      have ih := leftNodes_string hB₀ fs hl'
      obtain ⟨⟨m₁, hm₁⟩, -, -⟩ := leftNodes_spec (pushAll ws f.2.contour).2 fs hB₀ hl'
      have e : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 :: (leftNodes (pushAll ws f.2.contour).2 fs).1,
          (leftNodes (pushAll ws f.2.contour).2 fs).2) := by simp [leftNodes, hf, stringNode]
      rw [e, stretchContour_lefts_cons f fs hf', itemsString_append']
      simp only [List.filterMap_cons, id] at ih ⊢
      have hrest : itemsString (pushAll ws f.2.contour).2 (stretchContour (fs.filter fun g => !g.1)) =
          itemsString ws (stretchContour (fs.filter fun g => !g.1)) := by
        rw [hm₀]
        refine itemsString_grow ws m₀ _ fun x hx => ?_
        obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp hx
        exact RTree.contour_below g.2 (hl g (List.mem_cons_of_mem _ (List.mem_filter.mp hg).1)) x hx
      cases ho : (pushAll ws f.2.contour).1 with
      | none =>
        have hnil := pushAll_none_iff ws f.2.contour ho
        simp only [ho]
        rw [ih, hrest, hnil]
        rfl
      | some P =>
        simp only [ho, List.flatMap_cons]
        rw [ih, hrest, hm₁, WordProgram.word_append _ _ (hP₀ P ho)]
        have := hw₀
        rw [ho] at this
        rw [show (pushAll ws f.2.contour).2.word P = itemsString ws f.2.contour from this]

/-! ## The strings of the shaded bigon on the program after it -/

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- The program after the move is the program after the strings, grown. -/
theorem sb_program_grow_sLL : ∃ more, (r.sb d).program = (r.sbParts d).sLL.2 ++ more := by
  obtain ⟨a, ea⟩ := (Record.sb_norm_x hI d shadedKit₀ false).grow
  obtain ⟨b', eb⟩ := (Record.sb_norm_y hI d shadedKit₀ false).grow
  exact ⟨a ++ b', by rw [sb_program, eb, ea, List.append_assoc]⟩

/-- **The node of the string of `I`** reads, on the program after the move, the string of the contour of `I`. -/
theorem sb_word_sI :
    accWordS (r.sb d).program (r.sbParts d).sI.1 = itemsString r.program (stretchContour (r.sbParts d).I) := by
  obtain ⟨-, -, hP, hw, -⟩ := pushAll_spec hI.backward (stretchContour (r.sbParts d).I) (by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx)
  obtain ⟨m, em⟩ := sb_program_grow_sLL hI d
  obtain ⟨-, -, ⟨m', em'⟩, -⟩ := Record.sb_sLL_spec hI d
  have hP' : ∀ P, (r.sbParts d).sI.1 = some P → P < (r.sbParts d).sI.2.length := hP
  rw [em, em', List.append_assoc, accWordS_grow _ _ _ hP']
  exact hw

/-- **The node of the string of the trees of the left side** reads, on the program after the move, the string of
their contours. -/
theorem sb_word_sLL :
    accWordS (r.sb d).program (r.sbParts d).sLL.1 =
      itemsString r.program (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)) := by
  obtain ⟨⟨m₁, e₁⟩, hB₁, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨-, hB₂, h₂⟩ := Record.sb_sL_spec hI d
  have hL : ∀ x ∈ (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)), x.1 < (r.sbParts d).sL.2.length := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨o, ho, ho'⟩ := List.mem_filterMap.mp hp
    simp only [id] at ho'
    subst ho'
    exact h₂ p ho
  obtain ⟨-, -, hP, hw, -⟩ := pushAll_spec hB₂ _ hL
  obtain ⟨m, em⟩ := sb_program_grow_sLL hI d
  have hP' : ∀ P, (r.sbParts d).sLL.1 = some P → P < (r.sbParts d).sLL.2.length := hP
  rw [em, accWordS_grow _ _ _ hP']
  refine hw.trans ?_
  rw [itemsString_nodes]
  have hnb : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.NodesBelow (r.sbParts d).sI.2.length := fun f hf =>
    RTree.nodesBelow_le (by rw [e₁]; simp) f.2 (Record.sb_JI_fine hI d f hf).1
  rw [show (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) from rfl,
    leftNodes_string hB₁ _ hnb, e₁]
  refine itemsString_grow _ _ _ fun x hx => ?_
  obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
  exact RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_filter.mp hf).1).1 x hx

end Record

/-! ## The contents of the faces -/

section Contents

variable {K : RecordKit} {r : Record} (hI : RunInv K r)
include hI

/-- A content of a face is a node of the expressions. -/
theorem content_lt {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) : f.2.2 < r.exprs.length := by
  obtain ⟨its, hl, -⟩ := hI.contentItems f hf
  by_contra hi
  unfold Record.exprLegs at hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [legsFrom_eq, length_foldApp]; omega)] at hl
  cases hl

omit hI in
theorem itemWord_length (r : Record) (it : RItem) : (r.itemWord it).length = (r.program.word it.node).length := by
  unfold Record.itemWord
  split <;> simp [dualWord_length, length_crossWord]

/-- **A content has one letter for each leg of its reading.** -/
theorem content_tgt_length (nm : Naming) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    (nodeValue K r f.2.2).tgt.length = (readingLegs r.program nm (Record.faceReading f)).length := by
  have h := congrArg List.length (hI.contentLetters f hf)
  rw [List.length_map, List.length_flatMap] at h
  rw [h, readingLegs, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun it _ => ?_
  simp only [RItem.legs, length_names, List.length_map]
  exact itemWord_length r it

end Contents

/-! ## The merged content -/

theorem cup_rev_joinVal (u v : List ℕ) (ℓ : ℕ → ℕ) :
    (if u.reverse.map ℓ = (v.map ℓ).reverse then (1 : ℂ) else 0) = joinVal u v ℓ := by
  simp only [joinVal, List.map_reverse]
  by_cases h : u.map ℓ = v.map ℓ
  · simp [h]
  · have : ¬ (u.map ℓ).reverse = (v.map ℓ).reverse := fun e => h (List.reverse_injective e)
    simp [h, this]

theorem cup_rev_joinVal' (u v : List ℕ) (ℓ : ℕ → ℕ) :
    (if u.reverse.map ℓ = (v.map ℓ).reverse then (1 : ℂ) else 0) = joinVal v u ℓ := by
  rw [cup_rev_joinVal]
  simp only [joinVal]
  by_cases h : u.map ℓ = v.map ℓ
  · simp [h]
  · have : ¬ v.map ℓ = u.map ℓ := fun e => h e.symm
    simp [h, this]

namespace Record

variable {K : RecordKit} {r : Record}

/-- **The merged content of the shaded bigon** at the legs `a₂ zJ zpy zLy^r a₁ zI zLx zpx^r b₂` labelled by `ℓ`:
the content of the second face at its reading, times the content of the first face at its reading, times the cup
joining `zpx` to `zpy` and the cup joining `zLx` to `zLy`; here `b₂ a₂ zJ` and `a₁ zI` are the readings of the two
faces rotated as the merged content rotates them. -/
theorem sb_merged_value (hK : K.DetachedLocal) (hI : RunInv K r) (d : ℕ) (h₁ : r.sbF₁ d ∈ r.faces)
    (h₂ : r.sbF₂ d ∈ r.faces) (nm : Naming) (a₂ zJ zpy zLy a₁ zI zLx zpx b₂ : List ℕ) (ℓ : ℕ → ℕ)
    (hpy : zpy.length = r.sbLI d) (hpx : zpx.length = r.sbLI d) (hLy : zLy.length = r.sbLL d)
    (hLx : zLx.length = r.sbLL d)
    (hN₂ : (b₂ ++ a₂ ++ zJ).drop ((readingLegs r.program nm (Record.faceReading (r.sbF₂ d))).length - r.sbK₂ d) ++
      (b₂ ++ a₂ ++ zJ).take ((readingLegs r.program nm (Record.faceReading (r.sbF₂ d))).length - r.sbK₂ d) =
        readingLegs r.program nm (Record.faceReading (r.sbF₂ d)))
    (hN₁ : (a₁ ++ zI).drop ((readingLegs r.program nm (Record.faceReading (r.sbF₁ d))).length - r.sbK₁ d) ++
      (a₁ ++ zI).take ((readingLegs r.program nm (Record.faceReading (r.sbF₁ d))).length - r.sbK₁ d) =
        readingLegs r.program nm (Record.faceReading (r.sbF₁ d)))
    (hb₂ : b₂.length =
      sbItemsLen r.program (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length)) :
    contentMap K (r.sb d) (r.exprs.length + 7)
        ((a₂ ++ zJ ++ zpy ++ zLy.reverse ++ a₁ ++ zI ++ zLx ++ zpx.reverse ++ b₂).map ℓ) =
      contentMap K r (r.sbF₂ d).2.2 ((readingLegs r.program nm (Record.faceReading (r.sbF₂ d))).map ℓ) *
        contentMap K r (r.sbF₁ d).2.2 ((readingLegs r.program nm (Record.faceReading (r.sbF₁ d))).map ℓ) *
        (joinVal zpx zpy ℓ * joinVal zLx zLy ℓ) := by
  set N₁ := readingLegs r.program nm (Record.faceReading (r.sbF₁ d))
  set N₂ := readingLegs r.program nm (Record.faceReading (r.sbF₂ d))
  have hc₁ := content_lt hI h₁
  have hc₂ := content_lt hI h₂
  have hext := Record.sb_extends hI d
  have v₁ : nodeValue K (r.sb d) (r.sbF₁ d).2.2 = nodeValue K r (r.sbF₁ d).2.2 :=
    nodeValue_extend hK hext hI.backward hI.exprsBelow _ hc₁
  have v₂ : nodeValue K (r.sb d) (r.sbF₂ d).2.2 = nodeValue K r (r.sbF₂ d).2.2 :=
    nodeValue_extend hK hext hI.backward hI.exprsBelow _ hc₂
  have t₁ : (nodeValue K r (r.sbF₁ d).2.2).tgt.length = N₁.length := content_tgt_length hI nm h₁
  have t₂ : (nodeValue K r (r.sbF₂ d).2.2).tgt.length = N₂.length := content_tgt_length hI nm h₂
  have l₁ : N₁.length = (a₁ ++ zI).length := by
    have := congrArg List.length hN₁
    simp only [List.length_append, List.length_drop, List.length_take] at this ⊢; omega
  have l₂ : N₂.length = (b₂ ++ a₂ ++ zJ).length := by
    have := congrArg List.length hN₂
    simp only [List.length_append, List.length_drop, List.length_take] at this ⊢; omega
  have wI := sb_word_sI hI d
  have wL := sb_word_sLL hI d
  have hlI : ∀ p, (r.sbParts d).sI.1 = some p → ((r.sb d).program.word p).length = r.sbLI d := by
    intro p hp; rw [hp] at wI; exact congrArg List.length wI
  have hlL : ∀ p, (r.sbParts d).sLL.1 = some p → ((r.sb d).program.word p).length = r.sbLL d := by
    intro p hp; rw [hp] at wL; exact congrArg List.length wL
  have aI : (accWordS (r.sb d).program (r.sbParts d).sI.1).length = r.sbLI d := by rw [wI]; rfl
  have aL : (accWordS (r.sb d).program (r.sbParts d).sLL.1).length = r.sbLL d := by rw [wL]; rfl
  obtain ⟨hv, -⟩ := mergedNodes_value K (r.sb d) (sb_exprs r d) rfl hc₁ hc₂ hlL hlI
    (a₂.map ℓ) (zJ.map ℓ) (zpy.map ℓ) (zLy.reverse.map ℓ) (a₁.map ℓ) (zI.map ℓ) (zLx.map ℓ) (zpx.reverse.map ℓ)
    (b₂.map ℓ) (by simp [aI, hpy]) (by simp [aI, hpx]) (by simp [aL, hLy]) (by simp [aL, hLx])
    (by rw [v₂, t₂, l₂]; simp; omega) (by rw [v₁, t₁, l₁]; simp) (by simp only [sbMr, aI, List.length_map, hb₂])
  unfold contentMap
  simp only [List.map_append] at hv ⊢
  rw [hv, v₁, v₂, t₁, t₂]
  have e₂ : (b₂.map ℓ ++ a₂.map ℓ ++ zJ.map ℓ).drop (N₂.length - r.sbK₂ d) ++
      (b₂.map ℓ ++ a₂.map ℓ ++ zJ.map ℓ).take (N₂.length - r.sbK₂ d) = N₂.map ℓ := by
    conv_rhs => rw [← hN₂]
    simp [List.map_drop, List.map_take]
  have e₁ : (a₁.map ℓ ++ zI.map ℓ).drop (N₁.length - r.sbK₁ d) ++
      (a₁.map ℓ ++ zI.map ℓ).take (N₁.length - r.sbK₁ d) = N₁.map ℓ := by
    conv_rhs => rw [← hN₁]
    simp [List.map_drop, List.map_take]
  rw [e₂, e₁]
  congr 2
  · simp only [joinVal, List.map_reverse]
    by_cases h : zpx.map ℓ = zpy.map ℓ
    · simp [h]
    · have : ¬ (zpx.map ℓ).reverse = (zpy.map ℓ).reverse := fun e => h (List.reverse_injective e)
      simp [h, this]
  · simp only [joinVal, List.map_reverse]
    by_cases h : zLx.map ℓ = zLy.map ℓ
    · simp [h]
    · have : ¬ (zLy.map ℓ).reverse = (zLx.map ℓ).reverse := fun e => h (List.reverse_injective e).symm
      simp [h, this]

end Record

end SymPlGH.Paper.Section14Record
