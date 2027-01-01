module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeline
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeStart
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherNames

/-!
# The pipeline of the shaded doubled leaf keeps the invariants through the contents (proof of Lemma 14.23, `Boxes`)

The content of the face `W` with its stored form, on the program of the normal forms, is the content of the first
face of a scratch record whose faces are `W` and then the other faces of the record and whose stored forms are the
other forms and the form of `W` (`Record.slScratchF`, `Record.slScratchF_start`): it keeps the invariants of the
expressions and forms through the contents and spells the strings of the reading of `W`. Away from the final digon
the whole pipeline keeps them, the merged content spelling the reading of the merged face before the normal forms
without the sides of the removed crossings of the hub (`Record.slScratchF_nonfinal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-! ## Lists -/

theorem cons_eraseIdx_perm_sl {α : Type} : ∀ (l : List α) (i : ℕ) (h : i < l.length), (l[i] :: l.eraseIdx i).Perm l
  | [], _, h => by simp at h
  | x :: l, 0, _ => by simp
  | x :: l, i + 1, h => by
    have hi : i < l.length := by simpa using h
    have ih := cons_eraseIdx_perm_sl l i hi
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (List.Perm.swap x l[i] _).trans (ih.cons x)

theorem filter_eq_single_sl {l : List BVForm} (hnd : (l.map BVForm.node).Nodup) {g : BVForm} (hg : g ∈ l) :
    l.filter (fun h => decide (h.node = g.node)) = [g] := by
  induction l with
  | nil => simp at hg
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hg with rfl | hg'
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr]
      intro h hh e
      exact hnd.1 ⟨h, hh, by simpa using e⟩
    · have hx : x.node ≠ g.node := fun e => hnd.1 ⟨g, hg', e.symm⟩
      rw [List.filter_cons_of_neg (by simpa using hx)]
      exact ih hnd.2 hg'

/-- The forms without those of one node, with the form of that node, are the forms in another order. -/
theorem forms_split_perm_sl {l : List BVForm} (hnd : (l.map BVForm.node).Nodup) {g : BVForm} (hg : g ∈ l) :
    (l.filter (fun h => decide (h.node ≠ g.node)) ++ [g]).Perm l := by
  have h₁ := List.filter_append_perm (fun h : BVForm => decide (h.node = g.node)) l
  rw [filter_eq_single_sl hnd hg] at h₁
  refine List.perm_append_comm.trans (List.Perm.trans ?_ h₁)
  have e : (fun h : BVForm => decide (h.node ≠ g.node)) = fun x => !decide (x.node = g.node) := by
    funext h; simp
  rw [e]

/-! ## Words of items -/

/-- **The string of an item is the string of its node with its passage.** -/
theorem Record.itemWord_eq_slFlag (r : Record) (it : RItem) :
    r.itemWord it = crossWord r.program (r.slItemFlag it).1 (r.slItemFlag it).2 := by
  have := itemsString_slItemFlag r [it]
  simpa [itemsString] using this.symm

/-! ## The words of a content under other forms -/

theorem Record.FaceW.congr_perm {s s' : Record} {fi fj : ℕ} {W : List Word} (h : s.FaceW K fi W)
    (hp : s'.program = s.program) (he : s'.exprs = s.exprs) (hf : s'.forms.Perm s.forms)
    (hnd : (s.forms.map BVForm.node).Nodup) (hc : s'.contentOf fj = s.contentOf fi) : s'.FaceW K fj W := by
  obtain ⟨fm, hfo, S, G, h₁, h₂, h₃, h₄⟩ := h
  have hl : ∀ i, s'.exprLegs K i = s.exprLegs K i := fun i => by unfold Record.exprLegs; rw [hp, he]
  refine ⟨fm, ?_, S, G, by rw [hl]; exact h₁, by rw [hl]; exact h₂, by rw [hp]; exact h₃, by rw [hp]; exact h₄⟩
  rw [hc]
  have := Record.formOfNode_perm (s := s) hf hnd (s.contentOf fi)
  rw [← hfo, ← this]; rfl

/-! ## The scratch record of the move -/

section Scratch

variable (r : Record) (d : ℕ)

/-- The faces of the scratch record: `W` first, then the other faces. -/
def Record.slScratchF : List (List ℕ × List (List RItem) × ℕ) :=
  r.slW d :: r.faces.eraseIdx (Section14Record.faceOf r (r.graph.L d))

end Scratch

variable {r : Record} {d : ℕ}

theorem Record.slW_eq (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    r.slW d = r.faces[Section14Record.faceOf r (r.graph.L d)] := by
  unfold Record.slW; rw [List.getD_eq_getElem _ _ hiW]

/-- **The start of the pipeline on the scratch record**: it keeps the invariants through the contents and spells the
strings of the reading of `W`, item by item. -/
theorem Record.slScratchF_start (hI : RunInv K r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₀ d)).GState K Kt letters (kbank K) (kgen K) ∧
      (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₀ d)).FaceW K 0
        ((Record.faceReading (r.slW d)).map fun it => crossWord (r.slProgram d) (r.slItemFlag it).1
          (r.slItemFlag it).2) := by
  have hf : r.slW d ∈ r.faces := by rw [Record.slW_eq hiW]; exact List.getElem_mem _
  obtain ⟨hP, -⟩ := sl_pipe_start (letters := letters) hK hI hF hon d hf
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hI d
  have hg := Record.GState.of_runInv (letters := letters) hI hF hK hon
  set s₁ : Record := { r with program := r.slProgram d, faces := r.slScratchF d } with hs₁
  have hperm : (s₁.faces.map fun f => f.2.2).Perm (r.faces.map fun f => f.2.2) := by
    show ((r.slW d :: r.faces.eraseIdx (Section14Record.faceOf r (r.graph.L d))).map fun f => f.2.2).Perm _
    rw [Record.slW_eq hiW]
    exact (cons_eraseIdx_perm_sl r.faces _ hiW).map _
  have g₁ : s₁.GState K Kt letters (kbank K) (kgen K) :=
    hg.of_contents ⟨more, hmore⟩ hP.backward rfl rfl hperm hP.ne hP.on
  obtain ⟨hmem, hnode⟩ := Record.slFormOf_mem (hF.2 _ hf)
  have hfperm : (r.slForms₀ d ++ [r.slFormOf (r.slW d).2.2]).Perm r.forms := by
    have := forms_split_perm_sl hI.formsNodup.1 hmem
    unfold Record.slForms₀
    rw [hnode] at this
    exact this
  have hcon : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₀ d)).faces.map (fun f => f.2.2) =
      s₁.faces.map fun f => f.2.2 := by
    show ((r.slW d :: r.faces.eraseIdx _).modify 0 fun f => (f.1, f.2.1, (r.slFormOf (r.slW d).2.2).node)).map _ = _
    rw [hnode]; simp [hs₁, Record.slScratchF]
  have g₂ := Record.GState.congr_perm (s' := Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₀ d)) g₁ rfl
    rfl hfperm hcon
  refine ⟨g₂, ?_⟩
  have f₁ := Record.FaceW.of_runInv hI hF hK hf (s := s₁) (fi := 0) ⟨more, hmore⟩ rfl rfl rfl
  have hw : (Record.faceReading (r.slW d)).map r.itemWord = (Record.faceReading (r.slW d)).map fun it =>
      crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2 := by
    refine List.map_congr_left fun it hit => ?_
    have hall : it ∈ r.allItems := List.mem_flatMap.mpr ⟨_, hf, by simpa [Record.faceReading] using hit⟩
    have hlt := sl_node_lt_of_allItems hI hall
    rw [Record.itemWord_eq_slFlag, hmore, crossWord_append_sl _ (by rw [Record.slItemFlag_node]; exact hlt)]
  rw [hw] at f₁
  refine f₁.congr_perm rfl rfl hfperm (by rw [hmore] at *; exact hI.formsNodup.1) ?_
  show (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₀ d)).contentOf 0 = s₁.contentOf 0
  rw [slScratch_contentOf (by simp [Record.slScratchF])]
  show (r.slFormOf (r.slW d).2.2).node = (r.slW d).2.2
  exact hnode

/-! ## The pipeline away from the final digon -/

theorem map_slFlag_cross (r : Record) (ws : WordProgram) (l : List RItem) :
    (l.map r.slItemFlag).map (fun x => crossWord ws x.1 x.2) =
      l.map fun it => crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2 := by
  rw [List.map_map]; rfl

theorem sum_lengths_slFlag (r : Record) {ws more : WordProgram} (hws : ws = r.program ++ more) (l : List RItem)
    (hl : ∀ it ∈ l, it.node < r.program.length) :
    ((l.map fun it => crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2).map List.length).sum =
      slLetters r.program (l.map r.slItemFlag) := by
  unfold slLetters itemsString
  rw [List.length_flatMap, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun it hit => ?_
  simp only [Function.comp_apply, length_crossWord_node, Record.slItemFlag_node, hws]
  rw [WordProgram.word_append _ _ (hl it hit)]

/-- **The pipeline of the shaded doubled leaf up to the retirement of the closed tree of the leaf keeps the
invariants through the contents**: on the scratch record the content then spells `S_h ρ A`, item by item, and the
output list of the box of the leaf, entry by entry. -/
theorem Record.slScratchF_rf₃ (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (scale : ℕ → ℕ) (N : ℕ) (nm : Naming)
    (hI : RunInv K r) (hF : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) {T : List RItem}
    (hT₁ : Record.faceReading (r.slW d) = r.slY₀ d ++ T)
    (hT₂ : T ++ r.slY₀ d = r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d)
    -- the box of the closed tree of the leaf
    (ht : (r.slLeafTree d).NodesBelow (r.slProgram d).length) (hN : kbank K (r.graph.slSide d) N)
    (hsrc : (K.detached (r.slLeafTree d) (r.slProgram d) N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)))
    (hgen : kgen K (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)))
    {l : List Item} (hitems : (r.slLeafTree d).isEmptyEquality = false → (r.slLeafTree d).items = some l)
    (htgt : (r.slLeafTree d).isEmptyEquality = false →
      (K.detached (r.slLeafTree d) (r.slProgram d) N).tgt = itemsWord (r.slProgram d) (dualItems l))
    (hl : ∀ x ∈ dualItems l, x.InProgram (r.slProgram d) ∧ x.word (r.slProgram d) ≠ [])
    (hDet : (r.slLeafTree d).isEmptyEquality = false →
      itemsWord (r.slProgram d) (dualItems l) =
        WordNode.dualWord (itemsString (r.slProgram d) (r.slTu₀ d).clearStubs.contour))
    (hU : (r.slLeafTree d).isEmptyEquality = true → (r.slTu₀ d).clearStubs.contour = [])
    -- the closed tree of the leaf before its normal form
    (ht₀ : (r.slTu₀ d).NodesBelow (r.slProgram d).length)
    (hc₀ : ∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slProgram d).length)
    (hc₀' : ∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slProgram d).length)
    (hk : (r.slTu₀ d).keys.Nodup)
    (hmine : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTu₀ d).keys)) = (r.slTu₀ d).deadCross)
    -- the block: the strings of `S_u B`, item by item, merge to the strings of the entries of `V`
    (hcoarse : ∃ B : List (List Word), B.flatten = (r.slSegU d ++ r.slBs d).map (fun it => crossWord (r.slProgram d)
        (r.slItemFlag it).1 (r.slItemFlag it).2) ∧
      B.map List.flatten = (r.slV d).map (fun x => crossWord (r.slProgram d) x.1 x.2))
    (hCf : (∀ x ∈ r.slCfine d, x.1 < (r.slProgram d).length) ∧ itemsString (r.slProgram d) (r.slCfine d) =
      WordNode.dualWord (itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d)))) :
    (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₃ ops scale d N)).GState K Kt letters (kbank K) (kgen K) ∧
      (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₃ ops scale d N)).FaceW K 0
        ((r.slSegR d ++ r.slRho d ++ r.slA d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1
          (r.slItemFlag it).2) ++ (r.slCfine d).map fun x => crossWord (r.slProgram d) x.1 x.2) ∧
      (∃ more, (r.slRf₃ ops scale d N).1.program = r.slProgram d ++ more) ∧
      (∀ it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d, it.node < r.program.length) := by
  have hF₀ : 0 < (r.slScratchF d).length := by simp [Record.slScratchF]
  obtain ⟨more₀, hmore₀⟩ := Record.slProgram_extends hI d
  have hf : r.slW d ∈ r.faces := by rw [Record.slW_eq hiW]; exact List.getElem_mem _
  have hallR : ∀ it ∈ Record.faceReading (r.slW d), it.node < r.program.length := fun it hit =>
    sl_node_lt_of_allItems hI (List.mem_flatMap.mpr ⟨_, hf, by simpa [Record.faceReading] using hit⟩)
  have hR : r.program.length ≤ (r.slProgram d).length := by rw [hmore₀, List.length_append]; omega
  have hPR : ∀ it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d, it.node < r.program.length :=
    fun it hit => hallR it (by
      rw [hT₁]
      have : it ∈ T ++ r.slY₀ d := by rw [hT₂]; exact hit
      rcases List.mem_append.mp this with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h)
  have hallT : ∀ it ∈ T ++ r.slY₀ d, it.node < (r.slProgram d).length := fun it hit =>
    lt_of_lt_of_le (hallR it (by
      rw [hT₁]; rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h)) hR
  have hallP : ∀ it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d, it.node < (r.slProgram d).length :=
    fun it hit => lt_of_lt_of_le (hPR it hit) hR
  have mA : ∀ it ∈ r.slA d, it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d := fun it h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have mV : ∀ it ∈ r.slSegU d ++ r.slBs d, it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d :=
    fun it h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have mS : ∀ it ∈ r.slSegR d, it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d := fun it h =>
    List.mem_append_left _ (List.mem_append_right _ h)
  have mRho : ∀ it ∈ r.slRho d, it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d := fun it h =>
    List.mem_append_right _ h
  have mX : ∀ it ∈ r.slSegR d ++ r.slRho d ++ r.slA d,
      it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d := fun it h => by
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact mS it h
      · exact mRho it h
    · exact mA it h
  have hflx : ∀ L : List RItem, (∀ it ∈ L, it.node < (r.slProgram d).length) → ∀ x ∈ L.map r.slItemFlag, x.1 < (r.slProgram d).length := by
    intro L hL x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    rw [Record.slItemFlag_node]; exact hL it hit
  -- the start
  obtain ⟨g₀, f₀⟩ := Record.slScratchF_start (letters := letters) hI hF hK hon hiW
  rw [hT₁, List.map_append] at f₀
  -- the rotation by the items after `L d`
  have f₀' : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₀ d)).FaceW K 0
      (((r.slY₀ d).map r.slItemFlag).map (fun x => crossWord (r.slProgram d) x.1 x.2) ++ T.map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2)) := by
    rw [map_slFlag_cross]; exact f₀
  obtain ⟨g₁, f₁, hp₁⟩ := sl_rotItems_chain hK hdim PL ops hrot M hbl hF₀ _ _ _ g₀ f₀' ⟨[], by simp [Record.slRf₀]⟩
    (hflx _ fun it hit => hallT it (List.mem_append_right _ hit))
  rw [map_slFlag_cross, ← List.map_append, hT₂, List.map_append, List.map_append, List.map_append] at f₁
  -- the rotation by `A`
  have f₁' : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d)
      (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d))).FaceW K 0
      (((r.slA d).map r.slItemFlag).map (fun x => crossWord (r.slProgram d) x.1 x.2) ++
        ((r.slSegU d ++ r.slBs d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ++ (r.slSegR d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ++ (r.slRho d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2))) := by
    rw [map_slFlag_cross]; simpa [List.append_assoc] using f₁
  obtain ⟨g₂, f₂, hp₂⟩ := sl_rotItems_chain hK hdim PL ops hrot M hbl hF₀ _ _ _ g₁ f₁' hp₁
    (hflx _ fun it hit => hallP it (mA it hit))
  rw [map_slFlag_cross] at f₂
  -- the retirement
  obtain ⟨m₂, hm₂⟩ := hp₂
  have hm₂' : (r.slRf₂ ops d).1.program = (r.slProgram d) ++ m₂ := hm₂
  have hVl : ∀ x ∈ r.slV d, x.1 < (r.slProgram d).length := fun x hx => hc₀ x (List.mem_of_mem_take hx)
  have hVw : (r.slV d).map (fun x => crossWord (r.slRf₂ ops d).1.program x.1 x.2) =
      (r.slV d).map (fun x => crossWord (r.slProgram d) x.1 x.2) :=
    List.map_congr_left fun x hx => by rw [hm₂']; exact crossWord_append_sl _ (hVl x hx) _
  obtain ⟨B, hB₁, hB₂⟩ := hcoarse
  have f₂' : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₂ ops d)).FaceW K 0
      ((r.slV d).map (fun x => crossWord (r.slRf₂ ops d).1.program x.1 x.2) ++ (r.slSegR d ++ r.slRho d ++ r.slA d).map
        (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2)) := by
    have f₂c := (show (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₂ ops d)).FaceW K 0
        (B ++ ((r.slSegR d ++ r.slRho d ++ r.slA d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1
          (r.slItemFlag it).2)).map (fun w => [w])).flatten by
      rw [List.flatten_append, hB₁, flatten_map_single_sl]
      unfold Record.slRf₂; simpa [List.append_assoc] using f₂).coarsen
    rw [List.map_append, hB₂, List.map_map] at f₂c
    rw [hVw]
    simpa [Function.comp_def] using f₂c
  have hXw : (((r.slSegR d ++ r.slRho d ++ r.slA d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1
      (r.slItemFlag it).2)).map List.length).sum = r.slNX d :=
    sum_lengths_slFlag r hmore₀ _ fun it hit => hPR it (mX it hit)
  have hlen₂ : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by rw [hm₂']; simp
  have hdet : ∀ more : WordProgram, K.detached (r.slLeafTree d) ((r.slProgram d) ++ more) N = K.detached (r.slLeafTree d) (r.slProgram d) N :=
    fun more => hK _ (r.slProgram d) more N g₀.old.backward ht
  have hinw : ∀ x ∈ dualItems l, x.InProgram (r.slRf₂ ops d).1.program ∧ x.word (r.slRf₂ ops d).1.program = x.word (r.slProgram d) := fun x hx =>
    ⟨by rw [hm₂']; exact (hl x hx).1.append m₂, by rw [hm₂']; exact Item.word_append _ _ x (hl x hx).1⟩
  have hiw : itemsWord (r.slRf₂ ops d).1.program (dualItems l) = itemsWord (r.slProgram d) (dualItems l) := by
    rw [hm₂']; exact itemsWord_append_prog _ _ _ fun x hx => (hl x hx).1
  have hcw₂ : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < (r.slProgram d).length) → itemsString (r.slRf₂ ops d).1.program L = itemsString (r.slProgram d) L :=
    fun L hL => by rw [hm₂']; exact itemsString_grow_sl _ _ L hL
  obtain ⟨g₃, f₃, hp₃⟩ := sl_retire_chain hK hdim PL ops hrot M hbl scale (r.graph.slSide d) (r.slLeafTree d)
    (r.slTu₀ d) N (r.slStubs d) (r.slV d) (r.slNX d) nm hF₀ (rf := r.slRf₂ ops d) g₂ f₂' hXw
    (fun x hx => lt_of_lt_of_le (hVl x hx) hlen₂)
    (RTree.nodesBelow_mono hlen₂ _ ht) hN (by rw [hm₂', hdet]; exact hsrc) (by rw [hm₂', hdet]; exact hnat)
    (by rw [hm₂', hdet]; exact hgen) hitems (fun hu => by rw [hiw, hm₂', hdet]; exact htgt hu)
    (fun x hx => ⟨(hinw x hx).1, by rw [(hinw x hx).2]; exact (hl x hx).2⟩)
    (fun hu => by rw [hiw, hcw₂ _ hc₀']; exact hDet hu) hU
    (RTree.nodesBelow_mono hlen₂ _ ht₀) (fun x hx => lt_of_lt_of_le (hc₀ x hx) hlen₂)
    (fun x hx => lt_of_lt_of_le (hc₀' x hx) hlen₂) hk hmine (List.take_append_drop _ _).symm rfl
    (some (r.slCfine d)) fun C hC => by
      cases hC
      refine ⟨fun x hx => lt_of_lt_of_le (hCf.1 x hx) hlen₂, ?_⟩
      rw [hcw₂ _ hCf.1, hcw₂ _ fun x hx => hc₀ x (List.mem_of_mem_drop hx)]
      exact hCf.2
  -- the rotation by the white corner of the hub
  obtain ⟨m₃, hm₃⟩ := hp₃
  have hm₃' : (r.slRf₃ ops scale d N).1.program = r.slProgram d ++ (m₂ ++ m₃) := by
    show (slRetire ops scale _ _ _ N _ _ _ _ (r.slRf₂ ops d)).1.program = _
    rw [hm₃, hm₂', List.append_assoc]
  have hCr : slCoutWords (r.slRf₂ ops d).1.program ((r.slTu₀ d).contour.drop (r.slCntU d)) (some (r.slCfine d)) =
      (r.slCfine d).map (fun x => crossWord (r.slProgram d) x.1 x.2) :=
    List.map_congr_left fun x hx => by rw [hm₂', crossWord_append_sl _ (hCf.1 x hx)]
  rw [hCr] at f₃
  refine ⟨g₃, ?_, ⟨_, hm₃'⟩, hPR⟩
  unfold Record.slRf₃; simpa [List.append_assoc] using f₃

/-- **The pipeline of the shaded doubled leaf away from the final digon keeps the invariants through the contents**:
on the scratch record the merged content spells the reading of the merged face before the normal forms without the
sides of the removed crossings of the hub, when that reading spells, item by item, `ρ A`, the duals of the entries
of the contour of the closed tree of the leaf after the block `V`, and `S_h`, and the removed crossings of the hub
stand in it as their closings need. -/
theorem Record.slScratchF_nonfinal (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (scale : ℕ → ℕ) (N : ℕ) (nm : Naming)
    (hI : RunInv K r) (hF : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) {T : List RItem}
    (hT₁ : Record.faceReading (r.slW d) = r.slY₀ d ++ T)
    (hT₂ : T ++ r.slY₀ d = r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d)
    -- the box of the closed tree of the leaf
    (ht : (r.slLeafTree d).NodesBelow (r.slProgram d).length) (hN : kbank K (r.graph.slSide d) N)
    (hsrc : (K.detached (r.slLeafTree d) (r.slProgram d) N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)))
    (hgen : kgen K (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)))
    {l : List Item} (hitems : (r.slLeafTree d).isEmptyEquality = false → (r.slLeafTree d).items = some l)
    (htgt : (r.slLeafTree d).isEmptyEquality = false →
      (K.detached (r.slLeafTree d) (r.slProgram d) N).tgt = itemsWord (r.slProgram d) (dualItems l))
    (hl : ∀ x ∈ dualItems l, x.InProgram (r.slProgram d) ∧ x.word (r.slProgram d) ≠ [])
    (hDet : (r.slLeafTree d).isEmptyEquality = false →
      itemsWord (r.slProgram d) (dualItems l) =
        WordNode.dualWord (itemsString (r.slProgram d) (r.slTu₀ d).clearStubs.contour))
    (hU : (r.slLeafTree d).isEmptyEquality = true → (r.slTu₀ d).clearStubs.contour = [])
    -- the closed tree of the leaf before its normal form
    (ht₀ : (r.slTu₀ d).NodesBelow (r.slProgram d).length)
    (hc₀ : ∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slProgram d).length)
    (hc₀' : ∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slProgram d).length)
    (hk : (r.slTu₀ d).keys.Nodup)
    (hmine : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTu₀ d).keys)) = (r.slTu₀ d).deadCross)
    -- the block: the strings of `S_u B`, item by item, merge to the strings of the entries of `V`
    (hcoarse : ∃ B : List (List Word), B.flatten = (r.slSegU d ++ r.slBs d).map (fun it => crossWord (r.slProgram d)
        (r.slItemFlag it).1 (r.slItemFlag it).2) ∧
      B.map List.flatten = (r.slV d).map (fun x => crossWord (r.slProgram d) x.1 x.2))
    -- the merged reading before the normal forms
    (Vf : RItem → Word)
    -- the output list of the box of the leaf reads the strings of the contour after the block
    (hCf : (∀ x ∈ r.slCfine d, x.1 < (r.slProgram d).length) ∧ itemsString (r.slProgram d) (r.slCfine d) =
      WordNode.dualWord (itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d))))
    (hmatch : ∃ B : List (List Word), B.flatten = (((r.slRho d ++ r.slA d).map fun it => crossWord (r.slProgram d)
        (r.slItemFlag it).1 (r.slItemFlag it).2) ++ (r.slCfine d).map fun x => crossWord (r.slProgram d) x.1 x.2) ++
        (r.slSegR d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ∧
      B.map List.flatten = (r.slReading₀ d).map Vf)
    (hVf : ∀ x ∈ r.slReading₀ d, x.node < (r.slProgram d).length ∧ (Vf x).length = ((r.slProgram d).word x.node).length)
    (hst : ∀ x ∈ r.slStubsH d, x.2.1 < (r.slProgram d).length)
    (hclose : SbClosesItems (r.slProgram d) Vf (r.slStubsH d) (r.slReading₀ d)) :
    (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) ((r.slCl ops scale d N).1, (r.slCl ops scale d N).2.1)).GState
        K Kt letters (kbank K) (kgen K) ∧
      (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) ((r.slCl ops scale d N).1, (r.slCl ops scale d N).2.1)).FaceW
        K 0 ((stubsFilter (r.slStubsH d) (r.slReading₀ d)).map Vf) ∧
      ∃ more, (r.slCl ops scale d N).1.program = r.slProgram d ++ more := by
  have hF₀ : 0 < (r.slScratchF d).length := by simp [Record.slScratchF]
  obtain ⟨more₀, hmore₀⟩ := Record.slProgram_extends hI d
  have hf : r.slW d ∈ r.faces := by rw [Record.slW_eq hiW]; exact List.getElem_mem _
  have hallR : ∀ it ∈ Record.faceReading (r.slW d), it.node < r.program.length := fun it hit =>
    sl_node_lt_of_allItems hI (List.mem_flatMap.mpr ⟨_, hf, by simpa [Record.faceReading] using hit⟩)
  have hR : r.program.length ≤ (r.slProgram d).length := by rw [hmore₀, List.length_append]; omega
  have hPR : ∀ it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d, it.node < r.program.length :=
    fun it hit => hallR it (by
      rw [hT₁]
      have : it ∈ T ++ r.slY₀ d := by rw [hT₂]; exact hit
      rcases List.mem_append.mp this with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h)
  have hallT : ∀ it ∈ T ++ r.slY₀ d, it.node < (r.slProgram d).length := fun it hit =>
    lt_of_lt_of_le (hallR it (by
      rw [hT₁]; rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h)) hR
  have hallP : ∀ it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d, it.node < (r.slProgram d).length :=
    fun it hit => lt_of_lt_of_le (hPR it hit) hR
  have mA : ∀ it ∈ r.slA d, it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d := fun it h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have mV : ∀ it ∈ r.slSegU d ++ r.slBs d, it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d :=
    fun it h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have mS : ∀ it ∈ r.slSegR d, it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d := fun it h =>
    List.mem_append_left _ (List.mem_append_right _ h)
  have mRho : ∀ it ∈ r.slRho d, it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d := fun it h =>
    List.mem_append_right _ h
  have mX : ∀ it ∈ r.slSegR d ++ r.slRho d ++ r.slA d,
      it ∈ r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d := fun it h => by
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact mS it h
      · exact mRho it h
    · exact mA it h
  have hflx : ∀ L : List RItem, (∀ it ∈ L, it.node < (r.slProgram d).length) → ∀ x ∈ L.map r.slItemFlag, x.1 < (r.slProgram d).length := by
    intro L hL x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    rw [Record.slItemFlag_node]; exact hL it hit
  -- the start
  obtain ⟨g₀, f₀⟩ := Record.slScratchF_start (letters := letters) hI hF hK hon hiW
  rw [hT₁, List.map_append] at f₀
  -- the rotation by the items after `L d`
  have f₀' : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₀ d)).FaceW K 0
      (((r.slY₀ d).map r.slItemFlag).map (fun x => crossWord (r.slProgram d) x.1 x.2) ++ T.map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2)) := by
    rw [map_slFlag_cross]; exact f₀
  obtain ⟨g₁, f₁, hp₁⟩ := sl_rotItems_chain hK hdim PL ops hrot M hbl hF₀ _ _ _ g₀ f₀' ⟨[], by simp [Record.slRf₀]⟩
    (hflx _ fun it hit => hallT it (List.mem_append_right _ hit))
  rw [map_slFlag_cross, ← List.map_append, hT₂, List.map_append, List.map_append, List.map_append] at f₁
  -- the rotation by `A`
  have f₁' : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d)
      (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d))).FaceW K 0
      (((r.slA d).map r.slItemFlag).map (fun x => crossWord (r.slProgram d) x.1 x.2) ++
        ((r.slSegU d ++ r.slBs d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ++ (r.slSegR d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ++ (r.slRho d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2))) := by
    rw [map_slFlag_cross]; simpa [List.append_assoc] using f₁
  obtain ⟨g₂, f₂, hp₂⟩ := sl_rotItems_chain hK hdim PL ops hrot M hbl hF₀ _ _ _ g₁ f₁' hp₁
    (hflx _ fun it hit => hallP it (mA it hit))
  rw [map_slFlag_cross] at f₂
  -- the retirement
  obtain ⟨m₂, hm₂⟩ := hp₂
  have hm₂' : (r.slRf₂ ops d).1.program = (r.slProgram d) ++ m₂ := hm₂
  have hVl : ∀ x ∈ r.slV d, x.1 < (r.slProgram d).length := fun x hx => hc₀ x (List.mem_of_mem_take hx)
  have hVw : (r.slV d).map (fun x => crossWord (r.slRf₂ ops d).1.program x.1 x.2) =
      (r.slV d).map (fun x => crossWord (r.slProgram d) x.1 x.2) :=
    List.map_congr_left fun x hx => by rw [hm₂']; exact crossWord_append_sl _ (hVl x hx) _
  obtain ⟨B, hB₁, hB₂⟩ := hcoarse
  have f₂' : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₂ ops d)).FaceW K 0
      ((r.slV d).map (fun x => crossWord (r.slRf₂ ops d).1.program x.1 x.2) ++ (r.slSegR d ++ r.slRho d ++ r.slA d).map
        (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2)) := by
    have f₂c := (show (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₂ ops d)).FaceW K 0
        (B ++ ((r.slSegR d ++ r.slRho d ++ r.slA d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1
          (r.slItemFlag it).2)).map (fun w => [w])).flatten by
      rw [List.flatten_append, hB₁, flatten_map_single_sl]
      unfold Record.slRf₂; simpa [List.append_assoc] using f₂).coarsen
    rw [List.map_append, hB₂, List.map_map] at f₂c
    rw [hVw]
    simpa [Function.comp_def] using f₂c
  have hXw : (((r.slSegR d ++ r.slRho d ++ r.slA d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1
      (r.slItemFlag it).2)).map List.length).sum = r.slNX d :=
    sum_lengths_slFlag r hmore₀ _ fun it hit => hPR it (mX it hit)
  have hlen₂ : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by rw [hm₂']; simp
  have hdet : ∀ more : WordProgram, K.detached (r.slLeafTree d) ((r.slProgram d) ++ more) N = K.detached (r.slLeafTree d) (r.slProgram d) N :=
    fun more => hK _ (r.slProgram d) more N g₀.old.backward ht
  have hinw : ∀ x ∈ dualItems l, x.InProgram (r.slRf₂ ops d).1.program ∧ x.word (r.slRf₂ ops d).1.program = x.word (r.slProgram d) := fun x hx =>
    ⟨by rw [hm₂']; exact (hl x hx).1.append m₂, by rw [hm₂']; exact Item.word_append _ _ x (hl x hx).1⟩
  have hiw : itemsWord (r.slRf₂ ops d).1.program (dualItems l) = itemsWord (r.slProgram d) (dualItems l) := by
    rw [hm₂']; exact itemsWord_append_prog _ _ _ fun x hx => (hl x hx).1
  have hcw₂ : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < (r.slProgram d).length) → itemsString (r.slRf₂ ops d).1.program L = itemsString (r.slProgram d) L :=
    fun L hL => by rw [hm₂']; exact itemsString_grow_sl _ _ L hL
  obtain ⟨g₃, f₃, hp₃⟩ := sl_retire_chain hK hdim PL ops hrot M hbl scale (r.graph.slSide d) (r.slLeafTree d)
    (r.slTu₀ d) N (r.slStubs d) (r.slV d) (r.slNX d) nm hF₀ (rf := r.slRf₂ ops d) g₂ f₂' hXw
    (fun x hx => lt_of_lt_of_le (hVl x hx) hlen₂)
    (RTree.nodesBelow_mono hlen₂ _ ht) hN (by rw [hm₂', hdet]; exact hsrc) (by rw [hm₂', hdet]; exact hnat)
    (by rw [hm₂', hdet]; exact hgen) hitems (fun hu => by rw [hiw, hm₂', hdet]; exact htgt hu)
    (fun x hx => ⟨(hinw x hx).1, by rw [(hinw x hx).2]; exact (hl x hx).2⟩)
    (fun hu => by rw [hiw, hcw₂ _ hc₀']; exact hDet hu) hU
    (RTree.nodesBelow_mono hlen₂ _ ht₀) (fun x hx => lt_of_lt_of_le (hc₀ x hx) hlen₂)
    (fun x hx => lt_of_lt_of_le (hc₀' x hx) hlen₂) hk hmine (List.take_append_drop _ _).symm rfl
    (some (r.slCfine d)) fun C hC => by
      cases hC
      refine ⟨fun x hx => lt_of_lt_of_le (hCf.1 x hx) hlen₂, ?_⟩
      rw [hcw₂ _ hCf.1, hcw₂ _ fun x hx => hc₀ x (List.mem_of_mem_drop hx)]
      exact hCf.2
  -- the rotation by the white corner of the hub
  obtain ⟨m₃, hm₃⟩ := hp₃
  have hm₃' : (r.slRf₃ ops scale d N).1.program = r.slProgram d ++ (m₂ ++ m₃) := by
    show (slRetire ops scale _ _ _ N _ _ _ _ (r.slRf₂ ops d)).1.program = _
    rw [hm₃, hm₂', List.append_assoc]
  have hCr : slCoutWords (r.slRf₂ ops d).1.program ((r.slTu₀ d).contour.drop (r.slCntU d)) (some (r.slCfine d)) =
      (r.slCfine d).map (fun x => crossWord (r.slProgram d) x.1 x.2) :=
    List.map_congr_left fun x hx => by rw [hm₂', crossWord_append_sl _ (hCf.1 x hx)]
  rw [hCr] at f₃
  have f₃' : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₃ ops scale d N)).FaceW K 0
      (((r.slSegR d).map r.slItemFlag).map (fun x => crossWord (r.slProgram d) x.1 x.2) ++
        (((r.slRho d ++ r.slA d).map fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ++
          (r.slCfine d).map fun x => crossWord (r.slProgram d) x.1 x.2)) := by
    rw [map_slFlag_cross]; unfold Record.slRf₃; simpa [List.append_assoc] using f₃
  obtain ⟨g₄, f₄, hp₄⟩ := sl_rotItems_chain hK hdim PL ops hrot M hbl hF₀ _ (r.slRf₃ ops scale d N) _ g₃ f₃'
    ⟨_, hm₃'⟩ (hflx _ fun it hit => hallP it (mS it hit))
  rw [map_slFlag_cross] at f₄
  obtain ⟨Bm, hBm₁, hBm₂⟩ := hmatch
  rw [← hBm₁] at f₄
  have f₄' := f₄.coarsen
  rw [hBm₂] at f₄'
  -- the closings of the removed crossings of the hub
  exact sl_stubCloses_chain hdim PL M hF₀ Vf (r.slStubsH d) (r.slReading₀ d) (r.slRf₄ ops scale d N) g₄ hp₄ hst f₄'
    hVf hclose

/-! ## The record after the move -/

theorem mapIdx_contents_perm_sl (l : List (List ℕ × List (List RItem) × ℕ)) (i : ℕ) (hi : i < l.length)
    (g : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ) (hg : ∀ f, (g f).2.2 = f.2.2)
    (m : List ℕ × List (List RItem) × ℕ) :
    ((l.mapIdx fun j f => if j = i then m else g f).map fun f => f.2.2).Perm
      (m.2.2 :: (l.eraseIdx i).map fun f => f.2.2) := by
  have e : (l.mapIdx fun j f => if j = i then m else g f).map (fun f => f.2.2) =
      (l.map fun f => f.2.2).set i m.2.2 := by
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_set]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Ne.symm hj, hg]
  rw [e]
  have h₂ := cons_eraseIdx_perm_sl ((l.map fun f => f.2.2).set i m.2.2) i (by simpa using hi)
  rw [List.getElem_set_self, List.eraseIdx_set_eq, List.eraseIdx_map] at h₂
  exact h₂.symm

/-- **The record after the shaded doubled leaf away from the final digon keeps the invariants through the contents**
when the pipeline does on the scratch record. -/
theorem shadedLeafOp_gstate_nonfinal (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r' : Record}
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    (hG : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) ((r.slCl ops scale d N).1,
      (r.slCl ops scale d N).2.1)).GState K Kt letters (kbank K) (kgen K)) :
    r'.GState K Kt letters (kbank K) (kgen K) ∧
      ∀ W, (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) ((r.slCl ops scale d N).1,
        (r.slCl ops scale d N).2.1)).FaceW K 0 W → r'.FaceW K (Section14Record.faceOf r (r.graph.L d)) W := by
  obtain ⟨N', hN', hp, he, hfo, hfa⟩ := shadedLeafOpAt_nonfinal ops test scale h hf
  rw [hN] at hN'; cases hN'
  set S := Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) ((r.slCl ops scale d N).1, (r.slCl ops scale d N).2.1)
  have hcS : S.faces.map (fun f => f.2.2) = (r.slCl ops scale d N).2.1.node ::
      (r.faces.eraseIdx (Section14Record.faceOf r (r.graph.L d))).map fun f => f.2.2 := by
    simp [S, Record.slScratch, Record.slScratchF]
  have hperm : (r'.faces.map fun f => f.2.2).Perm (S.faces.map fun f => f.2.2) := by
    rw [hfa, hcS]
    exact mapIdx_contents_perm_sl _ _ hiW (r.slFi d) (fun f => rfl) (r.slMerged ops scale d N)
  refine ⟨hG.of_contents ⟨[], by rw [hp, List.append_nil]; rfl⟩ (by rw [hp]; exact hG.old.backward) he hfo hperm
    (by rw [hp]; exact hG.ne) (by rw [hp]; exact hG.on), fun W hW => ?_⟩
  have hc : r'.contentOf (Section14Record.faceOf r (r.graph.L d)) = S.contentOf 0 := by
    rw [slScratch_contentOf (by simp [Record.slScratchF])]
    unfold Record.contentOf
    rw [hfa, List.getD_eq_getElem _ _ (by simpa using hiW)]
    simp [Record.slMerged, renumberFace]
  exact hW.congr_perm hp he (by rw [hfo]; rfl) hG.formsNodup.1 hc

end SymPlGH.Paper.Section14Record
