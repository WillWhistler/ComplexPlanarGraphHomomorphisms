module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvDiskSwap

/-!
# The unshaded bigon on records: the steps at the face beyond as one replacement (Theorem 14.10)

A rotation (`vacRotStep`, for nonempty items) and the juxtaposition with the base vector (`vacJuxtStep`) each append
nodes that refer backwards, to the node and the map of the current form once each and otherwise to fresh nodes, none
as the map of an application (`VacChain`); such steps compose (`VacChain.trans`), and the step of the face beyond is a
replacement of its content and form in the sense of `Record.FaceSwap` (`vacBeyond_faceSwap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **Nodes appended for a form `fm`, giving the form `fm'`**: they refer backwards, to the node and the map of `fm`
once each as arguments and otherwise to fresh nodes, never as the map of an application; faces and forms stay. -/
structure VacChain (s s' : Record) (fm fm' : BVForm) (new : List ENode) : Prop where
  program : ∃ more : WordProgram, s'.program = s.program ++ more
  exprs : s'.exprs = s.exprs ++ new
  faces : s'.faces = s.faces
  forms : s'.forms = s.forms
  node_new : s.exprs.length ≤ fm'.node ∧ fm'.node < s'.exprs.length
  map_new : s.exprs.length ≤ fm'.map ∧ fm'.map < s'.exprs.length
  node_ne_map : fm'.node ≠ fm'.map
  argRefs : ∃ X : List ℕ, (new.flatMap ENode.argRefs).Perm (fm.node :: fm.map :: X) ∧ X.Nodup ∧
    (∀ x ∈ X, s.exprs.length ≤ x ∧ x ≠ fm'.node ∧ x ≠ fm'.map)
  mapRefs : new.flatMap ENode.mapRefs = []
  backward : ∀ k (hk : k < new.length), ∀ c ∈ new[k].refs, c < s.exprs.length + k

namespace VacChain

theorem chainRefsLt {s s' : Record} {fm fm' : BVForm} {new : List ENode} (h : VacChain s s' fm fm' new) :
    ∀ c ∈ new.flatMap ENode.refs, c < s'.exprs.length := by
  intro c hc
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  have := h.backward k hk c hc
  have hl : s'.exprs.length = s.exprs.length + new.length := by rw [h.exprs, List.length_append]
  omega

theorem chainTrans {s₁ s₂ s₃ : Record} {f₁ f₂ f₃ : BVForm} {n₁ n₂ : List ENode} (h₁ : VacChain s₁ s₂ f₁ f₂ n₁)
    (h₂ : VacChain s₂ s₃ f₂ f₃ n₂) : VacChain s₁ s₃ f₁ f₃ (n₁ ++ n₂) := by
  obtain ⟨X₁, hX₁, hn₁, hb₁⟩ := h₁.argRefs
  obtain ⟨X₂, hX₂, hn₂, hb₂⟩ := h₂.argRefs
  have hl₂ : s₂.exprs.length = s₁.exprs.length + n₁.length := by rw [h₁.exprs, List.length_append]
  have hl₃ : s₃.exprs.length = s₂.exprs.length + n₂.length := by rw [h₂.exprs, List.length_append]
  have hX₁lt : ∀ x ∈ X₁, x < s₂.exprs.length := fun x hx =>
    h₁.chainRefsLt x (by
      have hm : x ∈ n₁.flatMap ENode.argRefs := hX₁.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hm
      exact List.mem_flatMap.mpr ⟨e, he, argRefs_sub_refs e x hm⟩)
  refine ⟨?_, by rw [h₂.exprs, h₁.exprs, List.append_assoc], h₂.faces.trans h₁.faces, h₂.forms.trans h₁.forms,
    ⟨by have := h₂.node_new.1; omega, h₂.node_new.2⟩, ⟨by have := h₂.map_new.1; omega, h₂.map_new.2⟩, h₂.node_ne_map,
    ⟨X₁ ++ f₂.node :: f₂.map :: X₂, ?_, ?_, ?_⟩, by rw [List.flatMap_append, h₁.mapRefs, h₂.mapRefs]; rfl, ?_⟩
  · obtain ⟨a, ha⟩ := h₁.program; obtain ⟨b, hb⟩ := h₂.program
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩
  · rw [List.flatMap_append]
    refine (hX₁.append hX₂).trans ?_
    simp only [List.cons_append]
    exact List.Perm.refl _
  · rw [List.nodup_append]
    refine ⟨hn₁, List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hn₂⟩⟩, fun a ha b hb => ?_⟩
    · rcases List.mem_cons.mp hm with e | hm
      · exact h₁.node_ne_map e
      · have := (hb₂ _ hm).1; have := h₁.node_new.2; omega
    · have := (hb₂ _ hm).1; have := h₁.map_new.2; omega
    · have ha' := hX₁lt a ha
      rcases List.mem_cons.mp hb with rfl | hb
      · exact fun e => (hb₁ a ha).2.1 e
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact fun e => (hb₁ a ha).2.2 e
        · have := (hb₂ b hb).1; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := hX₁lt x hx
      refine ⟨(hb₁ x hx).1, ?_, ?_⟩
      · have := h₂.node_new.1; omega
      · have := h₂.map_new.1; omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨h₁.node_new.1, ?_, ?_⟩
        · have := h₂.node_new.1; have := h₁.node_new.2; omega
        · have := h₂.map_new.1; have := h₁.node_new.2; omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨h₁.map_new.1, ?_, ?_⟩
          · have := h₂.node_new.1; have := h₁.map_new.2; omega
          · have := h₂.map_new.1; have := h₁.map_new.2; omega
        · refine ⟨by have := (hb₂ x hx).1; omega, (hb₂ x hx).2.1, (hb₂ x hx).2.2⟩
  · intro k hk c hc
    by_cases hk₁ : k < n₁.length
    · rw [List.getElem_append_left hk₁] at hc
      have := h₁.backward k hk₁ c hc; omega
    · rw [List.getElem_append_right (by omega)] at hc
      have := h₂.backward (k - n₁.length) (by simp at hk; omega) c hc
      omega

end VacChain

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem vacRotStep_eq (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) {Y : List RItem} (hY : Y ≠ [])
    (rf : Record × BVForm) :
    vacRotStep ops r₀ Y rf = (((rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1).pushExprs
        (rotateNodes ops (rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1) rf.2
          (dualChain r₀ rf.1.program.length Y).2 (itemsLetters' r₀ Y))),
      rotateForm ops (rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1) rf.2
        (dualChain r₀ rf.1.program.length Y).2) := by
  unfold vacRotStep; rw [if_neg hY]

/-- **A rotation by nonempty items is a chain step.** -/
theorem vacChain_rot (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) {Y : List RItem} (hY : Y ≠ [])
    (rf : Record × BVForm) (hn : rf.2.node < rf.1.exprs.length) (hm : rf.2.map < rf.1.exprs.length) :
    VacChain rf.1 (vacRotStep ops r₀ Y rf).1 rf.2 (vacRotStep ops r₀ Y rf).2
      (rotateNodes ops (rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1) rf.2
        (dualChain r₀ rf.1.program.length Y).2 (itemsLetters' r₀ Y)) := by
  rw [vacRotStep_eq ops r₀ hY rf]
  set s₁ := rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1 with hs₁
  have hl : s₁.exprs.length = rf.1.exprs.length := rfl
  have hlen : (rotateNodes ops s₁ rf.2 (dualChain r₀ rf.1.program.length Y).2 (itemsLetters' r₀ Y)).length = 5 := rfl
  have hR : ∀ o, (rotSideNode ops true (s₁.program.word (dualChain r₀ rf.1.program.length Y).2)
      (dualChain r₀ rf.1.program.length Y).2 o).argRefs = [] := fun o => by cases o <;> simp [rotSideNode, ENode.argRefs, ENode.refs]
  have hL : ∀ o, (rotSideNode ops false (s₁.program.word (dualChain r₀ rf.1.program.length Y).2)
      (dualChain r₀ rf.1.program.length Y).2 o).argRefs = [] := fun o => by cases o <;> simp [rotSideNode, ENode.argRefs, ENode.refs]
  have hR' : ∀ o, (rotSideNode ops true (s₁.program.word (dualChain r₀ rf.1.program.length Y).2)
      (dualChain r₀ rf.1.program.length Y).2 o).mapRefs = [] := fun o => by cases o <;> simp [rotSideNode, ENode.mapRefs]
  have hL' : ∀ o, (rotSideNode ops false (s₁.program.word (dualChain r₀ rf.1.program.length Y).2)
      (dualChain r₀ rf.1.program.length Y).2 o).mapRefs = [] := fun o => by cases o <;> simp [rotSideNode, ENode.mapRefs]
  have hRr : ∀ s' o, (rotSideNode ops s' (s₁.program.word (dualChain r₀ rf.1.program.length Y).2)
      (dualChain r₀ rf.1.program.length Y).2 o).refs = [] := fun s' o => by cases o <;> simp [rotSideNode, ENode.refs]
  refine ⟨⟨(dualChain r₀ rf.1.program.length Y).1, by simp [Record.pushExprs_program, hs₁, Record.vacPushWords]⟩,
    by rw [Record.pushExprs_exprs]; rfl, by rw [Record.pushExprs_faces]; rfl, by rw [Record.pushExprs_forms]; rfl,
    ⟨by simp [rotateForm, hl], by simp [rotateForm, Record.pushExprs_length, hlen, hl]⟩,
    ⟨by simp [rotateForm, hl], by simp [rotateForm, Record.pushExprs_length, hlen, hl]⟩, by simp [rotateForm],
    ⟨[rf.1.exprs.length, rf.1.exprs.length + 1, rf.1.exprs.length + 2], ?_, by simp, by simp [rotateForm, hl]⟩, ?_, ?_⟩
  · simp only [rotateNodes, List.flatMap_cons, List.flatMap_nil, hR, hL, List.nil_append, hl]
    simp only [ENode.argRefs, ENode.refs, List.cons_append, List.nil_append, List.append_nil]
    rw [List.perm_iff_count]
    intro c
    simp only [List.count_cons, List.count_nil]
    split_ifs <;> omega
  · simp only [rotateNodes, List.flatMap_cons, List.flatMap_nil, hR', hL', List.nil_append]
    simp [ENode.mapRefs]
  · intro k hk c hc
    rw [hlen] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · simp [rotateNodes, hRr] at hc
    · simp [rotateNodes, hRr] at hc
    · simp only [rotateNodes, hl] at hc; simp [ENode.refs] at hc; omega
    · simp only [rotateNodes, hl] at hc; simp [ENode.refs] at hc; omega
    · simp only [rotateNodes] at hc; simp [ENode.refs] at hc; omega

/-- The nodes written by the juxtaposition with the base vector `β_N`. -/
def vacJuxtNodes (ops : KitFormOps K Kt letters bank Gen) (N pA n b : ℕ) (f : BVForm) : List ENode :=
  [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA],
    .fixedMap (ops.gatherTag f.right f.left none (some N))
      (wireAddrs b [ops.gatherR f.right f.left none (some N), ops.gatherL f.right f.left none (some N)])
      (wireAddrs (b + (wireAddrs b [ops.gatherR f.right f.left none (some N),
        ops.gatherL f.right f.left none (some N)]).length) [f.right, f.left] ++ [pA])] ++
    juxtNodes (n + 3) f ⟨n, none, some N, n + 1⟩ (n + 2) (ops.gatherConst f.right f.left none (some N))

theorem vacJuxtStep_eq (ops : KitFormOps K Kt letters bank Gen) (N pA : ℕ) (rf : Record × BVForm) :
    (vacJuxtStep ops N pA rf).1.exprs =
        rf.1.exprs ++ vacJuxtNodes ops N pA rf.1.exprs.length rf.1.program.length rf.2 ∧
      (vacJuxtStep ops N pA rf).1.program = rf.1.program ++ wireNodes K [ops.gatherR rf.2.right rf.2.left none (some N),
        ops.gatherL rf.2.right rf.2.left none (some N), rf.2.right, rf.2.left] ∧
      (vacJuxtStep ops N pA rf).1.faces = rf.1.faces ∧ (vacJuxtStep ops N pA rf).1.forms = rf.1.forms ∧
      (vacJuxtStep ops N pA rf).2 = ⟨rf.1.exprs.length + 6, ops.gatherR rf.2.right rf.2.left none (some N),
        ops.gatherL rf.2.right rf.2.left none (some N), rf.1.exprs.length + 5⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [vacJuxtStep, vacJuxtNodes, Record.pushExprs_exprs, Record.pushExprs_program, Record.pushExprs_faces,
      Record.pushExprs_forms, Record.pushExprs_length, Record.vacPushWords, Record.pushExpr, wireNodes] <;> omega

/-- **The juxtaposition with the base vector is a chain step.** -/
theorem vacChain_juxt (ops : KitFormOps K Kt letters bank Gen) (N pA : ℕ) (rf : Record × BVForm)
    (hn : rf.2.node < rf.1.exprs.length) (hm : rf.2.map < rf.1.exprs.length) :
    VacChain rf.1 (vacJuxtStep ops N pA rf).1 rf.2 (vacJuxtStep ops N pA rf).2
      (vacJuxtNodes ops N pA rf.1.exprs.length rf.1.program.length rf.2) := by
  obtain ⟨he, hp, hf, hfo, h2⟩ := vacJuxtStep_eq ops N pA rf
  set n := rf.1.exprs.length with hn'
  have hlen : (vacJuxtNodes ops N pA n rf.1.program.length rf.2).length = 7 := rfl
  have hl : (vacJuxtStep ops N pA rf).1.exprs.length = n + 7 := by rw [he, List.length_append, hlen]
  rw [h2]
  refine ⟨⟨_, hp⟩, he, hf, hfo, ⟨by dsimp only; omega, by dsimp only; omega⟩, ⟨by dsimp only; omega,
    by dsimp only; omega⟩, by simp, ⟨[n + 1, n + 2, n + 3, n + 4, n], ?_, ?_, fun x hx => ?_⟩, ?_, ?_⟩
  · simp only [vacJuxtNodes, juxtNodes, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      ENode.argRefs, ENode.refs, List.append_nil]
    rw [List.perm_iff_count]
    intro c
    simp only [List.count_cons, List.count_nil]
    split_ifs <;> omega
  · simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> (refine ⟨by omega, ?_, ?_⟩ <;> (dsimp only; omega))
  · simp [vacJuxtNodes, juxtNodes, ENode.mapRefs]
  · intro k hk c hc
    rw [hlen] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [vacJuxtNodes, juxtNodes, ENode.refs] at hc <;> omega

/-- **The step of the face beyond is a replacement of its content and its form.** -/
theorem vacBeyond_faceSwap (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (N pA fj : ℕ) (fm : BVForm)
    (Y₁ Y₂ : List RItem) (r : Record) (hfj : fj < r.faces.length) (hc : r.contentOf fj = fm.node) (hmem : fm ∈ r.forms)
    (hn : fm.node < r.exprs.length) (hm : fm.map < r.exprs.length) :
    ∃ new, r.FaceSwap (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) fj fm
      (vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))).2 new ∧
      VacChain r (vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))).1 fm
        (vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))).2 new := by
  -- the chain of the three steps
  have hch : ∃ new, VacChain r (vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))).1 fm
      (vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))).2 new := by
    have step₂ : ∀ rf : Record × BVForm, ∀ new₁, VacChain r rf.1 fm rf.2 new₁ →
        ∃ new, VacChain r (vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA rf)).1 fm
          (vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA rf)).2 new := by
      intro rf new₁ h₁
      have h₂ := vacChain_juxt ops N pA rf h₁.node_new.2 h₁.map_new.2
      have h₁₂ := h₁.chainTrans h₂
      by_cases hY : Y₂ = []
      · have e : vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA rf) = vacJuxtStep ops N pA rf := by
          rw [hY]; simp [vacRotStep]
        rw [e]; exact ⟨_, h₁₂⟩
      · exact ⟨_, h₁₂.chainTrans (vacChain_rot ops r₀ hY _ h₂.node_new.2 h₂.map_new.2)⟩
    by_cases hY : Y₁ = []
    · have e : vacRotStep ops r₀ Y₁ (r, fm) = (r, fm) := by rw [hY]; simp [vacRotStep]
      rw [e]
      -- the juxtaposition directly on `(r, fm)`
      have h₂ := vacChain_juxt ops N pA (r, fm) hn hm
      by_cases hY₂ : Y₂ = []
      · have e₂ : vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (r, fm)) = vacJuxtStep ops N pA (r, fm) := by
          rw [hY₂]; simp [vacRotStep]
        rw [e₂]; exact ⟨_, h₂⟩
      · exact ⟨_, h₂.chainTrans (vacChain_rot ops r₀ hY₂ _ h₂.node_new.2 h₂.map_new.2)⟩
    · exact step₂ _ _ (vacChain_rot ops r₀ hY (r, fm) hn hm)
  obtain ⟨new, h⟩ := hch
  refine ⟨new, ⟨?_, ?_, ?_, ?_, hfj, hc, hmem, ?_, ?_, h.node_ne_map, h.argRefs, h.mapRefs⟩, h⟩
  · obtain ⟨m, hm'⟩ := h.program; exact ⟨m, by simp [vacBeyondStep, Record.vacSetForm, Record.vacSetContent, hm']⟩
  · simp [vacBeyondStep, Record.vacSetForm, Record.vacSetContent, h.exprs]
  · simp [vacBeyondStep, Record.vacSetForm, Record.vacSetContent, h.forms]
  · simp [vacBeyondStep, Record.vacSetForm, Record.vacSetContent, h.faces]
  · exact ⟨h.node_new.1, by simpa [vacBeyondStep, Record.vacSetForm, Record.vacSetContent] using h.node_new.2⟩
  · exact ⟨h.map_new.1, by simpa [vacBeyondStep, Record.vacSetForm, Record.vacSetContent] using h.map_new.2⟩

end Steps

end SymPlGH.Paper.Section14Record
