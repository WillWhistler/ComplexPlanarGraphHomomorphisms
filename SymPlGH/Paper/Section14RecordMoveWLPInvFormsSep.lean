module

public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsRefs

/-!
# The nodes below the contents and the maps after the move are visited once each (proof of Lemma 14.23, `Boxes`)

Below the new content of the face beyond lie new nodes, the nodes below the emitted vector (new ones, or below the
content of the bigon or below its map, `LeafBelowLaw`) and the nodes below the old content; below the new map, new
nodes, the nodes below the map of the emitted vector (new ones, or below the map of the bigon) and below the old map
(`below_wlpContent`). The contents and the maps of the record are visited once each, and nothing below a content lies
below the map of a form of another node. So the same holds after the move (`wlpStep_belowSep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem disj_of_nodup_flatMap {g : ℕ → List ℕ} : ∀ {L : List ℕ}, (L.flatMap g).Nodup → ∀ {a b : ℕ}, a ∈ L → b ∈ L →
    a ≠ b → ∀ y ∈ g a, y ∉ g b
  | [], _, _, _, ha, _, _ => absurd ha (by simp)
  | c :: L, h, a, b, ha, hb, hab => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨-, hL, hd⟩ := h
    intro y hy hy'
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hab rfl
      · exact hd y hy y (List.mem_flatMap.mpr ⟨b, hb', hy'⟩) rfl
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hd y hy' y (List.mem_flatMap.mpr ⟨a, ha', hy⟩) rfl
      · exact disj_of_nodup_flatMap hL ha' hb' hab y hy hy'

theorem nodup_of_nodup_flatMap {g : ℕ → List ℕ} {L : List ℕ} (h : (L.flatMap g).Nodup) {a : ℕ} (ha : a ∈ L) :
    (g a).Nodup :=
  (List.nodup_flatMap.mp h).1 a ha

theorem nodup_flatMap_of_disj {g : ℕ → List ℕ} {L : List ℕ} (hL : L.Nodup) (h₁ : ∀ a ∈ L, (g a).Nodup)
    (h₂ : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ y ∈ g a, y ∉ g b) : (L.flatMap g).Nodup :=
  List.nodup_flatMap.mpr ⟨h₁, hL.pairwise_of_forall_ne fun a ha b hb hab y hy hy' => h₂ a ha b hb hab y hy hy'⟩

theorem nodup_three {A B C : List ℕ} (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup) (hAB : ∀ y ∈ A, y ∉ B)
    (hAC : ∀ y ∈ A, y ∉ C) (hBC : ∀ y ∈ B, y ∉ C) : (A ++ (B ++ C)).Nodup :=
  List.nodup_append.mpr ⟨hA, List.nodup_append.mpr ⟨hB, hC, fun y hy z hz e => hBC y hy (e ▸ hz)⟩,
    fun y hy z hz e => by
      rcases List.mem_append.mp hz with hz | hz
      · exact hAB y hy (e ▸ hz)
      · exact hAC y hy (e ▸ hz)⟩

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- **After the move the nodes below the contents and the maps are visited once each.** -/
theorem wlpStep_belowSep (hI : StageInv K letters r) (hF : LeafFaces r d (r.leafU d)) (hP : LeafForms r d)
    (hl : LeafRefsLaw lk r d) (hb : LeafBelowLaw lk r d) (h : wlpStep ops lk r d = some r') : r'.BelowSep := by
  obtain ⟨U, cz, th, hs, -, -, -, -, hprog, hexprs, -, hforms⟩ := wlpStep_all h
  obtain ⟨hL', hB', hCF'⟩ := wlpStep_refs_of_stage hI hF hP hl h
  obtain ⟨hMF', -, hFN'⟩ := wlpStep_mapsFree hI hF hP hl h
  have hBr := hI.exprBackward
  have hB₀ := wlpS₀_backward hI hl
  obtain ⟨⟨mx, hmx⟩, ⟨ex, hex⟩⟩ := wlpContent_ext ops lk r d U (r.wlpNew lk d)
  have e₀ : WlpExt (r.wlpS₀ lk d) r' := ⟨⟨mx, by rw [hprog]; exact hmx⟩, ⟨ex, by rw [hexprs]; exact hex⟩⟩
  have er : WlpExt r r' := ⟨⟨lk.prog r d ++ mx, by rw [hprog, hmx]; simp⟩, ⟨lk.exprs r d ++ ex, by rw [hexprs, hex]; simp⟩⟩
  have ers : WlpExt r (r.wlpS₀ lk d) := ⟨⟨lk.prog r d, rfl⟩, ⟨lk.exprs r d, rfl⟩⟩
  have hR : WlpExt (wlpContent ops lk r d U (r.wlpNew lk d)).1 r' :=
    ⟨⟨[], by rw [hprog]; simp⟩, ⟨[], by rw [hexprs]; simp⟩⟩
  have hs₀ : (r.wlpS₀ lk d).exprs.length = r.exprs.length + (lk.exprs r d).length := by simp
  obtain ⟨A, M, nA, nM, pA, pM⟩ := below_wlpContent ops lk r d U (r.wlpNew lk d) hR hB'
  obtain ⟨xn, xm, -⟩ := wlpContent_new ops lk r d U (r.wlpNew lk d)
  obtain ⟨sep₁, sep₂, sep₃⟩ := hI.belowSep
  -- the nodes below old nodes
  have Bold : ∀ u < r.exprs.length, r'.below (r'.exprs.length + 1) u = r.below (r.exprs.length + 1) u :=
    fun u hu => below_ext er hBr hu
  have hlt : ∀ g ∈ r.forms, g.node < r.exprs.length ∧ g.map < r.exprs.length := fun g hg => by
    obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems g hg
    exact ⟨exprLegs_lt_of_some h₁, exprLegs_lt_of_some h₂⟩
  have bρn := (fρ_lt hI hP).1
  have bρm := (fρ_lt hI hP).2
  have hEn : (r.wlpFE lk d).node < (r.wlpS₀ lk d).exprs.length := (wlpS₀_fE_free hI hF hP hl).1
  have hEm : (r.wlpFE lk d).map < (r.wlpS₀ lk d).exprs.length := (wlpS₀_fE_free hI hF hP hl).2.1
  have BEn : r'.below (r'.exprs.length + 1) (r.wlpFE lk d).node =
      (r.wlpS₀ lk d).below ((r.wlpS₀ lk d).exprs.length + 1) (r.wlpFE lk d).node := below_ext e₀ hB₀ hEn
  have BEm : r'.below (r'.exprs.length + 1) (r.wlpFE lk d).map =
      (r.wlpS₀ lk d).below ((r.wlpS₀ lk d).exprs.length + 1) (r.wlpFE lk d).map := below_ext e₀ hB₀ hEm
  rw [BEn, Bold _ bρn] at pA
  rw [BEm, Bold _ bρm] at pM
  have hlt₀ : ∀ y ∈ ((r.wlpS₀ lk d).below ((r.wlpS₀ lk d).exprs.length + 1)) (r.wlpFE lk d).node, y < (r.wlpS₀ lk d).exprs.length :=
    fun y hy => below_lt_wlp hB₀ _ _ hEn y hy
  have hlt₀m : ∀ y ∈ ((r.wlpS₀ lk d).below ((r.wlpS₀ lk d).exprs.length + 1)) (r.wlpFE lk d).map, y < (r.wlpS₀ lk d).exprs.length :=
    fun y hy => below_lt_wlp hB₀ _ _ hEm y hy
  have hltB : ∀ u < r.exprs.length, ∀ y ∈ (r.below (r.exprs.length + 1)) u, y < r.exprs.length := fun u hu y hy => below_lt_wlp hBr _ u hu y hy
  -- the contents and maps of the record
  have Lc : ∀ f ∈ r.faces, f.2.2 ∈ r.faces.map (fun f => f.2.2) := fun f hf => List.mem_map_of_mem hf
  have Lm : ∀ g ∈ r.forms, g.map ∈ r.forms.map BVForm.map := fun g hg => List.mem_map_of_mem hg
  have cne : ∀ f ∈ r.faces, ∀ f₂ ∈ r.faces, f ≠ f₂ → f.2.2 ≠ f₂.2.2 := fun f hf f₂ hf₂ hne e =>
    hne (eq_of_nodup_map hI.contentsFree.1 hf hf₂ e)
  have mne : ∀ g ∈ r.forms, ∀ g₂ ∈ r.forms, g ≠ g₂ → g.map ≠ g₂.map := fun g hg g₂ hg₂ hne e =>
    hne (eq_of_nodup_map hI.formsNodup.2 hg hg₂ e)
  have Rc : ∀ f ∈ r.faces, ∀ f₂ ∈ r.faces, f ≠ f₂ → ∀ y ∈ (r.below (r.exprs.length + 1)) f.2.2, y ∉ (r.below (r.exprs.length + 1)) f₂.2.2 := fun f hf f₂ hf₂ hne =>
    disj_of_nodup_flatMap sep₁ (Lc f hf) (Lc f₂ hf₂) (cne f hf f₂ hf₂ hne)
  have Rm : ∀ g ∈ r.forms, ∀ g₂ ∈ r.forms, g ≠ g₂ → ∀ y ∈ (r.below (r.exprs.length + 1)) g.map, y ∉ (r.below (r.exprs.length + 1)) g₂.map := fun g hg g₂ hg₂ hne =>
    disj_of_nodup_flatMap sep₂ (Lm g hg) (Lm g₂ hg₂) (mne g hg g₂ hg₂ hne)
  have hYB : r.faceWith (r.graph.leafKi d) ≠ r.faceWith d := fun e => hF.beyond.2.2 (e ▸ hF.bigon.2)
  -- the new content and map
  have Enew : ∀ y ∈ ((r.wlpS₀ lk d).below ((r.wlpS₀ lk d).exprs.length + 1)) (r.wlpFE lk d).node, r.exprs.length ≤ y ∨ y ∈ (r.below (r.exprs.length + 1)) (r.faceWith d).2.2 ∨ y ∈ (r.below (r.exprs.length + 1)) (r.wlpFB d).map := fun y hy => by
    have := hb.nodeSub y hy; rwa [hP.bigonNode] at this
  have Mnew : ∀ y ∈ ((r.wlpS₀ lk d).below ((r.wlpS₀ lk d).exprs.length + 1)) (r.wlpFE lk d).map, r.exprs.length ≤ y ∨ y ∈ (r.below (r.exprs.length + 1)) (r.wlpFB d).map := hb.mapSub
  have Xn : ∀ y ∈ (r'.below (r'.exprs.length + 1)) (wlpContent ops lk r d U (r.wlpNew lk d)).2.node,
      (r.wlpS₀ lk d).exprs.length ≤ y ∨ r.exprs.length ≤ y ∨ y ∈ (r.below (r.exprs.length + 1)) (r.faceWith d).2.2 ∨ y ∈ (r.below (r.exprs.length + 1)) (r.wlpFB d).map ∨ y ∈ (r.below (r.exprs.length + 1)) (r.faceWith (r.graph.leafKi d)).2.2 := by
    intro y hy
    rw [pA.mem_iff, List.mem_append, List.mem_append] at hy
    rcases hy with hy | hy | hy
    · exact Or.inl (nA.2 y hy).1
    · rcases Enew y hy with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · rw [hP.beyondNode] at hy; exact Or.inr (Or.inr (Or.inr (Or.inr hy)))
  have Xm : ∀ y ∈ (r'.below (r'.exprs.length + 1)) (wlpContent ops lk r d U (r.wlpNew lk d)).2.map,
      (r.wlpS₀ lk d).exprs.length ≤ y ∨ r.exprs.length ≤ y ∨ y ∈ (r.below (r.exprs.length + 1)) (r.wlpFB d).map ∨ y ∈ (r.below (r.exprs.length + 1)) (r.wlpFρ d).map := by
    intro y hy
    rw [pM.mem_iff, List.mem_append, List.mem_append] at hy
    rcases hy with hy | hy | hy
    · exact Or.inl (nM.2 y hy).1
    · rcases Mnew y hy with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr hy))
  -- disjointness facts with the old forms and faces
  have cB : ∀ f ∈ r.faces, d ∉ f.1 → r.graph.leafKi d ∉ f.1 → f ≠ r.faceWith d ∧ f ≠ r.faceWith (r.graph.leafKi d) :=
    fun f _ hd hk => ⟨fun e => hd (e ▸ hF.bigon.2), fun e => hk (e ▸ hF.beyond.2.1)⟩
  have fb_ne_fρ : (r.wlpFB d) ≠ (r.wlpFρ d) := fun e => by
    have := congrArg BVForm.node e
    rw [hP.bigonNode, hP.beyondNode] at this
    exact bigon_ne_beyond hI hF this
  have nX : ((r'.below (r'.exprs.length + 1)) (wlpContent ops lk r d U (r.wlpNew lk d)).2.node).Nodup := by
    refine pA.nodup_iff.mpr (nodup_three nA.1 hb.nodeNodup ?_ ?_ ?_ ?_)
    · rw [hP.beyondNode]; exact nodup_of_nodup_flatMap sep₁ (Lc _ hF.beyond.1)
    · intro y hy hy'; have := (nA.2 y hy).1; have := hlt₀ y hy'; omega
    · intro y hy hy'; have := (nA.2 y hy).1; have := hltB _ bρn y hy'; omega
    · intro y hy hy'
      rcases Enew y hy with h' | h' | h'
      · have := hltB _ bρn y hy'; omega
      · rw [hP.beyondNode] at hy'
        exact Rc _ hF.bigon.1 _ hF.beyond.1 hYB.symm y h' hy'
      · exact sep₃ _ hF.beyond.1 (r.wlpFB d) hP.bigonMem (by rw [hP.bigonNode]; exact bigon_ne_beyond hI hF)
          y (by rw [← hP.beyondNode]; exact hy') h'
  have nXm : ((r'.below (r'.exprs.length + 1)) (wlpContent ops lk r d U (r.wlpNew lk d)).2.map).Nodup := by
    refine pM.nodup_iff.mpr (nodup_three nM.1 hb.mapNodup ?_ ?_ ?_ ?_)
    · exact nodup_of_nodup_flatMap sep₂ (Lm _ hP.beyondMem)
    · intro y hy hy'; have := (nM.2 y hy).1; have := hlt₀m y hy'; omega
    · intro y hy hy'; have := (nM.2 y hy).1; have := hltB _ bρm y hy'; omega
    · intro y hy hy'
      rcases Mnew y hy with h' | h'
      · have := hltB _ bρm y hy'; omega
      · exact Rm _ hP.bigonMem _ hP.beyondMem fb_ne_fρ y h' hy'
  -- the faces and forms after the move
  have memF : ∀ g ∈ r'.forms, (g ∈ r.forms ∧ g.node ≠ (r.faceWith (r.graph.leafKi d)).2.2 ∧ g.node ≠ (r.faceWith d).2.2) ∨
      g = (wlpContent ops lk r d U (r.wlpNew lk d)).2 := by
    intro g hg
    rw [hforms, List.mem_append, List.mem_filter, List.mem_singleton] at hg
    rcases hg with ⟨hg, hp⟩ | rfl
    · left
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hp
      exact ⟨hg, hp.1, hp.2⟩
    · right; rfl
  have gne : ∀ g ∈ r.forms, g.node ≠ (r.faceWith (r.graph.leafKi d)).2.2 → g.node ≠ (r.faceWith d).2.2 → g ≠ (r.wlpFρ d) ∧ g ≠ (r.wlpFB d) := fun g _ h₁ h₂ =>
    ⟨fun e => h₁ (by rw [e]; exact hP.beyondNode), fun e => h₂ (by rw [e]; exact hP.bigonNode)⟩
  refine ⟨?_, ?_, ?_⟩
  · -- the contents
    have hcn : (r'.faces.map fun f => f.2.2).Nodup := hCF'.1
    refine nodup_flatMap_of_disj hcn (fun a ha => ?_) (fun a ha b hb' hab => ?_)
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp ha
      obtain ⟨f, hf, hd, (⟨-, e⟩ | ⟨hk, e⟩)⟩ := wlpStep_face_cases h hs hf'
      · rw [e]; exact nX
      · rw [e, Bold _ (face_content_lt hI.contentItems hf)]; exact nodup_of_nodup_flatMap sep₁ (Lc f hf)
    · obtain ⟨f₁', hf₁', rfl⟩ := List.mem_map.mp ha
      obtain ⟨f₂', hf₂', rfl⟩ := List.mem_map.mp hb'
      have one : ∀ (f : List ℕ × List (List RItem) × ℕ), f ∈ r.faces → d ∉ f.1 → r.graph.leafKi d ∉ f.1 →
          ∀ y ∈ (r'.below (r'.exprs.length + 1)) (wlpContent ops lk r d U (r.wlpNew lk d)).2.node, y ∉ (r.below (r.exprs.length + 1)) f.2.2 := by
        intro f hf hd hk y hy hy'
        have hfl := face_content_lt hI.contentItems hf
        have hyl := hltB _ hfl y hy'
        obtain ⟨n₁, n₂⟩ := cB f hf hd hk
        rcases Xn y hy with h' | h' | h' | h' | h'
        · omega
        · omega
        · exact Rc _ hF.bigon.1 f hf n₁.symm y h' hy'
        · exact sep₃ f hf (r.wlpFB d) hP.bigonMem (by rw [hP.bigonNode]; exact (cne f hf _ hF.bigon.1 n₁).symm) y hy' h'
        · exact Rc _ hF.beyond.1 f hf n₂.symm y h' hy'
      obtain ⟨f₁, hf₁, hd₁, (⟨hk₁, e₁⟩ | ⟨hk₁, e₁⟩)⟩ := wlpStep_face_cases h hs hf₁'
      · obtain ⟨f₂, hf₂, hd₂, (⟨hk₂, e₂⟩ | ⟨hk₂, e₂⟩)⟩ := wlpStep_face_cases h hs hf₂'
        · exact absurd (e₁.trans e₂.symm) hab
        · intro y hy hy'
          rw [e₁] at hy; rw [e₂, Bold _ (face_content_lt hI.contentItems hf₂)] at hy'
          exact one f₂ hf₂ hd₂ hk₂ y hy hy'
      · obtain ⟨f₂, hf₂, hd₂, (⟨hk₂, e₂⟩ | ⟨hk₂, e₂⟩)⟩ := wlpStep_face_cases h hs hf₂'
        · intro y hy hy'
          rw [e₂] at hy'; rw [e₁, Bold _ (face_content_lt hI.contentItems hf₁)] at hy
          exact one f₁ hf₁ hd₁ hk₁ y hy' hy
        · intro y hy hy'
          rw [e₁, Bold _ (face_content_lt hI.contentItems hf₁)] at hy
          rw [e₂, Bold _ (face_content_lt hI.contentItems hf₂)] at hy'
          have hne : f₁ ≠ f₂ := fun e => hab (by rw [e₁, e₂, e])
          exact Rc f₁ hf₁ f₂ hf₂ hne y hy hy'
  · -- the maps
    refine nodup_flatMap_of_disj hFN' (fun a ha => ?_) (fun a ha b hb' hab => ?_)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      rcases memF g hg with ⟨hg, -, -⟩ | rfl
      · rw [Bold _ (hlt g hg).2]; exact nodup_of_nodup_flatMap sep₂ (Lm g hg)
      · exact nXm
    · obtain ⟨g₁, hg₁, rfl⟩ := List.mem_map.mp ha
      obtain ⟨g₂, hg₂, rfl⟩ := List.mem_map.mp hb'
      have one : ∀ g ∈ r.forms, g.node ≠ (r.faceWith (r.graph.leafKi d)).2.2 → g.node ≠ (r.faceWith d).2.2 →
          ∀ y ∈ (r'.below (r'.exprs.length + 1)) (wlpContent ops lk r d U (r.wlpNew lk d)).2.map, y ∉ (r.below (r.exprs.length + 1)) g.map := by
        intro g hg h₁ h₂ y hy hy'
        have hyl := hltB _ (hlt g hg).2 y hy'
        obtain ⟨n₁, n₂⟩ := gne g hg h₁ h₂
        rcases Xm y hy with h' | h' | h' | h'
        · omega
        · omega
        · exact Rm _ hP.bigonMem g hg (Ne.symm n₂) y h' hy'
        · exact Rm _ hP.beyondMem g hg (Ne.symm n₁) y h' hy'
      rcases memF g₁ hg₁ with ⟨hg₁, a₁, b₁⟩ | rfl
      · rcases memF g₂ hg₂ with ⟨hg₂, a₂, b₂⟩ | rfl
        · intro y hy hy'
          rw [Bold _ (hlt g₁ hg₁).2] at hy; rw [Bold _ (hlt g₂ hg₂).2] at hy'
          exact disj_of_nodup_flatMap sep₂ (Lm g₁ hg₁) (Lm g₂ hg₂) hab y hy hy'
        · intro y hy hy'
          rw [Bold _ (hlt g₁ hg₁).2] at hy
          exact one g₁ hg₁ a₁ b₁ y hy' hy
      · rcases memF g₂ hg₂ with ⟨hg₂, a₂, b₂⟩ | rfl
        · intro y hy hy'
          rw [Bold _ (hlt g₂ hg₂).2] at hy'
          exact one g₂ hg₂ a₂ b₂ y hy hy'
        · exact absurd rfl hab
  · -- a content and the map of a form of another node
    intro f' hf' g hg hne y hy hy'
    obtain ⟨f, hf, hd, (⟨hk, e⟩ | ⟨hk, e⟩)⟩ := wlpStep_face_cases h hs hf'
    · rw [e] at hy hne
      rcases memF g hg with ⟨hg, a₁, b₁⟩ | rfl
      · rw [Bold _ (hlt g hg).2] at hy'
        have hyl := hltB _ (hlt g hg).2 y hy'
        obtain ⟨n₁, n₂⟩ := gne g hg a₁ b₁
        rcases Xn y hy with h' | h' | h' | h' | h'
        · omega
        · omega
        · exact sep₃ _ hF.bigon.1 g hg b₁ y h' hy'
        · exact Rm _ hP.bigonMem g hg (Ne.symm n₂) y h' hy'
        · exact sep₃ _ hF.beyond.1 g hg a₁ y h' hy'
      · exact hne rfl
    · have hfl := face_content_lt hI.contentItems hf
      rw [e, Bold _ hfl] at hy
      rw [e] at hne
      have hyl := hltB _ hfl y hy
      obtain ⟨n₁, n₂⟩ := cB f hf hd hk
      rcases memF g hg with ⟨hg, a₁, b₁⟩ | rfl
      · rw [Bold _ (hlt g hg).2] at hy'
        exact sep₃ f hf g hg hne y hy hy'
      · rcases Xm y hy' with h' | h' | h' | h'
        · omega
        · omega
        · exact sep₃ f hf (r.wlpFB d) hP.bigonMem (by rw [hP.bigonNode]; exact (cne f hf _ hF.bigon.1 n₁).symm) y hy h'
        · exact sep₃ f hf (r.wlpFρ d) hP.beyondMem (by rw [hP.beyondNode]; exact (cne f hf _ hF.beyond.1 n₂).symm) y hy h'

end SymPlGH.Paper.Section14Record
