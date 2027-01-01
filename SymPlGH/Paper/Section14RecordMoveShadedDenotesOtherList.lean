module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesOtherMatch

/-!
# The faces away from the shaded bigon after it, all together (Lemma 14.9(a), proof of Lemma 14.23)

The faces of the record after the move with its forms are the merged face and the faces away from the bigon, carried
through the move (`Record.sbF_faces_eq`, `Record.sbOthers_eq`); the legs read by any of them are legs of the state
after the move (`SbAt.face_legs_survive`). The inner faces of the record away from the bigon, carried through the
move, match, in some order, the inner white faces of the state after the move other than the merged face
(`SbAt.other_faces_match`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Lists

theorem mem_modify_sb {α : Type} (g : α → α) :
    ∀ (l : List α) (i : ℕ) (x : α), x ∈ l.modify i g → x ∈ l ∨ ∃ y ∈ l, x = g y
  | [], i, x, h => by cases i <;> simp at h
  | a :: l, 0, x, h => by
    rw [List.modify_zero_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr ⟨a, List.mem_cons_self, rfl⟩
    · exact .inl (List.mem_cons_of_mem _ h)
  | a :: l, i + 1, x, h => by
    rw [List.modify_succ_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl List.mem_cons_self
    · rcases mem_modify_sb g l i x h with h | ⟨y, hy, rfl⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

theorem range_filter_map_sb {α β : Type} (dflt : α) (F : α → β) (p : α → Bool) :
    ∀ (l : List α) (P : ℕ → Bool), (∀ i (hi : i < l.length), P i = p l[i]) →
      ((List.range l.length).filter P).map (fun i => F (l.getD i dflt)) = (l.filter p).map F
  | [], _, _ => rfl
  | a :: l, P, h => by
    have h0 : P 0 = p a := h 0 (by simp)
    have ih := range_filter_map_sb dflt F p l (fun i => P (i + 1)) fun i hi =>
      h (i + 1) (by simp only [List.length_cons]; omega)
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, List.filter_cons]
    have ih' : ((List.filter (P ∘ Nat.succ) (List.range l.length)).map Nat.succ).map
        (fun i => F ((a :: l).getD i dflt)) = (l.filter p).map F := by
      rw [List.map_map]
      exact ih
    by_cases hp : p a = true
    · rw [if_pos (h0.trans hp), if_pos hp, List.map_cons, List.map_cons, ih']
      rfl
    · rw [if_neg (by rw [h0]; exact hp), if_neg hp, ih']

theorem forall₂_filter_sb {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a ∈ l, ∀ b ∈ m, R a b → p a = q b) →
      List.Forall₂ R (l.filter p) (m.filter q)
  | [], [], .nil, _ => .nil
  | a :: l, b :: m, .cons h₁ h₂, hpq => by
    have ih := forall₂_filter_sb h₂ fun x hx y hy => hpq x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have he := hpq a List.mem_cons_self b List.mem_cons_self h₁
    rw [List.filter_cons, List.filter_cons, he]
    split
    · exact .cons h₁ ih
    · exact ih

theorem forall₂_perm_sb {α β : Type} {R : α → β → Prop} {l l' : List α} (hp : l.Perm l') :
    ∀ {m : List β}, List.Forall₂ R l m → ∃ m' : List β, m'.Perm m ∧ List.Forall₂ R l' m' := by
  induction hp with
  | nil => intro m h; exact ⟨m, List.Perm.refl _, h⟩
  | cons x _ ih =>
    intro m h
    cases h with
    | cons h₁ h₂ =>
      obtain ⟨m', hm', h'⟩ := ih h₂
      exact ⟨_, hm'.cons _, .cons h₁ h'⟩
  | swap x y t =>
    intro m h
    cases h with
    | cons h₁ h₂ =>
      cases h₂ with
      | cons h₃ h₄ => exact ⟨_, List.Perm.swap _ _ _, .cons h₃ (.cons h₁ h₄)⟩
  | trans _ _ ih₁ ih₂ =>
    intro m h
    obtain ⟨m₁, hm₁, h₁⟩ := ih₁ h
    obtain ⟨m₂, hm₂, h₂⟩ := ih₂ h₁
    exact ⟨m₂, hm₂.trans hm₁, h₂⟩

theorem forall₂_and_mem_sb {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → List.Forall₂ (fun a b => R a b ∧ a ∈ l ∧ b ∈ m) l m
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h₁ h₂ => .cons ⟨h₁, List.mem_cons_self, List.mem_cons_self⟩
      ((forall₂_and_mem_sb h₂).imp fun _ _ h => ⟨h.1, List.mem_cons_of_mem _ h.2.1, List.mem_cons_of_mem _ h.2.2⟩)

theorem forall₂_comp_sb {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} :
    ∀ {l : List α} {m : List β} {n : List γ}, List.Forall₂ R l m → List.Forall₂ S m n →
      List.Forall₂ (fun a c => ∃ b, R a b ∧ S b c) l n
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ h₂, .cons h₃ h₄ => .cons ⟨_, h₁, h₃⟩ (forall₂_comp_sb h₂ h₄)

theorem mem_dartsOf_sb {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) {l : List ℕ} {x : Dt} (h : (e x).val ∈ l) :
    x ∈ dartsOf e l :=
  List.mem_filterMap.mpr ⟨(e x).val, h, by simp⟩

end Lists

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The merged face after the move with its forms: the merged face holding the merged content. -/
abbrev sbMergedF (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen) : List ℕ × List (List RItem) × ℕ :=
  ((r.sbMerged d).1, (r.sbMerged d).2.1, (r.sbPipe d ops).contentOf 0)

/-- **The faces of the record after the shaded bigon with its forms**: the merged face first when a face across the
bigon is the outer face, last otherwise. -/
theorem sbF_faces_eq (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen) :
    (r.sbF d ops).faces = if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then r.sbMergedF d ops :: r.sbOthers d
      else r.sbOthers d ++ [r.sbMergedF d ops] := by
  have e : (r.sbF d ops).faces = (r.sb d).faces.modify
      (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1)
      (fun f => (f.1, f.2.1, (r.sbPipe d ops).contentOf 0)) := rfl
  rw [e, sb_faces]
  by_cases h : r.sbI₁ d = 0 ∨ r.sbI₂ d = 0
  · simp only [h, ↓reduceIte, modify_zero_content]
  · simp only [h, ↓reduceIte]
    have e' := modify_last_content (r.sbOthers d) (r.sbMerged d) ((r.sbPipe d ops).contentOf 0)
    rw [Nat.pred_eq_sub_one] at e'
    exact e'

/-- **The faces away from the bigon after the move** are the faces of the record holding neither corner of the
bigon, carried through the move. -/
theorem sbOthers_eq {r : Record} {d : ℕ} (hI : RunInv K r) (hFS : SBFaceShape r d) :
    r.sbOthers d = (r.faces.filter fun f => decide (r.graph.sbQ d ∉ f.1 ∧ r.graph.sbP d ∉ f.1)).map (r.sbFi d) := by
  unfold Record.sbOthers
  refine range_filter_map_sb ([], [], 0) (r.sbFi d) _ r.faces _ fun i hi => ?_
  have hgi : r.faces.getD i ([], [], 0) = r.faces[i] := List.getD_eq_getElem _ _ hi
  have k₁ : i ≠ Section14Record.faceOf r (r.graph.sbQ d) ↔ r.graph.sbQ d ∉ (r.faces[i]).1 := by
    constructor
    · intro hne hm
      exact hne (sb_face_idx_unique (ds := Prod.fst) hI.facesNodup.1 ([], [], 0) hi hFS.i₁_lt
        (by rw [hgi]; exact hm) hFS.q_mem)
    · intro hn he
      apply hn
      have := hFS.q_mem
      unfold Record.sbF₁ at this
      rw [← he, hgi] at this
      exact this
  have k₂ : i ≠ Section14Record.faceOf r (r.graph.sbP d) ↔ r.graph.sbP d ∉ (r.faces[i]).1 := by
    constructor
    · intro hne hm
      exact hne (sb_face_idx_unique (ds := Prod.fst) hI.facesNodup.1 ([], [], 0) hi hFS.i₂_lt
        (by rw [hgi]; exact hm) hFS.p_mem)
    · intro hn he
      apply hn
      have := hFS.p_mem
      unfold Record.sbF₂ at this
      rw [← he, hgi] at this
      exact this
  simp only [decide_eq_decide]
  exact and_congr k₁ k₂

end Record

section Survive

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

namespace SbAt

/-- **The legs read by a face of the record after the shaded bigon are legs of the state after the move.** -/
theorem face_legs_survive (laws : KitLaws Kt letters decs) (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen)
    (hfit : ∀ t ∈ (r.sbF d ops).rtrees, t.ReadoutsFit (r.sbF d ops).program) :
    ∀ f ∈ (r.sbF d ops).faces, ∀ n ∈ readingLegs (r.sbF d ops).program
      (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (Record.faceReading f), n ∈ (k.final Kt).legs := by
  intro f hf n hn
  obtain ⟨-, hlegs, -⟩ := h.after_fields laws hv ops
  refine hlegs.symm.subset ?_
  rw [← readingLegs_treeItems (r.sbF d ops) _ hfit]
  obtain ⟨it, hit, hn'⟩ := List.mem_flatMap.mp hn
  refine List.mem_flatMap.mpr ⟨it, ?_, hn'⟩
  -- the faces after the move with its forms carry the entries of the faces after the move
  have hsb : ∃ f₀ ∈ (r.sb d).faces, f₀.2.1 = f.2.1 := by
    have e : (r.sbF d ops).faces = (r.sb d).faces.modify
        (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1)
        (fun f => (f.1, f.2.1, (r.sbPipe d ops).contentOf 0)) := rfl
    rw [e] at hf
    rcases mem_modify_sb _ _ _ _ hf with hf | ⟨y, hy, rfl⟩
    · exact ⟨f, hf, rfl⟩
    · exact ⟨y, hy, rfl⟩
  obtain ⟨f₀, hf₀, he⟩ := hsb
  have hall : it ∈ (r.sb d).allItems := by
    unfold Record.faceReading at hit
    obtain ⟨its, hits, hit⟩ := List.mem_flatten.mp hit
    rw [List.mem_reverse, ← he] at hits
    exact List.mem_flatMap.mpr ⟨f₀, hf₀, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩
  exact Record.sb_itemsOfTrees h.run h.shape it hall

end SbAt

end Survive

section Others

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

namespace SbAt

/-- **The corners of the bigon in a face of the state and in the face of the record matching it.** -/
theorem away_iff (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {f : List ℕ × List (List RItem) × ℕ}
    {w : WRec D} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) :
    decide (r.graph.sbQ d ∉ f.1 ∧ r.graph.sbP d ∉ f.1) =
      (!listHas (st.S.right e₀) w.ds && !listHas (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) w.ds) := by
  obtain ⟨-, j, -, hds, -⟩ := hm
  obtain ⟨hQ, hP⟩ := h.corner_vals
  have k : ∀ x : D, x ∈ w.ds ↔ (e x).val ∈ f.1 := fun x => by
    rw [hds, List.mem_rotate]
    exact ⟨mem_face_of_dartsOf e, mem_dartsOf_sb e⟩
  have k₁ := k (st.S.right e₀)
  have k₂ := k (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))
  rw [hQ] at k₁
  rw [hP] at k₂
  simp only [listHas, k₁, k₂]
  by_cases a : r.graph.sbQ d ∈ f.1 <;> by_cases b : r.graph.sbP d ∈ f.1 <;> simp [a, b]

open Classical in
/-- **The inner faces of the record away from the bigon after the shaded bigon**: carried through the move, they
match, in some order, the inner white faces of the state after the move other than the merged face. -/
theorem other_faces_match (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) (hK : K.DetachedLocal)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) (laws : KitLaws Kt letters decs)
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (hfit : ∀ t ∈ (r.sbF d ops).rtrees, t.ReadoutsFit (r.sbF d ops).program)
    {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z)))
    {inner : List (List ℕ × List (List RItem) × ℕ)} {outer : List ℕ × List (List RItem) × ℕ}
    (hfaces : r.faces = outer :: inner) :
    ∃ ws₀ : List (WRec k.Dart),
      ws₀.Perm ((k.final Kt).whites.drop
        (if st.OuterP (st.S.right e₀) ∨ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))
          then 0 else 1)) ∧
      List.Forall₂ (fun f (w : WRec k.Dart) =>
          FaceMatch K (r.sbF d ops) (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
            (k.final Kt).frame.dc.entry (k.final Kt).ltr f w.ds w.R ((k.final Kt).frame.dc.reading w.ds))
        ((inner.filter fun f => decide (r.graph.sbQ d ∉ f.1 ∧ r.graph.sbP d ∉ f.1)).map (r.sbFi d)) ws₀ := by
  set K' := k.move₁.cut k.S₀.C with hK'
  set pp : List ℕ × List (List RItem) × ℕ → Bool := fun f => decide (r.graph.sbQ d ∉ f.1 ∧ r.graph.sbP d ∉ f.1)
    with hpp
  set qq : WRec D → Bool := fun w => !listHas (st.S.right e₀) w.ds &&
    !listHas (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) w.ds with hqq
  -- the faces before the move
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer₀, inner₀, hfaces₀, -, ws, hperm, hws⟩, -⟩ := h.den
  rw [hfaces] at hfaces₀
  obtain ⟨-, rfl⟩ := List.cons.inj hfaces₀
  have hA : List.Forall₂ (fun f (w : WRec D) =>
      FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds))
      (inner.filter pp) (ws.filter qq) :=
    forall₂_filter_sb hws fun f _ w _ hm => h.away_iff hm
  have hBp : (ws.filter qq).Perm (sbAway st e₀) := hperm.filter qq
  -- the faces after the move, stripped and cleaned
  obtain ⟨pre, hpre, hsw⟩ := SBCase.Valid.strip_whites h.uinv hv
  obtain ⟨ds', hps⟩ := hv.pieces h.pieces
  have hUs := SBCase.Valid.strip_uinv laws h.uinv h.pieces h.spot h.bigon h.black hv
  have hfc := white_clean₃_form laws hUs (ds₀ := ds') hps
  rw [hsw] at hfc
  have hdrop := List.forall₂_drop pre.length hfc
  rw [List.drop_left] at hdrop
  rw [hpre] at hdrop
  -- the faces away from the bigon, in the order of the record
  have hmap : ((sbAway st e₀).map fun w => (⟨pullList K'.flag w.ds, w.R⟩ : WRec k.Dart)).Perm
      ((ws.filter qq).map fun w => (⟨pullList K'.flag w.ds, w.R⟩ : WRec k.Dart)) := (hBp.map _).symm
  obtain ⟨ws₀, hws₀, hF⟩ := forall₂_perm_sb hmap hdrop
  refine ⟨ws₀, hws₀, ?_⟩
  rw [List.forall₂_map_left_iff] at hF
  have hC := forall₂_comp_sb (forall₂_and_mem_sb hA) hF
  rw [List.forall₂_map_left_iff]
  refine hC.imp fun f w' hfw => ?_
  obtain ⟨w, ⟨hm, hf, hw⟩, hw'ds, hFF⟩ := hfw
  have hfm : f ∈ r.faces := by rw [hfaces]; exact List.mem_cons_of_mem _ (List.mem_filter.mp hf).1
  have hpf : pp f = true := (List.mem_filter.mp hf).2
  have hwst : w ∈ st.whites := hperm.subset (List.mem_filter.mp hw).1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  have hgj : r.faces.getD j ([], [], 0) = r.faces[j] := List.getD_eq_getElem _ _ hj
  simp only [hpp, decide_eq_true_eq] at hpf
  have hj₁ : j ≠ faceOf r (r.graph.sbQ d) := fun he => hpf.1 (by
    have := h.faceShape.q_mem; unfold Record.sbF₁ at this; rw [← he, hgj] at this; exact this)
  have hj₂ : j ≠ faceOf r (r.graph.sbP d) := fun he => hpf.2 (by
    have := h.faceShape.p_mem; unfold Record.sbF₂ at this; rw [← he, hgj] at this; exact this)
  have hmemF : r.sbFi d (r.faces[j]) ∈ (r.sbF d ops).faces := by
    rw [Record.sbF_faces_eq, Record.sbOthers_eq h.run h.faceShape]
    have : r.sbFi d (r.faces[j]) ∈ (r.faces.filter pp).map (r.sbFi d) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hfm, by simp [hpp, hpf]⟩)
    split
    · exact List.mem_cons_of_mem _ this
    · exact List.mem_append_left _ this
  exact h.other_face_match_at hK hv laws ops e' he' hj hj₁ hj₂ hwst hm
    (h.face_legs_survive laws hv ops hfit _ hmemF) ⟨pullList K'.flag w.ds, w.R⟩ w' rfl (fun _ => rfl) hw'ds hFF

end SbAt

end Others

end SymPlGH.Paper.Section14Record
