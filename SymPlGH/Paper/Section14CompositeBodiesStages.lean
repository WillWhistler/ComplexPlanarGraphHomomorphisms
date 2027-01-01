module

public import SymPlGH.Paper.Section14CompositeBodiesRun
public import SymPlGH.Paper.Section14CompositeSourcesStages

/-!
# The constructions (C1) along the steps of a move (Section 14.10, Lemma 14.43, 'A port is bounded')

A step on records **grows** a record for the constructions (`Record.BGrow`) when it extends it, keeps the shape of the
maps of the stored forms, and, read in every final record, its new critical nodes are checked when the earlier nodes
are. Steps that grow compose (`Record.BGrow.trans`). A composite of a fixed tensor with a tensor product of the maps of
two stored forms is checked (`bodyOK_mcomp`, `body_mtensor`): the construction (C1) of its disc has the local tensor of
the fixed tensor and the at most two discs and two strings of at most `c` letters of the two maps. The rotation of the
content of a face, a cup placed in it and its closing grow the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (Dc Bc Lc c : ℕ)

/-- **The new critical nodes of a step are checked**, read in `Rf`, when the earlier nodes are. -/
def BCritOK (Rf s s' : Record) : Prop :=
  ∀ j, s.exprs.length ≤ j → j < s'.exprs.length → (∀ i, i < j → Record.BodyOK Cat leg K Dc Bc Lc Rf i) →
    ∀ e, Rf.exprs[j]? = some e → ENode.BCritical e → Record.BodyOK Cat leg K Dc Bc Lc Rf j

/-- **A step grows a record for the constructions (C1)**: it extends the record, keeps the shape of the maps of the
stored forms, and checks its critical nodes in every final record. -/
structure Record.BGrow (s s' : Record) : Prop where
  ext : s.Extends s'
  forms : Record.FormShape Cat c s → Record.FormShape Cat c s'
  step : ∀ Rf, s'.Extends Rf → Record.FormShape Cat c s → BCritOK Cat leg K Dc Bc Lc Rf s s'

variable {Cat leg K Dc Bc Lc c}

theorem Record.BGrow.refl (s : Record) : Record.BGrow Cat leg K Dc Bc Lc c s s :=
  ⟨extends_refl s, id, fun _ _ _ _ h1 h2 => absurd h2 (by omega)⟩

theorem Record.BGrow.trans {s s' s'' : Record} (h : Record.BGrow Cat leg K Dc Bc Lc c s s')
    (h' : Record.BGrow Cat leg K Dc Bc Lc c s' s'') : Record.BGrow Cat leg K Dc Bc Lc c s s'' := by
  refine ⟨extends_trans h.ext h'.ext, fun hF => h'.forms (h.forms hF), fun Rf hR hF => ?_⟩
  have hR' := extends_trans h'.ext hR
  intro j hj1 hj2 hlt e he hce
  by_cases hj : j < s'.exprs.length
  · exact h.step Rf hR' hF j hj1 hj hlt e he hce
  · exact h'.step Rf hR (h.forms hF) j (by omega) hj2 hlt e he hce

theorem Record.BGrow.of_eq {s s' s'' : Record} (h : Record.BGrow Cat leg K Dc Bc Lc c s s') (e : s'' = s') :
    Record.BGrow Cat leg K Dc Bc Lc c s s'' := by
  subst e; exact h

/-- No critical new node. -/
theorem bCritOK_of_none {Rf s s' : Record} {L : List ENode} (hn : s'.exprs = s.exprs ++ L) (h : s'.Extends Rf)
    (hc : ∀ e ∈ L, ¬ ENode.BCritical e) : BCritOK Cat leg K Dc Bc Lc Rf s s' := by
  intro j h1 h2 _ e he hce
  obtain ⟨i, hi, -, rfl⟩ := new_mem hn h h1 h2 he
  exact absurd hce (hc _ (List.getElem_mem hi))

/-- **The shape of the maps of the stored forms after a step**: every form is an old form or has a map of the shape. -/
theorem formShape_of_forms {s s' : Record} (h : s.Extends s')
    (hf : ∀ g ∈ s'.forms, g ∈ s.forms ∨ Record.MapShape Cat c s' g.map) :
    Record.FormShape Cat c s → Record.FormShape Cat c s' := by
  intro hF g hg
  rcases hf g hg with hg' | hm
  · exact (hF g hg').extend h
  · exact hm

/-- A step that keeps the expressions and the forms and extends the program. -/
theorem bGrow_of_same {s s' : Record} (hp : ∃ more, s'.program = s.program ++ more) (he : s'.exprs = s.exprs)
    (hf : s'.forms = s.forms) : Record.BGrow Cat leg K Dc Bc Lc c s s' := by
  have hx : s.Extends s' := ⟨hp, ⟨[], by simp [he]⟩⟩
  refine ⟨hx, formShape_of_forms hx fun g hg => Or.inl (by rw [← hf]; exact hg), fun Rf _ _ => ?_⟩
  intro j h1 h2; rw [he] at h2; omega

theorem bGrow_pushWord (s : Record) (n : WordNode ℕ ℕ) : Record.BGrow Cat leg K Dc Bc Lc c s (s.pushWord n) :=
  bGrow_of_same ⟨[n], rfl⟩ rfl rfl

theorem bGrow_setContent (s : Record) (fi c' : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c s (s.setContent fi c') :=
  bGrow_of_same ⟨[], by simp [Record.setContent]⟩ rfl rfl

theorem bGrow_dropFace (s : Record) (fi : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c s (s.dropFace fi) :=
  bGrow_of_same ⟨[], by simp [Record.dropFace]⟩ rfl rfl

/-! ## Critical nodes -/

/-- The disc of a composite of two nodes is a construction (C1) with the discs and legs of the second node. -/
theorem compParts_local (ws : WordProgram) {na nm : NodeParts P} {p : List Letter}
    {lam : Option (Term Letter (Piece P))} {bb : Body Letter (Piece P)}
    (e : (compParts Cat ws na nm).disc = some (.local p lam bb)) : nm.body = some bb := by
  unfold compParts at e
  split at e
  · next l b' _ hb' =>
    by_cases h0 : 0 < l.atoms
    · rw [if_pos h0] at e
      simp only [discParts, Option.some.injEq, Disc.local.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      exact hb'
    · rw [if_neg h0] at e; cases e
  · cases e

/-- The disc of a regrouping is the disc of the first node or that of the composite. -/
theorem regroupParts_local (ws : WordProgram) {na nb : NodeParts P} {T : Option (List Item)} {p : List Letter}
    {lam : Option (Term Letter (Piece P))} {bb : Body Letter (Piece P)}
    (e : (regroupParts Cat ws na nb T).disc = some (.local p lam bb)) :
    na.disc = some (.local p lam bb) ∨ nb.body = some bb := by
  unfold regroupParts at e
  rcases hd : na.disc with _ | Δ <;> rcases hp : nb.port with _ | t <;> rcases T with _ | T' <;>
    (try simp only [hd, hp] at e)
  all_goals first | exact Or.inr (compParts_local ws e) | skip
  by_cases h0 : t.atoms = 0 ∧ GapsOK Cat ws Δ T'
  · rw [if_pos h0] at e
    simp only [discParts, Option.some.injEq] at e
    exact Or.inl (by rw [e])
  · rw [if_neg h0] at e; exact Or.inr (compParts_local ws e)

/-- **A composite of two maps is checked** when the map applied first puts a fine construction into the composite. -/
theorem bodyOK_mcomp {R : Record} {j a b : ℕ} (he : R.exprs[j]? = some (.mcomp a b))
    (hlt : ∀ i, i < j → Record.BodyOK Cat leg K Dc Bc Lc R i)
    (hb : ∀ bb, (env_at Cat leg K R j b).body = some bb → Body.Fine Dc Bc Lc bb) :
    Record.BodyOK Cat leg K Dc Bc Lc R j := by
  have hj : j < R.exprs.length := lt_of_getElem?_some he
  have hE := envAt_disc_local (Cat := Cat) (leg := leg) (K := K) hlt
  intro p lam bb hΔ
  rw [partsAt_eq Cat leg K R j hj, getElem_of_getElem?_some he] at hΔ
  simp only [nodeParts] at hΔ
  rcases regroupParts_local R.program hΔ with h | h
  · exact hE a p lam bb h
  · exact hb bb h

/-- **A map applied to a node is checked** when the map puts a fine construction into the composite. -/
theorem bodyOK_apply {R : Record} {j m a : ℕ} (he : R.exprs[j]? = some (.apply m a))
    (hb : ∀ bb, (env_at Cat leg K R j m).body = some bb → Body.Fine Dc Bc Lc bb) :
    Record.BodyOK Cat leg K Dc Bc Lc R j := by
  have hj : j < R.exprs.length := lt_of_getElem?_some he
  intro p lam bb hΔ
  rw [partsAt_eq Cat leg K R j hj, getElem_of_getElem?_some he] at hΔ
  simp only [nodeParts] at hΔ
  exact hb bb (compParts_local R.program hΔ)

/-- **The construction of a tensor product of two maps**: the discs and legs of the first, then of the second. -/
theorem body_mtensor {R : Record} {k a b : ℕ} (he : R.exprs[k]? = some (.mtensor a b)) {bb : Body Letter (Piece P)}
    (h : (Record.partsAt Cat leg K R k).body = some bb) :
    ∃ ba bb', (env_at Cat leg K R k a).body = some ba ∧ (env_at Cat leg K R k b).body = some bb' ∧
      bb = ba.append bb' := by
  have hk : k < R.exprs.length := lt_of_getElem?_some he
  rw [partsAt_eq Cat leg K R k hk, getElem_of_getElem?_some he] at h
  simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨ba, hba, bb', hbb, rfl⟩ := h
  exact ⟨ba, bb', hba, hbb, rfl⟩

/-- The construction of an earlier node that has the shape of a map of a stored form. -/
theorem envAt_size {R : Record} {k a : ℕ} (hm : Record.MapShape Cat c R a) {b : Body Letter (Piece P)}
    (h : (env_at Cat leg K R k a).body = some b) : Body.Size 1 1 c b := by
  by_cases ha : a < k
  · rw [env_at, if_pos ha] at h; exact hm.size b h
  · rw [env_at, if_neg ha] at h; cases h

/-- **The composite of a map with the tensor product of the maps of two stored forms is checked.** -/
theorem bodyOK_mcomp_mtensor (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) {R : Record}
    {j a k f₁ f₂ : ℕ} (he : R.exprs[j]? = some (.mcomp a k)) (hk : R.exprs[k]? = some (.mtensor f₁ f₂))
    (h₁ : Record.MapShape Cat c R f₁) (h₂ : Record.MapShape Cat c R f₂)
    (hlt : ∀ i, i < j → Record.BodyOK Cat leg K Dc Bc Lc R i) : Record.BodyOK Cat leg K Dc Bc Lc R j := by
  refine bodyOK_mcomp he hlt fun bb e => ?_
  by_cases hkj : k < j
  · rw [env_at, if_pos hkj] at e
    obtain ⟨ba, bb', e1, e2, rfl⟩ := body_mtensor hk e
    have s := (envAt_size h₁ e1).append (envAt_size h₂ e2)
    exact s.fine.mono (by omega) (by omega) (by omega)
  · rw [env_at, if_neg hkj] at e; cases e

/-! ## The rotation of a content, cups and closings -/

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotSideNode_not_bcritical (s : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    ¬ ENode.BCritical (rotSideNode ops s Q p o) := by
  cases o <;> simp [rotSideNode, ENode.BCritical]

theorem rotateNodes_not_bcritical (r : Record) (f : BVForm) (p k : ℕ) :
    ∀ e ∈ rotateNodes ops r f p k, ¬ ENode.BCritical e := by
  intro e he
  simp only [rotateNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact rotSideNode_not_bcritical ops _ _ _ _
  · exact rotSideNode_not_bcritical ops _ _ _ _
  all_goals simp [ENode.BCritical]

theorem cupChain_not_bcritical (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) :
    ∀ e ∈ cupChain ws ps a i n, ¬ ENode.BCritical e := by
  intro e he
  rw [cupChain_eq] at he
  simp only [List.mem_map] at he
  obtain ⟨j, -, rfl⟩ := he
  simp [ENode.BCritical]

/-- **The rotation of the content of a face grows the record.** -/
theorem bGrow_rotFace (s : Record) (fi p k : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c s (s.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact Record.BGrow.refl s
  next fm hfo =>
  set s' := (((s.pushExprs (rotateNodes ops s fm p k)).setContent fi (s.exprs.length + 4)).setForm fm.node
      (rotateForm ops s fm p)) with hs'
  have hn : s'.exprs = s.exprs ++ rotateNodes ops s fm p k := by
    simp [s', Record.setForm, Record.setContent, Record.pushExprs_exprs]
  have hx : s.Extends s' := ⟨⟨[], by simp [s', Record.setForm, Record.setContent, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
  refine ⟨hx, formShape_of_forms hx fun g hg => ?_, fun Rf hR _ => bCritOK_of_none hn hR
    (rotateNodes_not_bcritical ops s fm p k)⟩
  simp only [s', Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
  obtain ⟨h, hh, rfl⟩ := hg
  split_ifs
  · have a2 := at_new hn (extends_refl s') (i := 2) (by simp [rotateNodes])
    have a3 := at_new hn (extends_refl s') (i := 3) (by simp [rotateNodes])
    simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3
    exact Or.inr (show Record.MapShape Cat c s' (s.exprs.length + 3) from .scalar a3 (by omega) (.one a2 trivial))
  · exact Or.inl hh

theorem bGrow_rotItemFace (s : Record) (fi : ℕ) (it : Item) :
    Record.BGrow Cat leg K Dc Bc Lc c s (s.rotItemFace ops fi it) := by
  unfold Record.rotItemFace
  split
  · exact bGrow_rotFace ops s fi _ _
  · exact (bGrow_pushWord s _).trans (bGrow_rotFace ops _ fi _ _)
  · exact (bGrow_pushWord s _).trans (bGrow_rotFace ops _ fi _ _)

theorem bGrow_rotItems (fi : ℕ) :
    ∀ (its : List Item) (s : Record), Record.BGrow Cat leg K Dc Bc Lc c s (Record.rotItems ops fi its s)
  | [], s => Record.BGrow.refl s
  | it :: its, s => (bGrow_rotItemFace ops s fi it).trans (bGrow_rotItems fi its _)

end Rot

/-- **A cup placed in the content of a face grows the record.** -/
theorem bGrow_cupFace (s : Record) (P' fi pos : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c s (s.cupFace P' fi pos) := by
  unfold Record.cupFace
  split
  · exact Record.BGrow.refl s
  next fm hfo =>
  set s' := (((s.pushExprs [.placeCup P' fm.map pos, .placeCup P' fm.node pos]).setContent fi
      (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩) with hs'
  have hn : s'.exprs = s.exprs ++ [.placeCup P' fm.map pos, .placeCup P' fm.node pos] := by
    simp [s', Record.setForm, Record.setContent, Record.pushExprs_exprs]
  have hx : s.Extends s' := ⟨⟨[], by simp [s', Record.setForm, Record.setContent, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
  refine ⟨hx, formShape_of_forms hx fun g hg => ?_, fun Rf hR _ => bCritOK_of_none hn hR (fun e he => ?_)⟩
  · simp only [s', Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    split_ifs
    · have a0 := at_new hn (extends_refl s') (i := 0) (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at a0
      exact Or.inr (.one a0 trivial)
    · exact Or.inl hh
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.BCritical]

theorem bGrow_cupsAt (P' fi : ℕ) :
    ∀ (ps : List ℕ) (s : Record), Record.BGrow Cat leg K Dc Bc Lc c s (Record.cupsAt P' fi ps s)
  | [], s => Record.BGrow.refl s
  | pos :: ps, s => (bGrow_cupFace s P' fi pos).trans (bGrow_cupsAt P' fi ps _)

/-- **A closing of the content of a face with its stored form grows the record.** -/
theorem bGrow_closeFace (r₀ : Record) (fi pos p₀ : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r₀
    (match r₀.formOfNode (r₀.contentOf fi) with
      | some fm =>
        ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (r₀.exprs.length + 1)).setForm
          fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
      | none => r₀) := by
  split
  · next fm hfo =>
    set s' := (((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
        (r₀.exprs.length + 1)).setForm fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩) with hs'
    have hn : s'.exprs = r₀.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := by
      simp [s', Record.setForm, Record.setContent, Record.pushExprs_exprs]
    have hx : r₀.Extends s' :=
      ⟨⟨[], by simp [s', Record.setForm, Record.setContent, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
    refine ⟨hx, formShape_of_forms hx fun g hg => ?_, fun Rf hR _ => bCritOK_of_none hn hR (fun e he => ?_)⟩
    · simp only [s', Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
      obtain ⟨h, hh, rfl⟩ := hg
      split_ifs
      · have a0 := at_new hn (extends_refl s') (i := 0) (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at a0
        exact Or.inr (.one a0 trivial)
      · exact Or.inl hh
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> simp [ENode.BCritical]
  · exact Record.BGrow.refl r₀

end SymPlGH.Paper.Section14Composite
