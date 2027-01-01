module

public import SymPlGH.Even.Direct.RegionStepJoins

/-!
# The labels through a renaming of physical ribbons

Lemmas 14.9, 14.23 and 14.34. Some writer steps rename ribbons of the
whole drawing: a plane slide exchanges the fresh host ribbon with the host ribbon of the corner it passes. When the
renaming moves only ribbons that carry no old letter and that only coupon nodes read, and the step has no events, every
old letter of the new drawing is a letter of the drawing with its label, every passage of the drawing between old
letters is one of the new drawing, and the node starts are those of the state (`renameStep_labels`): the items of the
per-writer template for a step outside region form. Only the moved names that are ribbons or ports of the drawing
matter (`renameStep_labels_of_read`): the exchange of the names of two corners may move a name no ribbon carries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A renaming of physical ribbons keeps the labels** (Section 14): a step without events renaming the ribbons
of the drawing by a bijection that moves, among the ribbons and the ports of the drawing, only ribbons without old
letters, read only by coupon nodes. The labelled old letters of the new drawing are letters of the drawing with their
labels, the passages of the drawing between old letters are passages of the new drawing, and the node starts are those
of the state. -/
theorem renameStep_labels_of_read (s s' : MacroState) (σ : ℕ ≃ ℕ) (hd : s'.1 = s.1.rename σ)
    (hs : s'.strands = s.strands) (hw : s'.wiring = s.wiring)
    (moved : ∀ e, σ e ≠ e → (e ∈ s.1.ribbonNames ∨ ∃ v ∈ s.1.2.2, ∃ q ∈ v.2, q.1 = e) →
      (∀ a ∈ macroWord s.1 e, a.1 ∉ T.oldLetters) ∧ ∀ v ∈ s.1.2.2, ∀ q ∈ v.2, q.1 = e → ∃ l, v.1 = .inl l) :
    OriginsInDrawing T s s' [] ∧ OriginJoins T listOne tsrc s s' [] ∧ NewNodeStarts T listOne tsrc s s' := by
  have inj : Function.Injective σ := σ.injective
  -- the words of the new drawing
  have word' : ∀ e, macroWord s'.1 e = macroWord s.1 (σ.symm e) := fun e => by
    rw [hd, ← macroWord_rename inj s.1 (σ.symm e), Equiv.apply_symm_apply]
  -- an old letter of the new drawing lies on a ribbon the renaming fixes
  have fixedOld : ∀ x, OldPlace T s' x → (σ.symm x.1 ∈ s.1.ribbonNames ∨
      ∃ v ∈ s.1.2.2, ∃ q ∈ v.2, q.1 = σ.symm x.1) → σ.symm x.1 = x.1 := by
    intro x ⟨a, ha, hold⟩ hread
    by_contra hne
    have hmv : σ (σ.symm x.1) ≠ σ.symm x.1 := by rw [Equiv.apply_symm_apply]; exact fun h => hne h.symm
    rw [word'] at ha
    exact (moved _ hmv hread).1 a (List.mem_of_getElem? ha) hold
  have fixWord : ∀ e, σ.symm e = e → macroWord s'.1 e = macroWord s.1 e := fun e he => by rw [word', he]
  have oldIff : ∀ x, σ.symm x.1 = x.1 → (OldPlace T s' x ↔ OldPlace T s x) := fun x hx => by
    unfold OldPlace
    rw [fixWord x.1 hx]
  have label : ∀ x, positionLabel s' x = positionLabel s x := fun x => by
    unfold positionLabel
    rw [hs, hw]
  have positions : ∀ x ∈ drawingPositions s'.1, σ.symm x.1 = x.1 → x ∈ drawingPositions s.1 := by
    intro x hx hfix
    obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hjr, rfl⟩ := List.mem_map.mp hj
    have hfe : σ.symm e = e := hfix
    have hmem : e ∈ (s.1.2.1.map Prod.fst).map σ := by
      have := he
      rw [hd] at this
      simpa [Macro.rename, Macro.ribbonNames, List.map_map, Function.comp_def] using this
    obtain ⟨e₀, he₀, he₀e⟩ := List.mem_map.mp hmem
    have e₀e : e₀ = e := by rw [← hfe, ← he₀e, Equiv.symm_apply_apply]
    rw [e₀e] at he₀
    exact mem_drawingPositions he₀ (by rw [← fixWord e hfe]; exact List.mem_range.mp hjr)
  -- a node with a moved port is a physical coupon node; the other nodes are kept
  have prog : s'.1.1 = s.1.1 := by rw [hd]; rfl
  have keepNode : ∀ v : MacroVertex, (∀ q ∈ v.2, σ q.1 = q.1) → renameNode σ v = v := fun v hq => by
    obtain ⟨v₁, ports⟩ := v
    show (v₁, ports.map fun p => (σ p.1, p.2)) = (v₁, ports)
    congr 1
    conv_rhs => rw [← List.map_id ports]
    exact List.map_congr_left fun q hq' => by rw [hq q hq']; rfl
  have inS' : ∀ v ∈ s.1.2.2, renameNode σ v ∈ s'.1.2.2 := fun v hv => by
    rw [hd]
    exact List.mem_map_of_mem hv
  -- an old letter of the drawing lies on a ribbon the renaming fixes
  have oldFixed : ∀ x, OldPlace T s x → (∃ v ∈ s.1.2.2, ∃ q ∈ v.2, q.1 = x.1) → σ.symm x.1 = x.1 := by
    intro x ⟨a, ha, hold⟩ hread
    by_contra hne
    have hmv : σ x.1 ≠ x.1 := fun h => hne (by rw [Equiv.symm_apply_eq]; exact h.symm)
    exact (moved x.1 hmv (Or.inr hread)).1 a (List.mem_of_getElem? ha) hold
  have oldFix : ∀ x, OldPlace T s x → (∃ v ∈ s.1.2.2, ∃ q ∈ v.2, q.1 = x.1) → σ x.1 = x.1 := fun x hx hread => by
    have := oldFixed x hx hread
    rw [Equiv.symm_apply_eq] at this
    exact this.symm
  -- the letters a node passes lie on its ports
  have portOf : ∀ v ∈ s.1.2.2, ∀ a b, PassesAt T listOne tsrc s v a b →
      (∃ v ∈ s.1.2.2, ∃ q ∈ v.2, q.1 = a.1) ∧ ∃ v ∈ s.1.2.2, ∃ q ∈ v.2, q.1 = b.1 := by
    intro v hv a b hp
    rcases hp with ⟨recipe, -, j, j', ha, hb, -⟩ | ⟨yIn, yOut, k, hvk, rfl, rfl, -⟩
    · obtain ⟨q, hq, haq⟩ := List.mem_flatMap.mp (List.mem_of_getElem? ha)
      obtain ⟨q', hq', hbq⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hb)
      exact ⟨⟨v, hv, q, hq, (mem_portPlaces haq).1.symm⟩, v, hv, q', hq', (mem_portPlaces hbq).1.symm⟩
    · rcases hvk with ⟨sh, legIn, legOut, rfl⟩ | ⟨g, rfl, rfl, rfl⟩
      · exact ⟨⟨_, hv, (yIn, false), by simp [stripNode], rfl⟩, _, hv, (yOut, true), by simp [stripNode], rfl⟩
      · exact ⟨⟨_, hv, (g.yIn, false), by simp [hostPassNode], rfl⟩, _, hv, (g.yOut, true), by simp [hostPassNode],
          rfl⟩
  -- a start of a renamed node lies on a renamed port of the node
  have startRead : ∀ v ∈ s.1.2.2, ∀ x ∈ nodeStartsAt T listOne tsrc s' (renameNode σ v),
      ∃ v ∈ s.1.2.2, ∃ q ∈ v.2, q.1 = σ.symm x.1 := by
    intro v hv x hx
    obtain ⟨q', hq', hxq⟩ := mem_nodeStartsAt T listOne tsrc hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    refine ⟨v, hv, q, hq, ?_⟩
    rw [(mem_portPlaces hxq).1, Equiv.symm_apply_apply]
  have passes : ∀ v ∈ s.1.2.2, ∀ a b, OldPlace T s a → OldPlace T s b → PassesAt T listOne tsrc s v a b →
      ∃ v' ∈ s'.1.2.2, PassesAt T listOne tsrc s' v' a b := by
    intro v hv a b oa ob hp
    rcases hp with ⟨recipe, hrec, j, j', ha, hb, hc⟩ | ⟨yIn, yOut, k, hvk, rfl, rfl, hk⟩
    · -- an owner has no moved port
      have fix : ∀ q ∈ v.2, σ q.1 = q.1 := fun q hq => by
        by_contra hmv
        obtain ⟨l, hl⟩ := (moved q.1 hmv (Or.inr ⟨v, hv, q, hq, rfl⟩)).2 v hv q hq rfl
        rw [hrec] at hl
        cases hl
      refine ⟨v, (keepNode v fix) ▸ inS' v hv, ?_⟩
      have hw' : ∀ q ∈ v.2, macroWord s'.1 q.1 = macroWord s.1 q.1 := fun q hq =>
        fixWord q.1 (by rw [Equiv.symm_apply_eq]; exact (fix q hq).symm)
      exact (passesAt_congr T listOne tsrc hw' (fun _ _ w _ => by rw [prog]) a b).mpr
        (Or.inl ⟨recipe, hrec, j, j', ha, hb, hc⟩)
    · -- a strip or a host passage keeps its two `Y` ribbons, which carry the old letters joined
      have rd := portOf v hv (yIn, k) (yOut, k) (Or.inr ⟨yIn, yOut, k, hvk, rfl, rfl, hk⟩)
      have e₁ : σ yIn = yIn := oldFix (yIn, k) oa rd.1
      have e₂ : σ yOut = yOut := oldFix (yOut, k) ob rd.2
      have hk' : k < (macroWord s'.1 yIn).length := by
        rw [fixWord yIn (by rw [Equiv.symm_apply_eq]; exact e₁.symm)]
        exact hk
      refine ⟨renameNode σ v, inS' v hv, Or.inr ⟨yIn, yOut, k, ?_, rfl, rfl, hk'⟩⟩
      rcases hvk with ⟨sh, legIn, legOut, rfl⟩ | ⟨g, hgi, hgo, rfl⟩
      · exact Or.inl ⟨sh, σ legIn, σ legOut, by simp [renameNode, stripNode, e₁, e₂]⟩
      · subst hgi
        subst hgo
        refine Or.inr ⟨⟨σ g.hostIn, σ g.segIn, σ g.segOut, σ g.hostOut, g.yIn, g.yOut⟩, rfl, rfl, ?_⟩
        simp [renameNode, hostPassNode, e₁, e₂]
  -- the origin of a letter without events is the letter itself
  have origin : ∀ x z, MoveOrigin [] x z → z = x := by
    intro x z hz
    rcases hz with ⟨-, rfl⟩ | ⟨ht, -⟩
    · rfl
    · exfalso
      cases ht with
      | single h =>
          obtain ⟨ev, hev, -⟩ := h
          exact absurd hev List.not_mem_nil
      | tail _ h =>
          obtain ⟨ev, hev, -⟩ := h
          exact absurd hev List.not_mem_nil
  -- an old start of a node of the new drawing is a start of the node it renames
  have startKept : ∀ v ∈ s.1.2.2, ∀ x ∈ nodeStartsAt T listOne tsrc s' (renameNode σ v), OldPlace T s' x →
      x ∈ nodeStartsAt T listOne tsrc s v := by
    intro v hv x hx old
    have hfx := fixedOld x old (Or.inr (startRead v hv x hx))
    have labels : ∀ q, portLabels s' q = portLabels s q := fun q => portLabels_congr hs hw q
    obtain ⟨v₁, ports⟩ := v
    cases v₁ with
    | inr recipe =>
        have fix : ∀ q ∈ ports, σ q.1 = q.1 := fun q hq => by
          by_contra hmv
          obtain ⟨l, hl⟩ := (moved q.1 hmv (Or.inr ⟨_, hv, q, hq, rfl⟩)).2 _ hv q hq rfl
          cases hl
        rw [keepNode _ fix] at hx
        rwa [nodeStartsAt_congr T listOne tsrc (fun q hq => fixWord q.1 (by
          rw [Equiv.symm_apply_eq]; exact (fix q hq).symm)) (fun q _ => labels q)
          (fun _ _ w _ => by rw [prog])] at hx
    | inl l =>
        simp only [nodeStartsAt, renameNode] at hx ⊢
        split_ifs at hx ⊢ with hl
        · exact absurd hx List.not_mem_nil
        · obtain ⟨q', hq', hxq⟩ := List.mem_flatMap.mp hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
          obtain ⟨⟨z₁, z₂⟩, hz, hzx⟩ := List.mem_filterMap.mp hxq
          split_ifs at hzx with hdir
          obtain rfl := Option.some.inj hzx
          have hz₁ : z₁ ∈ portPlaces s' (σ q.1, q.2) := (List.of_mem_zip hz).1
          have e₁ : z₁.1 = σ q.1 := (mem_portPlaces hz₁).1
          have qfix : σ q.1 = q.1 := by
            have h₁ : σ.symm (σ q.1) = σ q.1 := by rw [← e₁]; exact hfx
            rw [Equiv.symm_apply_apply] at h₁
            exact h₁.symm
          have hq'' : (σ q.1, q.2) = q := by rw [qfix]
          rw [hq''] at hz
          rw [portPlaces_congr (fixWord q.1 (by rw [Equiv.symm_apply_eq]; exact qfix.symm)), labels q] at hz
          have hdir' : z₂.2.2 = true := hdir
          exact List.mem_flatMap.mpr ⟨q, hq, List.mem_filterMap.mpr ⟨(z₁, z₂), hz, by simp [hdir']⟩⟩
  have mapPasses : ∀ a b, Relation.EqvGen (Passes T listOne tsrc s) a b →
      Relation.EqvGen (Passes T listOne tsrc s') a b := by
    intro a b hab
    induction hab with
    | rel a b hab =>
        obtain ⟨oa, ob, v, hv, hp⟩ := hab
        obtain ⟨v', hv', hp'⟩ := passes v hv a b oa ob hp
        have rd := portOf v hv a b hp
        exact Relation.EqvGen.rel _ _ ⟨(oldIff a (oldFixed a oa rd.1)).mpr oa, (oldIff b (oldFixed b ob rd.2)).mpr ob,
          v', hv', hp'⟩
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  refine ⟨fun x hx old _ => ?_, fun x _ y _ _ _ zx zy ox oy hz => ?_, ⟨some, ?_, ?_, ?_⟩⟩
  · -- the labelled old letters are letters of the drawing with their labels
    have hrib : σ.symm x.1 ∈ s.1.ribbonNames := by
      obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hj
      have hmem : e ∈ (s.1.2.1.map Prod.fst).map σ := by
        have := he
        rw [hd] at this
        simpa [Macro.rename, Macro.ribbonNames, List.map_map, Function.comp_def] using this
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hmem
      rw [Equiv.symm_apply_apply]
      exact he₀
    have hfx := fixedOld x old (Or.inl hrib)
    exact ⟨x, Or.inl ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩, positions x hx hfx, (oldIff x hfx).mp old,
      label x⟩
  · -- the passages of the drawing are passages of the new drawing
    rw [origin x zx ox, origin y zy oy] at hz
    exact mapPasses x y hz
  · -- every old start of the new state is the same start of the state, with its label
    intro x hx y hy
    obtain rfl := Option.some.inj hy
    obtain ⟨hxs, old⟩ := List.mem_filter.mp hx
    have old' : OldPlace T s' x := by simpa using old
    rw [nodeStartPlaces_eq, hd] at hxs
    obtain ⟨v', hv', hxv⟩ := List.mem_flatMap.mp hxs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    have hxv' : x ∈ nodeStartsAt T listOne tsrc s' (renameNode σ v) := hxv
    refine ⟨List.mem_filter.mpr ⟨?_, by
      simpa using (oldIff x (fixedOld x old' (Or.inr (startRead v hv x hxv')))).mp old'⟩, label x⟩
    rw [nodeStartPlaces_eq]
    exact List.mem_flatMap.mpr ⟨v, hv, startKept v hv x hxv' old'⟩
  · intro x _ x' _ y hy hy'
    exact (Option.some.inj hy).trans (Option.some.inj hy').symm
  · intro x _ h
    cases h

/-- **A renaming of physical ribbons keeps the labels** (Section 14): a step without events renaming the ribbons
of the drawing by a bijection that moves only ribbons without old letters, read only by coupon nodes. The labelled old
letters of the new drawing are letters of the drawing with their labels, the passages of the drawing between old
letters are passages of the new drawing, and the node starts are those of the state. -/
theorem renameStep_labels (s s' : MacroState) (σ : ℕ ≃ ℕ) (hd : s'.1 = s.1.rename σ)
    (hs : s'.strands = s.strands) (hw : s'.wiring = s.wiring)
    (moved : ∀ e, σ e ≠ e → (∀ a ∈ macroWord s.1 e, a.1 ∉ T.oldLetters) ∧
      ∀ v ∈ s.1.2.2, ∀ q ∈ v.2, q.1 = e → ∃ l, v.1 = .inl l) :
    OriginsInDrawing T s s' [] ∧ OriginJoins T listOne tsrc s s' [] ∧ NewNodeStarts T listOne tsrc s s' :=
  T.renameStep_labels_of_read listOne tsrc s s' σ hd hs hw fun e he _ => moved e he

end ReplayTable

end SymPlGH.Record.Direct
