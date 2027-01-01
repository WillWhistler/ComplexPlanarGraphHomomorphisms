module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesClose
public import SymPlGH.Paper.Section14RecordMoveCleanLegless

/-!
# The faces after the removal of ghosts, in strip pairs (Lemma 14.9(a), proof of Lemma 14.23)

The removal of a ghost (`OState.dropGhost`) caps the region map that reads it at its legs. Here a ghost is seen through
its strips: each strip carries the pair `(a, b)` of the names on its two sides (`CTree.stripPairs`), the legs of a ghost
are the sides of its strip pairs in some order (`CTree.legs_perm_pairSides`), and its cups are the product of the cups
of its strip pairs (`CTree.cupInd_eq_pairCups`). Every strip pair of a tree after a removal is a strip pair of a tree
before it (`OState.HasStrip`, `hasStrip_dropGhost`).

`FaceForm st st' L R R'` says that the face `L` with the map `R` in `st` becomes the face `L` with the map `R'` in
`st'` by summing over the sides of some strip pairs of `st`, read in `L` and not summed in `st'`, against their cups:
the reading of `L` loses those sides, and at every labelling `R'` reads the sum of the product of their cups and `R`.
It is reflexive and transitive (`FaceForm.refl`, `FaceForm.trans`), and a ghost read in one block or not at all gives
it (`faceForm_ghost`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14Record (sideCup sideCup_congr)

/-! ### Strip pairs -/

mutual
/-- **The strip pairs of a tree**: the names `(a, b)` on the two sides of each strip, in contour order. -/
def CTree.stripPairs : CTree → List (List ℕ × List ℕ)
  | .copy cs => cs.stripPairs
  | .strip _ a b c => (a, b) :: c.stripPairs
  | .decoder _ _ => []
  | .leaf _ => []

/-- The strip pairs of a forest. -/
def CForest.stripPairs : CForest → List (List ℕ × List ℕ)
  | .nil => []
  | .cons t rest => t.stripPairs ++ rest.stripPairs
end

/-- The sides of a list of strip pairs. -/
def pairSides (ps : List (List ℕ × List ℕ)) : List ℕ := ps.flatMap fun p => p.1 ++ p.2

/-- The product of the cups of a list of strip pairs. -/
def pairCups (ps : List (List ℕ × List ℕ)) (ℓ : ℕ → ℕ) : ℂ := (ps.map fun p => sideCup p.1 p.2 ℓ).prod

@[simp] theorem pairSides_nil : pairSides [] = [] := rfl

@[simp] theorem pairCups_nil (ℓ : ℕ → ℕ) : pairCups [] ℓ = 1 := rfl

theorem pairSides_append (ps qs : List (List ℕ × List ℕ)) : pairSides (ps ++ qs) = pairSides ps ++ pairSides qs := by
  simp [pairSides]

theorem pairCups_append (ps qs : List (List ℕ × List ℕ)) (ℓ : ℕ → ℕ) :
    pairCups (ps ++ qs) ℓ = pairCups ps ℓ * pairCups qs ℓ := by
  simp [pairCups]

theorem pairCups_congr : ∀ (ps : List (List ℕ × List ℕ)) {ℓ₁ ℓ₂ : ℕ → ℕ}, (∀ n ∈ pairSides ps, ℓ₁ n = ℓ₂ n) →
    pairCups ps ℓ₁ = pairCups ps ℓ₂
  | [], _, _, _ => rfl
  | p :: ps, ℓ₁, ℓ₂, h => by
    have h₁ : sideCup p.1 p.2 ℓ₁ = sideCup p.1 p.2 ℓ₂ :=
      sideCup_congr fun n hn => h n (by simp only [pairSides, List.flatMap_cons]; exact List.mem_append_left _ hn)
    have h₂ := pairCups_congr ps (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) fun n hn => h n (by
      simp only [pairSides, List.flatMap_cons]; exact List.mem_append_right _ hn)
    simp only [pairCups, List.map_cons, List.prod_cons] at h₂ ⊢
    rw [h₁, h₂]

variable {K : StrandKit} {letters : List ℕ}

/-- **The legs of a ghost are the sides of its strip pairs**, in another order. -/
theorem CTree.legs_perm_pairSides : ∀ {g : CTree}, g.isGhost = true →
    (g.ghostFirst ++ g.ghostSecond).Perm (pairSides g.stripPairs)
  | .copy .nil, _ => by simp [CTree.ghostFirst, CTree.ghostSecond, CTree.stripPairs, CForest.stripPairs]
  | .strip W a b c, h => by
    have ih := CTree.legs_perm_pairSides (g := c) h
    simp only [CTree.ghostFirst, CTree.ghostSecond, CTree.stripPairs, pairSides, List.flatMap_cons]
    have e : a ++ c.ghostFirst ++ (c.ghostSecond ++ b) = a ++ ((c.ghostFirst ++ c.ghostSecond) ++ b) := by simp
    rw [e, List.append_assoc a b]
    exact (List.perm_append_comm.trans (ih.append_left b)).append_left a

theorem CTree.legs_perm_pairSides' {g : CTree} (h : g.isGhost = true) : g.legs.Perm (pairSides g.stripPairs) := by
  rw [CTree.legs_ghost h]; exact CTree.legs_perm_pairSides h

/-- **The cups of a ghost are the product of the cups of its strip pairs.** -/
theorem CTree.cupInd_eq_pairCups (ℓ : ℕ → ℕ) : ∀ {g : CTree}, g.isGhost = true → g.WF K letters →
    g.cupInd ℓ = pairCups g.stripPairs ℓ
  | .copy .nil, _, _ => by simp [CTree.cupInd, CTree.ghostFirst, CTree.ghostSecond, CTree.stripPairs,
      CForest.stripPairs]
  | .strip W a b c, h, hwf => by
    have ih := CTree.cupInd_eq_pairCups ℓ (g := c) h hwf.2.2.2
    have hl := CTree.ghost_length (g := c) h hwf.2.2.2
    have key : (c.ghostSecond.map ℓ ++ b.map ℓ = (c.ghostFirst.map ℓ).reverse ++ (a.map ℓ).reverse) ↔
        (c.ghostSecond.map ℓ = (c.ghostFirst.map ℓ).reverse ∧ b.map ℓ = (a.map ℓ).reverse) :=
      ⟨fun h' => List.append_inj h' (by simp [hl]), fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
    unfold CTree.cupInd at ih ⊢
    simp only [CTree.stripPairs, pairCups, List.map_cons, List.prod_cons] at ih ⊢
    rw [← ih]
    simp only [CTree.ghostFirst, CTree.ghostSecond, List.map_append, List.reverse_append, key, sideCup]
    by_cases hb : b.map ℓ = (a.map ℓ).reverse <;> by_cases hc : c.ghostSecond.map ℓ = (c.ghostFirst.map ℓ).reverse <;>
      simp [hb, hc]

/-! ### Strip pairs kept by the removals -/

mutual
theorem CTree.stripPairs_dropGhost {p : List ℕ × List ℕ} : ∀ {t : CTree}, p ∈ t.dropGhost.stripPairs →
    p ∈ t.stripPairs
  | .copy cs, h => CForest.stripPairs_dropGhost (cs := cs) h
  | .strip W a b c, h => by
    simp only [CTree.dropGhost, CTree.stripPairs, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (CTree.stripPairs_dropGhost h)
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.stripPairs_dropGhost {p : List ℕ × List ℕ} : ∀ {cs : CForest}, p ∈ cs.dropGhost.stripPairs →
    p ∈ cs.stripPairs
  | .nil, h => h
  | .cons t rest, h => by
    simp only [CForest.dropGhost] at h
    simp only [CForest.stripPairs, List.mem_append]
    split_ifs at h
    · exact Or.inr h
    · simp only [CForest.stripPairs, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (CTree.stripPairs_dropGhost h)
      · exact Or.inr h
    · simp only [CForest.stripPairs, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (CForest.stripPairs_dropGhost h)
end

mutual
theorem CTree.stripPairs_theGhost {p : List ℕ × List ℕ} : ∀ {t : CTree}, p ∈ t.theGhost.stripPairs →
    p ∈ t.stripPairs
  | .copy cs, h => CForest.stripPairs_theGhost (cs := cs) h
  | .strip W a b c, h => by
    simp only [CTree.theGhost] at h
    simp only [CTree.stripPairs, List.mem_cons]
    exact Or.inr (CTree.stripPairs_theGhost h)
  | .decoder _ _, h => by simp [CTree.theGhost, CTree.stripPairs, CForest.stripPairs] at h
  | .leaf _, h => by simp [CTree.theGhost, CTree.stripPairs, CForest.stripPairs] at h

theorem CForest.stripPairs_theGhost {p : List ℕ × List ℕ} : ∀ {cs : CForest}, p ∈ cs.theGhost.stripPairs →
    p ∈ cs.stripPairs
  | .nil, h => by simp [CForest.theGhost, CTree.stripPairs, CForest.stripPairs] at h
  | .cons t rest, h => by
    simp only [CForest.theGhost] at h
    simp only [CForest.stripPairs, List.mem_append]
    split_ifs at h
    · exact Or.inl h
    · exact Or.inl (CTree.stripPairs_theGhost h)
    · exact Or.inr (CForest.stripPairs_theGhost h)
end

theorem CTree.stripPairs_wrapGhost (t : CTree) : t.wrapGhost.stripPairs = t.stripPairs := by
  rcases t.wrapGhost_cases with h | h <;> rw [h]
  simp [CTree.stripPairs, CForest.stripPairs]

theorem stripPairs_fringeGhost {p : List ℕ × List ℕ} : ∀ {fs : List (Bool × CTree)},
    p ∈ (fringeGhost fs).stripPairs → ∃ f ∈ fs, p ∈ f.2.stripPairs
  | [], h => by simp [fringeGhost, CTree.stripPairs, CForest.stripPairs] at h
  | f :: fs, h => by
    simp only [fringeGhost] at h
    split_ifs at h
    · exact ⟨f, List.mem_cons_self, h⟩
    · exact ⟨f, List.mem_cons_self, CTree.stripPairs_theGhost h⟩
    · obtain ⟨f', hf', hp⟩ := stripPairs_fringeGhost h
      exact ⟨f', List.mem_cons_of_mem _ hf', hp⟩

theorem stripPairs_fringeDrop {p : List ℕ × List ℕ} {fs : List (Bool × CTree)} {f' : Bool × CTree}
    (hf : f' ∈ fringeDrop fs) (hp : p ∈ f'.2.stripPairs) : ∃ f ∈ fs, p ∈ f.2.stripPairs := by
  obtain ⟨f, hf, e | e⟩ := mem_fringeDrop hf
  · rw [e] at hp; exact ⟨f, hf, hp⟩
  · rw [e] at hp; exact ⟨f, hf, CTree.stripPairs_dropGhost hp⟩

variable {D : Type} [Fintype D] [DecidableEq D]

theorem stripPairs_ghostVerts {p : List ℕ × List ℕ} : ∀ {vs : List (VRec D)} {v' : VRec D}, v' ∈ ghostVerts vs →
    p ∈ v'.tree.stripPairs → ∃ v ∈ vs, p ∈ v.tree.stripPairs
  | [], _, h, _ => by simp [ghostVerts] at h
  | v :: vs, v', h, hp => by
    simp only [ghostVerts] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨v, List.mem_cons_self, CTree.stripPairs_dropGhost hp⟩
      · exact ⟨v', List.mem_cons_of_mem _ h, hp⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨v', List.mem_cons_self, hp⟩
      · obtain ⟨u, hu, hpu⟩ := stripPairs_ghostVerts h hp
        exact ⟨u, List.mem_cons_of_mem _ hu, hpu⟩

theorem stripPairs_ghostOf {p : List ℕ × List ℕ} : ∀ {vs : List (VRec D)}, p ∈ (ghostOf vs).stripPairs →
    ∃ v ∈ vs, p ∈ v.tree.stripPairs
  | [], h => by simp [ghostOf, CTree.stripPairs, CForest.stripPairs] at h
  | v :: vs, h => by
    simp only [ghostOf] at h
    split_ifs at h
    · exact ⟨v, List.mem_cons_self, CTree.stripPairs_theGhost h⟩
    · obtain ⟨u, hu, hpu⟩ := stripPairs_ghostOf h
      exact ⟨u, List.mem_cons_of_mem _ hu, hpu⟩

namespace OState

/-- **A strip pair of the state**: of a strip of a vertex tree or of a fringe tree. -/
def HasStrip (st : OState D) (p : List ℕ × List ℕ) : Prop :=
  (∃ v ∈ st.verts, p ∈ v.tree.stripPairs) ∨ ∃ e ∈ st.blacks.flatten, ∃ f ∈ st.fringes e, p ∈ f.2.stripPairs

end OState

theorem hasStrip_dropGhost₁ (Kt : OpenKit) {st : OState D} {p : List ℕ × List ℕ}
    (h : (st.dropGhost₁ Kt).HasStrip p) : st.HasStrip p := by
  rcases h with ⟨v, hv, hp⟩ | h
  · exact Or.inl (stripPairs_ghostVerts hv hp)
  · exact Or.inr h

theorem hasStrip_dropFringe₁ (Kt : OpenKit) {st : OState D} {e : D} {p : List ℕ × List ℕ}
    (h : (st.dropFringe₁ Kt e).HasStrip p) : st.HasStrip p := by
  rcases h with h | ⟨e', he', f, hf, hp⟩
  · exact Or.inl h
  · refine Or.inr ?_
    change f ∈ Function.update st.fringes e (fringeDrop (st.fringes e)) e' at hf
    by_cases he : e' = e
    · subst he
      rw [Function.update_self] at hf
      obtain ⟨f₀, hf₀, hp₀⟩ := stripPairs_fringeDrop hf hp
      exact ⟨e', he', f₀, hf₀, hp₀⟩
    · rw [Function.update_of_ne he] at hf
      exact ⟨e', he', f, hf, hp⟩

/-- **The strip pairs after a removal of a ghost are strip pairs before it.** -/
theorem hasStrip_dropGhost (Kt : OpenKit) {st : OState D} {p : List ℕ × List ℕ}
    (h : (st.dropGhost Kt).HasStrip p) : st.HasStrip p := by
  unfold OState.dropGhost at h
  split at h
  · exact hasStrip_dropGhost₁ Kt h
  · cases hge : st.ghostEdge with
    | none => rw [hge] at h; exact h
    | some e => rw [hge] at h; exact hasStrip_dropFringe₁ Kt h

theorem hasStrip_wrapRoot {st : OState D} {p : List ℕ × List ℕ} (h : st.wrapRoot.HasStrip p) : st.HasStrip p := by
  rcases h with ⟨u, hu, hp⟩ | h
  · obtain ⟨v, hv, rfl⟩ := mem_wrapRoot_verts hu
    exact Or.inl ⟨v, hv, by rw [← CTree.stripPairs_wrapGhost]; exact hp⟩
  · exact Or.inr h

/-! ### The form of a face -/

theorem ghostKeep_append (a b : List ℕ) (l : List Item) :
    l.filter (ghostKeep (a ++ b)) = (l.filter (ghostKeep b)).filter (ghostKeep a) := by
  rw [List.filter_filter]
  congr 1
  funext x
  cases x with
  | inl n => simp [ghostKeep]
  | inr _ => rfl

theorem ghostKeep_congr {a b : List ℕ} (h : ∀ n, n ∈ a ↔ n ∈ b) : ghostKeep a = ghostKeep b := by
  funext x
  cases x with
  | inl n => simp [ghostKeep, h n]
  | inr _ => rfl

theorem mem_itemLegs_filter_ghostKeep {gl : List ℕ} {l : List Item} {n : ℕ}
    (h : n ∈ itemLegs (l.filter (ghostKeep gl))) : n ∈ itemLegs l ∧ n ∉ gl := by
  rw [itemLegs_filter_ghostKeep, List.mem_filter] at h
  simpa using h

/-- **The form of a face across a cleaning**: the face `L` with the map `R` in `st` becomes the face `L` with the map
`R'` in `st'` by summing over the sides of strip pairs of `st`, read in `L` and not summed in `st'`, against their
cups. -/
def FaceForm (Kt : OpenKit) (st st' : OState D) (L : List D) (R R' : List ℕ → ℂ) : Prop :=
  ∃ ps : List (List ℕ × List ℕ), (∀ p ∈ ps, st.HasStrip p) ∧ (pairSides ps).Nodup ∧
    (∀ n ∈ pairSides ps, n ∈ itemLegs (st.deco.reading L) ∧ n ∉ st'.legs) ∧
    st'.deco.reading L = (st.deco.reading L).filter (ghostKeep (pairSides ps)) ∧
    ∀ ℓ : ℕ → ℕ, R' ((itemLegs (st'.deco.reading L)).map ℓ) =
      sumVars (st.frame.ldim Kt) (pairSides ps)
        (fun ℓ' => pairCups ps ℓ' * R ((itemLegs (st.deco.reading L)).map ℓ')) ℓ

/-- A face form with the same reading and legs and an equal map. -/
theorem FaceForm.of_eq {Kt : OpenKit} {st st' : OState D} {L : List D} {R R' : List ℕ → ℂ}
    (hrd : st'.deco.reading L = st.deco.reading L) (hR : ∀ ℓ : ℕ → ℕ,
      R' ((itemLegs (st.deco.reading L)).map ℓ) = R ((itemLegs (st.deco.reading L)).map ℓ)) :
    FaceForm Kt st st' L R R' := by
  refine ⟨[], fun _ h => absurd h List.not_mem_nil, List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
    by rw [hrd, pairSides_nil, filter_ghostKeep_nil], fun ℓ => ?_⟩
  rw [hrd, hR ℓ]
  simp [sumVars]

theorem FaceForm.refl (Kt : OpenKit) (st : OState D) (L : List D) (R : List ℕ → ℂ) : FaceForm Kt st st L R R :=
  FaceForm.of_eq rfl fun _ => rfl

/-- **Face forms compose**, when the strip pairs, the summed legs and the letters of the middle state are those of the
first. -/
theorem FaceForm.trans {Kt : OpenKit} {s₀ s₁ s₂ : OState D} {L : List D} {R₀ R₁ R₂ : List ℕ → ℂ}
    (h₁ : FaceForm Kt s₀ s₁ L R₀ R₁) (h₂ : FaceForm Kt s₁ s₂ L R₁ R₂)
    (hstrip : ∀ p, s₁.HasStrip p → s₀.HasStrip p) (hlegs : ∀ n ∈ s₂.legs, n ∈ s₁.legs)
    (hltr : s₁.ltr = s₀.ltr) : FaceForm Kt s₀ s₂ L R₀ R₂ := by
  obtain ⟨ps₁, hs₁, hnd₁, hm₁, hrd₁, hv₁⟩ := h₁
  obtain ⟨ps₂, hs₂, hnd₂, hm₂, hrd₂, hv₂⟩ := h₂
  have hdis : ∀ n ∈ pairSides ps₂, n ∉ pairSides ps₁ := fun n hn => by
    have := (hm₂ n hn).1
    rw [hrd₁] at this
    exact (mem_itemLegs_filter_ghostKeep this).2
  have hdim : s₁.frame.ldim Kt = s₀.frame.ldim Kt := by
    funext n; show Kt.dim (s₁.ltr n).1 = Kt.dim (s₀.ltr n).1; rw [hltr]
  refine ⟨ps₂ ++ ps₁, fun p hp => ?_, ?_, fun n hn => ?_, ?_, fun ℓ => ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact hstrip p (hs₂ p hp)
    · exact hs₁ p hp
  · rw [pairSides_append]
    exact List.nodup_append.mpr ⟨hnd₂, hnd₁, fun a ha b hb hab => hdis a ha (hab ▸ hb)⟩
  · rw [pairSides_append] at hn
    rcases List.mem_append.mp hn with hn | hn
    · have h := (hm₂ n hn).1
      rw [hrd₁] at h
      exact ⟨(mem_itemLegs_filter_ghostKeep h).1, (hm₂ n hn).2⟩
    · exact ⟨(hm₁ n hn).1, fun h => (hm₁ n hn).2 (hlegs n h)⟩
  · rw [hrd₂, hrd₁, pairSides_append, ghostKeep_append]
  · rw [hv₂ ℓ, hdim, pairSides_append, sumVars_append]
    refine sumVars_congr_on _ _ _ _ _ fun ℓ' _ => ?_
    rw [hv₁ ℓ', ← sumVars_mul_left]
    refine sumVars_congr_on _ _ _ _ _ fun ℓ'' hv => ?_
    rw [pairCups_append, pairCups_congr ps₂ (ℓ₁ := ℓ'') (ℓ₂ := ℓ') fun n hn => hv.2 n (hdis n hn)]
    ring

/-- **One ghost, read in one block or not at all**, gives a face form: the reading loses its legs, and the map reads
the map before capped at them. -/
theorem faceForm_ghost {Kt : OpenKit} {st st' : OState D} {L : List D} {R R' : List ℕ → ℂ} {g : CTree}
    (hgg : g.isGhost = true) (hwf : g.WF K letters) (hnd : g.legs.Nodup)
    (h₁ : g.ghostFirst.map st.ltr = g.ghostWord) (h₂ : g.ghostSecond.map st.ltr = WordNode.dualWord g.ghostWord)
    (hstrip : ∀ p ∈ g.stripPairs, st.HasStrip p) (hlegs : ∀ n ∈ g.legs, n ∉ st'.legs)
    (hrd : st'.deco.reading L = (st.deco.reading L).filter (ghostKeep g.legs))
    (hR : ∀ ℓ : ℕ → ℕ, R' ((itemLegs (st'.deco.reading L)).map ℓ) =
      ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading L)) R
        ((itemLegs ((st.deco.reading L).filter (ghostKeep g.legs))).map ℓ))
    (hcase : (∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs) ∨ ∃ A B P Q : List Item,
      st.deco.reading L = A ++ (P ++ g.items ++ Q) ++ B ∧
        ∀ n ∈ itemLegs A ++ itemLegs B ++ (itemLegs P ++ itemLegs Q), n ∉ g.legs) :
    FaceForm Kt st st' L R R' := by
  have free : ∀ (_ : ∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs), FaceForm Kt st st' L R R' := fun hfree => by
    have hrd' : st'.deco.reading L = st.deco.reading L := by rw [hrd, filter_ghostKeep_of_free hfree]
    refine FaceForm.of_eq hrd' fun ℓ => ?_
    have := hR ℓ
    rw [hrd'] at this
    rw [this, face_keepF Kt.dim g.ghostWord hfree R (ℓ' := ℓ) fun _ _ => rfl]
  by_cases hne : g.legs = []
  · exact free fun n _ => by simp [hne]
  rcases hcase with hfree | ⟨A, B, P, Q, hrdL, hfr⟩
  · exact free hfree
  have hperm := CTree.legs_perm_pairSides' hgg
  have hmem : ∀ n, n ∈ pairSides g.stripPairs ↔ n ∈ g.legs := fun n => hperm.mem_iff.symm
  have hin : ∀ n ∈ g.legs, n ∈ itemLegs (st.deco.reading L) := fun n hn => by
    rw [hrdL]
    have hit : itemLegs g.items = g.legs := by rw [CTree.items_ghost hgg, itemLegs_map_inl, CTree.legs_ghost hgg]
    simp only [itemLegs_append, List.mem_append, hit]
    exact Or.inl (Or.inr (Or.inl (Or.inr hn)))
  refine ⟨g.stripPairs, hstrip, hperm.nodup_iff.mp hnd, fun n hn => ⟨hin n ((hmem n).mp hn),
    hlegs n ((hmem n).mp hn)⟩, by rw [hrd, ghostKeep_congr hmem], fun ℓ => ?_⟩
  rw [hR ℓ, ← face_capF Kt.dim st.ltr hgg hnd h₁ h₂ hne hrdL hfr R ℓ]
  show sumVars (fun n => Kt.dim (st.ltr n).1) _ _ ℓ = sumVars (fun n => Kt.dim (st.ltr n).1) _ _ ℓ
  rw [sumVars_perm _ hperm hnd]
  refine sumVars_congr_on _ _ _ _ _ fun ℓ' _ => ?_
  rw [CTree.cupInd_eq_pairCups ℓ' hgg hwf]

end SymPlGH.Decision.Even.Open
