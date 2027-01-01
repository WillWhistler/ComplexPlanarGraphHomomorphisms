module

public import SymPlGH.Paper.Section14RecordMoveShadedTreesClean
public import SymPlGH.Paper.Section14RecordMoveShadedNaming
public import SymPlGH.Paper.Section14RecordMoveWLPMatch
public import SymPlGH.Paper.Section14RecordMoveM2Bridge

/-!
# The grafts of the shaded bigon against the state (Lemma 14.9, proof of Lemma 14.23)

The grafts `xgTree`, `ygTree` of the state are built from the hanging trees of the state; those of the record from the
hanging trees of the record, which have the structure of the cleaned trees of the state. With the hanging trees of
the state replaced by their cleaned trees (`cleanFr`), the grafts of the record have the structure of the grafts of
the state (`merged_xgTree`, `merged_xgCopy`, `merged_ygTree`), and replacing them does not change the cleaned grafts
(`clean_xgTree`, `clean_ygTree`). A tree of the record with a tree in place of a corner leaf is the tree of the
diagram with the tree of the diagram in place of the leaf (`RTree.toCTree_sbSubstCorner`), and the structure survives a
tree in place of a leaf on both sides (`CTree.Merged.substAtS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## A tree in place of a corner leaf -/

mutual
/-- **The tree of the diagram of a tree with a tree in place of a corner leaf.** -/
theorem RTree.toCTree_sbSubstCorner (ws : WordProgram) (nm : Naming) (k : ℕ) (s : RTree) :
    ∀ t : RTree, (RTree.sbSubstCorner k s t).toCTree ws nm = (t.toCTree ws nm).substAt k (s.toCTree ws nm)
  | .equality cs => by
      simp only [RTree.sbSubstCorner, RTree.toCTree, CTree.substAt]
      rw [RForest.toCForest_sbSubstCorner ws nm k s cs]
  | .crossing key p inv c => by
      simp only [RTree.sbSubstCorner, RTree.toCTree, CTree.substAt]
      rw [RTree.toCTree_sbSubstCorner ws nm k s c]
  | .readout key k' p dd => by
      simp only [RTree.sbSubstCorner]
      refine (CTree.substAt_of_not_mem k _ _ ?_).symm
      rw [RTree.leaves_toCTree]
      simp [RTree.cornerNames]
  | .corner c => by
      simp only [RTree.sbSubstCorner, RTree.toCTree, CTree.substAt]
      split <;> rfl

theorem RForest.toCForest_sbSubstCorner (ws : WordProgram) (nm : Naming) (k : ℕ) (s : RTree) :
    ∀ cs : RForest, (RForest.sbSubstCorner k s cs).toCForest ws nm = (cs.toCForest ws nm).substAt k (s.toCTree ws nm)
  | .nil => rfl
  | .cons t rest => by
      simp only [RForest.sbSubstCorner, RForest.toCForest, CForest.substAt]
      rw [RTree.toCTree_sbSubstCorner ws nm k s t, RForest.toCForest_sbSubstCorner ws nm k s rest]
end

/-! ## Substitution and structure -/

theorem stackOn_substAtS (k : ℕ) (S : CTree) : ∀ (ps : StripStack) (C : CTree),
    (stackOn ps C).substAt k S = stackOn ps (C.substAt k S)
  | [], _ => rfl
  | (W, a, b) :: ps, C => by
      simp only [stackOn, CTree.substAt]
      rw [stackOn_substAtS k S ps C]

theorem forestApp_substAtS (k : ℕ) (S : CTree) : ∀ (xs ys : CForest),
    (forestApp xs ys).substAt k S = forestApp (xs.substAt k S) (ys.substAt k S)
  | .nil, _ => rfl
  | .cons t rest, ys => by
      simp only [forestApp, CForest.substAt]
      rw [forestApp_substAtS k S rest ys]

theorem CForest.substAt_ne_nilS (k : ℕ) (S : CTree) : ∀ {cs : CForest}, cs ≠ .nil → cs.substAt k S ≠ .nil
  | .nil, h => absurd rfl h
  | .cons _ _, _ => by simp [CForest.substAt]

mutual
/-- **The structure of a state tree survives a tree in place of a leaf** on both sides. -/
theorem CTree.Merged.substAtS (k : ℕ) {s S : CTree} (hs : CTree.Merged s S) :
    ∀ {t T : CTree}, CTree.Merged t T → CTree.Merged (t.substAt k s) (T.substAt k S)
  | _, _, .leaf j => by
      simp only [CTree.substAt]
      split
      · exact hs
      · exact .leaf j
  | _, _, .decoder d a => by
      simp only [CTree.substAt]
      exact .decoder d a
  | _, _, .strip ps c C hne hok h => by
      simp only [CTree.substAt]
      rw [stackOn_substAtS]
      exact .strip ps _ _ hne hok (CTree.Merged.substAtS k hs h)
  | _, _, .copy cs CS h => by
      simp only [CTree.substAt]
      exact .copy _ _ (CForest.MergedF.substAtS k hs h)

theorem CForest.MergedF.substAtS (k : ℕ) {s S : CTree} (hs : CTree.Merged s S) :
    ∀ {cs CS : CForest}, CForest.MergedF cs CS → CForest.MergedF (cs.substAt k s) (CS.substAt k S)
  | _, _, .nil => .nil
  | _, _, .cons t T ts TS h hr => by
      simp only [CForest.substAt]
      exact .cons _ _ _ _ (CTree.Merged.substAtS k hs h) (CForest.MergedF.substAtS k hs hr)
  | _, _, .splice cs inner rest hne h => by
      simp only [CForest.substAt, CTree.substAt]
      refine .splice _ _ _ (CForest.substAt_ne_nilS k S hne) ?_
      rw [← forestApp_substAtS]
      exact CForest.MergedF.substAtS k hs h
end

/-! ## Single strips and lists of children -/

/-- One strip on a pair of trees with the same structure. -/
theorem CTree.Merged.strip₁ (W : Word) (a b : List ℕ) {c C : CTree} (ha : a.length = W.length)
    (hb : b.length = W.length) (h : CTree.Merged c C) : CTree.Merged (.strip W a b c) (.strip W a b C) := by
  have := CTree.Merged.strip [(W, a, b)] c C (List.cons_ne_nil _ _)
    (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨ha, hb⟩) h
  simpa [stackWord, stackA, stackB, stackOn] using this

theorem CForest.mergedF_ofList : ∀ {L L' : List CTree}, List.Forall₂ CTree.Merged L L' →
    CForest.MergedF (CForest.ofList L) (CForest.ofList L')
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => .cons _ _ _ _ h (CForest.mergedF_ofList hr)

/-- The children cleaned alike, the equality tensors clean alike. -/
theorem CTree.clean_copy_ofList_map {L L' : List CTree} (h : L.map CTree.clean = L'.map CTree.clean) :
    (CTree.copy (CForest.ofList L)).clean = (CTree.copy (CForest.ofList L')).clean := by
  refine CTree.clean_copy_ofList ?_
  simp only [cleanList, h]

/-! ## The hanging trees cleaned -/

/-- **The hanging trees with their cleaned trees.** -/
def cleanFr (Fs : List (Bool × CTree)) : List (Bool × CTree) := Fs.map fun f => (f.1, f.2.clean)

theorem CTree.Agrees.legs_eq {Kt : OpenKit} {s : Bool} {T t : CTree} (h : CTree.Agrees Kt s T t) :
    T.legs = t.legs := by
  rw [CTree.legs_eq_items, CTree.legs_eq_items, h.1]

/-- The hanging trees of the state against those of the record, as `Denotes` gives them. -/
def FrMatch (Kt : OpenKit) (ws : WordProgram) (nm : Naming) (Fs : List (Bool × CTree)) (fs : List (Bool × RTree)) :
    Prop :=
  List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
    CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) Fs fs

theorem FrMatch.append {Kt : OpenKit} {ws : WordProgram} {nm : Naming} {Fs Fs' : List (Bool × CTree)}
    {fs fs' : List (Bool × RTree)} (h : FrMatch Kt ws nm Fs fs) (h' : FrMatch Kt ws nm Fs' fs') :
    FrMatch Kt ws nm (Fs ++ Fs') (fs ++ fs') :=
  List.rel_append h h'

theorem FrMatch.lefts {Kt : OpenKit} {ws : WordProgram} {nm : Naming} (ρ : ℕ → ℕ) :
    ∀ {Fs : List (Bool × CTree)} {fs : List (Bool × RTree)}, FrMatch Kt ws nm Fs fs →
    List.Forall₂ CTree.Merged (((stretchC ws nm fs).filter fun f => !f.1).map fun f => f.2.mapLegs ρ)
      (((cleanFr Fs).filter fun f => !f.1).map fun f => f.2.mapLegs ρ)
  | [], [], .nil => .nil
  | F :: Fs, g :: fs, .cons h hr => by
    have ih := FrMatch.lefts ρ hr
    simp only [stretchC, cleanFr, List.map_cons, List.filter_cons] at ih ⊢
    rw [h.1]
    cases g.1
    · simp only [Bool.not_false, ite_true, List.map_cons]
      exact .cons (CTree.Merged.mapLegs ρ h.2.2) ih
    · simpa using ih

/-! ## The graft at `P_x` -/

theorem lFringes_cleanFr (Fs : List (Bool × CTree)) : lFringes (cleanFr Fs) = cleanFr (lFringes Fs) := by
  simp [lFringes, cleanFr, List.filter_map, Function.comp_def]

/-- **The COPY of the trees of the left side of the record has the structure of that of the cleaned state trees.** -/
theorem merged_xgCopy {Kt : OpenKit} {ws : WordProgram} {nm : Naming} {Fs : List (Bool × CTree)}
    {fs : List (Bool × RTree)} (h : FrMatch Kt ws nm Fs fs) (ρ : ℕ → ℕ) :
    CTree.Merged (xgCopy (stretchC ws nm fs) ρ) (xgCopy (cleanFr Fs) ρ) :=
  .copy _ _ (CForest.mergedF_ofList (FrMatch.lefts ρ h))

/-- **The graft at `P_x` of the record has the structure of the graft of the cleaned state trees.** -/
theorem merged_xgTree {Kt : OpenKit} {ws : WordProgram} {nm : Naming} {Fs : List (Bool × CTree)}
    {fs : List (Bool × RTree)} (h : FrMatch Kt ws nm Fs fs) (WI : Word) (zI zpx : List ℕ) (ρ : ℕ → ℕ)
    (hI : zI.length = WI.length) (hp : zpx.length = WI.length) :
    CTree.Merged (xgTree WI zI zpx (stretchC ws nm fs) ρ) (xgTree WI zI zpx (cleanFr Fs) ρ) :=
  CTree.Merged.strip₁ _ _ _ (by rw [hI, dualWord_length]) (by rw [List.length_reverse, hp, dualWord_length])
    (merged_xgCopy h ρ)

theorem clean_xgCopy (Fs : List (Bool × CTree)) (ρ : ℕ → ℕ) :
    (xgCopy Fs ρ).clean = (xgCopy (cleanFr Fs) ρ).clean := by
  unfold xgCopy
  refine CTree.clean_copy_ofList_map ?_
  rw [lFringes_cleanFr]
  simp only [cleanFr, List.map_map, Function.comp_def, CTree.clean_mapLegs, CTree.clean_clean]

/-- **The cleaned graft at `P_x` does not see the cleaning of the hanging trees.** -/
theorem clean_xgTree (WI : Word) (zI zpx : List ℕ) (Fs : List (Bool × CTree)) (ρ : ℕ → ℕ) :
    (xgTree WI zI zpx Fs ρ).clean = (xgTree WI zI zpx (cleanFr Fs) ρ).clean :=
  CTree.clean_strip_congr _ _ _ (clean_xgCopy Fs ρ)

theorem lLegs_cleanFr (Fs : List (Bool × CTree)) : lLegs (cleanFr Fs) = lLegs Fs := by
  simp [lLegs, intervalLegs, cleanFr, lFringes, List.filter_map, Function.comp_def, List.flatMap_map,
    CTree.legs_clean]

/-! ## The graft at `Q_y` -/

/-- **The cleaned graft at `Q_y` does not see the cleaning of the hanging trees.** -/
theorem clean_ygTree (Kt : OpenKit) : ∀ (Fs : List (Bool × CTree)) (zs zLs : List ℕ),
    (ygTree Kt Fs zs zLs).clean = (ygTree Kt (cleanFr Fs) zs zLs).clean
  | [], _, _ => rfl
  | f :: Fs, zs, zLs => by
    simp only [cleanFr, List.map_cons]
    have ih := clean_ygTree Kt Fs
    simp only [cleanFr] at ih
    by_cases hf : f.1 = true
    · simp only [ygTree, hf, ite_true, CTree.legs_clean]
      refine CTree.clean_copy_ofList_map (L := [_, _]) (L' := [_, _]) ?_
      simp only [List.map_cons, List.map_nil, CTree.clean_mapLegs, CTree.clean_clean, ih]
    · simp only [ygTree, hf, Bool.false_eq_true, ite_false, CTree.legs_clean, CTree.word_clean]
      exact CTree.clean_strip_congr _ _ _ (ih _ _)

/-- **The graft at `Q_y` of the record trees has the structure of the graft of the cleaned state trees**, when the
hanging trees have one leg for each letter and the new legs suffice. -/
theorem merged_ygTree {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ {Fs : List (Bool × CTree)} {fs : List (Bool × RTree)}, FrMatch Kt ws nm Fs fs →
    (∀ f ∈ Fs, f.2.legs.length = (f.2.word (Kt.strand f.1)).length) →
    ∀ (zs zLs : List ℕ), (intervalLegs Fs).length ≤ zs.length → (lLegs Fs).length ≤ zLs.length →
    CTree.Merged (ygTree Kt (stretchC ws nm fs) zs zLs) (ygTree Kt (cleanFr Fs) zs zLs)
  | [], [], .nil, _, _, _, _, _ => .copy _ _ .nil
  | F :: Fs, g :: fs, .cons h hr, hw, zs, zLs, hzs, hzL => by
    have hl : (g.2.toCTree ws nm).legs = F.2.legs := h.2.1.legs_eq.symm
    have hF := hw F List.mem_cons_self
    have hw' : ∀ f ∈ Fs, f.2.legs.length = (f.2.word (Kt.strand f.1)).length :=
      fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [intervalLegs, List.flatMap_cons, List.length_append] at hzs
    rw [show stretchC ws nm (g :: fs) = (g.1, g.2.toCTree ws nm) :: stretchC ws nm fs from rfl,
      show cleanFr (F :: Fs) = (F.1, F.2.clean) :: cleanFr Fs from rfl]
    have e1 : F.1 = g.1 := h.1
    cases hg : g.1
    · rw [hg] at e1
      rw [lLegs_cons_false _ _ e1, List.length_append] at hzL
      simp only [ygTree, e1, Bool.false_eq_true, ite_false, CTree.legs_clean, CTree.word_clean, hl]
      have hword : (g.2.toCTree ws nm).word (Kt.strand false) = F.2.word (Kt.strand false) := by
        have := h.2.1.2.1; rw [e1] at this; exact this.symm
      rw [hword]
      rw [e1] at hF
      refine CTree.Merged.strip₁ _ _ _ ?_ ?_ (merged_ygTree hr hw' _ _ ?_ ?_)
      · rw [dualWord_length, List.length_take, ← hF]; omega
      · rw [List.length_reverse, dualWord_length, List.length_take, ← hF]; omega
      · simp only [List.length_drop, intervalLegs]; omega
      · simp only [List.length_drop]; omega
    · rw [hg] at e1
      rw [lLegs_cons_true _ _ e1] at hzL
      simp only [ygTree, e1, ite_true, CTree.legs_clean, hl]
      refine .copy _ _ (.cons _ _ _ _ (CTree.Merged.mapLegs _ h.2.2) (.cons _ _ _ _
        (merged_ygTree hr hw' _ _ ?_ hzL) .nil))
      simp only [List.length_drop, intervalLegs]; omega

end SymPlGH.Paper.Section14Record
