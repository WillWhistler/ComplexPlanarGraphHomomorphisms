module

public import SymPlGH.Paper.Section14RecordMoveM2FacesNaming
public import SymPlGH.Paper.Section14RecordStepInterface
public import SymPlGH.Decision.Even.Open.StateM2

/-!
# The old legs of the moved interval (Lemma 14.8)

The items of a hanging tree of a record in contour order read, letter by letter, the legs of the tree of the diagram it
stands for, when its readout leaves fit their strings (`RTree.readingLegs_ritems_fit`). So the old legs of the
interval of the contraction, read from the record (`Record.m2OldLegs`), are the legs of the interval of the state
(`m2OldLegs_eq_intervalLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem readingLegs_cat (ws : WordProgram) (nm : Naming) (a b : List RItem) :
    readingLegs ws nm (a ++ b) = readingLegs ws nm a ++ readingLegs ws nm b := by
  simp [readingLegs]

theorem names_cat (nm : Naming) (key side a b c : ℕ) :
    names nm key side a b ++ names nm key side (a + b) c = names nm key side a (b + c) := by
  simp only [names, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp [Nat.add_assoc]

/-- **The legs of the tree of a readout leaf** are the names of its letters, when its absorbed strings fit. -/
theorem readoutC_legs_of_fits (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), Fits Xs len →
      (readoutC nm key k Xs start len).legs = names nm key readSide start len
  | [], start, len, _ => by simp [readoutC, CTree.legs]
  | X :: Xs, start, len, h => by
    obtain ⟨h₁, h₂⟩ := h
    simp only [readoutC, CTree.legs, readoutC_legs_of_fits nm key k Xs _ _ h₂]
    rw [← List.append_assoc, names_cat,
      show start + (len - X.length) = start + (X.length + (len - 2 * X.length)) by omega, names_cat]
    congr 1
    omega

mutual
/-- **The items of the contour of a tree read its legs.** -/
theorem RTree.readingLegs_ritems_fit (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, t.ReadoutsFit ws → readingLegs ws nm t.ritems = (t.toCTree ws nm).legs
  | .equality cs, h => by
    simp only [RTree.ritems, RTree.toCTree, CTree.legs]
    exact RForest.readingLegs_ritems_fit ws nm cs h
  | .crossing key p inv c, h => by
    simp only [RTree.ritems, RTree.toCTree, CTree.legs]
    rw [show (⟨key, some false, p⟩ : RItem) :: (c.ritems ++ [⟨key, some true, p⟩]) =
      [⟨key, some false, p⟩] ++ c.ritems ++ [⟨key, some true, p⟩] by simp,
      readingLegs_cat, readingLegs_cat, RTree.readingLegs_ritems_fit ws nm c h]
    simp [readingLegs, RItem.legs, RItem.sideCode, nearSide, farSide, length_crossWord]
  | .readout key k p d, h => by
    simp only [RTree.ritems, RTree.toCTree]
    rw [readoutC_legs_of_fits nm key k _ 0 _ h]
    simp [readingLegs, RItem.legs, RItem.sideCode]
  | .corner _, _ => by simp [RTree.ritems, RTree.toCTree, CTree.legs, readingLegs]

/-- The items of the contour of a forest read its legs. -/
theorem RForest.readingLegs_ritems_fit (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, RTree.ReadoutsFit.RForest.ReadoutsFit ws cs →
      readingLegs ws nm cs.ritems = (cs.toCForest ws nm).legs
  | .nil, _ => by simp [RForest.ritems, RForest.toCForest, CForest.legs, readingLegs]
  | .cons t rest, h => by
    simp only [RForest.ritems, RForest.toCForest, CForest.legs]
    rw [readingLegs_cat, RTree.readingLegs_ritems_fit ws nm t h.1,
      RForest.readingLegs_ritems_fit ws nm rest h.2]
end

/-- **The legs of the items of an interval** of fitting hanging trees are the legs of their trees of the diagram. -/
theorem readingLegs_intervalItems (ws : WordProgram) (nm : Naming) (fs : List (Bool × RTree))
    (hfit : ∀ f ∈ fs, f.2.ReadoutsFit ws) :
    readingLegs ws nm (intervalItems fs) = fs.flatMap fun f => (f.2.toCTree ws nm).legs := by
  induction fs with
  | nil => simp [intervalItems, readingLegs]
  | cons f fs ih =>
    simp only [intervalItems, List.flatMap_cons] at ih ⊢
    rw [readingLegs_cat, RTree.readingLegs_ritems_fit ws nm f.2 (hfit f List.mem_cons_self),
      ih fun g hg => hfit g (List.mem_cons_of_mem _ hg)]

/-- **A fringe matching a stretch has its legs.** -/
theorem fringeLegs_of_matches {Kt : OpenKit} (ws : WordProgram) (nm : Naming) {fr : List (Bool × CTree)}
    {sr : List (Bool × RTree)} (h : List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) fr sr) :
    fr.flatMap (fun f => f.2.legs) = sr.flatMap fun g => (g.2.toCTree ws nm).legs := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.flatMap_cons, ih, hab.2.1.legs]

theorem mem_of_lookup {β : Type} : ∀ {l : List (ℕ × β)} {i : ℕ} {b : β}, l.lookup i = some b → (i, b) ∈ l
  | [], _, _, h => by simp at h
  | (j, c) :: l, i, b, h => by
    by_cases hij : i = j
    · subst hij
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have : (i == j) = false := by simpa using hij
      rw [List.lookup_cons, this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The old legs of the moved interval are the legs of the interval of the state**: the fringes of the two
edges of `z` match the stretches of the record, and the tree of `z` has the legs of the record's tree of `z`. -/
theorem m2OldLegs_eq_intervalLegs {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {st : OState Dt}
    (e : Dt ≃ Fin r.graph.count)
    (hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0)
    (hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0)
    (hfr : ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes x) ((r.stretches.lookup (e x).val).getD []))
    (hfit : ∀ t ∈ r.rtrees, t.ReadoutsFit r.program) (d : ℕ) {dS : Dt} (hz : (e dS).val = r.m2z d)
    (tz : CTree) (htz : tz.legs = ((r.treeAt (r.m2z d)).2.toCTree r.program nm).legs)
    (hfitz : (r.treeAt (r.m2z d)).2.ReadoutsFit r.program) :
    r.m2OldLegs nm d =
      intervalLegs (st.fringes (st.S.right dS) ++ [(st.C.shore dS, tz)] ++ st.fringes (st.S.left dS)) := by
  have hst : ∀ x, ∀ f ∈ r.stretchOf (e x).val, f.2.ReadoutsFit r.program := by
    intro x f hf
    apply hfit
    unfold Record.stretchOf at hf
    cases hl : r.stretches.lookup (e x).val with
    | none => rw [hl] at hf; simp at hf
    | some l =>
      rw [hl, Option.getD_some] at hf
      have hm := mem_of_lookup hl
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hm, List.mem_map_of_mem hf⟩)
  have eR : r.graph.R (r.m2z d) = (e (st.S.right dS)).val := by rw [hR, hz]; rfl
  have eL : r.graph.L (r.m2z d) = (e (st.S.left dS)).val := by rw [hL, hz]; rfl
  unfold Record.m2OldLegs Record.m2Interval
  rw [eR, eL, readingLegs_intervalItems]
  · by_cases hdead : (r.treeAt (r.m2z d)).2.isEmptyEquality = true
    · have htr : (r.treeAt (r.m2z d)).2 = .equality .nil := by
        revert hdead
        cases (r.treeAt (r.m2z d)).2 with
        | equality cs => cases cs <;> simp [RTree.isEmptyEquality]
        | _ => simp [RTree.isEmptyEquality]
      have htz' : tz.legs = [] := by rw [htz, htr]; rfl
      simp only [hdead, ite_true, intervalLegs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, htz']
      rw [fringeLegs_of_matches r.program nm (hfr (st.S.right dS)),
        fringeLegs_of_matches r.program nm (hfr (st.S.left dS))]
      rfl
    · simp only [hdead, Bool.false_eq_true, ite_false, intervalLegs, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [fringeLegs_of_matches r.program nm (hfr (st.S.right dS)),
        fringeLegs_of_matches r.program nm (hfr (st.S.left dS)), htz]
      rfl
  · intro f hf
    simp only [List.mem_append] at hf
    rcases hf with (hf | hf) | hf
    · exact hst _ f hf
    · split_ifs at hf
      · simp at hf
      · simp only [List.mem_singleton] at hf; subst hf; exact hfitz
    · exact hst _ f hf

end SymPlGH.Paper.Section14Record
