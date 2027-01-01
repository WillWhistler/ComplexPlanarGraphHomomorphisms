module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafFields
public import SymPlGH.Paper.Section14RecordMoveShadedFormsCount

/-!
# The size of the record after the shaded doubled leaf (proof of Lemma 14.23)

Every step of the operation of the shaded doubled leaf appends a bounded number of program and expression nodes
(`Record.Grows`): a rotation by an item at most one program node and five expressions, a close of an item against its dual at most one program node and two expressions, the box one program
node and four expressions, a cup at most one program node and two expressions, the juxtaposition at most six program
nodes and five expressions, a close two expressions, a closed stub at most one program node and two expressions, the regrouping of a box
at most one program node and four expressions for each entry (`grows_slRegroup`; `grows_slRetire` for a
retirement).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace Record

theorem grows_program (r : Record) (more : WordProgram) :
    r.Grows { r with program := r.program ++ more } more.length 0 :=
  ⟨⟨more, rfl, le_rfl⟩, ⟨[], by simp, le_rfl⟩⟩

theorem grows_slBoxStep (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ)
    (r : Record) : r.Grows (slBoxStep ops scale s t N r).1 1 4 := by
  unfold slBoxStep
  exact ((grows_program r _).trans (grows_pushExprs _ _)).mono (by simp) (by simp)

theorem grows_slBoxOf (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ)
    (r : Record) : r.Grows (slBoxOf ops scale s t N r).1 1 4 := by
  unfold slBoxOf; split
  · exact (grows_pushExprs _ _).mono (by omega) (by simp)
  · exact grows_slBoxStep ops scale s t N r

theorem grows_slNearNode (r : Record) (p : ℕ) (inv : Bool) :
    r.Grows { r with program := (slNearNode r.program p inv).2 } 1 0 := by
  unfold slNearNode
  split
  · exact (Grows.refl r).mono (by omega) le_rfl
  · exact grows_program r [.dual p]

theorem grows_cupAtStep (k p : ℕ) (rf : Record × BVForm) : rf.1.Grows (cupAtStep k p rf).1 0 2 := by
  unfold cupAtStep
  exact (grows_pushExprs _ _).mono le_rfl (by simp [cupNodes])

theorem grows_slCupChain (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    rf.1.Grows (slCupChain ws cs rf).1 cs.length (2 * cs.length)
  | [], rf => (Grows.refl _).mono (by simp) (by simp)
  | c :: cs, rf => by
    simp only [slCupChain]
    have g₁ := grows_slNearNode rf.1 c.2.2.1 c.2.2.2
    have g₂ := grows_cupAtStep c.2.1 (slNearNode rf.1.program c.2.2.1 c.2.2.2).1
      ({ rf.1 with program := (slNearNode rf.1.program c.2.2.1 c.2.2.2).2 }, rf.2)
    have g₃ := grows_slCupChain ws cs (cupAtStep c.2.1 (slNearNode rf.1.program c.2.2.1 c.2.2.2).1
      ({ rf.1 with program := (slNearNode rf.1.program c.2.2.1 c.2.2.2).2 }, rf.2))
    exact ((g₁.trans g₂).trans g₃).mono (by simp; omega) (by simp; omega)

theorem slOptWires_length (R L : Option ℕ) : (slOptWires R L).length ≤ 2 := by
  cases R <;> cases L <;> simp [slOptWires]

theorem grows_slJuxtStep (ops : KitFormOps K Kt letters bank Gen) (f₂ : BVForm) (rf : Record × BVForm) :
    rf.1.Grows (slJuxtStep ops f₂ rf).1 6 5 := by
  unfold slJuxtStep
  have h₁ := slOptWires_length (ops.gatherR rf.2.right rf.2.left f₂.right f₂.left)
    (ops.gatherL rf.2.right rf.2.left f₂.right f₂.left)
  have h₂ := slOptWires_length rf.2.right rf.2.left
  have h₃ := slOptWires_length f₂.right f₂.left
  refine ((grows_program rf.1 _).trans (grows_pushExprs _ _)).mono ?_ (by simp [juxtNodes])
  simp [slWireNodes]
  omega

theorem grows_closeStep (k p : ℕ) (rf : Record × BVForm) : rf.1.Grows (closeStep k p rf).1 0 2 := by
  unfold closeStep
  exact (grows_pushExprs _ _).mono le_rfl (by simp)

theorem grows_slRotItem (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) (rf : Record × BVForm) :
    rf.1.Grows (slRotItem ops x rf).1 1 5 := by
  unfold slRotItem
  exact ((grows_slNearNode rf.1 x.1 x.2).trans (grows_pushExprs _ _)).mono (by omega) (by simp [rotateNodes])

theorem grows_slRotItems (ops : KitFormOps K Kt letters bank Gen) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    rf.1.Grows (slRotItems ops l rf).1 l.length (5 * l.length)
  | [], rf => (Grows.refl _).mono (by simp) (by simp)
  | x :: xs, rf => by
    simp only [slRotItems]
    exact ((grows_slRotItem ops x rf).trans (grows_slRotItems ops xs _)).mono (by simp; omega) (by simp; omega)

theorem grows_slCloseItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    rf.1.Grows (slCloseItems i₀ l rf).1 l.length (2 * l.length)
  | [], rf => (Grows.refl _).mono (by simp) (by simp)
  | x :: xs, rf => by
    simp only [slCloseItems]
    have g₁ := grows_slNearNode rf.1 x.1 x.2
    have g₂ := grows_closeStep (i₀ + slLetters rf.1.program xs) (slNearNode rf.1.program x.1 x.2).1
      ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2)
    have g₃ := grows_slCloseItems i₀ xs (closeStep (i₀ + slLetters rf.1.program xs)
      (slNearNode rf.1.program x.1 x.2).1 ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2))
    exact ((g₁.trans g₂).trans g₃).mono (by simp; omega) (by simp; omega)

theorem grows_slStubCloses : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    rf.1.Grows (slStubCloses cs its rf).1 cs.length (2 * cs.length)
  | [], _, rf => (Grows.refl _).mono (by simp) (by simp)
  | c :: cs, its, rf => by
    simp only [slStubCloses]
    have g₁ := grows_slNearNode rf.1 c.2.1 c.2.2
    have g₂ := grows_closeStep (slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ c.1)).map fun it =>
        ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)) (slNearNode rf.1.program c.2.1 c.2.2).1
      ({ rf.1 with program := (slNearNode rf.1.program c.2.1 c.2.2).2 }, rf.2)
    have g₃ := grows_slStubCloses cs (its.filter fun it => decide (it.key ≠ c.1))
      (closeStep (slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ c.1)).map fun it =>
        ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)) (slNearNode rf.1.program c.2.1 c.2.2).1
        ({ rf.1 with program := (slNearNode rf.1.program c.2.1 c.2.2).2 }, rf.2))
    exact ((g₁.trans g₂).trans g₃).mono (by simp; omega) (by simp; omega)

theorem slStubCups_length (ws : WordProgram) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool)) :
    (slStubCups ws t₀ stubs).length ≤ stubs.length := by
  unfold slStubCups
  simp only [List.length_map, List.length_mergeSort]
  exact List.length_filter_le _ _

mutual
theorem RTree.clearStubs_contour_le_sl : ∀ t : RTree, t.clearStubs.contour.length ≤ t.contour.length
  | .equality cs => by simpa [RTree.clearStubs, RTree.contour] using RForest.clearStubs_contour_le_sl cs
  | .crossing key p inv c => by
    unfold RTree.clearStubs
    split
    · simp [RTree.contour, RForest.contour]
    · have := RTree.clearStubs_contour_le_sl c
      simp [RTree.contour]; omega
  | .readout _ _ _ _ => by simp [RTree.clearStubs]
  | .corner _ => by simp [RTree.clearStubs]

theorem RForest.clearStubs_contour_le_sl : ∀ cs : RForest, cs.clearStubs.contour.length ≤ cs.contour.length
  | .nil => by simp [RForest.clearStubs]
  | .cons t rest => by
    have h₁ := RTree.clearStubs_contour_le_sl t
    have h₂ := RForest.clearStubs_contour_le_sl rest
    simp [RForest.clearStubs, RForest.contour]; omega
end

theorem slRegroupNodes_grows : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)),
    (∃ more : WordProgram, (slRegroupNodes ws cs).2 = ws ++ more ∧ more.length ≤ cs.length) ∧
      (slRegroupNodes ws cs).1.length = cs.length
  | ws, [] => ⟨⟨[], by simp [slRegroupNodes], by simp⟩, rfl⟩
  | ws, x :: xs => by
    obtain ⟨⟨m, hm, hl⟩, hn⟩ := slRegroupNodes_grows (slNearNode ws x.1 x.2).2 xs
    have hq : ∃ m₀ : WordProgram, (slNearNode ws x.1 x.2).2 = ws ++ m₀ ∧ m₀.length ≤ 1 := by
      unfold slNearNode; split
      · exact ⟨[], by simp, by simp⟩
      · exact ⟨[.dual x.1], rfl, by simp⟩
    obtain ⟨m₀, hm₀, hl₀⟩ := hq
    refine ⟨⟨m₀ ++ m, ?_, by simp; omega⟩, by simp [slRegroupNodes, hn]⟩
    simp only [slRegroupNodes]
    rw [hm, hm₀, List.append_assoc]

theorem slIdents_length_cons : ∀ (g q : ℕ) (qs : List ℕ), (slIdents g (q :: qs)).length + 1 = 2 * (qs.length + 1)
  | _, _, [] => by simp [slIdents]
  | g, q, q' :: qs => by
    have := slIdents_length_cons (g + 1) q' qs
    simp only [slIdents, List.length_cons, List.length_append, List.length_singleton, List.length_nil] at this ⊢
    omega

theorem slIdents_length_le (g : ℕ) (qs : List ℕ) (h : qs ≠ []) : (slIdents g qs).length + 1 ≤ 2 * qs.length := by
  obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [slIdents_length_cons]; simp

/-- **The regrouping of a box** appends at most one program node and four expressions for each entry. -/
theorem grows_slRegroup (cs : List (ℕ × Bool)) (rf : Record × BVForm) :
    rf.1.Grows (slRegroup cs rf).1 cs.length (4 * cs.length) := by
  unfold slRegroup
  split
  · exact (Grows.refl _).mono (by omega) (by omega)
  · next hcs =>
    obtain ⟨⟨m, hm, hl⟩, hn⟩ := slRegroupNodes_grows rf.1.program cs
    have hp : rf.1.Grows { rf.1 with program := (slRegroupNodes rf.1.program cs).2 } cs.length 0 := by
      rw [hm]; exact (grows_program rf.1 m).mono hl le_rfl
    have hne : cs.length ≠ 0 := fun h => hcs (List.eq_nil_of_length_eq_zero h)
    have hq : (slRegroupNodes rf.1.program cs).1 ≠ [] := fun h => hne (by rw [← hn, h]; rfl)
    have h₁ := slIdents_length_le rf.1.exprs.length (slRegroupNodes rf.1.program cs).1 hq
    have h₂ := slIdents_length_le (rf.1.exprs.length + (slIdents rf.1.exprs.length (slRegroupNodes rf.1.program cs).1).length)
      (slRegroupNodes rf.1.program cs).1 hq
    refine (hp.trans (grows_pushExprs _ _)).mono (by omega) ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hn] at h₁ h₂
    omega

theorem grows_slRotItems_fwd (ops : KitFormOps K Kt letters bank Gen) :
    ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), (∀ x ∈ l, x.2 = true) →
      rf.1.Grows (slRotItems ops l rf).1 0 (5 * l.length)
  | [], rf, _ => (Grows.refl _).mono le_rfl (by simp)
  | x :: xs, rf, h => by
    simp only [slRotItems]
    have hx : x.2 = true := h x List.mem_cons_self
    have g₁ : rf.1.Grows (slRotItem ops x rf).1 0 5 := by
      unfold slRotItem slNearNode
      rw [if_pos hx]
      exact (grows_pushExprs _ _).mono le_rfl (by simp [rotateNodes])
    exact (g₁.trans (grows_slRotItems_fwd ops xs _ fun y hy => h y (List.mem_cons_of_mem _ hy))).mono
      (by omega) (by simp; omega)

theorem grows_slCloseItems_fwd (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), (∀ x ∈ l, x.2 = true) →
    rf.1.Grows (slCloseItems i₀ l rf).1 0 (2 * l.length)
  | [], rf, _ => (Grows.refl _).mono le_rfl (by simp)
  | x :: xs, rf, h => by
    simp only [slCloseItems]
    have hx : x.2 = true := h x List.mem_cons_self
    have g₁ : rf.1.Grows (closeStep (i₀ + slLetters rf.1.program xs) (slNearNode rf.1.program x.1 x.2).1
        ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2)).1 0 2 := by
      unfold slNearNode closeStep
      rw [if_pos hx]
      exact (grows_pushExprs _ _).mono le_rfl (by simp)
    exact (g₁.trans (grows_slCloseItems_fwd i₀ xs _ fun y hy => h y (List.mem_cons_of_mem _ hy))).mono
      (by omega) (by simp; omega)

theorem slRegroupV_fwd (ws : WordProgram) (cs : List (ℕ × Bool)) (k : ℕ) :
    (∀ x ∈ slRegroupV ws cs k, x.2 = true) ∧ (slRegroupV ws cs k).length ≤ k := by
  unfold slRegroupV
  refine ⟨fun x hx => ?_, by simp⟩
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
  rfl

/-- The entries of the regrouping along an optional output list. -/
def slOutLen (V : List (ℕ × Bool)) : Option (List (ℕ × Bool)) → ℕ
  | none => 0
  | some C => C.length + V.length

theorem grows_slRegroupOut (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm),
      rf.1.Grows (slRegroupOut V cf rf).1 (slOutLen V cf) (4 * slOutLen V cf)
  | none, rf => Grows.refl rf.1
  | some C, rf => by
    have := grows_slRegroup ((C.map fun x => (x.1, !x.2)) ++ V.reverse) rf
    simpa [slOutLen, slRegroupOut] using this

/-- **A retirement of a closed tree** appends at most `7 + |stubs| + |C₀| + |V|` program nodes and
`9 + 2|stubs| + 7|V| + 4|C₀|` expressions, for the contour `C₀` of the tree before its normal form, and with an output
list one more program node and four more expressions for each entry of the list and of `V`. -/
theorem grows_slRetire (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) :
    rf.1.Grows (slRetire ops scale s t t₀ N stubs V nX cf rf).1
      (7 + stubs.length + t₀.contour.length + V.length + slOutLen V cf)
      (9 + 2 * stubs.length + 7 * V.length + 4 * t₀.contour.length + 4 * slOutLen V cf) := by
  have hc := slStubCups_length rf.1.program t₀ stubs
  have hcl := RTree.clearStubs_contour_le_sl t₀
  set rb := slBoxOf ops scale s t N rf.1
  set rbg := slRegroup t₀.clearStubs.contour.reverse rb
  set rbc₀ := slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs) rbg
  set rbc := slRegroupOut V cf rbc₀
  obtain ⟨⟨mV, hmV, hlV⟩, hnV⟩ := slRegroupNodes_grows rbc.1.program V
  set V' := (slRegroupNodes rbc.1.program V).1.map fun q => (q, true)
  have hV' : ∀ x ∈ V', x.2 = true := by
    intro x hx; obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx; rfl
  have hVl : V'.length = V.length := by simp [V', hnV]
  have g₁ := grows_slBoxOf ops scale s t N rf.1
  have g₂ := grows_slRegroup t₀.clearStubs.contour.reverse rb
  have g₃ := (grows_slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs) rbg).trans (grows_slRegroupOut V cf rbc₀)
  have g₄ : rbc.1.Grows ({ rbc.1 with program := (slRegroupNodes rbc.1.program V).2 } : Record) V.length 0 := by
    rw [hmV]; exact (grows_program rbc.1 mV).mono hlV le_rfl
  have g₅ := grows_slJuxtStep ops rbc.2 ({ rbc.1 with program := (slRegroupNodes rbc.1.program V).2 }, rf.2)
  have g₆ := grows_slRotItems_fwd ops V'
    (slJuxtStep ops rbc.2 ({ rbc.1 with program := (slRegroupNodes rbc.1.program V).2 }, rf.2)) hV'
  have g₇ := grows_slCloseItems_fwd (nX + (slLetters rf.1.program t₀.contour - slLetters rf.1.program V)) V'
    (slRotItems ops V' (slJuxtStep ops rbc.2 ({ rbc.1 with program := (slRegroupNodes rbc.1.program V).2 }, rf.2)))
    hV'
  have g := (((((g₁.trans g₂).trans g₃).trans g₄).trans g₅).trans g₆).trans g₇
  rw [List.length_reverse, hVl] at g
  unfold slRetire
  exact g.mono (by omega) (by omega)

end Record

end SymPlGH.Paper.Section14Record
