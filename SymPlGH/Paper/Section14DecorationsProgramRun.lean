module

public import SymPlGH.Paper.Section14DecorationsProgram

@[expose] public section

noncomputable section

/-!
# The run of the straight-line program (Section 14.10, Lemma 14.47)

Every instruction of `RibbonDiagram.slp` reads registers that were written before it or hold their values from the start
(`RibbonDiagram.ok_slp`), so after the run every register written holds the product that it is meant to hold
(`RibbonDiagram.run_slp`): the products at the first occurrences of the pieces, the factors of the pieces, the products along
the paths, the bijections of the slots and of the leaves of the program. The bijection of an arbitrary occurrence takes
one further multiplication for each slot through which it is reached (`RibbonDiagram.run_occCode`), at most one for each
node of the program (`RibbonDiagram.length_occ_le`). The number of instructions of `slp` is at most six times the size of
the diagram (`RibbonDiagram.length_slp`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Decorations

theorem dsts_append (L₁ L₂ : List Instr) : dsts (L₁ ++ L₂) = dsts L₁ ∪ dsts L₂ := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, List.mem_append_left _ hi, rfl⟩
    · exact ⟨i, List.mem_append_right _ hi, rfl⟩

theorem mem_dsts_cons {i : Instr} {L : List Instr} : i.dst ∈ dsts (i :: L) := ⟨i, List.mem_cons_self .., rfl⟩

theorem listSum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem listSum_map_mul {α : Type*} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

namespace RibbonDiagram

variable {D : RibbonDiagram}

/-! ## The registers that the instructions write -/

theorem segCode_dsts (Y k : ℕ) :
    ((5, Y, k, 0) : Reg) ∈ dsts (D.segCode Y k) ∧ ((4, Y, k + 1, 0) : Reg) ∈ dsts (D.segCode Y k) ∧
      ((7, Y, k, 0) : Reg) ∈ dsts (D.segCode Y k) := by
  unfold segCode
  cases D.segOf Y k <;> simp [dsts]

theorem nodeCode_dsts (Y : ℕ) : ((6, Y, 0, 0) : Reg) ∈ dsts (D.nodeCode Y) ∧
    (∀ k ≤ (D.descOf Y).length, ((4, Y, k, 0) : Reg) ∈ dsts (D.nodeCode Y)) ∧
    (∀ k < (D.descOf Y).length, ((7, Y, k, 0) : Reg) ∈ dsts (D.nodeCode Y) ∧
      ((5, Y, k, 0) : Reg) ∈ dsts (D.nodeCode Y)) := by
  have hseg : ∀ k < (D.descOf Y).length, ∀ x ∈ dsts (D.segCode Y k), x ∈ dsts (D.nodeCode Y) := by
    intro k hk x hx
    unfold nodeCode
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨i, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hi⟩)),
      rfl⟩
  refine ⟨by unfold nodeCode; simp [dsts], fun k hk => ?_, fun k hk => ⟨hseg k hk _ (segCode_dsts Y k).2.2,
    hseg k hk _ (segCode_dsts Y k).1⟩⟩
  cases k with
  | zero => unfold nodeCode; simp [dsts]
  | succ k => exact hseg k (by omega) _ (segCode_dsts Y k).2.1

/-! ## Every instruction reads registers that hold their values -/

section OK

variable {M : Type*} [Group M] (lv : ℕ → M)

theorem ok_discCode : OK (D.availStart lv) D.discCode := by
  unfold discCode
  refine ok_flatMap _ _ _ fun pre d post h => ?_
  have hpre := range_split h
  refine ok_prodCode _ _ _ _ _ _ (Or.inl (D.oneR_mem lv)) fun x _ => ?_
  obtain ⟨a, b⟩ := x
  cases a with
  | leaf ℓ => exact Or.inl (D.leaf_mem lv ℓ)
  | disc e =>
    dsimp only [discAtomR]
    split_ifs with he
    · exact Or.inr (mem_dsts_flatMap _ (by rw [hpre]; exact List.mem_range.mpr he) (prodCode_dst ..))
    · exact Or.inl (D.oneR_mem lv)

/-- The registers available after the lists of the discs. -/
def availDiscs : Set Reg := D.availStart lv ∪ dsts D.discCode

theorem atomR_mem (a : Atom) : D.atomR a ∈ D.availDiscs lv := by
  cases a with
  | leaf ℓ => exact Or.inl (D.leaf_mem lv ℓ)
  | disc d =>
    by_cases hd : d < D.discs.length
    · exact Or.inr (mem_dsts_flatMap _ (List.mem_range.mpr hd) (prodCode_dst ..))
    · have h0 : D.discOf d = [] := by simp [discOf, List.getD_eq_getElem?_getD, hd]
      left
      show env0 lv _ = D.regVal lv _
      simp [atomR, h0, env0, regVal, prodF]

theorem ok_transCode : OK (D.availDiscs lv) D.transCode := by
  unfold transCode
  refine ok_flatMap _ _ _ fun pre Y post h => ?_
  refine ok_append _ _ _ (ok_flatMap _ _ _ fun pre' k post' h' => ?_) ?_
  · exact ok_prodCode _ _ _ _ _ _ (Or.inl (Or.inl (Or.inl (D.oneR_mem lv))))
      fun x _ => Or.inl (Or.inl (D.atomR_mem lv x.1))
  · exact ok_prodCode _ _ _ _ _ _ (Or.inl (Or.inl (Or.inl (D.oneR_mem lv))))
      fun x _ => Or.inl (Or.inl (D.atomR_mem lv x.1))

/-- The registers available after the transitions. -/
def availTrans : Set Reg := D.availDiscs lv ∪ dsts D.transCode

theorem trans_mem {Y k : ℕ} (hY : Y < D.nNodes) (hk : k < (D.descOf Y).length) :
    ((2, Y, k, (D.transOf Y k).length) : Reg) ∈ D.availTrans lv :=
  Or.inr (mem_dsts_flatMap _ (List.mem_range.mpr hY)
    (mem_dsts_append_left (mem_dsts_flatMap _ (List.mem_range.mpr hk) (prodCode_dst ..))))

theorem start_mem {Y : ℕ} (hY : Y < D.nNodes) : ((3, Y, 0, (D.startTrOf Y).length) : Reg) ∈ D.availTrans lv :=
  Or.inr (mem_dsts_flatMap _ (List.mem_range.mpr hY) (mem_dsts_append_right (prodCode_dst ..)))

theorem ok_segCode {Y k : ℕ} {S : Set Reg} (hA : ((4, Y, k, 0) : Reg) ∈ S)
    (hT : ((2, Y, k, (D.transOf Y k).length) : Reg) ∈ S) (h1 : oneR ∈ S) (hr : ∀ P, D.rGR Y P ∈ S) :
    OK S (D.segCode Y k) := by
  unfold segCode
  cases D.segOf Y k with
  | own o =>
    refine ⟨h1, hA, Set.mem_insert_of_mem _ hT, Set.mem_insert _ _, Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ h1), Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hA), trivial⟩
  | portion P c rv =>
    refine ⟨hr P, hA, Set.mem_insert_of_mem _ hT, Set.mem_insert _ _, ?_, Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ hA), trivial⟩
    refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_)
    split
    · exact hr P
    · exact h1

theorem ok_nodeCode {Y : ℕ} {S : Set Reg} (hY : Y < D.nNodes) (hS : D.availTrans lv ⊆ S)
    (hr : ∀ P, Y < P → P < D.nNodes → ((6, P, 0, 0) : Reg) ∈ S) : OK S (D.nodeCode Y) := by
  have h1 : oneR ∈ S := hS (Or.inl (Or.inl (D.oneR_mem lv)))
  unfold nodeCode
  refine ⟨h1, h1, ok_append _ _ _ (ok_flatMap _ _ _ fun pre k post h => ?_) ⟨?_, ?_, trivial⟩⟩
  · have hpre := range_split h
    have hk : k < (D.descOf Y).length := by
      have : k ∈ List.range (D.descOf Y).length := by rw [h]; simp
      exact List.mem_range.mp this
    refine ok_segCode ?_ (Or.inl (Set.mem_insert_of_mem _ (hS (D.trans_mem lv hY hk))))
      (Or.inl (Set.mem_insert_of_mem _ h1)) fun P => ?_
    · cases k with
      | zero => exact Or.inl (Set.mem_insert _ _)
      | succ k =>
        exact Or.inr (mem_dsts_flatMap _ (by rw [hpre]; simp) (segCode_dsts Y k).2.1)
    · unfold rGR
      split_ifs with hP
      · exact Or.inl (Set.mem_insert_of_mem _ (hr P hP.1 hP.2))
      · exact Or.inl (Set.mem_insert_of_mem _ h1)
  · split_ifs with hm
    · exact Or.inl (Set.mem_insert_of_mem _ h1)
    · exact Or.inr (mem_dsts_flatMap _ (List.mem_range.mpr (by omega)) (segCode_dsts Y _).1)
  · exact Or.inl (Set.mem_insert_of_mem _ h1)

theorem ok_nodesCode : OK (D.availTrans lv) D.nodesCode := by
  unfold nodesCode
  refine ok_flatMap _ _ _ fun pre Y post h => ?_
  have hY : Y < D.nNodes := by
    have : Y ∈ (List.range D.nNodes).reverse := by rw [h]; simp
    simpa using this
  refine ok_nodeCode lv hY Set.subset_union_left fun P h1 h2 => ?_
  exact Or.inr (mem_dsts_flatMap _ (range_reverse_split h h1 h2) (nodeCode_dsts P).1)

/-- The registers available after the nodes. -/
def availNodes : Set Reg := D.availTrans lv ∪ dsts D.nodesCode

theorem node_mem {Y : ℕ} (hY : Y < D.nNodes) {x : Reg} (hx : x ∈ dsts (D.nodeCode Y)) : x ∈ D.availNodes lv :=
  Or.inr (mem_dsts_flatMap _ (by simpa using hY) hx)

theorem ok_finalCode (hD : D.PathsWF) : OK (D.availNodes lv) D.finalCode := by
  have h1 : oneR ∈ D.availNodes lv := Or.inl (Or.inl (Or.inl (D.oneR_mem lv)))
  unfold finalCode
  refine ok_flatMap _ _ _ fun pre Y post h => ?_
  have hY : Y < D.nNodes := by
    have : Y ∈ List.range D.nNodes := by rw [h]; simp
    exact List.mem_range.mp this
  have hb : ∀ c, OK (D.availNodes lv) (D.bCode Y c) := by
    intro c
    unfold bCode
    cases hc : D.slotChild Y c with
    | none => trivial
    | some ch =>
      refine ⟨?_, h1, trivial⟩
      have hβ := slotChild_lt hc
      split_ifs
      all_goals first
        | exact h1
        | exact D.node_mem lv (by omega) ((nodeCode_dsts _).2.2 _ (by assumption)).1
  have hl : OK (D.availNodes lv) (D.progLeafCode Y) := by
    unfold progLeafCode
    split_ifs
    · unfold leafInstr
      have hr : ((6, Y, 0, 0) : Reg) ∈ D.availNodes lv := D.node_mem lv hY (nodeCode_dsts Y).1
      have hs : ((3, Y, 0, (D.startTrOf Y).length) : Reg) ∈ D.availNodes lv := Or.inl (D.start_mem lv hY)
      split_ifs
      · exact ⟨h1, h1, trivial⟩
      · exact ⟨hr, hs, trivial⟩
      · exact ⟨h1, hs, trivial⟩
    · trivial
  refine ok_mono _ (fun x hx => Or.inl hx) (ok_append _ _ _ (ok_append _ _ _ (hb 0) (ok_mono _ Set.subset_union_left (hb 1)))
    (ok_mono _ Set.subset_union_left hl))

/-- **Every instruction of the sequence reads registers that hold their values.** -/
theorem ok_slp (hD : D.PathsWF) : OK (D.availStart lv) D.slp := by
  unfold slp
  refine ok_append _ _ _ (ok_append _ _ _ (ok_append _ _ _ (D.ok_discCode lv) (D.ok_transCode lv))
    ?_) ?_
  · refine ok_mono _ ?_ (D.ok_nodesCode lv)
    intro x hx; rw [dsts_append] at *
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  · refine ok_mono _ ?_ (D.ok_finalCode lv hD)
    intro x hx
    rw [dsts_append, dsts_append]
    rcases hx with (((hx | hx) | hx) | hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inl hx))
    · exact Or.inr (Or.inl (Or.inr hx))
    · exact Or.inr (Or.inr hx)

/-! ## The values after the run -/

/-- **After the run, every register written holds its intended value.** -/
theorem run_slp (hD : D.PathsWF) {x : Reg} (hx : x ∈ dsts D.slp) : runInstrs D.slp (env0 lv) x = D.regVal lv x :=
  run_agree (D.regVal lv) D.slp (D.availStart lv) (env0 lv) (fun _ h => h) (D.ok_slp lv hD) (D.slp_sound lv) x (Or.inr hx)

theorem slp_mem_node {Y : ℕ} (hY : Y < D.nNodes) {x : Reg} (hx : x ∈ dsts (D.nodeCode Y)) : x ∈ dsts D.slp := by
  unfold slp nodesCode
  exact mem_dsts_append_left (mem_dsts_append_right (mem_dsts_flatMap _ (by simpa using hY) hx))

theorem slp_mem_final {Y : ℕ} (hY : Y < D.nNodes) {x : Reg}
    (hx : x ∈ dsts (D.bCode Y 0 ++ D.bCode Y 1 ++ D.progLeafCode Y)) : x ∈ dsts D.slp := by
  unfold slp finalCode
  exact mem_dsts_append_right (mem_dsts_flatMap _ (List.mem_range.mpr hY) hx)

/-- The product at the first occurrence of a piece, after the run. -/
theorem slp_AV (hD : D.PathsWF) {Y k : ℕ} (hY : Y < D.nNodes) (hk : k ≤ (D.descOf Y).length) :
    runInstrs D.slp (env0 lv) (4, Y, k, 0) = D.AV lv Y k :=
  D.run_slp lv hD (D.slp_mem_node hY ((nodeCode_dsts Y).2.1 k hk))

/-- The factor of a piece, after the run. -/
theorem slp_CV (hD : D.PathsWF) {Y k : ℕ} (hY : Y < D.nNodes) (hk : k < (D.descOf Y).length) :
    runInstrs D.slp (env0 lv) (7, Y, k, 0) = D.CV lv Y k :=
  D.run_slp lv hD (D.slp_mem_node hY ((nodeCode_dsts Y).2.2 k hk).1)

/-- The product at the last occurrence of a piece, after the run. -/
theorem slp_EV (hD : D.PathsWF) {Y k : ℕ} (hY : Y < D.nNodes) (hk : k < (D.descOf Y).length) :
    runInstrs D.slp (env0 lv) (5, Y, k, 0) = D.EV lv Y k :=
  D.run_slp lv hD (D.slp_mem_node hY ((nodeCode_dsts Y).2.2 k hk).2)

/-- The product along a path, after the run. -/
theorem slp_r (hD : D.PathsWF) {Y : ℕ} (hY : Y < D.nNodes) : runInstrs D.slp (env0 lv) (6, Y, 0, 0) = D.r lv Y :=
  D.run_slp lv hD (D.slp_mem_node hY (nodeCode_dsts Y).1)

/-- The bijection of a slot, after the run. -/
theorem slp_bSlot (hD : D.PathsWF) {Y c ch : ℕ} (hY : Y < D.nNodes) (hc : D.slotChild Y c = some ch) :
    runInstrs D.slp (env0 lv) (8, Y, c, 0) = D.bSlot lv Y c ch := by
  have hc2 : c = 0 ∨ c = 1 := slotChild_slot hc
  have hmem : ((8, Y, c, 0) : Reg) ∈ dsts (D.bCode Y c) := by
    unfold bCode; rw [hc]; exact ⟨_, List.mem_singleton_self _, rfl⟩
  have : ((8, Y, c, 0) : Reg) ∈ dsts D.slp := by
    refine D.slp_mem_final hY ?_
    rcases hc2 with rfl | rfl
    · exact mem_dsts_append_left (mem_dsts_append_left hmem)
    · exact mem_dsts_append_left (mem_dsts_append_right hmem)
  rw [D.run_slp lv hD this, V_eight]
  unfold bV; rw [hc]

/-- The bijection of a leaf of the program, after the run. -/
theorem slp_wLeaf (hD : D.PathsWF) {Y : ℕ} (hY : Y < D.nNodes) (hl : D.progNode Y = .leaf) :
    runInstrs D.slp (env0 lv) (9, Y, 0, 0) = D.wLeaf lv Y := by
  have hmem : ((9, Y, 0, 0) : Reg) ∈ dsts (D.progLeafCode Y) := by
    unfold progLeafCode leafInstr; simp only [hl, ↓reduceIte]
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    split_ifs <;> rfl
  rw [D.run_slp lv hD (D.slp_mem_final hY (mem_dsts_append_right hmem)), V_nine]

end OK

/-! ## The bijection of any occurrence -/

/-- **The multiplications for one occurrence**: the product at its own occurrence, times the factor of each slot through
which it is reached, into the registers `(10, 0, 0, j)`. -/
def occCode (D : RibbonDiagram) : ℕ → List (ℕ × ℕ) → ℕ → List Instr
  | Y, [], o => [⟨(10, 0, 0, 0), (4, Y, D.segIdx Y (.inl o), 0), false, oneR, false⟩]
  | Y, (P, c) :: s, o => occCode D P s o ++
      [⟨(10, 0, 0, s.length + 1), (10, 0, 0, s.length), false, (7, Y, D.segIdx Y (.inr (P, c)), 0), false⟩]

theorem length_occCode : ∀ (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ), (D.occCode Y s o).length = s.length + 1
  | Y, [], o => rfl
  | Y, (P, c) :: s, o => by simp [occCode, length_occCode P s o]

theorem occCode_dst : ∀ (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ), ∀ i ∈ D.occCode Y s o, i.dst.1 = 10
  | Y, [], o, i, h => by simp [occCode] at h; subst h; rfl
  | Y, (P, c) :: s, o, i, h => by
    simp only [occCode, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact occCode_dst P s o i h
    · rfl

theorem mem_path_nil {Y o : ℕ} (h : (([], o) : Occ) ∈ D.path Y) : PathSeg.own o ∈ D.descOf Y := by
  obtain ⟨k, hk, hx⟩ := mem_path.mp h
  have hm := segOf_mem hk
  cases hs : D.segOf Y k with
  | own o' =>
    rw [hs] at hx hm; simp [segPath] at hx; rw [hx]; exact hm
  | portion P c rv =>
    rw [hs] at hx
    simp only [segPath, gp] at hx
    cases rv <;> split_ifs at hx <;> simp [partOcc] at hx

theorem mem_path_cons {Y P c o : ℕ} {s : List (ℕ × ℕ)} (h : (((P, c) :: s, o) : Occ) ∈ D.path Y) :
    ∃ rv, PathSeg.portion P c rv ∈ D.descOf Y ∧ Y < P ∧ P < D.nNodes ∧ ((s, o) : Occ) ∈ D.path P := by
  obtain ⟨k, hk, hx⟩ := mem_path.mp h
  have hm := segOf_mem hk
  cases hs : D.segOf Y k with
  | own o' => rw [hs] at hx; simp [segPath] at hx
  | portion P' c' rv =>
    rw [hs] at hx hm
    simp only [segPath, gp] at hx
    by_cases hg : Y < P' ∧ P' < D.nNodes
    · simp only [hg, and_self, ↓reduceIte] at hx
      cases rv <;>
        simp only [List.mem_map, List.mem_reverse, partOcc, Prod.mk.injEq, List.cons.injEq, Bool.false_eq_true,
          ↓reduceIte] at hx <;>
        (obtain ⟨a, hab, ⟨⟨rfl, rfl⟩, ha1⟩, ha2⟩ := hx
         have e : ((s, o) : Occ) = a := by rw [← ha1, ← ha2]
         exact ⟨_, hm, hg.1, hg.2, e ▸ hab⟩)
    · simp only [hg, ↓reduceIte, List.map_nil, List.reverse_nil] at hx
      cases rv <;> simp at hx

section Occ

variable {M : Type*} [Group M] (lv : ℕ → M)

/-- **The bijection of an occurrence from the registers of the run.** -/
theorem run_occCode (hD : D.PathsWF) : ∀ (s : List (ℕ × ℕ)) (Y o : ℕ), Y < D.nNodes → ((s, o) : Occ) ∈ D.path Y →
    runInstrs (D.slp ++ D.occCode Y s o) (env0 lv) (10, 0, 0, s.length) = D.aOcc lv Y s o
  | [], Y, o, hY, h => by
    have hm := mem_path_nil h
    have hidx : D.segIdx Y (.inl o) < (D.descOf Y).length := by
      unfold segIdx
      have := List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f := key) hm)
      simpa [key] using this
    rw [run_append]
    simp only [occCode, runInstrs, List.foldl_cons, List.foldl_nil, stepInstr, Function.update_self, Instr.val, invIf,
      Bool.false_eq_true, ↓reduceIte]
    have h4 := D.slp_AV lv hD hY (Nat.le_of_lt hidx)
    have h1 : runInstrs D.slp (env0 lv) oneR = 1 :=
      run_agree (D.regVal lv) D.slp (D.availStart lv) (env0 lv) (fun _ h => h) (D.ok_slp lv hD) (D.slp_sound lv) oneR
        (Or.inl (D.oneR_mem lv))
    simp only [runInstrs] at h4 h1
    rw [h4, h1, mul_one]; rfl
  | (P, c) :: s, Y, o, hY, h => by
    obtain ⟨rv, hm, hYP, hPn, hs⟩ := mem_path_cons h
    have ih := run_occCode hD s P o hPn hs
    have hidx : D.segIdx Y (.inr (P, c)) < (D.descOf Y).length := by
      unfold segIdx
      have := List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f := key) hm)
      simpa [key] using this
    simp only [occCode, List.length_cons]
    rw [← List.append_assoc, run_append]
    simp only [runInstrs, List.foldl_cons, List.foldl_nil, stepInstr, Function.update_self, Instr.val, invIf,
      Bool.false_eq_true, ↓reduceIte]
    have hC : List.foldl stepInstr (env0 lv) (D.slp ++ D.occCode P s o) (7, Y, D.segIdx Y (.inr (P, c)), 0) =
        D.CV lv Y (D.segIdx Y (.inr (P, c))) := by
      rw [show List.foldl stepInstr (env0 lv) (D.slp ++ D.occCode P s o) = runInstrs (D.slp ++ D.occCode P s o) (env0 lv)
        from rfl, run_append, run_frame _ _ _ (fun i hi heq => by
          have := occCode_dst P s o i hi; rw [heq] at this; simp at this)]
      exact D.slp_CV lv hD hY hidx
    rw [hC]
    simp only [runInstrs] at ih
    rw [ih]
    rfl

end Occ

/-- **An occurrence is reached through fewer slots than there are nodes after it.** -/
theorem length_occ_le (hD : D.PathsWF) : ∀ (s : List (ℕ × ℕ)) (Y o : ℕ), Y < D.nNodes → ((s, o) : Occ) ∈ D.path Y →
    s.length + Y < D.nNodes
  | [], Y, o, hY, _ => by simpa using hY
  | (P, c) :: s, Y, o, hY, h => by
    obtain ⟨rv, -, hYP, hPn, hs⟩ := mem_path_cons h
    have := length_occ_le hD s P o hPn hs
    simp; omega

/-! ## The count -/

theorem length_bCode (Y c : ℕ) : (D.bCode Y c).length ≤ 1 := by
  unfold bCode; split <;> simp

theorem length_leafCode (Y : ℕ) : (D.progLeafCode Y).length ≤ 1 := by
  unfold progLeafCode; split <;> simp

theorem length_segCode (Y k : ℕ) : (D.segCode Y k).length = 3 := by
  unfold segCode; split <;> rfl

/-- **The number of multiplications is at most six times the size of the diagram** (Lemma 14.47, "The count"). -/
theorem length_slp : D.slp.length ≤ 6 * D.diagSize := by
  have hd : D.discCode.length = ((List.range D.discs.length).map fun d => (D.discOf d).length + 1).sum := by
    simp [discCode, List.length_flatMap, length_prodCode]
  have ht : D.transCode.length = ((List.range D.nNodes).map fun Y =>
      ((List.range (D.descOf Y).length).map fun k => (D.transOf Y k).length + 1).sum +
        ((D.startTrOf Y).length + 1)).sum := by
    simp [transCode, List.length_flatMap, length_prodCode]
  have hn : D.nodesCode.length = ((List.range D.nNodes).map fun Y => 3 * (D.descOf Y).length + 2).sum := by
    simp only [nodesCode, List.length_flatMap, List.map_reverse, List.sum_reverse]
    congr 1
    apply List.map_congr_left
    intro Y _
    simp [nodeCode, List.length_flatMap, length_segCode]
    omega
  have hf : D.finalCode.length ≤ ((List.range D.nNodes).map fun _ => 3).sum := by
    simp only [finalCode, List.length_flatMap]
    apply listSum_map_le
    intro Y _
    simp only [List.length_append]
    have := length_bCode (D := D) Y 0
    have := length_bCode (D := D) Y 1
    have := length_leafCode (D := D) Y
    omega
  have hk : ∀ Y, ((List.range (D.descOf Y).length).map fun k => (D.transOf Y k).length + 1).sum =
      ((List.range (D.descOf Y).length).map fun k => (D.transOf Y k).length).sum + (D.descOf Y).length := by
    intro Y
    rw [listSum_map_add]
    simp
  have hY : D.transCode.length + D.nodesCode.length + D.finalCode.length ≤
      6 * ((List.range D.nNodes).map fun Y => 1 + (D.descOf Y).length +
        ((List.range (D.descOf Y).length).map fun k => (D.transOf Y k).length).sum + (D.startTrOf Y).length).sum := by
    rw [ht, hn, ← listSum_map_mul, ← listSum_map_add]
    refine le_trans (Nat.add_le_add_left hf _) ?_
    rw [← listSum_map_add]
    apply listSum_map_le
    intro Y _
    rw [hk]
    omega
  have hd' : D.discCode.length ≤ 6 * ((List.range D.discs.length).map fun d => (D.discOf d).length + 1).sum := by
    rw [hd]; omega
  unfold slp diagSize
  simp only [List.length_append]
  omega

end RibbonDiagram

end SymPlGH.Paper.Decorations
