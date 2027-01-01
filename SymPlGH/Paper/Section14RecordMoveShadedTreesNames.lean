module

public import SymPlGH.Paper.Section14RecordMoveShadedTreesRecord

/-!
# The names and strings of the shaded bigon on records (Lemma 14.9, proof of Lemma 14.23)

The naming `sbNaming₀` of the record after the shaded bigon, before the normal form, read at the keys of the trees of
the record (below `2b`: the re-rooted naming of the renamed legs, `sbNaming₀_lt`), at the crossing of the graft at
`P_x` (`sbNaming₀_x_near`, `sbNaming₀_x_far`) and at the crossings of the graft at `Q_y` (`sbNaming₀_y_near`,
`sbNaming₀_y_far`). The strings written for the shaded bigon only grow the program (`sbProgram_grow`), the node of
`I` reads the string of its contour (`sbI_node`), and the nodes of the trees of the left side read the strings of
their contours (`sbLeft_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable (r : Record) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ)

theorem sbKeyBound_pos : 0 < r.sbKeyBound := Nat.succ_pos _

/-- The renaming of the moved legs of the shaded bigon. -/
abbrev sbσ : ℕ → ℕ := sbRename r.program nm (r.sbParts d).J (r.sbParts d).I zpy zLx

/-! ## The naming at the keys -/

theorem renameNaming_rerootNaming (σ : ℕ → ℕ) (b : ℕ) :
    renameNaming σ (rerootNaming nm b) = rerootNaming (renameNaming σ nm) b := by
  funext κ s i
  simp only [renameNaming, rerootNaming]
  split_ifs <;> rfl

/-- **Below `2b` the naming is the re-rooted naming of the renamed legs.** -/
theorem sbNaming₀_lt {κ : ℕ} (h : κ < 2 * r.sbKeyBound) :
    sbNaming₀ r d nm zpx zpy zLx zLy κ = rerootNaming (renameNaming (sbσ r d nm zpy zLx) nm) r.sbKeyBound κ := by
  funext s i
  have h₁ : κ ≠ 2 * r.sbKeyBound := by omega
  have h₂ : ¬ (2 * r.sbKeyBound < κ ∧ κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by omega
  rw [← renameNaming_rerootNaming]
  simp only [sbNaming₀, h₁, h₂, if_false, renameNaming]

/-- Below `b` the naming is the naming of the renamed legs. -/
theorem sbNaming₀_lt_b {κ : ℕ} (h : κ < r.sbKeyBound) :
    sbNaming₀ r d nm zpx zpy zLx zLy κ = renameNaming (sbσ r d nm zpy zLx) nm κ := by
  rw [sbNaming₀_lt r d nm zpx zpy zLx zLy (by omega), rerootNaming_lt _ h]

theorem sbNaming₀_x_near (i : ℕ) :
    sbNaming₀ r d nm zpx zpy zLx zLy (2 * r.sbKeyBound) nearSide i =
      (stretchLegs r.program nm (r.sbParts d).I).getD i 0 := by
  simp [sbNaming₀]

theorem sbNaming₀_x_far (i : ℕ) :
    sbNaming₀ r d nm zpx zpy zLx zLy (2 * r.sbKeyBound) farSide i = zpx.reverse.getD i 0 := by
  simp [sbNaming₀, nearSide, farSide]

theorem sbNaming₀_y_near {j : ℕ} (hj : j < (r.sbParts d).sL.1.length) (i : ℕ) :
    sbNaming₀ r d nm zpx zpy zLx zLy (2 * r.sbKeyBound + 1 + j) nearSide i =
      (leftChunk r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)
        (stretchLegs r.program nm (r.sbParts d).J ++ zpy) j).getD i 0 := by
  have h₁ : 2 * r.sbKeyBound + 1 + j ≠ 2 * r.sbKeyBound := by omega
  have h₂ : 2 * r.sbKeyBound < 2 * r.sbKeyBound + 1 + j ∧
      2 * r.sbKeyBound + 1 + j < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := by omega
  have h₃ : 2 * r.sbKeyBound + 1 + j - (2 * r.sbKeyBound + 1) = j := by omega
  simp only [sbNaming₀, h₁, h₂, if_false, if_true, and_self, h₃]

theorem sbNaming₀_y_far {j : ℕ} (hj : j < (r.sbParts d).sL.1.length) (i : ℕ) :
    sbNaming₀ r d nm zpx zpy zLx zLy (2 * r.sbKeyBound + 1 + j) farSide i =
      (leftChunkL r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) zLy j).reverse.getD i 0 := by
  have h₁ : 2 * r.sbKeyBound + 1 + j ≠ 2 * r.sbKeyBound := by omega
  have h₂ : 2 * r.sbKeyBound < 2 * r.sbKeyBound + 1 + j ∧
      2 * r.sbKeyBound + 1 + j < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := by omega
  have h₃ : 2 * r.sbKeyBound + 1 + j - (2 * r.sbKeyBound + 1) = j := by omega
  simp only [sbNaming₀, h₁, h₂, if_false, if_true, and_self, h₃, nearSide, farSide]
  simp

/-! ## The hanging trees under the new naming -/

/-- **A tree with keys below `b` reads, on the grown program, its legs renamed.** -/
theorem sb_toCTree_low (hB : Backward r.program) (more : WordProgram) (t : RTree)
    (hb : t.NodesBelow r.program.length) (hk : ∀ κ ∈ t.keys, κ < r.sbKeyBound) :
    t.toCTree (r.program ++ more) (sbNaming₀ r d nm zpx zpy zLx zLy) =
      (t.toCTree r.program nm).mapLegs (sbσ r d nm zpy zLx) := by
  rw [RTree.toCTree_append r.program more hB (renameNaming (sbσ r d nm zpy zLx) nm) _ t hb fun κ hκ s i => by
    rw [sbNaming₀_lt_b r d nm zpx zpy zLx zLy (hk κ hκ)], RTree.toCTree_rename]

theorem sb_toCTree_grow (hB : Backward r.program) (more : WordProgram) (nm' : Naming) (t : RTree)
    (hb : t.NodesBelow r.program.length) : t.toCTree (r.program ++ more) nm' = t.toCTree r.program nm' :=
  RTree.toCTree_append r.program more hB nm' nm' t hb fun _ _ _ _ => rfl

/-! ## The program -/

theorem sbParts_sI : (r.sbParts d).sI = pushAll r.program (stretchContour (r.sbParts d).I) := rfl

theorem sbParts_sL : (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl

theorem sbParts_sLL : (r.sbParts d).sLL =
    pushAll (r.sbParts d).sL.2 (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)) := rfl

theorem sbParts_xg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) :=
  rfl

theorem sbParts_yg : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 := rfl

/-- The hanging trees of the bigon lie on the program and have a contour. -/
structure SBHang (r : Record) (d : ℕ) : Prop where
  below : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.NodesBelow r.program.length
  contour : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.contour ≠ []

theorem SBHang.contour_below {r : Record} {d : ℕ} (h : SBHang r d) :
    ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ x ∈ f.2.contour, x.1 < r.program.length :=
  fun f hf => RTree.contour_lt f.2 (h.below f hf)

theorem stretchContour_below {n : ℕ} {fs : List (Bool × RTree)} (h : ∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < n) :
    ∀ x ∈ stretchContour fs, x.1 < n := by
  intro x hx
  simp only [stretchContour, List.mem_flatMap] at hx
  obtain ⟨f, hf, hx⟩ := hx
  exact h f hf x hx

/-- **The strings of the shaded bigon grow the program**: the string of `I`, the strings of the trees of the left
side and their string together are appended, and the program stays backward. -/
theorem sbProgram_grow (hB : Backward r.program) (h : SBHang r d) :
    (∃ m₁, (r.sbParts d).sI.2 = r.program ++ m₁) ∧ Backward (r.sbParts d).sI.2 ∧
    (∃ m₂, (r.sbParts d).sL.2 = (r.sbParts d).sI.2 ++ m₂) ∧ Backward (r.sbParts d).sL.2 ∧
    (∃ m₃, (r.sbParts d).sLL.2 = (r.sbParts d).sL.2 ++ m₃) ∧ Backward (r.sbParts d).sLL.2 := by
  have hc := h.contour_below
  have hI : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length :=
    stretchContour_below fun f hf => hc f (List.mem_append_right _ hf)
  obtain ⟨⟨m₁, e₁⟩, hB₁, -, -, -⟩ := pushAll_spec hB _ hI
  rw [← sbParts_sI] at e₁ hB₁
  have hl : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ x ∈ f.2.contour, x.1 < (r.sbParts d).sI.2.length := by
    intro f hf x hx; rw [e₁, List.length_append]; have := hc f hf x hx; omega
  obtain ⟨⟨m₂, e₂⟩, hB₂, hlen, hj⟩ := leftNodes_words hB₁ _ hl fun f hf _ => h.contour f hf
  rw [← sbParts_sL] at e₂ hB₂ hlen hj
  have hP : ∀ x ∈ (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)), x.1 < (r.sbParts d).sL.2.length := by
    intro x hx
    simp only [List.mem_map, List.mem_filterMap, id] at hx
    obtain ⟨P, ⟨o, ho, rfl⟩, rfl⟩ := hx
    obtain ⟨j, hjl, hjo⟩ := List.mem_iff_getElem.mp ho
    obtain ⟨P', h₁, h₂, -⟩ := hj j (by rw [← hlen]; exact hjl)
    rw [List.getD_eq_getElem _ _ hjl, hjo] at h₁
    cases h₁
    exact h₂
  obtain ⟨⟨m₃, e₃⟩, hB₃, -, -, -⟩ := pushAll_spec hB₂ _ hP
  rw [← sbParts_sLL] at e₃ hB₃
  exact ⟨⟨m₁, e₁⟩, hB₁, ⟨m₂, e₂⟩, hB₂, ⟨m₃, e₃⟩, hB₃⟩

/-- **The program before the normal forms is the old program grown.** -/
theorem sbProgram_grow₀ (hB : Backward r.program) (h : SBHang r d) :
    ∃ more, (r.sbParts d).sLL.2 = r.program ++ more := by
  obtain ⟨⟨m₁, e₁⟩, -, ⟨m₂, e₂⟩, -, ⟨m₃, e₃⟩, -⟩ := sbProgram_grow r d hB h
  exact ⟨m₁ ++ m₂ ++ m₃, by rw [e₃, e₂, e₁]; simp⟩

/-- **The node of the string of `I`** reads the string of the contour of `I`, when `I` is not empty. -/
theorem sbI_node (hB : Backward r.program) (h : SBHang r d) :
    ((r.sbParts d).I = [] → (r.sbParts d).sI.1 = none) ∧
    ((r.sbParts d).I ≠ [] → ∃ P, (r.sbParts d).sI.1 = some P ∧
      (r.sbParts d).sLL.2.word P = itemsString r.program (stretchContour (r.sbParts d).I)) := by
  refine ⟨fun hI => by rw [sbParts_sI, hI]; rfl, fun hI => ?_⟩
  obtain ⟨-, -, ⟨m₂, e₂⟩, -, ⟨m₃, e₃⟩, -⟩ := sbProgram_grow r d hB h
  have hc := h.contour_below
  have hIb : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length :=
    stretchContour_below fun f hf => hc f (List.mem_append_right _ hf)
  have hne : stretchContour (r.sbParts d).I ≠ [] := by
    obtain ⟨f, fs, e⟩ := List.exists_cons_of_ne_nil hI
    rw [e, stretchContour_cons]
    have := h.contour f (List.mem_append_right _ (by rw [e]; exact List.mem_cons_self))
    intro h'; exact this (List.append_eq_nil_iff.mp h').1
  obtain ⟨-, -, hP, hw, -⟩ := pushAll_spec hB _ hIb
  obtain ⟨P, hP'⟩ := pushAll_some r.program hne
  rw [← sbParts_sI] at hP hw hP'
  refine ⟨P, hP', ?_⟩
  rw [hP'] at hw
  have hPl := hP P hP'
  rw [e₃, e₂, List.append_assoc, WordProgram.word_append _ _ hPl]
  exact hw

/-- **The nodes of the trees of the left side** read the strings of their contours, on the program before the
normal forms. -/
theorem sbLeft_nodes (hB : Backward r.program) (h : SBHang r d) :
    (r.sbParts d).sL.1.length = (leftTrees ((r.sbParts d).J ++ (r.sbParts d).I)).length ∧
    ∀ j < (leftTrees ((r.sbParts d).J ++ (r.sbParts d).I)).length, ∃ P, (r.sbParts d).sL.1.getD j none = some P ∧
      (r.sbParts d).sLL.2.word P = itemsString r.program
        ((leftTrees ((r.sbParts d).J ++ (r.sbParts d).I)).getD j (false, .equality .nil)).2.contour := by
  obtain ⟨⟨m₁, e₁⟩, hB₁, -, -, ⟨m₃, e₃⟩, -⟩ := sbProgram_grow r d hB h
  have hc := h.contour_below
  have hl : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ x ∈ f.2.contour, x.1 < (r.sbParts d).sI.2.length := by
    intro f hf x hx; rw [e₁, List.length_append]; have := hc f hf x hx; omega
  obtain ⟨-, -, hlen, hj⟩ := leftNodes_words hB₁ _ hl fun f hf _ => h.contour f hf
  rw [← sbParts_sL] at hlen hj
  refine ⟨hlen, fun j hjl => ?_⟩
  obtain ⟨P, h₁, h₂, h₃⟩ := hj j hjl
  refine ⟨P, h₁, ?_⟩
  rw [e₃, WordProgram.word_append _ _ h₂, h₃, e₁]
  refine itemsString_append _ _ _ fun x hx => hc _ ?_ x hx
  rw [List.getD_eq_getElem _ _ hjl]
  exact (List.mem_filter.mp (List.getElem_mem hjl)).1

end SymPlGH.Paper.Section14Record
