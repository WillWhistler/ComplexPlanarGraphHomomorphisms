module

public import SymPlGH.Decision.Run.SupportEntries
public import SymPlGH.Problem.RankOneTensorRelabel
public import SymPlGH.Problem.SupportBlockFieldReduction

/-!
# The blocks of the support plan

See Lemma 45.3. A block of the support plan is an
ordinary edge on the colours of a component (`listPres`) or the rectangular
block between the two shores of a complete bipartite component; `blockEdge`
is the edge problem, over the field of the presentation. Its code
(`blockCode`) denotes it (`denotes_blockCode`). The edge problem of a block is
the support block of Theorem 2.2 up to a renumbering of the colours,
so both complexity properties agree with those of
`P.restrictToFinset (supportBlockFinset P c)` (`ordinaryBlock_relabel`,
`sortedBlock_relabel`), by `value_eq_of_matrix_relabel`.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement
  SymPlGH.Decision PlanarHom.RootedRestriction

/-! ### Outcomes of the classification -/

/-- A component classified as a block is either a zero block on all its vertices, or a split block
    whose parts are the vertices where the row of `a` is nonzero and where it is zero, with
    nonempty second part and zero pattern given by equality of the parts. -/
theorem classify_some_some {Z : List (List Bool)} {a : ℕ} {b : Block}
    (h : classify Z a = some (some b)) :
    (b = (true, compOf Z a, compOf Z a) ∧ ∀ u ∈ compOf Z a, ∀ v ∈ compOf Z a, zget Z u v = false) ∨
      (b = (false, (compOf Z a).filter (fun j => zget Z a j), (compOf Z a).filter fun j => !zget Z a j) ∧
        ((compOf Z a).filter fun j => !zget Z a j) ≠ [] ∧
        ∀ u ∈ compOf Z a, ∀ v ∈ compOf Z a, zget Z u v = (zget Z a u == zget Z a v)) := by
  rw [classify_eq] at h
  split at h
  · rename_i h1
    cases h
    left
    refine ⟨rfl, fun u hu v hv => ?_⟩
    simp only [List.all_eq_true, Bool.not_eq_true'] at h1
    exact h1 u hu v hv
  · split at h
    · cases h
    · split at h
      · rename_i h3
        cases h
        right
        simp only [List.all_eq_true, beq_iff_eq] at h3
        exact ⟨rfl, h3.1, fun u hu v hv => by rw [h3.2 u hu v hv]⟩
      · cases h

/-- A component classified as trivial has one vertex. -/
theorem classify_some_none {Z : List (List Bool)} {a : ℕ} (h : classify Z a = some none) :
    (compOf Z a).length = 1 := by
  rw [classify_eq] at h
  split at h
  · cases h
  · split at h
    · assumption
    · split at h <;> cases h

/-! ### Tables on lists of colours -/

variable {q : ℕ}

/-- The table on natural indices, zero outside. -/
def tab (P : Presentation q) (i j : ℕ) : P.field.K :=
  if h : i < q ∧ j < q then P.interaction.table ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The interaction table read by index is symmetric. -/
theorem tab_symm (P : Presentation q) (i j : ℕ) : tab P i j = tab P j i := by
  by_cases h1 : i < q <;> by_cases h2 : j < q <;> simp [tab, h1, h2]
  exact P.interaction.symmetric _ _

/-- The interaction table read at colour indices is the interaction table. -/
theorem tab_fin (P : Presentation q) (a b : Fin q) : tab P a b = P.interaction.table a b := by
  simp [tab]

/-- The ordinary edge on a list of colours. -/
def listPres (P : Presentation q) (C : List ℕ) : Presentation C.length :=
  ⟨P.field, ⟨fun a b => tab P (C.getD a 0) (C.getD b 0), fun _ _ => tab_symm _ _ _⟩⟩

/-- The rectangular block between two lists of colours. -/
def listBlock (P : Presentation q) (L R : List ℕ) : Fin L.length → Fin R.length → P.field.K :=
  fun a c => tab P (L.getD a 0) (R.getD c 0)

/-- The edge problem of a block. -/
def blockEdge (P : Presentation q) : Block → EdgeProblem
  | (true, L, _) => .ordinary (listPres P L)
  | (false, L, R) => .sorted P.field (listBlock P L R)

/-! ### The code of a block denotes it -/

/-- **The code of a block denotes its edge problem**, at the selected
presentation. -/
theorem denotes_blockCode (P : Presentation q) (b : Block)
    (hL : ∀ i ∈ b.2.1, i < q) (hR : ∀ j ∈ b.2.2, j < q) (hord : b.1 = true → b.2.2 = b.2.1) :
    Denotes (blockCode (selectEmbedding (matrixCode P)) (matrixCode P) b)
      (blockEdge (selected P) b) := by
  obtain ⟨o, L, R⟩ := b
  have entry : ∀ (x : Fin L.length) (y : Fin R.length),
      NumC.Good (envOf (selReals P))
        ((blockCode (selectEmbedding (matrixCode P)) (matrixCode P) (o, L, R)).entry x y) ∧
      (selected P).field.complexEmbedding (tab (selected P) (L.getD x 0) (R.getD y 0)) =
        NumC.val (envOf (selReals P))
          ((blockCode (selectEmbedding (matrixCode P)) (matrixCode P) (o, L, R)).entry x y) := by
    intro x y
    have hx : L.getD x 0 < q := by rw [List.getD_eq_getElem _ _ x.isLt]; exact hL _ (List.getElem_mem _)
    have hy : R.getD y 0 < q := by rw [List.getD_eq_getElem _ _ y.isLt]; exact hR _ (List.getElem_mem _)
    have he : (blockCode (selectEmbedding (matrixCode P)) (matrixCode P) (o, L, R)).entry x y =
        entryNum (matrixCode P) (L.getD x 0) (R.getD y 0) := by
      simp [SheetCode.entry, blockCode, List.getD_eq_getElem?_getD]
    rw [he]
    obtain ⟨good, val⟩ := val_entryNum P hx hy
    refine ⟨good, ?_⟩
    rw [val]
    refine (selected_embedding P _).trans ?_
    simp only [tab, hx, hy, and_self, dite_true]
    rfl
  cases o with
  | true =>
    have hRL : R = L := hord rfl
    subst hRL
    refine ⟨rfl, rfl, rfl, selReals P, selReals_describes P, fun x y => ?_⟩
    exact ⟨(entry x y).1, (entry x y).2⟩
  | false =>
    exact ⟨rfl, rfl, rfl, selReals P, selReals_describes P, fun x y => ⟨(entry x y).1, (entry x y).2⟩⟩

/-! ### Renumbering -/

/-- Renumbering the colours keeps both complexity properties. -/
theorem complexity_relabel {r : ℕ} (P : Presentation q) (N : SymmetricInteraction P.field.K r)
    (e : Fin q ≃ Fin r) (h : ∀ i j, P.interaction.table i j = N.table (e i) (e j)) :
    (SymPlGH.GHStatement.IsTuringHard P ↔
        SymPlGH.GHStatement.IsTuringHard ({ field := P.field, interaction := N } : Presentation r)) ∧
      (SymPlGH.GHStatement.HasPolynomialTimeAlgorithm P ↔ SymPlGH.GHStatement.HasPolynomialTimeAlgorithm
        ({ field := P.field, interaction := N } : Presentation r)) := by
  have same : value P = value ({ field := P.field, interaction := N } : Presentation r) :=
    funext (value_eq_of_matrix_relabel P N e h)
  unfold SymPlGH.GHStatement.IsTuringHard SymPlGH.GHStatement.HasPolynomialTimeAlgorithm
  rw [same]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A nodup list listing exactly the members of a finite set enumerates it. -/
noncomputable def listEquiv (S : Finset (Fin q)) (C : List ℕ) (hnd : C.Nodup)
    (hmem : ∀ j, j ∈ C ↔ ∃ h : j < q, (⟨j, h⟩ : Fin q) ∈ S) :
    Fin C.length ≃ SubsetColour q S :=
  Equiv.ofBijective
    (fun k => ⟨⟨C[k], ((hmem _).1 (List.getElem_mem k.isLt)).1⟩,
      ((hmem _).1 (List.getElem_mem k.isLt)).2⟩)
    ⟨fun k k' h => by
      have : C[k] = C[k'] := congrArg (fun z : SubsetColour q S => (z.1 : ℕ)) h
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 this),
     fun ⟨w, hw⟩ => by
      obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem ((hmem w).2 ⟨w.isLt, hw⟩)
      exact ⟨⟨k, hk⟩, Subtype.ext (Fin.ext hkw)⟩⟩

/-- The listed equivalence sends index `k` to entry `k` of the list. -/
theorem listEquiv_apply (S : Finset (Fin q)) (C : List ℕ) (hnd : C.Nodup) (hmem) (k : Fin C.length) :
    ((listEquiv S C hnd hmem k).1 : ℕ) = C.getD k 0 := by
  simp [listEquiv]

/-- The ordinary block of a component has the complexity of the support block. -/
theorem ordinaryBlock_relabel (P : Presentation q) (S : Finset (Fin q)) (C : List ℕ) (hnd : C.Nodup)
    (hmem : ∀ j, j ∈ C ↔ ∃ h : j < q, (⟨j, h⟩ : Fin q) ∈ S) :
    (SymPlGH.GHStatement.IsTuringHard (P.restrictToFinset S) ↔
        SymPlGH.GHStatement.IsTuringHard (listPres P C)) ∧
      (SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (P.restrictToFinset S) ↔
        SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (listPres P C)) := by
  let e : Fin (Fintype.card (SubsetColour q S)) ≃ Fin C.length :=
    (subsetIndexEquiv S).trans (listEquiv S C hnd hmem).symm
  refine complexity_relabel (P.restrictToFinset S) (listPres P C).interaction e fun i j => ?_
  have hi : ∀ i, (subsetColourEmbedding S i : ℕ) = C.getD (e i) 0 := fun i => by
    have := listEquiv_apply S C hnd hmem ((listEquiv S C hnd hmem).symm (subsetIndexEquiv S i))
    rw [Equiv.apply_symm_apply] at this
    exact this
  have hj := hi j
  have hi := hi i
  change P.interaction.table _ _ = tab P (C.getD (e i) 0) (C.getD (e j) 0)
  rw [← hi, ← hj, tab_fin]

/-- The sorted block of a complete bipartite component has the complexity of
the support block: same-side entries vanish and the cross entries are those
of the block. -/
theorem sortedBlock_relabel (P : Presentation q) (S : Finset (Fin q)) (L R : List ℕ)
    (hnd : (L ++ R).Nodup) (hmem : ∀ j, j ∈ L ++ R ↔ ∃ h : j < q, (⟨j, h⟩ : Fin q) ∈ S)
    (hLL : ∀ u ∈ L, ∀ v ∈ L, tab P u v = 0) (hRR : ∀ u ∈ R, ∀ v ∈ R, tab P u v = 0) :
    (SymPlGH.GHStatement.IsTuringHard (P.restrictToFinset S) ↔
        SymPlGH.GHStatement.IsTuringHard (EdgeProblem.sorted P.field (listBlock P L R)).member.2) ∧
      (SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (P.restrictToFinset S) ↔
        SymPlGH.GHStatement.HasPolynomialTimeAlgorithm
          (EdgeProblem.sorted P.field (listBlock P L R)).member.2) := by
  let e0 : Fin (L ++ R).length ≃ Fin (L.length + R.length) := finCongr (List.length_append)
  let e : Fin (Fintype.card (SubsetColour q S)) ≃ Fin (L.length + R.length) :=
    ((subsetIndexEquiv S).trans (listEquiv S (L ++ R) hnd hmem).symm).trans e0
  have he : ∀ i, (subsetColourEmbedding S i : ℕ) = (L ++ R).getD (e i) 0 := fun i => by
    have := listEquiv_apply S (L ++ R) hnd hmem
      ((listEquiv S (L ++ R) hnd hmem).symm (subsetIndexEquiv S i))
    rw [Equiv.apply_symm_apply] at this
    exact this
  refine complexity_relabel (P.restrictToFinset S)
    ⟨SymPlGH.TwoSorted.symmetricBlock (listBlock P L R),
      SymPlGH.TwoSorted.symmetricBlock_symmetric _⟩ e fun i j => ?_
  change P.interaction.table _ _ = SymPlGH.TwoSorted.symmetricBlock (listBlock P L R) (e i) (e j)
  rw [← tab_fin, he i, he j]
  -- split each index into its shore
  have split : ∀ k : Fin (L.length + R.length),
      (∃ a : Fin L.length, k = Fin.castAdd R.length a ∧ (L ++ R).getD k 0 = L.getD a 0) ∨
      (∃ c : Fin R.length, k = Fin.natAdd L.length c ∧ (L ++ R).getD k 0 = R.getD c 0) := by
    intro k
    by_cases hk : (k : ℕ) < L.length
    · refine Or.inl ⟨⟨k, hk⟩, Fin.ext rfl, ?_⟩
      rw [List.getD_append _ _ _ _ hk]
    · refine Or.inr ⟨⟨k - L.length, by omega⟩, Fin.ext (by simp; omega), ?_⟩
      rw [List.getD_append_right _ _ _ _ (by omega)]
  have memL : ∀ a : Fin L.length, L.getD a 0 ∈ L := fun a => by
    rw [List.getD_eq_getElem _ _ a.isLt]; exact List.getElem_mem _
  have mem_r : ∀ c : Fin R.length, R.getD c 0 ∈ R := fun c => by
    rw [List.getD_eq_getElem _ _ c.isLt]; exact List.getElem_mem _
  rcases split (e i) with ⟨a, ha, ga⟩ | ⟨c, hc, gc⟩ <;>
    rcases split (e j) with ⟨a', ha', ga'⟩ | ⟨c', hc', gc'⟩
  · rw [ga, ga', ha, ha', SymPlGH.TwoSorted.symmetricBlock_left_left]
    exact hLL _ (memL a) _ (memL a')
  · rw [ga, gc', ha, hc', SymPlGH.TwoSorted.symmetricBlock_left_right]; rfl
  · rw [gc, ga', hc, ha', SymPlGH.TwoSorted.symmetricBlock_right_left, tab_symm]; rfl
  · rw [gc, gc', hc, hc', SymPlGH.TwoSorted.symmetricBlock_right_right]
    exact hRR _ (mem_r c) _ (mem_r c')

end SymPlGH.Decision.Run
