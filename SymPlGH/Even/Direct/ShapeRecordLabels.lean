module

public import SymPlGH.Even.Direct.NodeClauses

/-!
# The coupon labels of a state that writes the live map

Lemma 14.23 (the count). The corners of a state that writes
the live map carry the corner labels, its COPY nodes, attached or detached, the COPY label, its physical nodes strips,
decoders and corners, apart from host passages, and its old nodes old coupons or owners
(Section 14). So every coupon label
of such a state with no host passage among its physical nodes is a label of the record (`Shape.inl_mem_recordLabels`),
whatever its detached components.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

namespace ReplayTable

variable (T)

/-- The strip labels are record labels. -/
theorem strip_mem_recordLabels (s : Bool) : T.strip s ∈ T.recordLabels := by
  cases s <;> simp [ReplayTable.recordLabels]

/-- The corner labels are record labels. -/
theorem corner_mem_recordLabels (s : Bool) : T.L.corner s ∈ T.recordLabels := by
  cases s <;> simp [ReplayTable.recordLabels, PhysicalLabels.corner]

/-- The copy label is a record label. -/
theorem copy_mem_recordLabels : T.L.copy ∈ T.recordLabels := by
  simp [ReplayTable.recordLabels]

variable {T}

/-- The decoder labels of a shore are record labels. -/
theorem decoder_mem_recordLabels {s : Bool} {l : ℕ} (h : l ∈ T.decoders s) : l ∈ T.recordLabels := by
  cases s <;> simp [ReplayTable.recordLabels, h]

end ReplayTable

/-- **The physical nodes of a state carry labels of the record** (Section 14) when none is a host passage: they are the
strips of the stems, the fringe leaves (a decoder, strips and a corner) and the grafted decoders with their strips. -/
theorem PhysicalData.inl_mem_recordLabels {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {detached : List (List ℕ)} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} {items : ℕ → List HostItem} {grafts : List GraftedDecoder} {ribbonFace : ℕ → ℕ}
    (D : PhysicalData T M m hostIn legs detached physical old root stem fringe items grafts ribbonFace)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass) :
    ∀ v ∈ physical, ∀ l, v.1 = .inl l → l ∈ T.recordLabels := by
  intro v hv l hl
  have strip : ∀ (s : Bool) (prev : ℕ) (links : List StripLink), v ∈ linkNodes (T.strip s) prev links →
      l ∈ T.recordLabels := fun s prev links h => by
    rw [linkNodes_label _ prev links v h] at hl
    cases hl
    exact T.strip_mem_recordLabels s
  rcases List.mem_append.mp (D.phys.subset hv) with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, hv'⟩ := List.mem_flatMap.mp h
      rcases List.mem_append.mp hv' with h | h
      · exact strip _ _ _ h
      · obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.mp h
        have hdec := (D.leaves i hi f hf).1
        simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hvf
        rcases hvf with rfl | hvf | rfl
        · simp only [decoderNode, Sum.inl.injEq] at hl
          subst hl
          exact ReplayTable.decoder_mem_recordLabels hdec
        · exact strip _ _ _ hvf
        · simp only [cornerNode, Sum.inl.injEq] at hl
          subst hl
          exact T.corner_mem_recordLabels _
    · obtain ⟨g, hg, hvg⟩ := List.mem_flatMap.mp h
      have hdec := (D.graftWords g hg).1
      simp only [GraftedDecoder.nodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvg
      rcases hvg with hvg | rfl
      · exact strip _ _ _ hvg
      · simp only [decoderNode, Sum.inl.injEq] at hl
        subst hl
        exact ReplayTable.decoder_mem_recordLabels hdec
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
    exact absurd rfl (noPass _ hv)

/-- **The coupon labels of a state that writes the live map are labels of the record** (Section 14)
when no physical node
is a host passage: its corners carry the corner labels, its COPY nodes, attached or detached, the COPY label, its
physical nodes labels of the record and its old nodes old coupons. -/
theorem Shape.inl_mem_recordLabels {entrance : MacroState} {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs detached physical old) (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass) :
    ∀ v ∈ m.1.2.2, ∀ l, v.1 = .inl l → l ∈ T.recordLabels := by
  intro v hv l hl
  obtain ⟨root, stem, fringe, items, grafts, rf, D⟩ := shape.physicalClause
  have hv' := shape.nodes.subset hv
  simp only [List.mem_append, LiveMap.corners, LiveMap.copies, List.mem_map] at hv'
  rcases hv' with ((((⟨i, -, rfl⟩ | ⟨u, -, rfl⟩) | ⟨ls, -, rfl⟩) | hp) | ho)
  · simp only [cornerNode, Sum.inl.injEq] at hl
    subst hl
    unfold LiveMap.cornerLabel
    split
    · exact T.corner_mem_recordLabels true
    · exact T.corner_mem_recordLabels false
  · simp only [copyNode, Sum.inl.injEq] at hl
    subst hl
    exact T.copy_mem_recordLabels
  · simp only [copyNode, Sum.inl.injEq] at hl
    subst hl
    exact T.copy_mem_recordLabels
  · exact D.inl_mem_recordLabels noPass v hp l hl
  · rcases shape.oldNodes v ho with ⟨l', hl', e⟩ | ⟨recipe, e, -, -⟩
    · rw [hl] at e
      cases e
      exact T.mem_recordLabels_of_old hl'
    · rw [hl] at e
      cases e

end SymPlGH.Record.Direct
