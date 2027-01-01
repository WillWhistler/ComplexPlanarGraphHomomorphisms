module

public import SymPlGH.Paper.RealHadamard.PrefixSumsFlat

/-!
# The reading orders and the zero case

For Lemma 49.4: the four stages. The word bits are read in the dual-tree order of the flat
graph (`orderW`), the labels in reverse elimination order of the greedy run of the flat graph,
completed by the vertices it does not remove (`orderC`); both list every vertex once.

If some vertex has a degree at which every zero-word moment of its shore vanishes
(`ZeroCase`), every prefix sum of the word and label stages is zero. Otherwise, when odd degrees
have vanishing moments, every degree is even and the greedy run removes every vertex
(`exists_fullRun`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open scoped BigOperators

/-! ### Orders -/

/-- A list completed by the numbers below `N` it misses. -/
def completeOrder (N : ℕ) (o : List ℕ) : List ℕ := o ++ (List.range N).filter fun v => v ∉ o

theorem completeOrder_perm {N : ℕ} {o : List ℕ} (hnd : o.Nodup) (hlt : ∀ v ∈ o, v < N) :
    (completeOrder N o).Perm (List.range N) := by
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun v => ?_
  · refine List.nodup_append.mpr ⟨hnd, (List.nodup_range).filter _, fun a ha b hb hab => ?_⟩
    subst hab
    simp only [List.mem_filter, decide_eq_true_eq] at hb
    exact hb.2 ha
  · simp only [completeOrder, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact hlt v h
      · exact h.1
    · intro h
      by_cases hv : v ∈ o
      · exact Or.inl hv
      · exact Or.inr ⟨h, hv⟩

theorem completeOrder_eq {N : ℕ} {o : List ℕ} (hall : ∀ v < N, v ∈ o) : completeOrder N o = o := by
  unfold completeOrder
  rw [List.filter_eq_nil_iff.mpr fun v hv => by
    simp only [decide_eq_true_eq, not_not]
    exact hall v (List.mem_range.mp hv), List.append_nil]

variable (g : PlaneInput)

/-- The order of the word stage: the dual-tree order of the flat graph. -/
def orderW : List ℕ := (globalOrderProgram schedulePrograms).run (flatPlane g)

/-- The order of the label stage: reverse elimination order of the greedy run of the flat graph,
completed by the vertices it does not remove. -/
def orderC : List ℕ :=
  completeOrder (g.val.leftVertices + g.val.rightVertices)
    (codeOrder (greedyRun (g.val.leftVertices + g.val.rightVertices) (flatCode g.val).edges))

theorem orderW_perm : (orderW g).Perm (List.range (g.val.leftVertices + g.val.rightVertices)) :=
  isReadingOrder_globalOrder component_split schedule_read_spec (flatPlane g)

/-- The greedy run of the flat graph is the code of a legal run. -/
theorem exists_greedyRun :
    ∃ ss : List (EulerStep (Fin (flatCode g.val).vertices) (Fin (flatCode g.val).edges.length)),
      greedyRun (flatCode g.val).vertices (flatCode g.val).edges = ss.map EulerStep.code ∧
        FlatState.LegalRun ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property)))
          FlatState.initial ss ∧
        ∀ side : Fin (flatCode g.val).vertices → Bool,
          ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property))).IsPlane →
          ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property))).ProperSide side →
          (∀ v, Even (degree ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property))) v)) →
            (FlatState.initial.run ss : FlatState _ _).alive = ∅ :=
  greedyRun_spec (hg := flatCode_valid (Classical.choose g.property))

theorem orderC_perm : (orderC g).Perm (List.range (g.val.leftVertices + g.val.rightVertices)) := by
  obtain ⟨ss, hcode, hss, -⟩ := exists_greedyRun g
  unfold orderC
  change completeOrder _ (codeOrder (greedyRun (flatCode g.val).vertices (flatCode g.val).edges)) |>.Perm _
  rw [hcode, codeOrder_map]
  exact completeOrder_perm ((readingOrder_nodup hss).map Fin.val_injective)
    (fun v hv => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
      exact w.2)

/-! ### The zero case -/

variable {F : ExactFieldPresentation} {l' r' q : ℕ} (D : TwinPhaseCompletionData F l' r' q q)

/-- The zero-word moment of class `c` at the degree of a vertex of either shore. -/
def vertexMoment (v : Fin g.val.leftVertices ⊕ Fin g.val.rightVertices) (c : Fin q) : F.K :=
  match v with
  | .inl _ => zeroMoment D.leftClass D.leftPhase c ((sideGraph (edgeLeft g) (edgeRight g)).degree v)
  | .inr _ => zeroMoment D.rightClass D.rightPhase c ((sideGraph (edgeLeft g) (edgeRight g)).degree v)

/-- **The zero case**: some vertex has a degree at which every zero-word moment of its shore
vanishes. -/
def ZeroCase : Prop := ∃ v, ∀ c, vertexMoment g D v c = 0

instance : Decidable (ZeroCase g D) := by unfold ZeroCase; exact Classical.dec _

theorem sheetSum_eq_zero_of_zeroCase (h : ZeroCase g D)
    (AL : Fin g.val.leftVertices → Fin q → Prop) (AR : Fin g.val.rightVertices → Fin q → Prop)
    [∀ a, DecidablePred (AL a)] [∀ b, DecidablePred (AR b)] :
    sheetSum (edgeLeft g) (edgeRight g) D AL AR = 0 := by
  obtain ⟨v, hv⟩ := h
  cases v with
  | inl a => exact sheetSum_eq_zero_left D _ _ AL AR a hv
  | inr b => exact sheetSum_eq_zero_right D _ _ AL AR b hv

/-- **Outside the zero case every degree is even**, when odd degrees have vanishing zero-word
moments on both shores. -/
theorem even_of_not_zeroCase
    (hodd : ∀ d, Odd d → ∀ c, zeroMoment D.leftClass D.leftPhase c d = 0 ∧
      zeroMoment D.rightClass D.rightPhase c d = 0)
    (h : ¬ ZeroCase g D) (v : Fin (flatCode g.val).vertices) :
    Even (degree ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property))) v) := by
  rw [degree_eq_degree, ← degree_flat]
  by_contra hne
  apply h
  refine ⟨flatVertexEquiv g v, fun c => ?_⟩
  have hodd' := hodd _ (Nat.not_even_iff_odd.mp hne) c
  unfold vertexMoment
  split
  · exact hodd'.1
  · exact hodd'.2

/-- **Outside the zero case the greedy run removes every vertex.** -/
theorem exists_fullRun
    (hodd : ∀ d, Odd d → ∀ c, zeroMoment D.leftClass D.leftPhase c d = 0 ∧
      zeroMoment D.rightClass D.rightPhase c d = 0)
    (h : ¬ ZeroCase g D) :
    ∃ ss : List (EulerStep (Fin (flatCode g.val).vertices) (Fin (flatCode g.val).edges.length)),
      greedyRun (flatCode g.val).vertices (flatCode g.val).edges = ss.map EulerStep.code ∧
        FlatState.LegalRun ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property)))
          FlatState.initial ss ∧
        (FlatState.initial.run ss : FlatState _ _).alive = ∅ := by
  obtain ⟨ss, hcode, hss, hfull⟩ := exists_greedyRun g
  refine ⟨ss, hcode, hss, hfull (flatSide g.val) ?_ (flatSide_proper (Classical.choose g.property))
    (even_of_not_zeroCase g D hodd h)⟩
  obtain ⟨_, hp⟩ := (flatPlane g).property
  exact hp

/-- Outside the zero case, the order of the label stage is the reading order of the full run. -/
theorem orderC_eq_of_full
    {ss : List (EulerStep (Fin (flatCode g.val).vertices) (Fin (flatCode g.val).edges.length))}
    (hcode : greedyRun (flatCode g.val).vertices (flatCode g.val).edges = ss.map EulerStep.code)
    (hss : FlatState.LegalRun ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property)))
      FlatState.initial ss)
    (hfull : (FlatState.initial.run ss : FlatState _ _).alive = ∅) :
    orderC g = (readingOrder ss).map Fin.val := by
  unfold orderC
  change completeOrder _ (codeOrder (greedyRun (flatCode g.val).vertices (flatCode g.val).edges)) = _
  rw [hcode, codeOrder_map]
  exact completeOrder_eq fun v hv =>
    List.mem_map.mpr ⟨⟨v, hv⟩, mem_readingOrder hss hfull _, rfl⟩

end SymPlGH.Paper.RealHadamard
