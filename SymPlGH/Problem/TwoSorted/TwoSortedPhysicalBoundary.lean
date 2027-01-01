module

public import SymPlGH.Problem.TwoSorted.TwoSortedSingleMomentBoundary
public import SymPlGH.Problem.TwoSorted.TwoSortedBoundaryDrawingBridge
public import SymPlGH.Problem.Native.NativeOrientedBoundary
public import SymPlGH.Problem.BoundaryFrameCoefficientExtension
public import SymPlGH.Problem.OrientedBinaryFrame
public import SymPlGH.Problem.ClosedBoundaryPairValue
public import SymPlGH.Problem.TypedBoundaryPadding
/-!
# Physical typed boundary values on a rectangular block

A rectangular input gives a sorted reading of the symmetric block.
Renumber the graph at the same exposed ports and reindex its
colourings by the two separate shores. This retains all edge
occurrences and the colour choices of private isolates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical Matrix BigOperators

namespace TwoSorted

open PlanarCounting.Statement SymPlGH

/-- The two values of the public sort tag, in shore order. -/
def boolShoreTag (side : Bool) : Fin 2 := if side then 1 else 0

/-- The Boolean shore tag is injective. -/
theorem boolShoreTag_injective : Function.Injective boolShoreTag := by
  intro left right
  cases left <;> cases right <;> simp [boolShoreTag]

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d n : ℕ}
    (D : TwinPhaseCompletionData field l r c d) {word : Fin n → Bool}

/-- The native colour tag of a sum colour is the tag of its shore. -/
@[simp] theorem nativeColourTag_finSumFinEquiv (x : Fin l ⊕ Fin r) :
    nativeColourTag (finSumFinEquiv x) = boolShoreTag (shoreSide x) := by
  rcases x with a | b
  · change (if colourSide (Fin.castAdd r a) then 1 else 0) = boolShoreTag false
    simp [boolShoreTag]
  · change (if colourSide (Fin.natAdd l b) then 1 else 0) = boolShoreTag true
    simp [boolShoreTag]

/-- A pair of left and right colourings as one shore-typed colouring. -/
def shoredAssignment {A B : Type} (a : (A → Fin l) × (B → Fin r)) :
    A ⊕ B → Fin l ⊕ Fin r := Sum.elim (Sum.inl ∘ a.1) (Sum.inr ∘ a.2)

theorem shoredAssignment_side {A B : Type} (a : (A → Fin l) × (B → Fin r)) (v : A ⊕ B) :
    shoreSide (shoredAssignment a v) = shoreSide v := by
  cases v <;> rfl

/-- Pairs of left and right colourings correspond to native colourings respecting the shores. -/
def shoredAssignmentEquiv {A B : Type} :
    ((A → Fin l) × (B → Fin r)) ≃
      {f : A ⊕ B → Fin (l+r) // ∀ v, nativeColourTag (f v) = boolShoreTag (shoreSide v)} := by
  refine Equiv.ofBijective (fun a => ⟨finSumFinEquiv ∘ shoredAssignment a,?_⟩) ⟨?_,?_⟩
  · intro v
    rw [Function.comp_apply,nativeColourTag_finSumFinEquiv,shoredAssignment_side]
  · intro a b eq
    have read := congrArg Subtype.val eq
    apply Prod.ext
    · funext v
      exact Sum.inl.inj (finSumFinEquiv.injective (congr_fun read (.inl v)))
    · funext v
      exact Sum.inr.inj (finSumFinEquiv.injective (congr_fun read (.inr v)))
  · intro target
    have side (v : A ⊕ B) : shoreSide (finSumFinEquiv.symm (target.val v)) = shoreSide v := by
      apply boolShoreTag_injective
      simpa only [← nativeColourTag_finSumFinEquiv,Equiv.apply_symm_apply] using target.property v
    have left (v : A) : ∃ i : Fin l, Sum.inl i = finSumFinEquiv.symm (target.val (.inl v)) := by
      rcases h : finSumFinEquiv.symm (target.val (.inl v)) with a | b
      · exact ⟨a,rfl⟩
      · have contradiction := side (.inl v)
        rw [h] at contradiction
        cases contradiction
    have right (v : B) : ∃ i : Fin r, Sum.inr i = finSumFinEquiv.symm (target.val (.inr v)) := by
      rcases h : finSumFinEquiv.symm (target.val (.inr v)) with a | b
      · have contradiction := side (.inr v)
        rw [h] at contradiction
        cases contradiction
      · exact ⟨b,rfl⟩
    refine ⟨(fun v => Classical.choose (left v),fun v => Classical.choose (right v)),Subtype.ext ?_⟩
    funext v
    apply finSumFinEquiv.symm.injective
    cases v with
    | inl v =>
      simpa only [Function.comp_apply,shoredAssignment,Equiv.symm_apply_apply,Sum.elim_inl] using
        Classical.choose_spec (left v)
    | inr v =>
      simpa only [Function.comp_apply,shoredAssignment,Equiv.symm_apply_apply,Sum.elim_inr] using
        Classical.choose_spec (right v)

/-- The boundary weight is the product of the pin weights. -/
theorem weight_of_pinProducts {K : Type} [CommSemiring K] {g : GraphCode}
    (ports : Fin n ↪ ShoreVertices g) (colour : Fin n → Fin l ⊕ Fin r)
    (fits : ∀ i, shoreSide (colour i) = shoreSide (ports i))
    (a : (Fin g.leftVertices → Fin l) × (Fin g.rightVertices → Fin r)) :
    ((∏ v, pinIndicator (F := K) (boundaryLeftPin ports colour v) (a.1 v)) *
      ∏ v, pinIndicator (F := K) (boundaryRightPin ports colour v) (a.2 v)) =
      ∏ i, if shoredAssignment a (ports i) = colour i then (1 : K) else 0 := by
  let weight (v : ShoreVertices g) (x : Fin l ⊕ Fin r) : K :=
    if shoredAssignment a v = x then 1 else 0
  calc
    _ = ∏ v : ShoreVertices g, ((portState ports colour v).map (weight v)).getD 1 := by
      rw [Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        by_cases hit : Sum.inl v ∈ Set.range ports
        · obtain ⟨i,atPort⟩ := hit
          have h := fits i
          rw [atPort] at h
          have read : portState ports colour (.inl v) = some (colour i) :=
            atPort ▸ portState_atPort ports colour i
          unfold boundaryLeftPin
          rw [read]
          rcases hc : colour i with x | x
          · simp [leftState,pinIndicator,weight,shoredAssignment]
          · simp [hc,shoreSide] at h
        · have empty : portState ports colour (.inl v) = none := by
            simp [portState,Set.mem_range] at hit ⊢
            exact hit
          unfold boundaryLeftPin
          rw [empty]
          rfl
      · apply Finset.prod_congr rfl
        intro v _
        by_cases hit : Sum.inr v ∈ Set.range ports
        · obtain ⟨i,atPort⟩ := hit
          have h := fits i
          rw [atPort] at h
          have read : portState ports colour (.inr v) = some (colour i) :=
            atPort ▸ portState_atPort ports colour i
          unfold boundaryRightPin
          rw [read]
          rcases hc : colour i with x | x
          · simp [hc,shoreSide] at h
          · simp [rightState,pinIndicator,weight,shoredAssignment]
        · have empty : portState ports colour (.inr v) = none := by
            simp [portState,Set.mem_range] at hit ⊢
            exact hit
          unfold boundaryRightPin
          rw [empty]
          rfl
    _ = _ := prod_portState ports colour weight

variable [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

end TwinPhaseCompletionData
end TwoSorted
end SymPlGH
