module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyFork

/-!
# A planar fixed-palette Boolean copy spider

The unary seed has one exposed state, including for an isolated CSP
variable.  Each fork step consumes the last exposed state and adds two
new states.  The resulting open gadget has one more exposed port, all
on the right boundary shore.  In a CSP substitution one of these ports
is the marked variable state; the other ports follow the supplied
cyclic occurrence order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Source

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)

def BooleanFiniteCopySpider.stepFirst (n : ℕ) : Fin (n + 1 + 3) :=
  ⟨n, by omega⟩
open BooleanFiniteCopySpider

def stepSecond (n : ℕ) : Fin (n + 1 + 3) :=
  ⟨n + 1, by omega⟩

def stepThird (n : ℕ) : Fin (n + 1 + 3) :=
  (finRotate (n + 1 + 3)).symm (stepFirst n)

theorem stepFirst_ne_stepSecond (n : ℕ) :
    stepFirst n ≠ stepSecond n := by
  intro h
  have hv := congrArg Fin.val h
  simp [stepFirst, stepSecond] at hv

theorem stepThird_ne_stepFirst (n : ℕ) :
    stepThird n ≠ stepFirst n := by
  intro h
  have hpred :=
    (finRotate_symm_eq_iff_isCyclicPredecessor
      (stepFirst n) (stepFirst n)).mp h
  rcases hpred with hzero | hsucc
  · have hval := (stepFirst n).isLt
    dsimp [stepFirst] at hzero hval
    omega
  · dsimp [stepFirst] at hsucc
    omega

theorem stepThird_ne_stepSecond (n : ℕ) :
    stepThird n ≠ stepSecond n := by
  intro h
  have hpred :=
    (finRotate_symm_eq_iff_isCyclicPredecessor
      (stepFirst n) (stepSecond n)).mp h
  rcases hpred with hzero | hsucc
  · dsimp [stepFirst, stepSecond] at hzero
    omega
  · dsimp [stepFirst, stepSecond] at hsucc
    omega

theorem stepSecond_predecessor (n : ℕ) :
    (finRotate (n + 1 + 3)).symm (stepSecond n) =
      stepFirst n := by
  apply (finRotate_symm_eq_iff_isCyclicPredecessor
    (stepSecond n) (stepFirst n)).mpr
  right
  rfl

theorem stepFirst_word (n : ℕ) :
    Fin.append (fun _ : Fin (n + 1) => true)
      BooleanFiniteCopyResource.forkWord
        (stepFirst n) = true := by
  have h : stepFirst n =
      Fin.castAdd 3 (Fin.last n) := by
    apply Fin.ext
    rfl
  rw [h, Fin.append_left]

theorem stepSecond_word (n : ℕ) :
    Fin.append (fun _ : Fin (n + 1) => true)
      BooleanFiniteCopyResource.forkWord
        (stepSecond n) = false := by
  have h : stepSecond n =
      Fin.natAdd (n + 1) (0 : Fin 3) := by
    apply Fin.ext
    rfl
  rw [h, Fin.append_right]
  exact BooleanFiniteCopyResource.forkWord_zero

/-- A planar physical fork addition from `n+1` exposed copy states to
`n+2`.  The adjacent closure consumes the old last port and the fork
input; its other two ports become the new last two ports. -/
def stepOpen (n : ℕ)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => true)) :
    PaletteFormalBoundary palette
      (PaletteFormalBoundary.deleteBoundaryWord
        (Fin.append (fun _ : Fin (n + 1) => true)
          BooleanFiniteCopyResource.forkWord)
        (stepFirst n) (stepSecond n)
        (stepFirst_ne_stepSecond n)) :=
  (old.juxtapose (resource.forkBoundary palette)).closeAdjacentCanonical
    (stepFirst n) (stepSecond n) (stepThird n)
    (stepFirst_ne_stepSecond n)
    (stepThird_ne_stepFirst n)
    (stepThird_ne_stepSecond n)
    rfl
    (stepSecond_predecessor n)
    (by
      have hfirst : Fin.append (fun _ : Fin (n + 1) => true)
          (PaletteFormalBoundary.deleteBoundaryWord
            (Fin.append (fun _ : Fin 2 => false)
              (fun _ : Fin 3 => true)) 1 2 (by decide))
          (stepFirst n) = true := stepFirst_word n
      have hsecond : Fin.append (fun _ : Fin (n + 1) => true)
          (PaletteFormalBoundary.deleteBoundaryWord
            (Fin.append (fun _ : Fin 2 => false)
              (fun _ : Fin 3 => true)) 1 2 (by decide))
          (stepSecond n) = false := stepSecond_word n
      rw [hfirst, hsecond]
      decide)

/-- Deleting the glued old and fork input ports leaves only right-side
external ports, in the same cyclic order. -/
theorem stepWord_allTrue (n : ℕ) :
    PaletteFormalBoundary.deleteBoundaryWord
      (Fin.append (fun _ : Fin (n + 1) => true)
        BooleanFiniteCopyResource.forkWord)
      (stepFirst n) (stepSecond n)
      (stepFirst_ne_stepSecond n) =
        (fun _ : Fin (n + 1 + 3 - 2) => true) := by
  funext index
  let survivor :=
    (SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (stepFirst n) (stepSecond n)
      (stepFirst_ne_stepSecond n)).symm index
  change Fin.append (fun _ : Fin (n + 1) => true)
    BooleanFiniteCopyResource.forkWord survivor.val = true
  by_cases hleft : survivor.val.val < n + 1
  · let old : Fin (n + 1) := ⟨survivor.val.val, hleft⟩
    have hcast : survivor.val = Fin.castAdd 3 old := Fin.ext rfl
    rw [hcast, Fin.append_left]
  · let fork : Fin 3 := ⟨survivor.val.val - (n + 1), by
        have hbound := survivor.val.isLt
        omega⟩
    have hcast : survivor.val = Fin.natAdd (n + 1) fork := by
      apply Fin.ext
      dsimp [fork]
      omega
    rw [hcast, Fin.append_right]
    have hnonzero : fork ≠ 0 := by
      intro hzero
      have hsecond : survivor.val = stepSecond n := by
        calc
          survivor.val = Fin.natAdd (n + 1) fork := hcast
          _ = Fin.natAdd (n + 1) (0 : Fin 3) := by rw [hzero]
          _ = stepSecond n := Fin.ext rfl
      exact survivor.property.2 hsecond
    have hcases : fork = 1 ∨ fork = 2 := by
      have hval : fork.val ≠ 0 := by
        intro hzero
        exact hnonzero (Fin.ext hzero)
      have hbound := fork.isLt
      rcases (show fork.val = 1 ∨ fork.val = 2 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hcases with h | h
    · rw [h]
      exact BooleanFiniteCopyResource.forkWord_one
    · rw [h]
      exact BooleanFiniteCopyResource.forkWord_two

private theorem afterRemovingFirst_of_adjacent {m : ℕ}
    (first second : Fin (m + 2)) (hdistinct : first ≠ second)
    (position : ℕ) (hfirst : first.val = position)
    (hsecond : second.val = position + 1)
    (hposition : position < m + 1) :
    SymPlGH.Encoding.FinRemoval.afterRemovingFirst
      first second hdistinct = ⟨position, hposition⟩ := by
  apply (finSuccAboveEquiv first).injective
  simp only [SymPlGH.Encoding.FinRemoval.afterRemovingFirst,
    Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [finSuccAboveEquiv_apply]
  apply Fin.ext
  simp only [Fin.succAbove]
  split_ifs with hlt
  · have hlt' : position < first.val := hlt
    omega
  · simp [hsecond]

/-- The order-preserving deletion keeps the first `n` old boundary
positions and shifts the two fork outputs down by two. -/
private theorem stepSurvivor_val (n : ℕ)
    (index : Fin (n + 1 + 3 - 2)) :
    (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (stepFirst n) (stepSecond n)
      (stepFirst_ne_stepSecond n)).symm index).val).val =
      if index.val < n then index.val else index.val + 2 := by
  rw [SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct_symm_val,
    SymPlGH.Encoding.FinRemoval.removeTwoEquiv_symm_val]
  let first := SymPlGH.Encoding.FinRemoval.normaliseForTwo
    (stepFirst n) (stepSecond n) (stepFirst_ne_stepSecond n) (stepFirst n)
  let second := SymPlGH.Encoding.FinRemoval.normaliseForTwo
    (stepFirst n) (stepSecond n) (stepFirst_ne_stepSecond n) (stepSecond n)
  have hfirst : first.val = n := rfl
  have hsecond : second.val = n + 1 := rfl
  have hposition : n < (n + 1 + 3 - 2) + 1 := by omega
  have hdistinct : first ≠ second := by
    intro heq
    have hv := congrArg Fin.val heq
    omega
  have hafter :
      SymPlGH.Encoding.FinRemoval.afterRemovingFirst
        first second hdistinct = ⟨n, hposition⟩ :=
    afterRemovingFirst_of_adjacent first second hdistinct
      n hfirst hsecond hposition
  change (first.succAbove
    ((SymPlGH.Encoding.FinRemoval.afterRemovingFirst
      first second hdistinct).succAbove index)).val =
      if index.val < n then index.val else index.val + 2
  rw [hafter]
  by_cases hindex : index.val < n
  · have hinner : index.castSucc < (⟨n, hposition⟩ : Fin (n + 1 + 3 - 2 + 1)) := by
      exact Fin.lt_def.mpr (by simpa using hindex)
    rw [Fin.succAbove_of_castSucc_lt _ _ hinner]
    have houter : index.castSucc.castSucc < first := by
      exact Fin.lt_def.mpr (by simpa [hfirst] using hindex)
    rw [Fin.succAbove_of_castSucc_lt _ _ houter]
    simp [hindex]
  · have hinner : (⟨n, hposition⟩ : Fin (n + 1 + 3 - 2 + 1)) ≤ index.castSucc := by
      exact Fin.le_def.mpr (by simpa using Nat.le_of_not_gt hindex)
    rw [Fin.succAbove_of_le_castSucc _ _ hinner]
    have houter : first ≤ index.succ.castSucc := by
      apply Fin.le_def.mpr
      simp only [Fin.val_castSucc, Fin.val_succ, hfirst]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ houter]
    simp [hindex]

private theorem stepSurvivor_forward_val (n : ℕ)
    (old : {index : Fin (n + 1 + 3) //
      index ≠ stepFirst n ∧ index ≠ stepSecond n}) :
    (SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (stepFirst n) (stepSecond n)
      (stepFirst_ne_stepSecond n) old).val =
        if old.val.val < n then old.val.val else old.val.val - 2 := by
  let equivalence :=
    SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (stepFirst n) (stepSecond n)
      (stepFirst_ne_stepSecond n)
  have hfirst : old.val.val ≠ n := by
    intro h
    exact old.property.1 (Fin.ext (by simpa [stepFirst] using h))
  have hsecond : old.val.val ≠ n + 1 := by
    intro h
    exact old.property.2 (Fin.ext (by simpa [stepSecond] using h))
  let compressed : Fin (n + 1 + 3 - 2) :=
    ⟨if old.val.val < n then old.val.val else old.val.val - 2,
      by
        have hbound := old.val.isLt
        split_ifs <;> omega⟩
  have hinverse : (equivalence.symm compressed).val = old := by
    apply Fin.ext
    have hvalue := stepSurvivor_val n compressed
    change (equivalence.symm compressed).val.val = old.val.val
    rw [hvalue]
    dsimp [compressed]
    split_ifs <;> omega
  have hactual : equivalence.symm compressed = old :=
    Subtype.ext hinverse
  calc
    (equivalence old).val = compressed.val := by
      rw [← hactual, equivalence.apply_symm_apply]
    _ = if old.val.val < n then old.val.val else old.val.val - 2 := rfl

private def stepAssignment (n : ℕ)
    (assignment : Fin (n + 2) → Fin 2) (contracted : Fin 2) :
    Fin (n + 1 + 3) → Fin 2 :=
  SymPlGH.Diagram.HalfEdge.extendBoundaryAssignment
    (stepFirst n) (stepSecond n)
    ((assignment ∘ Fin.cast (by omega : n + 1 + 3 - 2 = n + 2)) ∘
      SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
        (stepFirst n) (stepSecond n)
        (stepFirst_ne_stepSecond n)) contracted

private theorem stepAssignment_first (n : ℕ)
    (assignment : Fin (n + 2) → Fin 2) (contracted : Fin 2) :
    stepAssignment n assignment contracted (stepFirst n) = contracted := by
  exact SymPlGH.Diagram.HalfEdge.extendBoundaryAssignment_first
    (stepFirst n) (stepSecond n) _ contracted

private theorem stepAssignment_second (n : ℕ)
    (assignment : Fin (n + 2) → Fin 2) (contracted : Fin 2) :
    stepAssignment n assignment contracted (stepSecond n) = contracted := by
  exact SymPlGH.Diagram.HalfEdge.extendBoundaryAssignment_second
    (stepFirst n) (stepSecond n) _ contracted

private theorem stepAssignment_surviving (n : ℕ)
    (assignment : Fin (n + 2) → Fin 2) (contracted : Fin 2)
    (old : Fin (n + 1 + 3))
    (hfirst : old ≠ stepFirst n) (hsecond : old ≠ stepSecond n) :
    stepAssignment n assignment contracted old =
      assignment ⟨if old.val < n then old.val else old.val - 2,
        by
          have hbound := old.isLt
          have _hf : old.val ≠ n := by
            intro heq
            exact hfirst (Fin.ext (by simpa [stepFirst] using heq))
          have _hs : old.val ≠ n + 1 := by
            intro heq
            exact hsecond (Fin.ext (by simpa [stepSecond] using heq))
          split_ifs <;> omega⟩ := by
  unfold stepAssignment
  rw [SymPlGH.Diagram.HalfEdge.extendBoundaryAssignment_surviving
    (stepFirst n) (stepSecond n) _ contracted ⟨old, hfirst, hsecond⟩]
  simp only [Function.comp_apply]
  congr 1
  apply Fin.ext
  simpa using stepSurvivor_forward_val n ⟨old, hfirst, hsecond⟩

private theorem stepAssignment_old (n : ℕ)
    (assignment : Fin (n + 2) → Fin 2) (contracted : Fin 2)
    (index : Fin (n + 1)) :
    stepAssignment n assignment contracted (Fin.castAdd 3 index) =
      if index.val = n then contracted else
        assignment ⟨index.val, by have := index.isLt; omega⟩ := by
  by_cases hlast : index.val = n
  · have hport : Fin.castAdd 3 index = stepFirst n :=
      Fin.ext (by simpa [stepFirst] using hlast)
    rw [hport, stepAssignment_first]
    simp [hlast]
  · have hfirst : Fin.castAdd 3 index ≠ stepFirst n := by
      intro heq
      exact hlast (by have hv := congrArg Fin.val heq; simpa [stepFirst] using hv)
    have hsecond : Fin.castAdd 3 index ≠ stepSecond n := by
      intro heq
      have hv := congrArg Fin.val heq
      have hbound := index.isLt
      dsimp [stepSecond] at hv
      omega
    rw [stepAssignment_surviving n assignment contracted
      (Fin.castAdd 3 index) hfirst hsecond]
    have hlt : index.val < n := by have := index.isLt; omega
    simp only [Fin.val_castAdd, ite_eq_left hlt, ite_eq_right hlast]

private theorem stepAssignment_fork_zero (n : ℕ)
    (assignment : Fin (n + 2) → Fin 2) (contracted : Fin 2) :
    stepAssignment n assignment contracted
      (Fin.natAdd (n + 1) (0 : Fin 3)) = contracted := by
  have hport : Fin.natAdd (n + 1) (0 : Fin 3) = stepSecond n := Fin.ext rfl
  rw [hport, stepAssignment_second]

private theorem stepAssignment_fork_one (n : ℕ)
    (assignment : Fin (n + 2) → Fin 2) (contracted : Fin 2) :
    stepAssignment n assignment contracted
      (Fin.natAdd (n + 1) (1 : Fin 3)) =
        assignment ⟨n, by omega⟩ := by
  have hfirst : Fin.natAdd (n + 1) (1 : Fin 3) ≠ stepFirst n := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [stepFirst] at hv
    omega
  have hsecond : Fin.natAdd (n + 1) (1 : Fin 3) ≠ stepSecond n := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [stepSecond] at hv
    omega
  rw [stepAssignment_surviving n assignment contracted _ hfirst hsecond]
  congr 1
  apply Fin.ext
  dsimp
  split_ifs <;> omega

private theorem stepAssignment_fork_two (n : ℕ)
    (assignment : Fin (n + 2) → Fin 2) (contracted : Fin 2) :
    stepAssignment n assignment contracted
      (Fin.natAdd (n + 1) (2 : Fin 3)) =
        assignment ⟨n + 1, by omega⟩ := by
  have hfirst : Fin.natAdd (n + 1) (2 : Fin 3) ≠ stepFirst n := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [stepFirst] at hv
    omega
  have hsecond : Fin.natAdd (n + 1) (2 : Fin 3) ≠ stepSecond n := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [stepSecond] at hv
    omega
  rw [stepAssignment_surviving n assignment contracted _ hfirst hsecond]
  congr 1
  apply Fin.ext
  dsimp
  split_ifs <;> omega

private theorem stepOpen_value (n : ℕ)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => true))
    (assignment : Fin (n + 1 + 3 - 2) → Fin 2) :
    (stepOpen palette resource n old).sourceValue assignment =
      SymPlGH.Diagram.HalfEdge.contractBoundaryPair
        (old.juxtapose (resource.forkBoundary palette)).sourceValue
        (stepFirst n) (stepSecond n)
        (assignment ∘
          SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            (stepFirst n) (stepSecond n)
            (stepFirst_ne_stepSecond n)) := by
  unfold stepOpen
  exact PaletteFormalBoundary.sourceValue_closeAdjacentCanonical
    _ _ _ _ _ _ _ _ _ _ assignment

/-- A physical planar copy extension with every surviving external
port on the right boundary shore. -/
def stepBoundary (n : ℕ)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => true)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => true) :=
  ((stepOpen palette resource n old).castPortCount (by omega)).relabelColour
    (by
      funext index
      simp only [Function.comp_apply, stepWord_allTrue])

/-- One fork step contracts its old last state with the fork input.
The two fork outputs become the last two external states. -/
theorem stepBoundary_value (n : ℕ)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => true))
    (assignment : Fin (n + 2) → Fin 2) :
    (stepBoundary palette resource n old).sourceValue assignment =
      ∑ contracted : Fin 2,
        old.sourceValue
          (fun index : Fin (n + 1) =>
            if index.val = n then contracted else
              assignment ⟨index.val, by have := index.isLt; omega⟩) *
        (resource.forkBoundary palette).sourceValue
          ![contracted, assignment ⟨n, by omega⟩,
            assignment ⟨n + 1, by omega⟩] := by
  unfold stepBoundary
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  rw [PaletteFormalBoundary.sourceValue_castPortCount]
  change (stepOpen palette resource n old).sourceValue
    (assignment ∘ Fin.cast (by omega : n + 1 + 3 - 2 = n + 2)) = _
  rw [stepOpen_value]
  simp only [
    SymPlGH.Diagram.HalfEdge.contractBoundaryPair,
    PaletteFormalBoundary.sourceValue_juxtapose,
    juxtaposeBoundaryTensor]
  change (∑ contracted : Fin 2,
    old.sourceValue (stepAssignment n assignment contracted ∘ Fin.castAdd 3) *
      (resource.forkBoundary palette).sourceValue
        (stepAssignment n assignment contracted ∘ Fin.natAdd (n + 1))) = _
  apply Finset.sum_congr rfl
  intro contracted _
  have hold : (stepAssignment n assignment contracted ∘ Fin.castAdd 3) =
      (fun index : Fin (n + 1) =>
        if index.val = n then contracted else
          assignment ⟨index.val, by have := index.isLt; omega⟩) := by
    funext index
    exact stepAssignment_old n assignment contracted index
  have hfork : (stepAssignment n assignment contracted ∘ Fin.natAdd (n + 1)) =
      ![contracted, assignment ⟨n, by omega⟩,
        assignment ⟨n + 1, by omega⟩] := by
    funext index
    fin_cases index
    · exact stepAssignment_fork_zero n assignment contracted
    · exact stepAssignment_fork_one n assignment contracted
    · exact stepAssignment_fork_two n assignment contracted
  rw [hold, hfork]

private theorem sum_boolean_selected (first second : Fin 2)
    (value : Fin 2 → K) :
    (∑ contracted : Fin 2,
      value contracted *
        (if contracted = first ∧ first = second then 1 else 0)) =
      if first = second then value first else 0 := by
  fin_cases first <;> fin_cases second <;> simp

/-- The fork enforces equality of its two exposed outputs and selects
the old last state. -/
theorem stepBoundary_value_selected (n : ℕ)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => true))
    (assignment : Fin (n + 2) → Fin 2) :
    (stepBoundary palette resource n old).sourceValue assignment =
      if assignment ⟨n, by omega⟩ = assignment ⟨n + 1, by omega⟩ then
        old.sourceValue
          (fun index : Fin (n + 1) =>
            if index.val = n then assignment ⟨n, by omega⟩ else
              assignment ⟨index.val, by have := index.isLt; omega⟩)
      else 0 := by
  rw [stepBoundary_value]
  have hfork (contracted : Fin 2) :
      (resource.forkBoundary palette).sourceValue
        ![contracted, assignment ⟨n, by omega⟩,
          assignment ⟨n + 1, by omega⟩] =
        if contracted = assignment ⟨n, by omega⟩ ∧
            assignment ⟨n, by omega⟩ =
              assignment ⟨n + 1, by omega⟩ then 1 else 0 := by
    simpa using resource.forkBoundary_value palette contracted
      (assignment ⟨n, by omega⟩)
      (assignment ⟨n + 1, by omega⟩)
  simp_rw [hfork]
  exact sum_boolean_selected (assignment ⟨n, by omega⟩)
    (assignment ⟨n + 1, by omega⟩) _

private theorem step_equal_iff (n : ℕ)
    (assignment : Fin (n + 2) → Fin 2) :
    (assignment ⟨n, by omega⟩ = assignment ⟨n + 1, by omega⟩ ∧
      ∀ index : Fin (n + 1),
        (if index.val = n then assignment ⟨n, by omega⟩ else
          assignment ⟨index.val, by have := index.isLt; omega⟩) =
            assignment ⟨n, by omega⟩) ↔
      ∀ index : Fin (n + 2),
        assignment index = assignment (Fin.last (n + 1)) := by
  constructor
  · rintro ⟨hjoin, hold⟩ index
    by_cases hlt : index.val < n
    · have hi := hold (⟨index.val, hlt.trans (Nat.lt_succ_self n)⟩ : Fin (n + 1))
      have heq : assignment index = assignment ⟨n, by omega⟩ := by
        have hne : index.val ≠ n := by omega
        simpa [hne] using hi
      calc
        assignment index = assignment ⟨n, by omega⟩ := heq
        _ = assignment (Fin.last (n + 1)) := by
          simpa [Fin.last] using hjoin
    · by_cases heq : index.val = n
      · have hindex : index = (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext heq
        rw [hindex]
        simpa [Fin.last] using hjoin
      · have hindex : index = Fin.last (n + 1) := by
          apply Fin.ext
          have hbound := index.isLt
          simp only [Fin.val_last]
          omega
        rw [hindex]
  · intro hall
    have hjoin : assignment ⟨n, by omega⟩ =
        assignment ⟨n + 1, by omega⟩ := by
      simpa [Fin.last] using hall (⟨n, by omega⟩ : Fin (n + 2))
    refine ⟨hjoin, ?_⟩
    intro index
    by_cases hlast : index.val = n
    · simp [hlast]
    · have hi : assignment ⟨index.val, by have := index.isLt; omega⟩ =
          assignment (Fin.last (n + 1)) := hall _
      simp only [ite_eq_right hlast]
      exact hi.trans (by simpa [Fin.last] using hjoin.symm)

/-- A fork step preserves the equality-tensor specification. -/
theorem stepBoundary_equal_value (n : ℕ)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => true))
    (hOld : ∀ oldAssignment : Fin (n + 1) → Fin 2,
      old.sourceValue oldAssignment =
        if ∀ index, oldAssignment index = oldAssignment (Fin.last n)
        then 1 else 0)
    (assignment : Fin (n + 2) → Fin 2) :
    (stepBoundary palette resource n old).sourceValue assignment =
      if ∀ index, assignment index = assignment (Fin.last (n + 1))
      then 1 else 0 := by
  rw [stepBoundary_value_selected]
  by_cases hjoin : assignment ⟨n, by omega⟩ =
      assignment ⟨n + 1, by omega⟩
  · simp only [ite_eq_left hjoin]
    rw [hOld]
    have hcondition :
        (∀ index : Fin (n + 1),
          (if index.val = n then assignment ⟨n, by omega⟩ else
            assignment ⟨index.val, by have := index.isLt; omega⟩) =
          (if (Fin.last n).val = n then assignment ⟨n, by omega⟩ else
            assignment ⟨(Fin.last n).val, by omega⟩)) ↔
        (∀ index : Fin (n + 2),
          assignment index = assignment (Fin.last (n + 1))) := by
      simpa [Fin.val_last, hjoin] using
        (step_equal_iff n assignment)
    by_cases hnew : ∀ index : Fin (n + 2),
        assignment index = assignment (Fin.last (n + 1))
    · have hold := hcondition.mpr hnew
      simp only [ite_eq_left hold, ite_eq_left hnew]
    · have hold : ¬∀ index : Fin (n + 1),
          (if index.val = n then assignment ⟨n, by omega⟩ else
            assignment ⟨index.val, by have := index.isLt; omega⟩) =
            (if (Fin.last n).val = n then assignment ⟨n, by omega⟩ else
              assignment ⟨(Fin.last n).val, by omega⟩) :=
        fun h => hnew (hcondition.mp h)
      simp only [ite_eq_right hold, ite_eq_right hnew]
  · simp only [ite_eq_right hjoin]
    have hfalse : ¬∀ index : Fin (n + 2),
        assignment index = assignment (Fin.last (n + 1)) := by
      intro hall
      exact hjoin ((step_equal_iff n assignment).mpr hall).1
    simp [hfalse]

/-- One marked state and `degree` ordered occurrence states are exposed
by an actual planar gadget using only the three fixed palette labels. -/
def spider : (degree : ℕ) →
    PaletteFormalBoundary palette
      (fun _ : Fin (degree + 1) => true)
  | 0 => resource.unaryBoundary palette
  | degree + 1 =>
      (stepBoundary palette resource degree
        (spider degree)).castPortCount (by omega)

/-- The physical planar spider is the equality tensor at every arity,
including the unary state marker for degree zero. -/
theorem spider_value (degree : ℕ)
    (assignment : Fin (degree + 1) → Fin 2) :
    (spider palette resource degree).sourceValue assignment =
      if ∀ index, assignment index = assignment (Fin.last degree)
      then 1 else 0 := by
  induction degree with
  | zero =>
      change (resource.unaryBoundary palette).sourceValue assignment = _
      rw [resource.unaryBoundary_value]
      have hall : ∀ index : Fin 1,
          assignment index = assignment (Fin.last 0) := by
        intro index
        fin_cases index
        rfl
      simp [hall]
  | succ n ih =>
      change ((stepBoundary palette resource n
        (spider palette resource n)).castPortCount (by omega)).sourceValue
          assignment = _
      rw [PaletteFormalBoundary.sourceValue_castPortCount]
      have h := stepBoundary_equal_value palette resource n
        (spider palette resource n) ih
        (assignment ∘ Fin.cast (by omega : n + 2 = (n + 1) + 1))
      simpa only [Function.comp_apply, Fin.cast_eq_self] using h

end SymPlGH.Bridge
