module

public import SymPlGH.Bridge.Palette.PaletteLastFirstJoin
public import SymPlGH.Encoding.IndexRemovalCorrectness
public import SymPlGH.Core.Finite.FiniteCopyFanParallelContraction

/-!
# Exact value of the ordered last-to-first join

The canonical two-port deletion has an explicit assignment map. The
physical join therefore evaluates by one sum over the common label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

/-- The canonical middle-pair survivor map inserts the same contracted
label at the two adjacent ports and leaves both blocks in order. -/
theorem lastFirstJoin_extendedAssignment
    (a b : ℕ) (left : Fin a → Domain d)
    (right : Fin b → Domain d) (x : Domain d) :
    extendBoundaryAssignment
        (middlePairFirst a b) (middlePairSecond a b)
        ((Fin.append left right) ∘
          Fin.cast (by omega : ((a+b)+2)-2 = a+b) ∘
          removeTwoEquivOfDistinct
            (middlePairFirst a b) (middlePairSecond a b)
            (middlePair_distinct a b)) x ∘
      Fin.cast (by omega : (a+1)+(b+1) = (a+b)+2) =
    Fin.append (Fin.snoc left x) (Fin.cons x right) := by
  classical
  let first := middlePairFirst a b
  let second := middlePairSecond a b
  let deletion := removeTwoEquivOfDistinct first second
    (middlePair_distinct a b)
  funext j
  let jNew : Fin ((a+b)+2) :=
    Fin.cast (by omega : (a+1)+(b+1) = (a+b)+2) j
  by_cases hfirst : jNew = first
  · have hj : j = Fin.castAdd (b+1) (Fin.last a) :=
      Fin.ext (by simpa [jNew, first, middlePairFirst] using congrArg Fin.val hfirst)
    change extendBoundaryAssignment first second
      ((Fin.append left right) ∘
        Fin.cast (by omega : ((a+b)+2)-2 = a+b) ∘ deletion)
      x jNew = _
    rw [hfirst, extendBoundaryAssignment_first, hj,
      Fin.append_left, Fin.snoc_last]
  by_cases hsecond : jNew = second
  · have hj : j = Fin.natAdd (a+1) (0 : Fin (b+1)) :=
      Fin.ext (by simpa [jNew, second, middlePairSecond] using congrArg Fin.val hsecond)
    change extendBoundaryAssignment first second
      ((Fin.append left right) ∘
        Fin.cast (by omega : ((a+b)+2)-2 = a+b) ∘ deletion)
      x jNew = _
    rw [hsecond, extendBoundaryAssignment_second, hj,
      Fin.append_right]
    simp
  have hsurv := extendBoundaryAssignment_surviving
    (domainCardinality := d) first second
    ((Fin.append left right) ∘
      Fin.cast (by omega : ((a+b)+2)-2 = a+b) ∘ deletion)
    x ⟨jNew, hfirst, hsecond⟩
  change extendBoundaryAssignment first second
    ((Fin.append left right) ∘
      Fin.cast (by omega : ((a+b)+2)-2 = a+b) ∘ deletion)
    x jNew = _
  rw [hsurv]
  have hjfirst : j.val ≠ a := by
    intro h
    exact hfirst (Fin.ext (by simpa [jNew, first, middlePairFirst] using h))
  have hjsecond : j.val ≠ a+1 := by
    intro h
    exact hsecond (Fin.ext (by simpa [jNew, second, middlePairSecond] using h))
  by_cases hleft : j.val < a
  · let i : Fin a := ⟨j.val, hleft⟩
    have hcompressed :
        Fin.cast (by omega : ((a+b)+2)-2 = a+b)
          (deletion ⟨jNew, hfirst, hsecond⟩) =
            Fin.castAdd b i := by
      apply Fin.ext
      change (deletion ⟨jNew, hfirst, hsecond⟩).val = i.val
      unfold deletion
      rw [SymPlGH.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val]
      change j.val - ((if a < j.val then 1 else 0) +
        (if a+1 < j.val then 1 else 0)) = j.val
      simp [show ¬a < j.val by omega,
        show ¬a+1 < j.val by omega]
    simp only [Function.comp_apply]
    rw [hcompressed]
    have hj : j = Fin.castAdd (b+1) i.castSucc := Fin.ext rfl
    rw [hj, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
  · have hright : a+1 < j.val := by omega
    let i : Fin b := ⟨j.val-(a+2), by omega⟩
    have hcompressed :
        Fin.cast (by omega : ((a+b)+2)-2 = a+b)
          (deletion ⟨jNew, hfirst, hsecond⟩) =
            Fin.natAdd a i := by
      apply Fin.ext
      change (deletion ⟨jNew, hfirst, hsecond⟩).val = a+i.val
      unfold deletion
      rw [SymPlGH.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val]
      change j.val - ((if a < j.val then 1 else 0) +
        (if a+1 < j.val then 1 else 0)) =
          a + (j.val-(a+2))
      simp [show a < j.val by omega, hright]
      omega
    simp only [Function.comp_apply]
    rw [hcompressed]
    have hj : j = Fin.natAdd (a+1) i.succ := Fin.ext (by simp [i]; omega)
    rw [hj, Fin.append_right, Fin.append_right]
    simp

/-- The physical join is exactly a one-label contraction of its two
source tables, with the surviving ports in concatenated order. -/
theorem lastFirstJoin_value {a b : ℕ} (ha : 0 < a)
    (palette : Palette F d)
    (headWord : Fin a → Bool) (suffix : Fin b → Bool)
    (first : PaletteFormalBoundary palette (Fin.snoc headWord false))
    (second : PaletteFormalBoundary palette (Fin.cons true suffix))
    (left : Fin a → Domain d) (right : Fin b → Domain d) :
    (lastFirstJoin ha palette headWord suffix first second).sourceValue
      (Fin.append left right) =
      ∑ x : Domain d,
        first.sourceValue (Fin.snoc left x) *
          second.sourceValue (Fin.cons x right) := by
  unfold lastFirstJoin
  unfold PaletteFormalBoundary.closeMiddleCanonical
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro x _
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount,
    PaletteFormalBoundary.sourceValue_juxtapose]
  change juxtaposeBoundaryTensor (a+1) (b+1)
    first.sourceValue second.sourceValue
      ((extendBoundaryAssignment
        (middlePairFirst a b) (middlePairSecond a b)
        ((Fin.append left right) ∘
          Fin.cast (by omega : ((a+b)+2)-2 = a+b) ∘
          removeTwoEquivOfDistinct
            (middlePairFirst a b) (middlePairSecond a b)
            (middlePair_distinct a b)) x) ∘
        Fin.cast (by omega : (a+1)+(b+1) = (a+b)+2)) = _
  rw [lastFirstJoin_extendedAssignment]
  unfold juxtaposeBoundaryTensor
  have hleft :
      (Fin.append (Fin.snoc left x) (Fin.cons x right)) ∘
        Fin.castAdd (b+1) = Fin.snoc left x := by
    funext i
    simp
  have hright :
      (Fin.append (Fin.snoc left x) (Fin.cons x right)) ∘
        Fin.natAdd (a+1) = Fin.cons x right := by
    funext i
    simp
  rw [hleft, hright]

/-- Joining two unit-weight copy boundaries along one physical edge
gives the unit-weight copy boundary on the surviving ports. -/
theorem lastFirstJoin_copyTable {a b : ℕ} (ha : 0 < a)
    (palette : Palette F d)
    (headWord : Fin a → Bool) (suffix : Fin b → Bool)
    (first : PaletteFormalBoundary palette (Fin.snoc headWord false))
    (second : PaletteFormalBoundary palette (Fin.cons true suffix))
    (hfirst : ∀ assignment : Fin (a+1) → Domain d,
      first.sourceValue assignment =
        if ∃ v : Domain d, assignment = (fun _ => v)
        then (1 : F) else 0)
    (hsecond : ∀ assignment : Fin (b+1) → Domain d,
      second.sourceValue assignment =
        if ∃ v : Domain d, assignment = (fun _ => v)
        then (1 : F) else 0)
    (assignment : Fin (a+b) → Domain d) :
    (lastFirstJoin ha palette headWord suffix first second).sourceValue
      assignment =
        if ∃ v : Domain d, assignment = (fun _ => v)
        then (1 : F) else 0 := by
  let left : Fin a → Domain d := assignment ∘ Fin.castAdd b
  let right : Fin b → Domain d := assignment ∘ Fin.natAdd a
  have hsplit : Fin.append left right = assignment :=
    Fin.append_castAdd_natAdd
  rw [← hsplit, lastFirstJoin_value]
  simp_rw [hfirst, hsecond,
    SymPlGH.Core.snoc_copy_iff,
    SymPlGH.Core.cons_copy_iff]
  have hsum := SymPlGH.Core.parallel_copy_sum (K := F)
    ha left right
  by_cases hex : ∃ v : Domain d,
      Fin.append left right = (fun _ => v)
  · simp only [ite_eq_left hex] at hsum ⊢
    exact hsum
  · simp only [ite_eq_right hex] at hsum ⊢
    exact hsum

end SymPlGH.Bridge
