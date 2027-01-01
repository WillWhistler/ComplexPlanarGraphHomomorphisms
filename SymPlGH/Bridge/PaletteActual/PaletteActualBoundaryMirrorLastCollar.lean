module

public import SymPlGH.Bridge.Palette.PaletteHadamardClosingFaithful
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.Palette.PaletteAdjacentMiddlePairIndex
public import SymPlGH.Bridge.BinaryLastJoinKernel

/-!
# A mixed-boundary one-port equality collar

For a source with at least two boundary ports, join its final port to
one port of an actual binary equality cap on the opposite shore. The
remaining cap port replaces the source's last port. This is an actual
planar operation for an arbitrary mixed source word. Its exact value
and ordered output word are proved below.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

def lastCollarThird (n : ℕ) : Fin ((n + 2) + 2) :=
  ⟨n, by omega⟩

theorem lastCollarThird_ne_first (n : ℕ) :
    lastCollarThird n ≠ middlePairFirst (n + 1) 1 := by
  intro h
  have hv := congrArg Fin.val h
  simp [lastCollarThird, middlePairFirst] at hv

theorem lastCollarThird_ne_second (n : ℕ) :
    lastCollarThird n ≠ middlePairSecond (n + 1) 1 := by
  intro h
  have hv := congrArg Fin.val h
  simp [lastCollarThird, middlePairSecond] at hv
  omega

theorem lastCollarFirst_predecessor (n : ℕ) :
    (finRotate ((n + 2) + 2)).symm
        (middlePairFirst (n + 1) 1) = lastCollarThird n := by
  apply (finRotate ((n + 2) + 2)).injective
  rw [(finRotate ((n + 2) + 2)).apply_symm_apply]
  apply Fin.ext
  have hlt : (lastCollarThird n).val < (n + 2) + 2 - 1 := by
    simp [lastCollarThird]
  rw [finRotate_apply, Fin.val_add_one_of_lt hlt]
  rfl

theorem lastCollarSecond_predecessor (n : ℕ) :
    (finRotate ((n + 2) + 2)).symm
        (middlePairSecond (n + 1) 1) =
      middlePairFirst (n + 1) 1 := by
  apply (finRotate ((n + 2) + 2)).injective
  rw [(finRotate ((n + 2) + 2)).apply_symm_apply]
  apply Fin.ext
  have hlt : (middlePairFirst (n + 1) 1).val <
      (n + 2) + 2 - 1 := by
    simp [middlePairFirst]
  rw [finRotate_apply, Fin.val_add_one_of_lt hlt]
  rfl

theorem lastCollar_joinColour
    (n : ℕ) (word : Fin (n + 2) → Bool) :
    (Fin.append word
      (fun _ : Fin 2 => !word (Fin.last (n + 1))))
        (middlePairFirst (n + 1) 1) ≠
      (Fin.append word
        (fun _ : Fin 2 => !word (Fin.last (n + 1))))
          (middlePairSecond (n + 1) 1) := by
  have hfirst : middlePairFirst (n + 1) 1 =
      Fin.castAdd 2 (Fin.last (n + 1)) := Fin.ext rfl
  have hsecond : middlePairSecond (n + 1) 1 =
      Fin.natAdd (n + 2) (0 : Fin 2) := Fin.ext rfl
  rw [hfirst, hsecond, Fin.append_left, Fin.append_right]
  cases word (Fin.last (n + 1)) <;> decide

/-- Closing the host's last port against the cap's first port leaves
the initial word unchanged and flips only its final shore. -/
theorem lastCollar_deleted_word
    (n : ℕ) (word : Fin (n + 2) → Bool) :
    PaletteFormalBoundary.deleteBoundaryWord
        (Fin.append word
          (fun _ : Fin 2 => !word (Fin.last (n + 1))))
        (middlePairFirst (n + 1) 1)
        (middlePairSecond (n + 1) 1)
        (middlePair_distinct (n + 1) 1) =
      Fin.snoc (Fin.init word) (!word (Fin.last (n + 1))) := by
  funext port
  have hdel := deleteBoundaryWord_middlePair (n + 1) 1
    (Fin.append word
      (fun _ : Fin 2 => !word (Fin.last (n + 1)))) port
  rw [hdel]
  cases port using Fin.lastCases with
  | last =>
      have hindex : middlePairExpanded (n + 1) 1
          (Fin.last (n + 1)) =
          Fin.natAdd (n + 2) (1 : Fin 2) := by
        apply Fin.ext
        simp [middlePairExpanded]
      rw [hindex, Fin.append_right]
      simp
  | cast index =>
      have hindex : middlePairExpanded (n + 1) 1
          index.castSucc = Fin.castAdd 2 index.castSucc := by
        apply Fin.ext
        simp [middlePairExpanded, index.isLt]
      rw [hindex, Fin.append_left]
      simp only [Fin.snoc_castSucc]
      rfl

/-- Physically attach an actual opposite-shore binary cap to the
last port of an arbitrary mixed-word boundary of width at least two.
The canonical output word is the deletion of the joined pair. -/
noncomputable def PaletteFormalBoundary.attachEqualityCapLast
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => !word (Fin.last (n + 1)))) :
    PaletteFormalBoundary palette
      (PaletteFormalBoundary.deleteBoundaryWord
        (Fin.append word
          (fun _ : Fin 2 => !word (Fin.last (n + 1))))
        (middlePairFirst (n + 1) 1)
        (middlePairSecond (n + 1) 1)
        (middlePair_distinct (n + 1) 1)) :=
  (host.juxtapose cap).closeAdjacentCanonical
    (middlePairFirst (n + 1) 1)
    (middlePairSecond (n + 1) 1)
    (lastCollarThird n)
    (middlePair_distinct (n + 1) 1)
    (lastCollarThird_ne_first n)
    (lastCollarThird_ne_second n)
    (lastCollarFirst_predecessor n)
    (lastCollarSecond_predecessor n)
    (lastCollar_joinColour n word)

/-- The collar contracts exactly the host's final port against the
cap's first port. Its other cap port is the new final boundary port;
there is no scalar normalization or boundary permutation. -/
theorem PaletteFormalBoundary.sourceValue_attachEqualityCapLast
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => !word (Fin.last (n + 1))))
    (assignment : Fin (n + 1) → Domain d)
    (surviving : Domain d) :
    (host.attachEqualityCapLast cap).sourceValue
        ((Fin.snoc assignment surviving) ∘
          Fin.cast (show ((n + 2) + 2) - 2 = n + 2 by omega)) =
      ∑ contracted : Domain d,
        host.sourceValue (Fin.snoc assignment contracted) *
          cap.sourceValue ![contracted, surviving] := by
  rw [PaletteFormalBoundary.attachEqualityCapLast,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical,
    PaletteFormalBoundary.sourceValue_juxtapose]
  exact BinaryLastJoin.kernel host.sourceValue cap.sourceValue
    assignment surviving

/-- Repackage the physical collar at the explicit flipped-last-port
word. This does not change its gadget or numerical value. -/
noncomputable def PaletteFormalBoundary.turnLastByCap
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => !word (Fin.last (n + 1)))) :
    PaletteFormalBoundary palette
      (Fin.snoc (Fin.init word)
        (!word (Fin.last (n + 1)))) :=
  (host.attachEqualityCapLast cap).relabelColour
    (lastCollar_deleted_word n word)

/-- Exact value kernel after normalizing the output word. -/
theorem PaletteFormalBoundary.sourceValue_turnLastByCap_apply
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => !word (Fin.last (n + 1))))
    (assignment : Fin (n + 2) → Domain d) :
    (host.turnLastByCap cap).sourceValue assignment =
      ∑ contracted : Domain d,
        host.sourceValue (Fin.snoc (Fin.init assignment) contracted) *
          cap.sourceValue ![contracted,
            assignment (Fin.last (n + 1))] := by
  have h := host.sourceValue_attachEqualityCapLast cap
    (Fin.init assignment) (assignment (Fin.last (n + 1)))
  have hcast :
      (Fin.cast (show ((n + 2) + 2) - 2 = n + 2 by omega) :
        Fin (((n + 2) + 2) - 2) → Fin (n + 2)) = id := by
    funext port
    rfl
  have hboundary :
      (Fin.snoc (Fin.init assignment)
          (assignment (Fin.last (n + 1)))) ∘
        Fin.cast (show ((n + 2) + 2) - 2 = n + 2 by omega) =
      assignment := by
    rw [hcast, Function.comp_id]
    exact Fin.snoc_init_self assignment
  rw [hboundary] at h
  rw [PaletteFormalBoundary.turnLastByCap,
    PaletteFormalBoundary.sourceValue_relabelColour]
  exact h

/-- A unit-weight equality cap flips the final boundary shore while
leaving the complete host tensor unchanged. Other shore positions may
be arbitrarily mixed. -/
theorem PaletteFormalBoundary.sourceValue_turnLastByEqualityCap
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => !word (Fin.last (n + 1))))
    (hcap : cap.sourceValue =
      fun assignment : Fin 2 → Domain d =>
        if assignment 0 = assignment 1 then (1 : F) else 0) :
    (host.turnLastByCap cap).sourceValue = host.sourceValue := by
  funext assignment
  rw [sourceValue_turnLastByCap_apply]
  simp [hcap]

/-- A cap with a known scalar equality value gives precisely that
scalar times the host tensor. It is left as a span-level resource if
the scalar inverse is not an actual nullary gadget. -/
theorem PaletteFormalBoundary.sourceValue_turnLastByScaledEqualityCap
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => !word (Fin.last (n + 1))))
    (scalar : F)
    (hcap : cap.sourceValue =
      fun assignment : Fin 2 → Domain d =>
        if assignment 0 = assignment 1 then scalar else 0) :
    (host.turnLastByCap cap).sourceValue =
      scalar • host.sourceValue := by
  funext assignment
  rw [sourceValue_turnLastByCap_apply]
  simp [hcap, mul_comm]

end SymPlGH.Bridge
