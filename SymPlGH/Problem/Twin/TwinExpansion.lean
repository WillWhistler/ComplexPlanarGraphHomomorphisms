module

public import SymPlGH.Problem.MomentExpansion

/-!
# Every GH matrix is its twin-moment expansion

The fibre above a quotient class consists of the original colours in
that class. The original colour type is equivalent to the dependent
sum of these fibres, and the original matrix agrees entrywise with
the quotient interaction multiplied by the two fibre amplitudes.
The fibre moments have the same multiplicities as the canonical
degree law of the quotient presentation.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {K : Type} [Field K] {q : ℕ}

/-- The colours in a twin class. -/
def TwinFiber (M : SymmetricInteraction K q)
    (c : Fin (Fintype.card (TwinClass M))) : Type :=
  {i : Fin q // twinClassIndex M i = c}

/-- `TwinFiber M c` is finite. -/
noncomputable instance twinFiberFintype
    (M : SymmetricInteraction K q)
    (c : Fin (Fintype.card (TwinClass M))) :
    Fintype (TwinFiber M c) := by
  classical
  unfold TwinFiber
  exact Subtype.fintype _

/-- The colours of the twin-moment expansion. -/
abbrev TwinExpansionColor (M : SymmetricInteraction K q) :=
  MomentExpansionColor (TwinFiber M)

/-- The twin class index map is surjective. -/
theorem twinClassIndex_surjective
    (M : SymmetricInteraction K q) :
    Function.Surjective (twinClassIndex M) := by
  intro c
  obtain ⟨rowClass, hclass⟩ :=
    (twinClassEquivFin M).surjective c
  obtain ⟨i, hi⟩ := twinClassOf_surjective M rowClass
  refine ⟨i, ?_⟩
  simpa [twinClassIndex, hi] using hclass

/-- Every canonical class contains at least one labelled colour. -/
theorem twinFiber_nonempty
    (M : SymmetricInteraction K q)
    (c : Fin (Fintype.card (TwinClass M))) :
    Nonempty (TwinFiber M c) := by
  obtain ⟨i, hi⟩ := twinClassIndex_surjective M c
  exact ⟨⟨i, hi⟩⟩

/-- Each original colour is the corresponding labelled fibre colour. -/
noncomputable def originalTwinExpansionEquiv
    (M : SymmetricInteraction K q) :
    Fin q ≃ TwinExpansionColor M where
  toFun i := ⟨twinClassIndex M i, ⟨i, rfl⟩⟩
  invFun x := x.2.val
  left_inv i := rfl
  right_inv x := by
    rcases x with ⟨c, ⟨i, hi⟩⟩
    cases hi
    rfl

/-- The amplitude of a colour in its twin fibre. -/
noncomputable def twinFibreAmplitude
    (M : SymmetricInteraction K q)
    (c : Fin (Fintype.card (TwinClass M)))
    (i : TwinFiber M c) : K :=
  twinAmplitude M i.val

/-- Twin fibre amplitudes are nonzero. -/
theorem twinFibreAmplitude_ne_zero
    (M : SymmetricInteraction K q)
    (c : Fin (Fintype.card (TwinClass M)))
    (i : TwinFiber M c) :
    twinFibreAmplitude M c i ≠ 0 :=
  twinAmplitude_ne_zero M i.val

/-- A class's degree moment sums the original colours in precisely
that class, including repeated amplitude values. -/
theorem contractedWeight_eq_twinFibreMoment
    (P : Presentation q)
    (c : Fin (Fintype.card (TwinClass P.interaction)))
    (degree : ℕ) :
    contractedWeight P
      (twinClassIndex P.interaction)
      (twinAmplitude P.interaction)
      (fun _ _ => 1) c degree =
    momentExpansionWeight
      (twinFibreAmplitude P.interaction) c degree := by
  classical
  simp only [contractedWeight, mul_one,
    momentExpansionWeight, twinFibreAmplitude]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  simpa [TwinFiber] using
    (Finset.sum_subtype_eq_sum_filter
      (s := Finset.univ)
      (p := fun i : Fin q => twinClassIndex P.interaction i = c)
      (fun i : Fin q => twinAmplitude P.interaction i ^ degree)).symm

private def assignmentEquiv {V A B : Type}
    (equiv : A ≃ B) : (V → A) ≃ (V → B) where
  toFun assignment := equiv ∘ assignment
  invFun assignment := equiv.symm ∘ assignment
  left_inv assignment := by
    funext vertex
    simp
  right_inv assignment := by
    funext vertex
    simp

/-- The official planar value is the finite-fibre moment problem of
its canonical reduced quotient. -/
theorem value_eq_canonicalTwinFibreMoment
    (P : Presentation q)
    (input : PlanarCounting.Statement.PlaneGraphInput) :
    value P input =
      degreeWeightedValue (twinQuotientPresentation P)
        (momentExpansionWeight
          (twinFibreAmplitude P.interaction)) input := by
  rw [value_eq_indexedTwinQuotient P input]
  congr 1
  funext c degree
  exact contractedWeight_eq_twinFibreMoment P c degree

end SymPlGH.GHStatement
