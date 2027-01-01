module

public import SymPlGH.Core.Finite.FiniteGroupCopyCoordinateSumClosure
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticTensorClosure
public import SymPlGH.Core.Finite.FiniteGroupCopyMarkHomPullback

/-!
# Finite factor products of group-copy easy marks

The zero-or-quadratic-coset class is closed under pointwise products,
finite factor products and summation over a finite hidden coordinate.
The factor maps may include additive substitutions and shifts. These
are semantic equalities over finite groups; no algorithm or physical
gadget is asserted here.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A B C ι : Type*}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

private def groupCopyDiagonal : A →+ A × A where
  toFun a := (a, a)
  map_zero' := rfl
  map_add' := by intro a b; rfl

/-- Two marks on the same group retain the easy form after
pointwise multiplication. -/
theorem groupCopyEasyMark_mul
    {f g : A → ℂ}
    (hf : GroupCopyEasyMark f)
    (hg : GroupCopyEasyMark g) :
    GroupCopyEasyMark (fun a => f a * g a) := by
  exact groupCopyEasyMark_compAddHom
    (groupCopyEasyMark_prod hf hg) groupCopyDiagonal

/-- The constant-one mark is quadratic on the whole group. -/
theorem groupCopyEasyMark_one :
    GroupCopyEasyMark (fun _ : A => (1 : ℂ)) := by
  let hphase : GroupCopyQuadraticPhase (⊤ : AddSubgroup A)
      (fun _ => (1 : ℂ)) := by
    constructor
    · rfl
    · intro x
      simp
    · intro x y z
      simp [groupCopyPolarization]
    · intro x y z
      simp [groupCopyPolarization]
  right
  refine ⟨{
    subgroup := ⊤
    shift := 0
    scalar := 1
    scalar_ne_zero := one_ne_zero
    phase := fun _ => 1
    phase_quadratic := hphase
    on_coset := ?_
    outside_coset := ?_
  }⟩
  · intro x
    simp
  · intro a ha
    simp at ha

/-- A finite pointwise product of easy marks stays easy, including
the empty product and any zero factor. -/
theorem groupCopyEasyMark_finset_prod
    [DecidableEq ι]
    (s : Finset ι) (f : ι → A → ℂ)
    (hf : ∀ i ∈ s, GroupCopyEasyMark (f i)) :
    GroupCopyEasyMark (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (groupCopyEasyMark_one (A := A))
  | @insert i s hi ih =>
      have hfi : GroupCopyEasyMark (f i) :=
        hf i (Finset.mem_insert_self i s)
      have hfs : ∀ j ∈ s, GroupCopyEasyMark (f j) := by
        intro j hj
        exact hf j (Finset.mem_insert_of_mem hj)
      have hprod := groupCopyEasyMark_mul hfi (ih hfs)
      simpa [Finset.prod_insert hi] using hprod

end SymPlGH.Core
