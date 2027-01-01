module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSourceState
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPaidSourceBlockSum
/-!
# Aligning paid block factors with recursive source states

The exact paid factor and the source-state transition may construct
their orthogonal projections independently. Both physical survivor
words have the same value before restriction to a kernel. Surjectivity
therefore identifies their kernels and transports the exact factor to
the recursive state.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement
open scoped Classical Matrix BigOperators

/-- `Fintype` instances induced by distinct decidable kernels enumerate
the same finite subtype. -/
private theorem sum_equiv_with_instances
    {α β γ : Type*} [AddCommMonoid γ]
    (e : α ≃ β) (f : α → γ) (g : β → γ)
    (I : Fintype α) (J : Fintype β)
    (h : ∀ x, f x = g (e x)) :
    (@Finset.univ α I).sum f =
      (@Finset.univ β J).sum g := by
  let := I
  let := J
  exact Fintype.sum_equiv e f g h

/-- Two projections whose kernels are spanned by the same physical
shifted survivor word have equal kernels. -/
theorem unitGramShiftedSurvivor_kernel_eq
    {A C ι R : Type*}
    [AddCommGroup A] [AddCommGroup C]
    [CommRing R] [Fintype ι]
    (word : ((ι → R) × C) →+ A)
    (shift : C →+ (ι → R))
    (first second : A →+ (ι → R))
    (hfirst : ∀ c : C,
      first (word (shift c, c)) = 0)
    (hsecond : ∀ c : C,
      second (word (shift c, c)) = 0)
    (hsurjFirst : Function.Surjective
      (unitGramShiftedSurvivorHom
        word first shift hfirst))
    (hsurjSecond : Function.Surjective
      (unitGramShiftedSurvivorHom
        word second shift hsecond)) :
    first.ker = second.ker := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c, hc⟩ := hsurjFirst ⟨x, hx⟩
    have hvalue : word (shift c, c) = x :=
      congrArg Subtype.val hc
    change second x = 0
    rw [← hvalue]
    exact hsecond c
  · intro x hx
    obtain ⟨c, hc⟩ := hsurjSecond ⟨x, hx⟩
    have hvalue : word (shift c, c) = x :=
      congrArg Subtype.val hc
    change first x = 0
    rw [← hvalue]
    exact hfirst c

/-- A source-state cyclic transition carries the exact physical block
factor and cardinality drop on its own recursive carrier. -/
theorem PrimePowerSourceState.exists_cyclic_paid_next
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a n : ℕ}
    {A : Type*} [AddCommGroup A] [Fintype A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p a (n + 1) phase)
    (hp : p.Prime) (ha : 0 < a)
    (pivot : Fin (n + 1)) (second : ℕ)
    (htag : (primePowerAutomaticPivotProgram
      p a hp ha).run state.rows =
        (false, (pivot.val, second)))
    (hself : IsUnit
      (primePowerGramRead state.rows pivot.val
        pivot.val : ZMod (p ^ a))) :
    ∃ projection : A →+ (Fin 1 → ZMod (p ^ a)),
      ∃ nextState : PrimePowerSourceState P embedding
          p a n (fun x : projection.ker => phase x.val),
        nextState.root = state.root ∧
        (nextState.rows, nextState.phases) =
          (P.quadraticSchurCyclicStepProgram
            p a hp ha state.root).run
              (pivot.val, (state.rows, state.phases)) ∧
        2 * Nat.card projection.ker ≤ Nat.card A ∧
        (∑ x : A, phase x) =
          embedding
            ((P.quadraticAutomaticBlockValueProgram
              p a hp ha state.root).run
                (state.rows, state.phases)) *
            ∑ y : projection.ker, phase y.val := by
  classical
  let : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  let : DecidableEq (ZMod (p ^ a)) := Classical.decEq _
  obtain ⟨projection, hshiftKer, nextState,
      hroot, hword, hphysical⟩ :=
    state.exists_cyclic_next hp ha pivot hself
  have hqx : embedding
      (state.phases[pivot.val]?.getD 1) =
      phase (state.generatorMap
        (groupCopyCyclicUnit (p ^ a) (n + 1) pivot)) := by
    have hi : pivot.val < state.phases.length := by
      rw [state.phaseLength]
      exact pivot.isLt
    simpa [hi] using state.phaseRows pivot
  have hprinted :=
    Presentation.quadraticAutomaticBlockValue_cyclic_source_sum
      P phase state.quadratic embedding
      p a n hp ha pivot second state.generatorMap
      state.root state.rows state.phases
      state.square htag hqx
      (state.gramRows pivot pivot)
  have hrootComplex : IsPrimitiveRoot
      (embedding state.root) (p ^ a) :=
    state.primitive.map_of_injective
      (f := embedding) (RingHom.injective embedding)
  obtain ⟨other, hotherShift, hotherSurj,
      hotherHalf, hotherFactor⟩ :=
    exists_primePowerCyclicSource_exactFactor
      phase state.quadratic embedding
      p a n hp ha pivot state.generatorMap
      state.surjective (embedding state.root)
      hrootComplex state.rows state.square
      state.gramRows hself
      ((P.quadraticAutomaticBlockValueProgram
        p a hp ha state.root).run
          (state.rows, state.phases)) hprinted
  have hstateSurj : Function.Surjective
      (unitGramShiftedSurvivorHom
        (primePowerCyclicSourceWord
          (p ^ a) n pivot state.generatorMap)
        projection
        (primePowerPhysicalCyclicShiftVectorHom
          p a hp ha n pivot state.rows)
        hshiftKer) := by
    simpa only [hword] using nextState.surjective
  have hker : other.ker = projection.ker :=
    unitGramShiftedSurvivor_kernel_eq
      (primePowerCyclicSourceWord
        (p ^ a) n pivot state.generatorMap)
      (primePowerPhysicalCyclicShiftVectorHom
        p a hp ha n pivot state.rows)
      other projection hotherShift hshiftKer
      hotherSurj hstateSurj
  refine ⟨projection, nextState, hroot,
    hphysical, ?_, ?_⟩
  · rw [← hker]
    exact hotherHalf
  · let e : other.ker ≃ projection.ker := {
      toFun := fun x => ⟨x.val, hker ▸ x.property⟩
      invFun := fun x => ⟨x.val, hker.symm ▸ x.property⟩
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl
    }
    refine hotherFactor.trans ?_
    apply congrArg (fun z : ℂ =>
      embedding
        ((P.quadraticAutomaticBlockValueProgram
          p a hp ha state.root).run
            (state.rows, state.phases)) * z)
    apply sum_equiv_with_instances e
      (fun x : other.ker => phase x.val)
      (fun y : projection.ker => phase y.val)
    intro x
    rfl

/-- A source-state pair transition carries the exact physical block
factor and cardinality drop on its own recursive carrier. -/
theorem PrimePowerSourceState.exists_pair_paid_next
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a n : ℕ}
    {A : Type*} [AddCommGroup A] [Fintype A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p a (n + 2) phase)
    (hp : p.Prime) (ha : 0 < a)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (htag : (primePowerAutomaticPivotProgram
      p a hp ha).run state.rows =
        (true, (first.val, second.val)))
    (hdet : IsUnit
      ((primePowerGramRead state.rows
          first.val first.val : ZMod (p ^ a)) *
        primePowerGramRead state.rows
          second.val second.val -
        (primePowerGramRead state.rows
          first.val second.val : ZMod (p ^ a)) *
        primePowerGramRead state.rows
          first.val second.val)) :
    ∃ projection : A →+ (Fin 2 → ZMod (p ^ a)),
      ∃ nextState : PrimePowerSourceState P embedding
          p a n (fun x : projection.ker => phase x.val),
        nextState.root = state.root ∧
        (nextState.rows, nextState.phases) =
          (P.quadraticSchurPairStepProgram
            p a hp ha state.root).run
              ((first.val, second.val),
                (state.rows, state.phases)) ∧
        2 * Nat.card projection.ker ≤ Nat.card A ∧
        (∑ x : A, phase x) =
          embedding
            ((P.quadraticAutomaticBlockValueProgram
              p a hp ha state.root).run
                (state.rows, state.phases)) *
            ∑ y : projection.ker, phase y.val := by
  classical
  let : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  let : DecidableEq (ZMod (p ^ a)) := Classical.decEq _
  obtain ⟨projection, hshiftKer, nextState,
      hroot, hword, hphysical⟩ :=
    state.exists_pair_next hp ha
      first second hdistinct hdet
  have hqx : embedding
      (state.phases[first.val]?.getD 1) =
      phase (state.generatorMap
        (groupCopyCyclicUnit (p ^ a) (n + 2) first)) := by
    have hi : first.val < state.phases.length := by
      rw [state.phaseLength]
      exact first.isLt
    simpa [hi] using state.phaseRows first
  have hqy : embedding
      (state.phases[second.val]?.getD 1) =
      phase (state.generatorMap
        (groupCopyCyclicUnit (p ^ a) (n + 2) second)) := by
    have hi : second.val < state.phases.length := by
      rw [state.phaseLength]
      exact second.isLt
    simpa [hi] using state.phaseRows second
  have hprinted :=
    Presentation.quadraticAutomaticBlockValue_pair_source_sum
      P phase state.quadratic embedding
      p a n hp ha first second hdistinct
      state.generatorMap state.root
      state.rows state.phases state.square
      htag hqx hqy state.gramRows
  have hrootComplex : IsPrimitiveRoot
      (embedding state.root) (p ^ a) :=
    state.primitive.map_of_injective
      (f := embedding) (RingHom.injective embedding)
  obtain ⟨other, hotherShift, hotherSurj,
      hotherHalf, hotherFactor⟩ :=
    exists_primePowerPairSource_exactFactor
      phase state.quadratic embedding
      p a n hp ha first second hdistinct
      state.generatorMap state.surjective
      (embedding state.root) hrootComplex
      state.rows state.square state.symmetric
      state.gramRows hdet
      ((P.quadraticAutomaticBlockValueProgram
        p a hp ha state.root).run
          (state.rows, state.phases)) hprinted
  have hstateSurj : Function.Surjective
      (unitGramShiftedSurvivorHom
        (primePowerPairSourceWord
          (p ^ a) n first second hdistinct
            state.generatorMap)
        projection
        (primePowerPhysicalPairShiftHom
          p a hp ha n first second hdistinct
            state.rows)
        hshiftKer) := by
    simpa only [hword] using nextState.surjective
  have hker : other.ker = projection.ker :=
    unitGramShiftedSurvivor_kernel_eq
      (primePowerPairSourceWord
        (p ^ a) n first second hdistinct
          state.generatorMap)
      (primePowerPhysicalPairShiftHom
        p a hp ha n first second hdistinct
          state.rows)
      other projection hotherShift hshiftKer
      hotherSurj hstateSurj
  refine ⟨projection, nextState, hroot,
    hphysical, ?_, ?_⟩
  · rw [← hker]
    exact hotherHalf
  · let e : other.ker ≃ projection.ker := {
      toFun := fun x => ⟨x.val, hker ▸ x.property⟩
      invFun := fun x => ⟨x.val, hker.symm ▸ x.property⟩
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl
    }
    refine hotherFactor.trans ?_
    apply congrArg (fun z : ℂ =>
      embedding
        ((P.quadraticAutomaticBlockValueProgram
          p a hp ha state.root).run
            (state.rows, state.phases)) * z)
    apply sum_equiv_with_instances e
      (fun x : other.ker => phase x.val)
      (fun y : projection.ker => phase y.val)
    intro x
    rfl

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
