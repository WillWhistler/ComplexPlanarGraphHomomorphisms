module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTGeneratorKernelCard
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSolution

/-!
# A printed generator list as a homogeneous dense system

The variables of this physical system are the coefficients of the
printed generators. Each ambient coordinate supplies one zero-target
equation. Its solutions are precisely the relations among the
generators, including redundant and empty lists.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical BigOperators

/-- Transpose the printed generator list into canonical homogeneous
dense equations, reducing every numeric entry at the chosen modulus. -/
def cosetGeneratorKernelDenseSystem
    (modulus : ℕ) (coset : CosetWord) : DenseSystemWord :=
  (coset.2.2.length,
    List.ofFn fun coordinate : Fin coset.1 =>
      (List.ofFn (fun generator : Fin coset.2.2.length =>
        (coset.2.2[generator.val]?.getD []).getD
          coordinate.val 0 % modulus), 0))

/-- The transposed matrix is valid for every positive modulus, even
when the original coset word has noncanonical numeric entries. -/
theorem cosetGeneratorKernelDenseSystem_valid
    (modulus : ℕ) (coset : CosetWord)
    (hpositive : 0 < modulus) :
    DenseSystemValid modulus
      (cosetGeneratorKernelDenseSystem modulus coset) := by
  refine ⟨hpositive, ?_⟩
  intro row hrow
  obtain ⟨coordinate, rfl⟩ := List.mem_ofFn.mp hrow
  refine ⟨by simp [cosetGeneratorKernelDenseSystem], hpositive, ?_⟩
  intro coefficient hcoefficient
  obtain ⟨generator, rfl⟩ := List.mem_ofFn.mp hcoefficient
  exact Nat.mod_lt _ hpositive

/-- Canonical numeric coefficient word for a typed vector. -/
def cosetGeneratorCoefficientWord
    (modulus : ℕ) (coset : CosetWord)
    (coefficients : Fin coset.2.2.length → ZMod modulus) :
    List ℕ :=
  List.ofFn fun generator => (coefficients generator).val

/-- The coefficient word has one entry per generator. -/
theorem cosetGeneratorCoefficientWord_length
    (modulus : ℕ) (coset : CosetWord)
    (coefficients : Fin coset.2.2.length → ZMod modulus) :
    (cosetGeneratorCoefficientWord modulus coset
      coefficients).length = coset.2.2.length := by
  simp [cosetGeneratorCoefficientWord]

/-- The coefficient word has reduced residues. -/
theorem cosetGeneratorCoefficientWord_canonical
    (modulus : ℕ) (coset : CosetWord)
    (hpositive : 0 < modulus)
    (coefficients : Fin coset.2.2.length → ZMod modulus) :
    ∀ value ∈ cosetGeneratorCoefficientWord modulus coset
      coefficients, value < modulus := by
  intro value hvalue
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  obtain ⟨generator, rfl⟩ := List.mem_ofFn.mp hvalue
  exact ZMod.val_lt _

/-- One dense equation is the corresponding coordinate of the typed
generator map. -/
theorem cosetGeneratorKernelDenseSystem_rowValue
    (modulus : ℕ) (coset : CosetWord)
    (hpositive : 0 < modulus)
    (coefficients : Fin coset.2.2.length → ZMod modulus)
    (coordinate : Fin coset.1) :
    denseCyclicRowValue modulus coset.2.2.length
      (List.ofFn (fun generator : Fin coset.2.2.length =>
        (coset.2.2[generator.val]?.getD []).getD
          coordinate.val 0 % modulus))
      (cosetGeneratorCoefficientWord modulus coset coefficients) =
    cosetTypedGeneratorHom modulus coset coefficients
      coordinate := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  unfold denseCyclicRowValue cosetTypedGeneratorHom
    cosetTypedGenerator cosetTypedVector
    cosetGeneratorCoefficientWord
  apply Finset.sum_congr rfl
  intro generator _
  simp [List.getD, ZMod.natCast_mod, ZMod.natCast_val,
    mul_comm]

/-- The source homogeneous system has exactly the typed generator
relations as its canonical solutions. -/
theorem cosetGeneratorKernelDenseSystem_solution_iff
    (modulus : ℕ) (coset : CosetWord)
    (hpositive : 0 < modulus)
    (coefficients : Fin coset.2.2.length → ZMod modulus) :
    DenseSystemSolution modulus
      (cosetGeneratorKernelDenseSystem modulus coset)
      (cosetGeneratorCoefficientWord modulus coset coefficients) ↔
    cosetTypedGeneratorHom modulus coset coefficients = 0 := by
  constructor
  · rintro ⟨_, _, _, hrows⟩
    funext coordinate
    have hrow :
        (List.ofFn (fun generator : Fin coset.2.2.length =>
            (coset.2.2[generator.val]?.getD []).getD
              coordinate.val 0 % modulus), 0) ∈
          (cosetGeneratorKernelDenseSystem modulus coset).2 := by
      exact List.mem_ofFn.mpr ⟨coordinate, rfl⟩
    have h := hrows _ hrow
    dsimp only [cosetGeneratorKernelDenseSystem, Prod.fst] at h
    rw [cosetGeneratorKernelDenseSystem_rowValue
      modulus coset hpositive] at h
    simpa using h
  · intro hzero
    refine ⟨cosetGeneratorKernelDenseSystem_valid
      modulus coset hpositive, ?_, ?_, ?_⟩
    · exact cosetGeneratorCoefficientWord_length
        modulus coset coefficients
    · exact cosetGeneratorCoefficientWord_canonical
        modulus coset hpositive coefficients
    · intro row hrow
      obtain ⟨coordinate, rfl⟩ := List.mem_ofFn.mp hrow
      dsimp only [cosetGeneratorKernelDenseSystem,
        Prod.fst, Prod.snd] at ⊢
      rw [cosetGeneratorKernelDenseSystem_rowValue
        modulus coset hpositive]
      simpa using congrFun hzero coordinate

/-- The printed relation kernel is equivalent to the canonical
solutions of its physical transposed dense system. -/
noncomputable def cosetGeneratorKernelSolutionEquiv
    (modulus : ℕ) (coset : CosetWord)
    (hpositive : 0 < modulus) :
    (cosetTypedGeneratorHom modulus coset).ker ≃
      {word : CanonicalLabelWord modulus coset.2.2.length //
        DenseSystemSolution modulus
          (cosetGeneratorKernelDenseSystem modulus coset)
          word.val} := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  let e : (Fin coset.2.2.length → ZMod modulus) ≃
      CanonicalLabelWord modulus coset.2.2.length :=
    (canonicalVectorRingEquiv modulus coset.2.2.length).symm.trans
      (canonicalLabelWordEquiv modulus coset.2.2.length)
  have hword (coefficients : Fin coset.2.2.length → ZMod modulus) :
      (e coefficients).val =
        cosetGeneratorCoefficientWord modulus coset coefficients := by
    simp [e, canonicalVectorRingEquiv,
      canonicalLabelWordEquiv, cosetGeneratorCoefficientWord]
    cases modulus with
    | zero => omega
    | succ n => rfl
  refine Equiv.subtypeEquiv e ?_
  intro coefficients
  change cosetTypedGeneratorHom modulus coset coefficients = 0 ↔
    DenseSystemSolution modulus
      (cosetGeneratorKernelDenseSystem modulus coset)
      (e coefficients).val
  rw [hword]
  exact (cosetGeneratorKernelDenseSystem_solution_iff
    modulus coset hpositive coefficients).symm

/-- A relation count for the printed generators is exactly a
canonical solution count for the transposed homogeneous matrix. -/
theorem cosetGeneratorKernel_card_eq_denseSolutions
    (modulus : ℕ) (coset : CosetWord)
    (hpositive : 0 < modulus) :
    letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
    Fintype.card (cosetTypedGeneratorHom modulus coset).ker =
      Nat.card {word : CanonicalLabelWord modulus
          coset.2.2.length //
        DenseSystemSolution modulus
          (cosetGeneratorKernelDenseSystem modulus coset)
          word.val} := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  simpa using Nat.card_congr
    (cosetGeneratorKernelSolutionEquiv modulus coset hpositive)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
