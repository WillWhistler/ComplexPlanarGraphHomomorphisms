module

public import SymPlGH.Core.Finite.FinitePowerTableCalibration
public import SymPlGH.Core.Finite.FiniteUniformTorsionExponent
public import SymPlGH.Problem.Marked.MarkedDisjointUnion
public import SymPlGH.Problem.Marked.MarkedCopyGatheringValue
public import SymPlGH.Problem.Marked.MarkedTypedCutRead

/-!
# Normalize actual unaries of finite raw type

Every positive power is taken in the original marked palette
and in the same ordered boundary. One occupied entry fixes the
scale. The normalized entries are zero or roots of unity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH
open SymPlGH (copyGatherPins)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin 1 → Bool}

theorem unary_tail_typed (i : Fin 2) : (Fin.append word word) (Fin.natAdd 0 i) = word 0 := by
  fin_cases i <;> rfl

theorem unary_gather_word :
    copyGatherWord (a := 0) (b := 1) (Fin.append word word : Fin 2 → Bool) (word 0) = word := by
  funext i
  fin_cases i
  rfl

/-- Join two actual unary roots of the same shore and retain the
merged vertex as their common ordered boundary. -/
def joinUnaryMarked (G H : ResidueBoundaryGadget R word) : ResidueBoundaryGadget R word :=
  unary_gather_word (word := word) ▸ (G.disjointMarked H).gatherMarkedCopy (a := 0) (b := 1) (word 0) unary_tail_typed

/-- Joining two unary residue boundary gadgets at their common terminal multiplies their tensors
    pointwise. -/
theorem joinUnaryMarked_tensor (G H : ResidueBoundaryGadget R word) (pins : Fin 1 → Fin l ⊕ Fin r) :
    (G.joinUnaryMarked H).tensor pins = G.tensor pins * H.tensor pins := by
  have duplicate : copyGatherPins (a := 0) (b := 1) pins = Fin.append pins pins := by
    funext i
    fin_cases i <;> rfl
  change (unary_gather_word (word := word) ▸ (G.disjointMarked H).gatherMarkedCopy (a := 0) (b := 1) (word 0) unary_tail_typed :
    ResidueBoundaryGadget R word).tensor pins = _
  rw [castMarkedWord_tensor,gatherMarkedCopy_tensor,duplicate,disjointMarked_tensor]
  congr 1
  · exact congrArg G.tensor (funext fun i => Fin.append_left _ _ i)
  · exact congrArg H.tensor (funext fun i => Fin.append_right _ _ i)

private theorem exists_unaryTensor_power (G : ResidueBoundaryGadget R word) (k : ℕ) :
    ∃ H : ResidueBoundaryGadget R word, ∀ t, H.tensor t = G.tensor t^(k+1) := by
  induction k with
  | zero => exact ⟨G,fun p => (pow_one (G.tensor p)).symm⟩
  | succ k ih =>
    obtain ⟨H,read⟩ := ih
    refine ⟨H.joinUnaryMarked G,fun p => ?_⟩
    rw [joinUnaryMarked_tensor,read]
    exact (pow_succ (G.tensor p) (k+1)).symm

/-- The ordinary value ratio of any two occupied pins of an actual
marked tensor has finite order. -/
theorem unary_ratio_isOfFinOrder (G : ResidueBoundaryGadget R word)
    (finite : (rays R word).Finite) (a b : Fin 1 → Fin l ⊕ Fin r)
    (liveA : G.tensor a ≠ 0) (liveB : G.tensor b ≠ 0) :
    IsOfFinOrder (G.tensor a / G.tensor b) := by
  choose powers read using G.exists_unaryTensor_power
  let host := Set.range (fun k => (powers k).tensor)
  have frame : (projectiveRay P.field.K '' host).Finite :=
    finite_linearRead_rays powers (LinearMap.id (R := P.field.K)) finite
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine finite_power_tables_nonzero_entry_ratio_has_finite_order host frame G.tensor id 1 (by decide)
    (fun k => (powers k).tensor) (fun k => ⟨k,rfl⟩) ?_ liveA liveB
  intro k pins
  simpa only [id_eq,mul_one] using read k pins

/-- One live entry normalizes the original actual table with no
change of support. The finite common period is computed on the
support, and every normalized nonzero entry has complex norm one. -/
theorem exists_unary_rootNormalization (G : ResidueBoundaryGadget R word)
    (finite : (rays R word).Finite) (base : Fin 1 → Fin l ⊕ Fin r) (live : G.tensor base ≠ 0) :
    ∃ period : ℕ, 0 < period ∧
      ∀ pins, let z := G.tensor pins / G.tensor base
        (z = 0 ↔ G.tensor pins = 0) ∧ (z = 0 ∨ z^period=1) ∧
        (z ≠ 0 → ‖P.field.complexEmbedding z‖=1) := by
  let support := {pins : Fin 1 → Fin l ⊕ Fin r // G.tensor pins ≠ 0}
  let coeff (pins : support) := G.tensor pins.1 / G.tensor base
  obtain ⟨N,positive,root⟩ := exists_uniform_pow_eq_one_of_finite coeff
    (fun pins => G.unary_ratio_isOfFinOrder finite pins.1 base pins.2 live)
  refine ⟨N,positive,?_⟩
  intro pins
  have zeros : G.tensor pins / G.tensor base = 0 ↔ G.tensor pins = 0 := by
    simp only [div_eq_zero_iff,live,or_false]
  dsimp only
  refine ⟨zeros,?_,?_⟩
  · by_cases h : G.tensor pins = 0
    · exact Or.inl (zeros.mpr h)
    · exact Or.inr (root ⟨pins,h⟩)
  · intro nonzero
    have rootInC : P.field.complexEmbedding (G.tensor pins / G.tensor base)^N = 1 := by
      rw [← map_pow,root ⟨pins,fun h => nonzero (zeros.mpr h)⟩,map_one]
    exact Complex.norm_eq_one_of_pow_eq_one rootInC positive.ne'

end SymPlGH.TwoSorted.ResidueBoundaryGadget
