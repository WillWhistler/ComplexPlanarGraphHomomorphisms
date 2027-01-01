module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTScalarLookup
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSmithContract
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Dimension-paid component systems for coprime cyclic moduli

Every coefficient and target is reduced physically to one fixed
component modulus. The unary variable count and binary indices are
retained exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicCRTComponentProgram.N := natBitEncoding
open FiniteNetworkCyclicCRTComponentProgram
abbrev FiniteNetworkCyclicCRTComponentProgram.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicCRTComponentProgram.Terms := listBitEncoding Pair
abbrev FiniteNetworkCyclicCRTComponentProgram.Equation := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicCRTComponentProgram.Rows := listBitEncoding Equation

/-- The semantic fixed-modulus projection of a sparse system. -/
def cyclicComponentSystem (modulus : ℕ)
    (system : SystemWord) : SystemWord :=
  (system.1,
    system.2.map fun row =>
      (row.1.map fun term => (term.1, term.2 % modulus),
        row.2 % modulus))

/-- Defaulted indexing commutes with coordinatewise remainder,
including out-of-range indices. -/
theorem componentLabels_getD
    (modulus index : ℕ) (labels : List ℕ) :
    ((labels.map fun value => value % modulus)[index]?.getD 0) =
      (labels[index]?.getD 0) % modulus := by
  simp only [List.getElem?_map]
  cases h : labels[index]? <;> simp

/-- Reducing all numeric coefficients and labels preserves a sparse
row sum modulo the selected component. -/
theorem componentRow_sum_mod
    (modulus : ℕ) (terms : List (ℕ × ℕ))
    (labels : List ℕ) :
    ((terms.map fun term =>
      term.2 * (labels[term.1]?.getD 0)).sum) % modulus =
    ((terms.map fun term =>
      (term.2 % modulus) *
        ((labels.map fun value => value % modulus)[term.1]?.getD 0)).sum) % modulus := by
  induction terms with
  | nil => simp
  | cons term rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsingle :
          term.2 * (labels[term.1]?.getD 0) ≡
            term.2 % modulus *
              ((labels.map fun value => value % modulus)[term.1]?.getD 0)
                [MOD modulus] := by
        rw [componentLabels_getD]
        simp [Nat.ModEq, Nat.mul_mod]
      exact hsingle.add ih

/-- Standard-TM2 natural remainder by one fixed divisor. -/
noncomputable def fixedNaturalModuloProgram (modulus : ℕ) :
    Program ℕ ℕ N N := by
  let input : Program ℕ ℕ N N := Program.identity N
  let divisor : Program ℕ ℕ N N := constant N N modulus
  exact (projectSecond N N).comp
    (naturalDivMod.comp (input.fanout divisor))

/-- The fixed-modulus reduction program computes `value % modulus`. -/
@[simp] theorem fixedNaturalModuloProgram_run
    (modulus value : ℕ) :
    (fixedNaturalModuloProgram modulus).run value =
      value % modulus := by
  simp [fixedNaturalModuloProgram]

/-- Map one indexed coefficient to its fixed-modulus residue. -/
noncomputable def cyclicComponentTermProgram (modulus : ℕ) :
    Program (ℕ × ℕ) (ℕ × ℕ) Pair Pair := by
  let index : Program _ ℕ Pair N := projectFirst N N
  let coefficient : Program _ ℕ Pair N :=
    (fixedNaturalModuloProgram modulus).comp
      (projectSecond N N)
  exact index.fanout coefficient

/-- The component term program reduces the coefficient modulo the modulus. -/
@[simp] theorem cyclicComponentTermProgram_run
    (modulus index coefficient : ℕ) :
    (cyclicComponentTermProgram modulus).run
      (index, coefficient) =
        (index, coefficient % modulus) := by
  simp [cyclicComponentTermProgram]

/-- Reduce every coefficient and target of one sparse row. -/
noncomputable def cyclicComponentRowProgram (modulus : ℕ) :
    Program (List (ℕ × ℕ) × ℕ)
      (List (ℕ × ℕ) × ℕ) Equation Equation := by
  let terms : Program _ (List (ℕ × ℕ)) Equation Terms :=
    (projectFirst Terms N)
  let target : Program _ ℕ Equation N :=
    (projectSecond Terms N)
  exact ((mapFramedList
    (cyclicComponentTermProgram modulus)).comp terms).fanout
      ((fixedNaturalModuloProgram modulus).comp target)

/-- The component row program reduces all coefficients and the target modulo the modulus. -/
@[simp] theorem cyclicComponentRowProgram_run
    (modulus : ℕ) (terms : List (ℕ × ℕ)) (target : ℕ) :
    (cyclicComponentRowProgram modulus).run
      (terms, target) =
        (terms.map fun term => (term.1, term.2 % modulus),
          target % modulus) := by
  simp [cyclicComponentRowProgram]

/-- Print the complete component system from a dimension-paid
sparse input in standard-TM2 polynomial time. -/
noncomputable def cyclicComponentSystemProgram (modulus : ℕ) :
    Program SystemWord SystemWord
      sizedSystemEncoding sizedSystemEncoding := by
  let width : Program _ ℕ sizedSystemEncoding
      unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Rows
  let rows : Program _ (List (List (ℕ × ℕ) × ℕ))
      sizedSystemEncoding Rows :=
    projectSecond unaryNatBitEncoding Rows
  exact width.fanout
    ((mapFramedList (cyclicComponentRowProgram modulus)).comp
      rows)

/-- The component system program computes the component system. -/
@[simp] theorem cyclicComponentSystemProgram_run
    (modulus : ℕ) (system : SystemWord) :
    (cyclicComponentSystemProgram modulus).run system =
      cyclicComponentSystem modulus system := by
  rcases system with ⟨width, rows⟩
  simp [cyclicComponentSystemProgram,
    cyclicComponentSystem]

/-- A valid source at any positive modulus projects to a canonical
system at the chosen positive component modulus. -/
theorem cyclicComponentSystem_valid
    (sourceModulus componentModulus : ℕ)
    (system : SystemWord)
    (hvalid : SystemValid sourceModulus system)
    (hpositive : 0 < componentModulus) :
    SystemValid componentModulus
      (cyclicComponentSystem componentModulus system) := by
  refine ⟨hpositive, ?_⟩
  intro row hrow
  obtain ⟨original, horiginal, rfl⟩ :=
    List.mem_map.mp hrow
  refine ⟨Nat.mod_lt _ hpositive, ?_⟩
  intro term hterm
  obtain ⟨oldTerm, holdTerm, rfl⟩ :=
    List.mem_map.mp hterm
  exact ⟨((hvalid.2 original horiginal).2
    oldTerm holdTerm).1, Nat.mod_lt _ hpositive⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
