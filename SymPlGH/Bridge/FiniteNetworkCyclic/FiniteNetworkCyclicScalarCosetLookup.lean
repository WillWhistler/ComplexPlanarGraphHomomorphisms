module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicScalarKernel
public import SymPlGH.Complexity.Structured.Finite

/-!
# Fixed-modulus scalar coset lookup

The modulus is compiled into a finite standard-TM2 table. For each
canonical scalar equation, the table returns no solution or one
canonical offset and one canonical generator. Its solution-set theorem
uses the cyclic-kernel result and applies to composite moduli as well.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

abbrev F_finiteNetworkCyclicScalarCosetLookup (modulus : ℕ) := finBitEncoding modulus
abbrev FiniteNetworkCyclicScalarCosetLookup.Pair (modulus : ℕ) :=
  prodBitEncoding (F_finiteNetworkCyclicScalarCosetLookup modulus) (F_finiteNetworkCyclicScalarCosetLookup modulus)
open FiniteNetworkCyclicScalarCosetLookup

/-- Compile-time choice of a scalar equation's offset and kernel
generator, printed as canonical residues. -/
noncomputable def scalarEquationCoset
    (modulus : ℕ) (hpositive : 0 < modulus)
    (coefficient target : Fin modulus) :
    Option (Fin modulus × Fin modulus) := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  let a : ZMod modulus := coefficient.val
  let b : ZMod modulus := target.val
  by_cases hsolvable : ∃ offset : ZMod modulus,
      a * offset = b
  · let offset := Classical.choose hsolvable
    let hoffset := Classical.choose_spec hsolvable
    let generator := Classical.choose
      (scalarEquation_coset modulus a b offset hoffset)
    exact some
      (⟨offset.val, ZMod.val_lt offset⟩,
        ⟨generator.val, ZMod.val_lt generator⟩)
  · exact none

/-- The finite lookup reports failure exactly when the scalar
equation has no solution. -/
theorem scalarEquationCoset_none_iff
    (modulus : ℕ) (hpositive : 0 < modulus)
    (coefficient target : Fin modulus) :
    scalarEquationCoset modulus hpositive coefficient target = none ↔
      ¬ ∃ value : ZMod modulus,
        (coefficient.val : ZMod modulus) * value =
          (target.val : ZMod modulus) := by
  unfold scalarEquationCoset
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  dsimp only
  split <;> simp_all

/-- A present lookup result describes every scalar solution by one
coefficient on its single printed kernel generator. -/
theorem scalarEquationCoset_some_spec
    (modulus : ℕ) (hpositive : 0 < modulus)
    (coefficient target offset generator : Fin modulus)
    (hresult : scalarEquationCoset modulus hpositive coefficient
      target = some (offset, generator)) :
    ∀ value : ZMod modulus,
      (coefficient.val : ZMod modulus) * value =
          (target.val : ZMod modulus) ↔
        ∃ multiplier : ZMod modulus,
          value = (offset.val : ZMod modulus) +
            multiplier * (generator.val : ZMod modulus) := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  unfold scalarEquationCoset at hresult
  dsimp only at hresult
  split at hresult
  · rename_i hsolvable
    let selected := Classical.choose hsolvable
    let hoffset := Classical.choose_spec hsolvable
    let hcoset := scalarEquation_coset modulus
      (coefficient.val : ZMod modulus) (target.val : ZMod modulus)
      selected hoffset
    let chosen := Classical.choose hcoset
    have hchosen := Classical.choose_spec hcoset
    have hoffsetVal : (offset.val : ZMod modulus) = selected := by
      have hpair := Option.some.inj hresult
      have hfirst := congrArg Prod.fst hpair
      have hvalue := congrArg Fin.val hfirst
      simpa [ZMod.natCast_zmod_val] using
        congrArg (fun x : ℕ => (x : ZMod modulus)) hvalue.symm
    have hgeneratorVal : (generator.val : ZMod modulus) = chosen := by
      have hpair := Option.some.inj hresult
      have hsecond := congrArg Prod.snd hpair
      have hvalue := congrArg Fin.val hsecond
      simpa [ZMod.natCast_zmod_val] using
        congrArg (fun x : ℕ => (x : ZMod modulus)) hvalue.symm
    intro value
    rw [hoffsetVal, hgeneratorVal]
    exact hchosen value
  · cases hresult

/-- The fixed finite lookup is a standard polynomial-time TM2
program with a constant-size output for its fixed modulus. -/
noncomputable def scalarEquationCosetProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program (Fin modulus × Fin modulus)
      (Option (Fin modulus × Fin modulus))
      (Pair modulus) (optionBitEncoding (Pair modulus)) :=
  ofFiniteDomain (Pair modulus) (optionBitEncoding (Pair modulus))
    (fun input => scalarEquationCoset modulus hpositive input.1 input.2)

/-- The scalar equation program computes the solution coset of a scalar congruence. -/
@[simp] theorem scalarEquationCosetProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus)
    (coefficient target : Fin modulus) :
    (scalarEquationCosetProgram modulus hpositive).run
        (coefficient, target) =
      scalarEquationCoset modulus hpositive coefficient target := rfl

/-- The printed offset and generator describe exactly the canonical
numeric solutions of the scalar congruence. -/
theorem scalarEquationCosetProgram_numeric_exact
    (modulus : ℕ) (hpositive : 0 < modulus)
    (coefficient target offset generator : Fin modulus)
    (hresult : (scalarEquationCosetProgram modulus hpositive).run
      (coefficient, target) = some (offset, generator))
    (value : Fin modulus) :
    (coefficient.val * value.val) % modulus = target.val ↔
      ∃ multiplier : Fin modulus,
        value.val =
          (offset.val + multiplier.val * generator.val) % modulus := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  have hspec := scalarEquationCoset_some_spec modulus hpositive
    coefficient target offset generator
    (by simpa using hresult)
  constructor
  · intro hvalue
    have hring : (coefficient.val : ZMod modulus) *
        (value.val : ZMod modulus) = (target.val : ZMod modulus) := by
      have hcast := (ZMod.natCast_eq_natCast_iff'
        (coefficient.val * value.val) target.val modulus).2
        (by simpa [Nat.mod_eq_of_lt target.isLt] using hvalue)
      simpa only [Nat.cast_mul] using hcast
    obtain ⟨multiplier, hword⟩ := (hspec _).1 hring
    refine ⟨⟨multiplier.val, ZMod.val_lt multiplier⟩, ?_⟩
    have hwordNat : (value.val : ZMod modulus) =
        ((offset.val + multiplier.val * generator.val : ℕ) :
          ZMod modulus) := by
      simpa only [Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val] using hword
    calc
      value.val = ((value.val : ZMod modulus)).val := by
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt value.isLt]
      _ = (((offset.val + multiplier.val * generator.val : ℕ) :
          ZMod modulus)).val := congrArg ZMod.val hwordNat
      _ = (offset.val + multiplier.val * generator.val) % modulus :=
        ZMod.val_natCast modulus _
  · rintro ⟨multiplier, hword⟩
    have hcast := congrArg
      (fun number : ℕ => (number : ZMod modulus)) hword
    have hringWord : (value.val : ZMod modulus) =
        (offset.val : ZMod modulus) +
          (multiplier.val : ZMod modulus) *
            (generator.val : ZMod modulus) := by
      simpa [ZMod.natCast_mod] using hcast
    have hring := (hspec _).2
      ⟨(multiplier.val : ZMod modulus), hringWord⟩
    have hmod := (ZMod.natCast_eq_natCast_iff'
      (coefficient.val * value.val) target.val modulus).1
        (by simpa [Nat.cast_mul] using hring)
    simpa [Nat.mod_eq_of_lt target.isLt] using hmod

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
