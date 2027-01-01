module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithContract
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Logic.Equiv.Sigma

/-!
# Numeric change of variables for cyclic column addition

For distinct source and target coordinates, adding a scalar multiple
of one matrix column to another corresponds to an invertible shear
of solution vectors. The equivalence below acts on the canonical
numeric lists used by `SystemSolution`. It fixes the vector length
and every residue bound, including zero-dimensional vectors.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

variable {modulus count : ℕ}

/-- A new vector `y` represents the old vector `x` with
`x_source = y_source + scalar * y_target`. -/
def columnForwardVector
    (source target : Fin count) (scalar : ZMod modulus)
    (labels : Fin count → ZMod modulus) :
    Fin count → ZMod modulus :=
  Function.update labels source
    (labels source + scalar * labels target)

/-- Inverse change of variables on the same two coordinates. -/
def columnBackwardVector
    (source target : Fin count) (scalar : ZMod modulus)
    (labels : Fin count → ZMod modulus) :
    Fin count → ZMod modulus :=
  Function.update labels source
    (labels source - scalar * labels target)

/-- A column addition with distinct indices is a bijection of all
modular vectors, with an explicit subtraction inverse. -/
def columnForwardVectorEquiv
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target) :
    (Fin count → ZMod modulus) ≃
      (Fin count → ZMod modulus) where
  toFun := columnForwardVector source target scalar
  invFun := columnBackwardVector source target scalar
  left_inv := by
    intro labels
    funext index
    by_cases hsource : index = source
    · subst index
      have htarget : target ≠ source := Ne.symm hdistinct
      simp [columnForwardVector, columnBackwardVector, htarget]
    · simp [columnForwardVector, columnBackwardVector,
        Function.update_apply, hsource]
  right_inv := by
    intro labels
    funext index
    by_cases hsource : index = source
    · subst index
      have htarget : target ≠ source := Ne.symm hdistinct
      simp [columnForwardVector, columnBackwardVector, htarget]
    · simp [columnForwardVector, columnBackwardVector,
        Function.update_apply, hsource]

/-- A canonical numeric solution vector is exactly a list of the
declared length whose entries are residues below the fixed modulus. -/
abbrev CanonicalLabelWord (modulus count : ℕ) :=
  {labels : List ℕ //
    labels.length = count ∧
      ∀ label ∈ labels, label < modulus}

/-- Index the canonical numeric word by its declared dimension. -/
def canonicalLabelWordEquiv (modulus count : ℕ) :
    (Fin count → Fin modulus) ≃
      CanonicalLabelWord modulus count where
  toFun labels := by
    refine ⟨List.ofFn (fun index => (labels index).val), ?_⟩
    constructor
    · exact List.length_ofFn
    · intro label hlabel
      obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hlabel
      exact (labels index).isLt
  invFun word := fun index => by
    have hindex : index.val < word.val.length := by
      rw [word.property.1]
      exact index.isLt
    exact ⟨word.val[index.val],
      word.property.2 _ (List.getElem_mem hindex)⟩
  left_inv := by
    intro labels
    funext index
    apply Fin.ext
    simp [List.getElem_ofFn]
  right_inv := by
    intro word
    apply Subtype.ext
    apply List.ext_getElem
    · simpa using word.property.1.symm
    · intro index hleft hright
      simp only [List.getElem_ofFn]

/-- Cast each canonical numeric residue to the cyclic ring. -/
def canonicalVectorRingEquiv (modulus count : ℕ)
    [NeZero modulus] :
    (Fin count → Fin modulus) ≃
      (Fin count → ZMod modulus) :=
  Equiv.piCongrRight (fun _ => (ZMod.finEquiv modulus).toEquiv)

/-- The explicit modular shear transported to canonical numeric
lists. Both directions preserve the exact `SystemSolution` label
format, independent of any row operation. -/
noncomputable def columnForwardNumericWordEquiv
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target) :
    CanonicalLabelWord modulus count ≃
      CanonicalLabelWord modulus count := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  let vectorEquiv := canonicalVectorRingEquiv modulus count
  let shear := columnForwardVectorEquiv source target scalar hdistinct
  exact (canonicalLabelWordEquiv modulus count).symm |>.trans
    (vectorEquiv.trans (shear.trans vectorEquiv.symm)) |>.trans
          (canonicalLabelWordEquiv modulus count)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
