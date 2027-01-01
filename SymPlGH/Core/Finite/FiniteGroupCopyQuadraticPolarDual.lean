module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticFiberSupport
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.DirectSum.AddChar
public import Mathlib.Algebra.Field.ModEq
public import Mathlib.Algebra.Group.Ext
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors

/-!
# The polar character map of a finite nondegenerate quadratic phase

The polarization of a quadratic phase defines a homomorphism to the
finite additive character group. If its radical is zero, Mathlib's
finite abelian character cardinality theorem makes this map an
isomorphism. This is the duality input for quadratic pushforward.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {q : L → ℂ}

/-- Fixing the first argument of a quadratic polarization gives an
additive character in the second argument. -/
noncomputable def GroupCopyQuadraticPhase.polarAddChar
    (hq : GroupCopyQuadraticPhase L q) (x : L) : AddChar L ℂ where
  toFun y := groupCopyPolarization L q x y
  map_zero_eq_one' := by
    simp [groupCopyPolarization, hq.at_zero, hq.ne_zero x]
  map_add_eq_mul' := hq.polar_add_right x

/-- The polar character depends additively on its first argument. -/
noncomputable def GroupCopyQuadraticPhase.polarAddHom
    (hq : GroupCopyQuadraticPhase L q) : L →+ AddChar L ℂ where
  toFun x := hq.polarAddChar x
  map_zero' := by
    apply AddChar.ext
    intro y
    simp [polarAddChar, groupCopyPolarization, hq.at_zero,
      hq.ne_zero y]
  map_add' := by
    intro x y
    apply AddChar.ext
    intro z
    exact hq.polar_add_left x y z

/-- The kernel of the polar character map is exactly the quadratic
radical. -/
theorem GroupCopyQuadraticPhase.polarAddHom_ker
    (hq : GroupCopyQuadraticPhase L q) :
    hq.polarAddHom.ker = hq.radical := by
  ext x
  rw [AddMonoidHom.mem_ker, hq.mem_radical_iff_polar]
  constructor
  · intro hx y
    have h := congrArg (fun χ : AddChar L ℂ => χ y) hx
    simpa [polarAddHom, polarAddChar] using h
  · intro hx
    apply AddChar.ext
    intro y
    simpa [polarAddHom, polarAddChar] using hx y

/-- Zero radical makes the polar character map injective. -/
theorem GroupCopyQuadraticPhase.polarAddHom_injective
    (hq : GroupCopyQuadraticPhase L q)
    (hzero : hq.radical = ⊥) :
    Function.Injective hq.polarAddHom := by
  intro x y hxy
  have hkernel : x - y ∈ hq.polarAddHom.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hxy, sub_self]
  rw [hq.polarAddHom_ker, hzero] at hkernel
  exact sub_eq_zero.mp (by simpa using hkernel)

/-- Over a finite group, zero radical also makes the polar map
surjective onto all complex additive characters. -/
theorem GroupCopyQuadraticPhase.polarAddHom_surjective
    [Fintype L]
    (hq : GroupCopyQuadraticPhase L q)
    (hzero : hq.radical = ⊥) :
    Function.Surjective hq.polarAddHom := by
  classical
  have hinj := hq.polarAddHom_injective hzero
  have hcard : Fintype.card (AddChar L ℂ) = Fintype.card L :=
    AddChar.card_eq
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, hcard.symm⟩ |>.2

/-- A finite nondegenerate quadratic polarization gives the canonical
equivalence with its complex character group. -/
noncomputable def GroupCopyQuadraticPhase.polarAddEquiv
    [Fintype L]
    (hq : GroupCopyQuadraticPhase L q)
    (hzero : hq.radical = ⊥) :
    L ≃+ AddChar L ℂ :=
  AddEquiv.ofBijective hq.polarAddHom
    ⟨hq.polarAddHom_injective hzero,
      hq.polarAddHom_surjective hzero⟩

end SymPlGH.Core
