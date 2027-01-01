module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductTypedHom
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.Group.Ext
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.ChainOfDivisors

/-!
# Finite product coordinates at a prescribed exponent
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Bridge.FixedAffineProductPresentation

open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- The common modulus annihilates every state of the represented
product. -/
theorem commonModulus_nsmul_eq_zero (C : FixedAffineProductPresentation G) (x : G) :
    C.commonModulus • x = 0 := by
  apply C.coordinates.injective
  rw [map_nsmul,map_zero]
  funext i
  change C.commonModulus • (C.coordinates x i) = 0
  rw [nsmul_eq_mul,C.sourceFactor i,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_mul]

/-- A finite abelian group killed by a positive modulus has a fixed
product presentation with that same modulus. It can be used for both
an original assignment group and each of its support quotients. -/
theorem exists_of_annihilator [Finite G]
    (modulus : ℕ) (positive : 0 < modulus) (kills : ∀ x : G, modulus • x = 0) :
    ∃ C : FixedAffineProductPresentation G, C.commonModulus = modulus := by
  obtain ⟨I,types,orders,wide,⟨chart⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let index := Fintype.equivFin I
  let reindex : (∀ i : I, ZMod (orders i)) ≃+ (∀ i : Fin (Fintype.card I), ZMod (orders (index.symm i))) :=
    { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (orders i)) index
      map_add' := fun _ _ => rfl }
  let coordinates := chart.trans ((DirectSum.addEquivProd _).trans reindex)
  let order (i : Fin (Fintype.card I)) := orders (index.symm i)
  have divisibility (i : Fin (Fintype.card I)) : order i ∣ modulus := by
    let x := coordinates.symm (Pi.single i (1 : ZMod (order i)))
    have killed := congrFun (congrArg coordinates (kills x)) i
    rw [map_nsmul,map_zero] at killed
    have coordinate : coordinates x i = 1 := by
      simp [x]
    change modulus • (coordinates x i) = 0 at killed
    first | rw [coordinate,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at killed | (rw [coordinate] at killed; dsimp only at killed; rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at killed)
    exact killed
  exact ⟨{
    factorCount := Fintype.card I
    order := order
    orderPositive := fun i => (wide (index.symm i)).pos
    coordinates := coordinates
    commonModulus := modulus
    commonPositive := positive
    sourceScale := fun i => modulus / order i
    sourceFactor := fun i => (Nat.mul_div_cancel' (divisibility i)).symm
  },rfl⟩

end SymPlGH.Bridge.FixedAffineProductPresentation
