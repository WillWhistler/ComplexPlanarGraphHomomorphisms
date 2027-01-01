module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductExistence
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductLinearCertificate
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicLinearRows

/-!
# Affine rows for local cosets in a fixed product group
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Bridge.FixedAffineProductPresentation

open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

variable {G : Type*} [AddCommGroup G] [Finite G] (C : FixedAffineProductPresentation G)

set_option backward.isDefEq.respectTransparency false in
/-- Every affine coset in a fixed finite product group is exactly a
fixed list of valid numeric rows at the scaled coordinates. -/
theorem exists_stateRow_cosetSystem (H : AddSubgroup G) (shift : G) :
    ∃ rows : List NumericRow,
      (∀ row ∈ rows, RowValid C.commonModulus C.factorCount row) ∧
      ∀ x : G, SystemSolution C.commonModulus (C.factorCount,rows) (C.stateRow x) ↔ x-shift ∈ H := by
  let q := QuotientAddGroup.mk' H
  have quotientKills (x : G ⧸ H) : C.commonModulus • x = 0 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    change C.commonModulus • q x = 0
    rw [← map_nsmul,C.commonModulus_nsmul_eq_zero,map_zero]
  obtain ⟨T,sameModulus⟩ := exists_of_annihilator C.commonModulus C.commonPositive quotientKills
  let project (i : Fin T.factorCount) : (G ⧸ H) →+ ZMod (T.order i) :=
    (Pi.evalAddMonoidHom (fun j => ZMod (T.order j)) i).comp T.coordinates.toAddMonoidHom
  let coordinate (i : Fin T.factorCount) : G →+ ZMod C.commonModulus :=
    (ZMod.ringEquivCongr sameModulus).toAddMonoidHom.comp ((T.factorToCommon i).comp ((project i).comp q))
  choose coeff bounds coeffRead using fun i => C.exists_commonLinearCoefficients (coordinate i)
  let equation (i : Fin T.factorCount) : NumericRow :=
    (List.ofFn fun j : Fin C.factorCount => (j.val,coeff i j),(coordinate i shift).val)
  let rows := List.ofFn equation
  have : NeZero C.commonModulus := ⟨C.commonPositive.ne'⟩
  have rowValid (r : NumericRow) (mem : r ∈ rows) : RowValid C.commonModulus C.factorCount r := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    refine ⟨ZMod.val_lt _,?_⟩
    intro term used
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp used
    exact ⟨j.isLt,bounds i j⟩
  refine ⟨rows,rowValid,fun x => ?_⟩
  have read (i : Fin T.factorCount) :
      linearRowValue C.commonModulus (C.stateRow x) (equation i).1 = coordinate i x := by
    change ((List.ofFn fun j : Fin C.factorCount => (j.val,coeff i j)).map
      (fun term => (term.2 : ZMod C.commonModulus) * ((C.stateRow x)[term.1]?.getD 0 : ℕ))).sum = _
    rw [List.map_ofFn,List.sum_ofFn,coeffRead]
    apply Finset.sum_congr rfl
    intro j _
    simp [stateRow,Nat.cast_mul]
  have equal : (∀ i, coordinate i x = coordinate i shift) ↔ q x = q shift := by
    constructor
    · intro all
      apply T.coordinates.injective
      funext i
      have eq := (ZMod.ringEquivCongr sameModulus).injective (all i)
      exact (T.factorToCommon_injective i) eq
    · intro eq i
      exact congrArg (fun y => (ZMod.ringEquivCongr sameModulus)
        (T.factorToCommon i (T.coordinates y i))) eq
  rw [systemSolution_iff_linearRows]
  have width : (C.stateRow x).length = C.factorCount := by simp [stateRow]
  have canonical : ∀ i ∈ C.stateRow x, i < C.commonModulus := by
    intro a mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact C.encodedCoordinate_lt x i
  have linear : (∀ r ∈ rows, linearRowValue C.commonModulus (C.stateRow x) r.1 =
      (r.2 : ZMod C.commonModulus)) ↔ ∀ i, coordinate i x = coordinate i shift := by
    constructor
    · intro test i
      have check := test (equation i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
      rw [read] at check
      exact check.trans (ZMod.natCast_zmod_val _)
    · intro all r mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      rw [read,all]
      exact (ZMod.natCast_zmod_val _).symm
  have exactQuotient : q x = q shift ↔ x-shift ∈ H := QuotientAddGroup.eq_iff_sub_mem
  exact (and_iff_right ⟨C.commonPositive,rowValid⟩).trans
    ((and_iff_right width).trans ((and_iff_right canonical).trans (linear.trans (equal.trans exactQuotient))))

end SymPlGH.Bridge.FixedAffineProductPresentation
