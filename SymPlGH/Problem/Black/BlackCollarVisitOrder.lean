module

public import SymPlGH.Problem.Ordered.OrderedDisplacedBlackDiscs
public import SymPlGH.Problem.AlternatingFaceOrbitClock
public import PlanarHom.FinitePermutationCycleWords

/-!
# Literal black visits on the measured disjoint collars

The representatives name already selected disks. Their ordinal rows
cover the original black darts exactly once, with a separate ordinal
even for multiple visits to one old vertex.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Function Equiv.Perm

variable {A : Type} (P : Equiv.Perm A) (black : A → Bool)

/-- A face writer can prescribe the first occurrence of every selected
orbit. The default still uses the original existential representative. -/
class DisplacedBlackOrbitRoots where
  rep : DisplacedBlackOrbit P black → A
  dark : ∀ o, black (rep o) = true
  atOrbit : ∀ o, displacedBlackOrbitAt P black (rep o) (dark o) = o

instance (priority := 100) displacedBlackOrbitRootsDefault : DisplacedBlackOrbitRoots P black where
  rep o := o.property.choose
  dark o := o.property.choose_spec.1
  atOrbit o := Subtype.ext o.property.choose_spec.2

variable [roots : DisplacedBlackOrbitRoots P black]

/-- The representative of a displaced black orbit. -/
def displacedBlackOrbitRep (o : DisplacedBlackOrbit P black) : A := roots.rep o

/-- The displaced orbit representative is dark. -/
theorem displacedBlackOrbitRep_dark (o : DisplacedBlackOrbit P black) :
    black (displacedBlackOrbitRep P black o) = true := roots.dark o

/-- The displaced black orbit at the representative of an orbit is that orbit. -/
theorem displacedBlackOrbitRep_at (o : DisplacedBlackOrbit P black) :
    displacedBlackOrbitAt P black (displacedBlackOrbitRep P black o)
      (displacedBlackOrbitRep_dark P black o) = o := roots.atOrbit o

/-- The minimal period of the representative of a displaced black orbit, minus one. -/
def displacedBlackVisitTail (o : DisplacedBlackOrbit P black) : ℕ :=
  minimalPeriod P (displacedBlackOrbitRep P black o)-1

variable [Finite A]

/-- The visit tail of a displaced black orbit plus one is its minimal period. -/
theorem displacedBlackVisitTail_succ (o : DisplacedBlackOrbit P black) :
    displacedBlackVisitTail P black o + 1 = minimalPeriod P (displacedBlackOrbitRep P black o) := by
  unfold displacedBlackVisitTail
  exact Nat.sub_add_cancel
    (minimalPeriod_pos_of_mem_periodicPts (P.injective.mem_periodicPts _))

/-- The visits of the displaced black orbits. -/
abbrev DisplacedBlackVisit := Σ o : DisplacedBlackOrbit P black, Fin (displacedBlackVisitTail P black o+1)

omit roots in
/-- `DisplacedBlackOrbit P black` is finite. -/
noncomputable instance displacedBlackOrbitFintype : Fintype (DisplacedBlackOrbit P black) :=
  Fintype.ofFinite _

/-- `DisplacedBlackVisit P black` is finite. -/
instance displacedBlackVisitFinite : Finite (DisplacedBlackVisit P black) := by infer_instance

variable (stable : ∀ a, black (P a) = black a)

include stable in
omit [Finite A] roots in
theorem BlackCollarVisitOrder.black_iterate (a : A) (n : ℕ) : black ((P^[n]) a) = black a := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [iterate_succ_apply',stable,ih]
open BlackCollarVisitOrder

/-- The corner label at a physical rim ordinal. -/
def displacedBlackVisitRead (v : DisplacedBlackVisit P black) : {a : A // black a = true} :=
  ⟨(P^[v.2.val]) (displacedBlackOrbitRep P black v.1),
    (black_iterate P black stable _ _).trans (displacedBlackOrbitRep_dark P black v.1)⟩

omit [Finite A] roots in
private theorem sameCycle_fromFalse (a : A) (n : ℕ) :
    (alternatingBoundaryStep P).SameCycle (a,false) ((P^[n]) a,true) := by
  refine ⟨((2*n+1 : ℕ) : ℤ),?_⟩
  rw [zpow_natCast,← Equiv.Perm.iterate_eq_pow,alternatingBoundaryStep_odd]

omit [Finite A] in
/-- Every physical visit lies on its indicated chosen disk. -/
theorem displacedBlackVisitRead_orbit (v : DisplacedBlackVisit P black) :
    displacedBlackOrbitAt P black (displacedBlackVisitRead P black stable v).val
      (displacedBlackVisitRead P black stable v).prop = v.1 := by
  rw [← displacedBlackOrbitRep_at P black v.1]
  apply Subtype.ext
  apply Quotient.sound
  exact (sameCycle_fromFalse P (displacedBlackOrbitRep P black v.1) v.2.val).symm.trans
    (sameCycle_fromFalse P (displacedBlackOrbitRep P black v.1) 0)

omit roots in
/-- The corner-side loop preserves exactly the original face orbits. -/
theorem sameCycle_displacedCorner_iff (a b : A) :
    (alternatingBoundaryStep P).SameCycle (a,true) (b,true) ↔ P.SameCycle a b := by
  constructor
  · intro same
    have read : (alternatingBoundaryStep P).SameCycle (a,false) (b,true) :=
      (sameCycle_fromFalse P a 0).trans same
    obtain ⟨n, atB⟩ := read.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at atB
    have parity : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    rcases parity with even | odd
    · rw [even,alternatingBoundaryStep_even] at atB
      cases congrArg Prod.snd atB
    · rw [odd,alternatingBoundaryStep_odd] at atB
      exact ⟨((n/2 : ℕ) : ℤ),by
        rw [zpow_natCast,← Equiv.Perm.iterate_eq_pow]
        exact congrArg Prod.fst atB⟩
  · intro same
    obtain ⟨n,atB⟩ := same.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at atB
    exact (sameCycle_fromFalse P a 0).symm.trans (atB ▸ sameCycle_fromFalse P a n)

include stable in
/-- The displaced visit readout is bijective. -/
theorem displacedBlackVisitRead_bijective :
    Function.Bijective (displacedBlackVisitRead P black stable) := by
  constructor
  · rintro ⟨o,i⟩ ⟨o',j⟩ same
    have orbit : o = o' :=
      (displacedBlackVisitRead_orbit P black stable ⟨o,i⟩).symm.trans
        ((congrArg (fun a : {a : A // black a = true} => displacedBlackOrbitAt P black a.val a.prop)
          same).trans (displacedBlackVisitRead_orbit P black stable ⟨o',j⟩))
    subst o'
    congr 1
    apply Fin.ext
    have left : i.val < minimalPeriod P (displacedBlackOrbitRep P black o) :=
      displacedBlackVisitTail_succ P black o ▸ i.isLt
    have right : j.val < minimalPeriod P (displacedBlackOrbitRep P black o) :=
      displacedBlackVisitTail_succ P black o ▸ j.isLt
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod left right).mp (congrArg Subtype.val same)
  · intro a
    let o := displacedBlackOrbitAt P black a.val a.prop
    let b := displacedBlackOrbitRep P black o
    have names : (alternatingBoundaryStep P).SameCycle (a.val,true) (b,true) :=
      Quotient.exact (congrArg Subtype.val (displacedBlackOrbitRep_at P black o)).symm
    have cyclic : P.SameCycle b a.val :=
      (sameCycle_displacedCorner_iff P b a.val).mp names.symm
    have member := (PlanarHom.FinitePermutationCycles.mem_cycleWord P b a.val).mpr cyclic
    obtain ⟨i,fits,atA⟩ := (PlanarHom.FinitePermutationReturnWords.mem_orbitPrefix P
      (minimalPeriod P b) b a.val).mp member
    refine ⟨⟨o,⟨i,?_⟩⟩,Subtype.ext atA⟩
    exact (displacedBlackVisitTail_succ P black o).symm ▸ fits

/-- The complete correspondence from physical rim ranks to the original
black darts, with their original edge and direction. -/
def displacedBlackVisitEquiv : DisplacedBlackVisit P black ≃ {a : A // black a = true} :=
  Equiv.ofBijective _ (displacedBlackVisitRead_bijective P black stable)

end PlanarHom.MultiGraph
