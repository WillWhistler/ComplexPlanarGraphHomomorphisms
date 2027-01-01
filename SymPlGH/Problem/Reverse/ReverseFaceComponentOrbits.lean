module

public import SymPlGH.Bridge.RotationContourEulerSystem
public import SymPlGH.Problem.Black.BlackCollarVisitOrder
public import SymPlGH.Source.Permutation.PermutationInjectiveOrbitSemiconjugacy

/-!
# Exact black visits on one original component

Restriction keeps the original root dart and the ordinal of each visit.
Isolated vertices have no black visit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider.ReverseFaceComponent

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization
open SymPlGH.Bridge.RotationContour SymPlGH.Source.Permutation
open Equiv.Perm Function
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype E] {G : MultiGraph V E} [DecidableEq (Dart E)]
    (R : RotationRows G) (black : Dart E → Bool)

local notation "face" => R.rotation * reversePerm E
local notation "Part" => Component.Index G
local notation "partEdge" => Component.Edge G

/-- The face permutation of one component: its rotation composed with dart reversal. -/
abbrev localFace (c : Part) := (Component.rows G R c).rotation * reversePerm (Component.Edge G c)

/-- The black colouring of the darts of one component. -/
abbrev localBlack (c : Part) : Dart (partEdge c) → Bool := black ∘ Component.liftDart G

variable [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black]

/-- The component containing a displaced black orbit. -/
def orbitClass (o : DisplacedBlackOrbit face black) : Part :=
  Component.edgeClass G (displacedBlackOrbitRep face black o).1

private theorem edgeClass_face (a : Dart E) :
    Component.edgeClass G (face a).1 = Component.edgeClass G a.1 := by
  have host := R.rotation_host (reversePerm E a)
  change (G.dartPair (face a)).1 = _ at host
  rw [Component.edgeClass_dartHost G (face a),host,
    ← Component.edgeClass_dartHost G (reversePerm E a)]
  rfl

theorem edgeClass_sameFace {a b : Dart E} (same : (face).SameCycle a b) :
    Component.edgeClass G a.1 = Component.edgeClass G b.1 := by
  obtain ⟨n,atEnd⟩ := same.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at atEnd
  rw [← atEnd]
  clear atEnd same b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',edgeClass_face R,← ih]

theorem root_cycle (a : Dart E) (dark : black a = true) :
    (face).SameCycle (displacedBlackOrbitRep face black (displacedBlackOrbitAt face black a dark)) a :=
  (sameCycle_displacedCorner_iff face _ _).mp
    (Quotient.exact (congrArg Subtype.val (displacedBlackOrbitRep_at face black
      (displacedBlackOrbitAt face black a dark))))

def liftOrbit (c : Part) (o : DisplacedBlackOrbit (localFace R c) (localBlack black c)) :
    DisplacedBlackOrbit face black :=
  displacedBlackOrbitAt face black (Component.liftDart G o.property.choose) o.property.choose_spec.1

omit [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black] in
theorem liftOrbit_at (c : Part) (a : Dart (partEdge c)) (dark : localBlack black c a = true) :
    liftOrbit R black c (displacedBlackOrbitAt (localFace R c) (localBlack black c) a dark) =
      displacedBlackOrbitAt face black (Component.liftDart G a) dark := by
  let o := displacedBlackOrbitAt (localFace R c) (localBlack black c) a dark
  have same : (localFace R c).SameCycle o.property.choose a :=
    (sameCycle_displacedCorner_iff _ _ _).mp (Quotient.exact o.property.choose_spec.2)
  have lift := (sameCycle_iff_of_injective_semiconjugacy (localFace R c) face
    (Component.liftDart G) (Component.liftDart_injective G c) (fun a => (Component.liftDart_face G R c a).symm)
    _ _).2 same
  exact Subtype.ext (Quotient.sound ((sameCycle_displacedCorner_iff _ _ _).2 lift))

theorem liftOrbit_class (c : Part) (o : DisplacedBlackOrbit (localFace R c) (localBlack black c)) :
    orbitClass R black (liftOrbit R black c o) = c :=
  (edgeClass_sameFace R (root_cycle R black _ _)).trans o.property.choose.1.property

def restrictRoot (c : Part) (o : DisplacedBlackOrbit face black) (fits : orbitClass R black o = c) :
    Dart (partEdge c) :=
  (⟨(displacedBlackOrbitRep face black o).1,fits⟩,(displacedBlackOrbitRep face black o).2)

theorem restrictRoot_same (c : Part) {a : Dart (partEdge c)} (dark : localBlack black c a = true) :
    let o := displacedBlackOrbitAt face black (Component.liftDart G a) dark
    let fits : orbitClass R black o = c := (edgeClass_sameFace R (root_cycle R black _ _)).trans a.1.property
    (localFace R c).SameCycle (restrictRoot R black c o fits) a := by
  intro o fits
  apply (sameCycle_iff_of_injective_semiconjugacy (localFace R c) face
    (Component.liftDart G) (Component.liftDart_injective G c) (fun a => (Component.liftDart_face G R c a).symm)
    _ _).1
  exact root_cycle R black _ _

/-- Take the original representative on every restricted orbit. -/
@[instance_reducible] def localRoots (c : Part) : DisplacedBlackOrbitRoots (localFace R c) (localBlack black c) where
  rep o := restrictRoot R black c (liftOrbit R black c o) (liftOrbit_class R black c o)
  dark o := displacedBlackOrbitRep_dark face black (liftOrbit R black c o)
  atOrbit o := by
    apply Subtype.ext
    refine (Quotient.sound ((sameCycle_displacedCorner_iff _ _ _).2
      (restrictRoot_same R black c o.property.choose_spec.1))).trans o.property.choose_spec.2

/-- Each original black face belongs to exactly one original component. -/
def localOrbitEquiv (c : Part) :
    DisplacedBlackOrbit (localFace R c) (localBlack black c) ≃ {o // orbitClass R black o = c} where
  toFun o := ⟨liftOrbit R black c o,liftOrbit_class R black c o⟩
  invFun o := displacedBlackOrbitAt (localFace R c) (localBlack black c)
    (restrictRoot R black c o.val o.prop) (displacedBlackOrbitRep_dark face black o.val)
  left_inv o := (localRoots R black c).atOrbit o
  right_inv o := by
    apply Subtype.ext
    exact (liftOrbit_at R black c _ _).trans (displacedBlackOrbitRep_at face black o.val)

variable (c : Component.Index G)
local instance : DisplacedBlackOrbitRoots (localFace R c) (localBlack black c) := localRoots R black c

/-- The directed face of the restricted original row has the same period. -/
theorem local_visit_tail (o : DisplacedBlackOrbit (localFace R c) (localBlack black c)) :
    displacedBlackVisitTail (localFace R c) (localBlack black c) o =
      displacedBlackVisitTail face black (localOrbitEquiv R black c o).val := by
  let a := displacedBlackOrbitRep (localFace R c) (localBlack black c) o
  have step : Semiconj (Component.liftDart G) (localFace R c) face := Component.liftDart_face G R c
  have period : minimalPeriod (localFace R c) a = minimalPeriod face (Component.liftDart G a) := by
    apply Nat.dvd_antisymm
    · apply IsPeriodicPt.minimalPeriod_dvd
      apply Component.liftDart_injective G c
      rw [step.iterate_right]
      exact isPeriodicPt_minimalPeriod _ _
    · apply IsPeriodicPt.minimalPeriod_dvd
      change face^[minimalPeriod (localFace R c) a] (Component.liftDart G a) = _
      rw [← step.iterate_right]
      exact congrArg (Component.liftDart G) (isPeriodicPt_minimalPeriod _ _)
  exact congrArg (fun k => k-1) period

omit [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black] in
/-- If the black marking is face-stable, so is its local restriction. -/
theorem local_stable (stable : ∀ a, black (face a) = black a) (a : Dart (partEdge c)) :
    localBlack black c (localFace R c a) = localBlack black c a := by
  change black (Component.liftDart G (localFace R c a)) = black (Component.liftDart G a)
  exact (congrArg black (Component.liftDart_face G R c a)).trans (stable (Component.liftDart G a))

/-- The local clock reads the same original dart at each finite ordinal. -/
theorem local_visit_read (stable : ∀ a, black (face a) = black a) (o : DisplacedBlackOrbit (localFace R c) (localBlack black c))
    (i : Fin (displacedBlackVisitTail (localFace R c) (localBlack black c) o + 1)) :
    Component.liftDart G (displacedBlackVisitRead (localFace R c) (localBlack black c)
      (local_stable R black c stable) ⟨o,i⟩).val =
      (displacedBlackVisitRead face black stable ⟨(localOrbitEquiv R black c o).val,
        i.cast (congrArg (· + 1) (local_visit_tail R black c o))⟩).val := by
  change Component.liftDart G (((localFace R c)^[i.val])
    (displacedBlackOrbitRep (localFace R c) (localBlack black c) o)) = _
  have step : Semiconj (Component.liftDart G) (localFace R c) face := Component.liftDart_face G R c
  rw [step.iterate_right]
  rfl

/-- The edge class of a displaced black visit's dart is the orbit class of the visit. -/
theorem visit_edgeClass (stable : ∀ a, black (face a) = black a) (v : DisplacedBlackVisit face black) :
    Component.edgeClass G (displacedBlackVisitRead face black stable v).val.1 = orbitClass R black v.1 := by
  have same : (face).SameCycle (displacedBlackOrbitRep face black v.1)
      (displacedBlackVisitRead face black stable v).val := by
    refine ⟨(v.2.val : ℤ),?_⟩
    rw [zpow_natCast,← Equiv.Perm.iterate_eq_pow]
    rfl
  exact (edgeClass_sameFace R same).symm

end SymPlGH.ProjectingSpider.ReverseFaceComponent
