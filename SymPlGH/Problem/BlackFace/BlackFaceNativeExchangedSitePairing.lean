module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeRailExchange

/-!
# The site pairing that follows the exchanged rail rotation

The original trace needs the coherent exchange of both sides of
all doubled spokes. At a site the resulting oriented cycle has
an arm, then two rails of one leaf, then the next arm. This
order determines a new bijective pairing of arms with leaves.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

abbrev BlackFaceNativeExchangedSitePairing.graph := checkerboardNativeRailSkeleton input success seed
open BlackFaceNativeExchangedSitePairing
abbrev BlackFaceNativeExchangedSitePairing.wires := CheckerboardNativeWire input success
private abbrev exchange := checkerboardNativeDartRailExchange input success
private abbrev rows := checkerboardNativeRotationRows input success seed
abbrev BlackFaceNativeExchangedSitePairing.rotate := checkerboardNativeExchangedRotation input success seed

theorem exchanged_host (a : Dart (wires input success)) :
    ((graph input success seed).dartPair (rotate input success seed a)).1 =
      ((graph input success seed).dartPair a).1 :=
  (checkerboardNativeDartRailExchange_host input success seed ((rows input success seed).rotation (exchange input success a))).trans
    (((rows input success seed).rotation_host (exchange input success a)).trans
      (checkerboardNativeDartRailExchange_host input success seed a))

variable (v : PublicExteriorSite input)

abbrev BlackFaceNativeExchangedSitePairing.slots := CheckerboardSiteRailSlot input v
abbrev BlackFaceNativeExchangedSitePairing.hostChart := checkerboardNativeHostSocket input success seed (.inl v)
abbrev BlackFaceNativeExchangedSitePairing.dart := checkerboardNativeSocketDart input success seed (.inl v)

def BlackFaceNativeExchangedSitePairing.step (p : slots input v) : slots input v :=
  let a := hostChart input success seed v p
  (hostChart input success seed v).symm ⟨rotate input success seed a.val,
    (exchanged_host input success seed a.val).trans a.property⟩

theorem BlackFaceNativeExchangedSitePairing.step_injective : Function.Injective (step input success seed v) := by
  intro p q equal
  have label := congrArg Subtype.val ((hostChart input success seed v).symm.injective equal)
  have same : (hostChart input success seed v p).val = (hostChart input success seed v q).val :=
    (rotate input success seed).injective label
  exact (hostChart input success seed v).injective (Subtype.ext same)

/-- The compiled exchange restricts to a literal permutation on
the sockets of each original site, including empty sites. -/
def checkerboardExchangedSiteRotation : Equiv.Perm (slots input v) :=
  Equiv.ofBijective (step input success seed v)
    ⟨step_injective input success seed v,Finite.surjective_of_injective (step_injective input success seed v)⟩

abbrev siteTurn := checkerboardExchangedSiteRotation input success seed v

/-- Restricting to the site changes no literal directed wire address. -/
theorem checkerboardExchangedSiteRotation_dart (p : slots input v) :
    dart input success seed v (siteTurn input success seed v p) =
      rotate input success seed (dart input success seed v p) := by
  let a := hostChart input success seed v p
  let b : HostDart (graph input success seed) (.inl v) :=
    ⟨rotate input success seed a.val,(exchanged_host input success seed a.val).trans a.property⟩
  exact congrArg Subtype.val ((hostChart input success seed v).apply_symm_apply b)

private theorem dart_injective : Function.Injective (dart input success seed v) :=
  fun _ _ same => (hostChart input success seed v).injective (Subtype.ext same)

variable (well : (publicBlockFaceMap input).WellFormed)

abbrev BlackFaceNativeExchangedSitePairing.pair := checkerboardPrintedArmLeafPair input well success v

/-- The exchanged positive cycle still traverses rail zero,
then rail one, at each original black leaf. -/
theorem checkerboardExchangedSiteRotation_leaf_zero (leaf : CheckerboardPrintedLeaves input v) :
    siteTurn input success seed v (.inr (leaf,0)) = .inr (leaf,1) := by
  apply dart_injective input success seed v
  rw [checkerboardExchangedSiteRotation_dart]
  let d := dart input success seed v
  let t := (rows input success seed).rotation
  have exchanged (k : Fin 2) : exchange input success (d (.inr (leaf,k))) = d (.inr (leaf,k.rev)) :=
    checkerboardNativeDartRailExchange_socket input success seed (.inl v) (.inr (leaf,k))
  have prev : t.symm (d (.inr (leaf,0))) = d (.inr (leaf,1)) :=
    checkerboardNativeSiteDart_leaf_previous input success seed v leaf
  have next : t (d (.inr (leaf,1))) = d (.inr (leaf,0)) := (t.eq_symm_apply).mp prev.symm
  change exchange input success (t (exchange input success (d (.inr (leaf,0))))) = _
  rw [exchanged,show (0 : Fin 2).rev = 1 from rfl,next,exchanged]
  rfl

/-- The last rail reaches the arm of its original pair. -/
theorem checkerboardExchangedSiteRotation_leaf_one (leaf : CheckerboardPrintedLeaves input v) :
    siteTurn input success seed v (.inr (leaf,1)) = .inl ((pair input success v well).symm leaf) := by
  apply dart_injective input success seed v
  rw [checkerboardExchangedSiteRotation_dart]
  let d := dart input success seed v
  let t := (rows input success seed).rotation
  let arm := (pair input success v well).symm leaf
  have fits : pair input success v well arm = leaf := (pair input success v well).apply_symm_apply leaf
  have prev : t.symm (d (.inl arm)) = d (.inr (leaf,0)) :=
    (checkerboardNativeSiteDart_arm_previous input well success seed v arm).trans
      (congrArg (fun b => d (.inr (b,0))) fits)
  have next : t (d (.inr (leaf,0))) = d (.inl arm) := (t.eq_symm_apply).mp prev.symm
  have flipRail : exchange input success (d (.inr (leaf,1))) = d (.inr (leaf,0)) :=
    checkerboardNativeDartRailExchange_socket input success seed (.inl v) (.inr (leaf,1))
  have flipArm : exchange input success (d (.inl arm)) = d (.inl arm) :=
    checkerboardNativeDartRailExchange_socket input success seed (.inl v) (.inl arm)
  change exchange input success (t (exchange input success (d (.inr (leaf,1))))) = _
  rw [flipRail,next,flipArm]

include well in
theorem arm_has_next_leaf (arm : CheckerboardPrintedArms input v) :
    ∃ leaf, siteTurn input success seed v (.inl arm) = .inr (leaf,0) := by
  let turn := siteTurn input success seed v
  rcases address : turn (.inl arm) with other | ⟨leaf,k⟩
  · let mate := pair input success v well other
    have next : turn (.inr (mate,1)) = .inl other := by
      exact (checkerboardExchangedSiteRotation_leaf_one input success seed v well mate).trans
        (congrArg Sum.inl ((pair input success v well).symm_apply_apply other))
    exact (Sum.inl_ne_inr (turn.injective (address.trans next.symm))).elim
  · have options : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases options k with rfl | rfl
    · exact ⟨leaf,rfl⟩
    · have hit := checkerboardExchangedSiteRotation_leaf_zero input success seed v leaf
      exact (Sum.inl_ne_inr (turn.injective (address.trans hit.symm))).elim

include success seed well in
/-- After exchanging rails, each original arm is followed by one
new leaf group. This accounts for all original leaves exactly once. -/
def checkerboardExchangedSiteLeafPair : CheckerboardPrintedArms input v ≃ CheckerboardPrintedLeaves input v := by
  let next := fun a => Classical.choose (arm_has_next_leaf input success seed v well a)
  have read (a) : siteTurn input success seed v (.inl a) = .inr (next a,0) :=
    Classical.choose_spec (arm_has_next_leaf input success seed v well a)
  have unique : Function.Injective next := by
    intro a b equal
    exact Sum.inl.inj ((siteTurn input success seed v).injective
      ((read a).trans ((congrArg (fun x => (.inr (x,0) : slots input v)) equal).trans (read b).symm)))
  refine Equiv.ofBijective next ⟨unique,?_⟩
  have onto := Finite.surjective_of_injective ((pair input success v well).symm.injective.comp unique)
  intro b
  obtain ⟨a,read⟩ := onto ((pair input success v well).symm b)
  exact ⟨a,(pair input success v well).symm.injective read⟩

/-- The local exchanged successor of an arm selects exactly its
new labelled leaf, with the rail roles unchanged. -/
theorem checkerboardExchangedSiteRotation_arm (arm : CheckerboardPrintedArms input v) :
    siteTurn input success seed v (.inl arm) = .inr (checkerboardExchangedSiteLeafPair input success seed v well arm,0) :=
  Classical.choose_spec (arm_has_next_leaf input success seed v well arm)

end SymPlGH.Record
