module

public import SymPlGH.Bridge.Challenge.ChallengeGroupDartLabels
public import SymPlGH.Bridge.Challenge.ChallengePlanarity
public import SymPlGH.Core.Finite.FiniteGroupPairedLabelTransport

/-!
# Official group labels in numeric map coordinates

The statement's dart numbering transports inverse-paired group
labels to the finite numeric map used by the face-gauge theorem. The
value comparison keeps the original row tables, including the
right-shore inverse decoding, and holds for any supplied rotation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core

variable {G : Type} [Group G]

/-- Exact transport of inverse-labelled darts from the official input
to its numbered combinatorial map. -/
def officialGroupMapLabelsEquiv
    (code : RawCode) (rotation : Equiv.Perm (Dart code)) :
    RankedRootedTree.PairedLabels
        (flipDart (code := code)) G ≃
      RankedRootedTree.PairedLabels
        (toMapCode code rotation).pairing G :=
  pairedLabelsTransport
    (dartEquiv code)
    (flipDart (code := code))
    (toMapCode code rotation).pairing
    (fun dart =>
      (toMapCode_pairing_dart code rotation dart).symm)

/-- The map labels at a dart are the code labels at the corresponding code dart. -/
@[simp] theorem officialGroupMapLabels_apply
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (labels : RankedRootedTree.PairedLabels
      (flipDart (code := code)) G)
    (dart : Fin (toMapCode code rotation).dartCount) :
    (officialGroupMapLabelsEquiv code rotation labels).1 dart =
      labels.1 ((dartEquiv code).symm dart) := rfl

/-- The code labels at a dart are the map labels at the corresponding map dart. -/
@[simp] theorem officialGroupMapLabels_symm_apply
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (labels : RankedRootedTree.PairedLabels
      (toMapCode code rotation).pairing G)
    (dart : Dart code) :
    ((officialGroupMapLabelsEquiv code rotation).symm labels).1
        dart = labels.1 (dartEquiv code dart) := rfl

noncomputable instance pairedNumericMapLabelsFintype
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    [Fintype G] :
    Fintype (RankedRootedTree.PairedLabels
      (toMapCode code rotation).pairing G) := by
  classical
  unfold RankedRootedTree.PairedLabels
  infer_instance

end SymPlGH.Bridge
