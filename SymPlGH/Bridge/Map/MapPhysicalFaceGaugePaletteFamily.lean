module

public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeOfficialValue
public import SymPlGH.Bridge.Challenge.ChallengeGroupRowOrbitTensor

/-!
# A fixed cyclic face family from an ordinary palette

Each positive-arity signature contributes finitely many cyclic
readings of its ordered group table. The right-shore table retains
the inverse-dart decoding of the official Holant convention. Bending
each reading into a face record gives a language fixed by the palette
and the state-group identification, independently of the input map.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian

variable {G K : Type} [Group G] [Zero K] {d : ℕ}

/-- Read one fixed signature on a finite group word. A wrong-length
word has value zero, matching the official row-orbit decoder. -/
def officialSignatureWordTensor
    (signature : Statement.Signature K d) (states : Fin d ≃ G)
    (shore : Bool) (word : List G) : K :=
  if hlength : word.length = signature.arity then
    officialGroupSignatureTable signature states shore
      (fun port => word.get ⟨port.val, by
        rw [hlength]
        exact port.isLt⟩)
  else 0

/-- One cyclic reading, with its final word entry bent to a charge
port in the face-gauge language. Zero-arity signatures yield no
member of the family below. -/
def officialSignatureCyclicFaceFunction
    (signature : Statement.Signature K d) (states : Fin d ≃ G)
    (shore : Bool) (offset : ℕ) : GroupFaceFunction G K :=
  groupFaceRecordFunction (signature.arity - 1)
    (fun word => cyclicallyRotatedTensor signature.arity offset
      (officialSignatureWordTensor signature states shore)
        (word.1 ++ [word.2]))

/-- The finite language of all cyclic bent tables of the fixed
palette. It contains both shores with their distinct group-dart
decoders, and contains no map-dependent row or tree data. -/
def officialPaletteCyclicFaceFamily
    (palette : Palette K d) (states : Fin d ≃ G) :
    List (GroupFaceFunction G K) :=
  ([false, true] : List Bool).flatMap fun shore =>
    (paletteSide palette shore).flatMap fun signature =>
      (List.range signature.arity).map fun offset =>
        officialSignatureCyclicFaceFunction signature states
          shore offset

/-- Every cyclic reading of a present, positive-arity signature
occurs in the fixed family, including repeated signature tables. -/
theorem officialSignatureCyclicFaceFunction_mem_family
    (palette : Palette K d) (states : Fin d ≃ G)
    (shore : Bool) (signature : Statement.Signature K d)
    (hsignature : signature ∈ paletteSide palette shore)
    (offset : ℕ) (hoffset : offset < signature.arity) :
    officialSignatureCyclicFaceFunction signature states shore
        offset ∈ officialPaletteCyclicFaceFamily palette states := by
  unfold officialPaletteCyclicFaceFamily
  apply List.mem_flatMap.mpr
  refine ⟨shore, by cases shore <;> simp, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨signature, hsignature, ?_⟩
  apply List.mem_map.mpr
  exact ⟨offset, List.mem_range.mpr hoffset, rfl⟩

/-- A local coordinate witness identifies the selected official row
and its physical cyclic reading. The table equality includes the
right-shore inverse decoder and is stated for every group word; a
separate port-order theorem can construct this witness from the
numeric rotation of a particular input. -/
structure OfficialPhysicalVertexCyclicWitness
    (palette : Palette K d)
    (raw : RawCode)
    (rotation : Equiv.Perm (Dart raw))
    (hrotation : RotationMatches raw rotation)
    (hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1)
    (hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1)
    (states : Fin d ≃ G)
    (certificate : MapTreeCotreeCertificate
      (toMapCode raw rotation)
      (toMapCode_wellFormed raw rotation))
    (index : Fin (canonicalOrbitSeeds
      ((toMapCode raw rotation).rotationPermutation
        (toMapCode_wellFormed raw rotation))).length) where
  shore : Bool
  label : Fin (paletteSide palette shore).length
  offset : Fin (((paletteSide palette shore).get label).arity)
  arity :
    (certificate.primalLocalFrontRow
      (canonicalNumericVertexEquiv
        (toMapCode raw rotation)
        (toMapCode_wellFormed raw rotation) index)).length + 1 =
      ((paletteSide palette shore).get label).arity
  table : ∀ word : List G × G,
    officialPhysicalFaceGaugeTensor palette raw rotation
        hrotation hleft hright states certificate
        (canonicalNumericVertexEquiv
          (toMapCode raw rotation)
          (toMapCode_wellFormed raw rotation) index) word =
      cyclicallyRotatedTensor
        ((paletteSide palette shore).get label).arity
        offset.val
        (officialSignatureWordTensor
          ((paletteSide palette shore).get label) states shore)
        (word.1 ++ [word.2])

end SymPlGH.Bridge
