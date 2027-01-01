module

public import SymPlGH.Problem.Planar.PlanarPottsPendantMapCode

/-!
# One numbered series subdivision of a public plane map

The old edge at `site` is split by appending a two-dart vertex. The
pairing is a conjugate of the ordinary appended pairing by one swap.
This file fixes only the raw tables and their local equations; the
whole-map plane certificate and public series writer are separate.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- Exchange the old opposite dart with the first new dart. -/
def seriesSubdivideSwap (code : MapCode) (site : Fin code.dartCount) :
    Equiv.Perm (Fin (code.dartCount + 2)) :=
  Equiv.swap (pendantOldDart code (code.pairing site))
    (pendantRootDart code)

/-- The old rotation and one new two-cycle. -/
def seriesSubdivideRotation (code : MapCode) :
    Fin (code.dartCount + 2) → Fin (code.dartCount + 2) :=
  fun dart => Equiv.swap (pendantRootDart code) (pendantLeafDart code)
    (appendedRotation code dart)

/-- Conjugating the disjoint old/new pairing exchanges edge partners. -/
def seriesSubdividePairing (code : MapCode)
    (site : Fin code.dartCount) :
    Fin (code.dartCount + 2) → Fin (code.dartCount + 2) :=
  fun dart => seriesSubdivideSwap code site
    (appendedPairing code (seriesSubdivideSwap code site dart))

/-- One old paired edge becomes a two-edge path through a new vertex. -/
def seriesSubdivideMapCode (code : MapCode)
    (site : Fin code.dartCount) : MapCode where
  dartCount := code.dartCount + 2
  rotation := seriesSubdivideRotation code
  pairing := seriesSubdividePairing code site

/-- A series subdivision adds two darts. -/
@[simp] theorem seriesSubdivideMapCode_dartCount
    (code : MapCode) (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).dartCount = code.dartCount + 2 := rfl

/-- The subdivided rotation acts on old darts by the original rotation. -/
@[simp] theorem seriesSubdivideRotation_old
    (code : MapCode) (dart : Fin code.dartCount) :
    seriesSubdivideRotation code (pendantOldDart code dart) =
      pendantOldDart code (code.rotation dart) := by
  simp only [seriesSubdivideRotation, appendedRotation_old]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantOldDart, pendantRootDart] at h
    omega
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantOldDart, pendantLeafDart] at h
    omega

/-- The subdivided rotation sends the root dart to the leaf dart. -/
@[simp] theorem seriesSubdivideRotation_root (code : MapCode) :
    seriesSubdivideRotation code (pendantRootDart code) =
      pendantLeafDart code := by
  simp [seriesSubdivideRotation]

/-- The subdivided rotation sends the leaf dart to the root dart. -/
@[simp] theorem seriesSubdivideRotation_leaf (code : MapCode) :
    seriesSubdivideRotation code (pendantLeafDart code) =
      pendantRootDart code := by
  simp [seriesSubdivideRotation]

/-- The subdivision swap sends the old partner dart to the root dart. -/
@[simp] theorem seriesSubdivideSwap_partner (code : MapCode)
    (site : Fin code.dartCount) :
    seriesSubdivideSwap code site
      (pendantOldDart code (code.pairing site)) =
      pendantRootDart code := by
  simp [seriesSubdivideSwap]

/-- The subdivision swap sends the root dart to the old partner dart. -/
@[simp] theorem seriesSubdivideSwap_root (code : MapCode)
    (site : Fin code.dartCount) :
    seriesSubdivideSwap code site (pendantRootDart code) =
      pendantOldDart code (code.pairing site) := by
  simp [seriesSubdivideSwap]

/-- The subdivision swap fixes the site dart. -/
@[simp] theorem seriesSubdivideSwap_site (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    seriesSubdivideSwap code site (pendantOldDart code site) =
      pendantOldDart code site := by
  unfold seriesSubdivideSwap
  apply Equiv.swap_apply_of_ne_of_ne
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantOldDart] at h
    exact hwell.2.2 site (Fin.ext h.symm)
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantOldDart, pendantRootDart] at h
    omega

/-- The subdivision swap fixes the leaf dart. -/
@[simp] theorem seriesSubdivideSwap_leaf (code : MapCode)
    (site : Fin code.dartCount) :
    seriesSubdivideSwap code site (pendantLeafDart code) =
      pendantLeafDart code := by
  unfold seriesSubdivideSwap
  apply Equiv.swap_apply_of_ne_of_ne
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantOldDart, pendantLeafDart] at h
    omega
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantRootDart, pendantLeafDart] at h

/-- The subdivision swap fixes old darts other than the partner. -/
theorem seriesSubdivideSwap_old_other (code : MapCode)
    (site other : Fin code.dartCount)
    (hother : other ≠ code.pairing site) :
    seriesSubdivideSwap code site (pendantOldDart code other) =
      pendantOldDart code other := by
  unfold seriesSubdivideSwap
  apply Equiv.swap_apply_of_ne_of_ne
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantOldDart] at h
    exact hother (Fin.ext h)
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantOldDart, pendantRootDart] at h
    omega

/-- The subdivided pairing sends the site dart to the root dart. -/
@[simp] theorem seriesSubdividePairing_site (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    seriesSubdividePairing code site (pendantOldDart code site) =
      pendantRootDart code := by
  simp [seriesSubdividePairing, seriesSubdivideSwap_site code hwell site]

/-- The subdivided pairing sends the site's partner to the leaf dart. -/
@[simp] theorem seriesSubdividePairing_partner (code : MapCode)
    (site : Fin code.dartCount) :
    seriesSubdividePairing code site
      (pendantOldDart code (code.pairing site)) =
      pendantLeafDart code := by
  simp [seriesSubdividePairing]

/-- The subdivided pairing sends the root dart to the site dart. -/
@[simp] theorem seriesSubdividePairing_root (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    seriesSubdividePairing code site (pendantRootDart code) =
      pendantOldDart code site := by
  simp [seriesSubdividePairing, hwell.2.1 site,
    seriesSubdivideSwap_site code hwell site]

/-- The subdivided pairing sends the leaf dart to the site's partner. -/
@[simp] theorem seriesSubdividePairing_leaf (code : MapCode)
    (site : Fin code.dartCount) :
    seriesSubdividePairing code site (pendantLeafDart code) =
      pendantOldDart code (code.pairing site) := by
  simp [seriesSubdividePairing]

/-- The subdivided pairing keeps the pairing of every other old dart. -/
theorem seriesSubdividePairing_old_other (code : MapCode)
    (hwell : code.WellFormed) (site other : Fin code.dartCount)
    (hsite : other ≠ site)
    (hpartner : other ≠ code.pairing site) :
    seriesSubdividePairing code site (pendantOldDart code other) =
      pendantOldDart code (code.pairing other) := by
  have hotherPartner : code.pairing other ≠ code.pairing site := by
    intro heq
    have h := congrArg code.pairing heq
    rw [hwell.2.1 other, hwell.2.1 site] at h
    exact hsite h
  simp [seriesSubdividePairing,
    seriesSubdivideSwap_old_other code site other hpartner,
    seriesSubdivideSwap_old_other code site
      (code.pairing other) hotherPartner]

/-- One directed old face step through `site` is split by the high new dart. -/
theorem seriesSubdivide_face_site (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).faceRotation
      (pendantOldDart code site) = pendantLeafDart code := by
  simp [MapCode.faceRotation, seriesSubdivideMapCode,
    seriesSubdividePairing_site code hwell site]

/-- The high new dart completes the old face step through `site`. -/
theorem seriesSubdivide_face_leaf (code : MapCode)
    (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).faceRotation
      (pendantLeafDart code) =
      pendantOldDart code (code.rotation (code.pairing site)) := by
  simp [MapCode.faceRotation, seriesSubdivideMapCode]

/-- The opposite old face step is split by the low new dart. -/
theorem seriesSubdivide_face_partner (code : MapCode)
    (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).faceRotation
      (pendantOldDart code (code.pairing site)) =
      pendantRootDart code := by
  simp [MapCode.faceRotation, seriesSubdivideMapCode]

/-- The low new dart completes the opposite old face step. -/
theorem seriesSubdivide_face_root (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).faceRotation
      (pendantRootDart code) =
      pendantOldDart code (code.rotation site) := by
  simp [MapCode.faceRotation, seriesSubdivideMapCode,
    seriesSubdividePairing_root code hwell site]

/-- Every other old directed face step is literally unchanged. -/
theorem seriesSubdivide_face_old_other (code : MapCode)
    (hwell : code.WellFormed) (site other : Fin code.dartCount)
    (hsite : other ≠ site)
    (hpartner : other ≠ code.pairing site) :
    (seriesSubdivideMapCode code site).faceRotation
      (pendantOldDart code other) =
      pendantOldDart code (code.faceRotation other) := by
  simp [MapCode.faceRotation, seriesSubdivideMapCode,
    seriesSubdividePairing_old_other code hwell site other hsite hpartner]

/-- The local table operation preserves the public map's well-formedness. -/
theorem seriesSubdivideMapCode_wellFormed (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).WellFormed := by
  let s := seriesSubdivideSwap code site
  have hs (x : Fin (code.dartCount + 2)) : s (s x) = x := by
    exact Equiv.swap_apply_self _ _ x
  constructor
  · change Function.Bijective (seriesSubdivideRotation code)
    exact (Equiv.swap (pendantRootDart code)
      (pendantLeafDart code)).bijective.comp
      (appendedRotation_bijective code hwell)
  constructor
  · intro dart
    change s (appendedPairing code
      (s (s (appendedPairing code (s dart))))) = dart
    rw [hs, (appendedPairing_involutive code hwell) (s dart)]
    exact hs dart
  · intro dart hfixed
    change s (appendedPairing code (s dart)) = dart at hfixed
    have hswap := congrArg s hfixed
    rw [hs] at hswap
    have hbad : appendedPairing code
        (s dart) = s dart := hswap
    exact appendedPairing_fixedPointFree code hwell _ hbad

end SymPlGH.Problem
