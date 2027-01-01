module

public import SymPlGH.Algorithm.Pfaffian.GaussianOrderedMaskPrincipalMinor
public import SymPlGH.Core.GaussianRegularChart

/-!
# Comparing the ordered pair minor with the Fock principal mode order

The unselected modes form a finset of even cardinality. The explicit
pair-mode inclusion is its unique increasing enumeration, hence its
Pfaffian is the same principal-submatrix Pfaffian used by regular
Gaussian Fock charts. This is a local coefficient identity; the
global Koszul and contraction signs are separate.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- The modes `2k` and `2k+1` of the wire pairs `k` not in the mask. -/
def modesOutsideWireMask
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected))) :
    Finset (Fin (2 * (remaining + selected))) :=
  Finset.univ.filter fun mode =>
    canonicalPairIndex mode ∉ mask

/-- The pair index of an ordered complement mode is the ordered enumeration of the complement of
    the mask. -/
theorem canonicalPairIndex_orderedMaskComplementMode
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hremaining : (Finset.univ \ mask).card = remaining)
    (mode : Fin (2 * remaining)) :
    canonicalPairIndex
        (orderedMaskComplementMode mask hremaining mode) =
      (Finset.univ \ mask).orderEmbOfFin
        hremaining (canonicalPairIndex mode) := by
  apply Fin.ext
  dsimp [canonicalPairIndex,
    orderedMaskComplementMode]
  omega

/-- The ordered complement modes lie outside the wire mask. -/
theorem orderedMaskComplementMode_mem
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hremaining : (Finset.univ \ mask).card = remaining)
    (mode : Fin (2 * remaining)) :
    orderedMaskComplementMode mask hremaining mode ∈
      modesOutsideWireMask mask := by
  simp only [modesOutsideWireMask,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [canonicalPairIndex_orderedMaskComplementMode]
  have hmem := Finset.orderEmbOfFin_mem
    (Finset.univ \ mask) hremaining
    (canonicalPairIndex mode)
  exact (Finset.mem_sdiff.mp hmem).2

/-- The ordered complement mode map is strictly increasing. -/
theorem orderedMaskComplementMode_strictMono
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hremaining : (Finset.univ \ mask).card = remaining) :
    StrictMono (orderedMaskComplementMode mask hremaining) := by
  intro first second hlt
  let pairFirst := canonicalPairIndex first
  let pairSecond := canonicalPairIndex second
  by_cases hpair : pairFirst < pairSecond
  · have hslot :=
      ((Finset.univ \ mask).orderEmbOfFin
        hremaining).strictMono hpair
    apply Fin.lt_def.mpr
    change 2 * ((Finset.univ \ mask).orderEmbOfFin
        hremaining pairFirst).val + first.val % 2 <
      2 * ((Finset.univ \ mask).orderEmbOfFin
        hremaining pairSecond).val + second.val % 2
    have hslotVal := Fin.lt_def.mp hslot
    omega
  · have hpairs : pairFirst = pairSecond := by
      apply Fin.ext
      have hle := Fin.not_lt.mp hpair
      have hmode := Fin.lt_def.mp hlt
      change second.val / 2 ≤ first.val / 2 at hle
      change first.val / 2 = second.val / 2
      omega
    apply Fin.lt_def.mpr
    change 2 * ((Finset.univ \ mask).orderEmbOfFin
        hremaining pairFirst).val + first.val % 2 <
      2 * ((Finset.univ \ mask).orderEmbOfFin
        hremaining pairSecond).val + second.val % 2
    rw [hpairs]
    have hmode := Fin.lt_def.mp hlt
    have hpairVal := congrArg Fin.val hpairs
    change first.val / 2 = second.val / 2 at hpairVal
    omega

/-- The ordered complement modes are exactly the modes outside the wire mask. -/
theorem orderedMaskComplementMode_image
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hremaining : (Finset.univ \ mask).card = remaining) :
    Finset.univ.image
        (orderedMaskComplementMode mask hremaining) =
      modesOutsideWireMask mask := by
  ext mode
  constructor
  · intro h
    obtain ⟨source, _, rfl⟩ := Finset.mem_image.mp h
    exact orderedMaskComplementMode_mem mask hremaining source
  · intro houtside
    have hpair : canonicalPairIndex mode ∈
        Finset.univ \ mask := by
      have hnot : canonicalPairIndex mode ∉ mask :=
        (Finset.mem_filter.mp houtside).2
      simp [hnot]
    let pair : Fin remaining :=
      ((Finset.univ \ mask).orderIsoOfFin hremaining).symm
        ⟨canonicalPairIndex mode, hpair⟩
    have hslot :
        (Finset.univ \ mask).orderEmbOfFin
          hremaining pair = canonicalPairIndex mode :=
      congrArg Subtype.val
        (((Finset.univ \ mask).orderIsoOfFin
          hremaining).apply_symm_apply
          ⟨canonicalPairIndex mode, hpair⟩)
    rcases mode_eq_canonicalPair_endpoint mode with
      hfirst | hsecond
    · refine Finset.mem_image.mpr
        ⟨blockFirst pair, Finset.mem_univ _, ?_⟩
      rw [orderedMaskComplementMode_first,
        hslot, ← hfirst]
    · refine Finset.mem_image.mpr
        ⟨blockSecond pair, Finset.mem_univ _, ?_⟩
      rw [orderedMaskComplementMode_second,
        hslot, ← hsecond]

/-- There are `2 * remaining` modes outside the wire mask. -/
theorem modesOutsideWireMask_card
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hremaining : (Finset.univ \ mask).card = remaining) :
    (modesOutsideWireMask mask).card = 2 * remaining := by
  rw [← orderedMaskComplementMode_image mask hremaining]
  rw [Finset.card_image_of_injective _
    (orderedMaskComplementMode_strictMono mask
      hremaining).injective]
  simp

/-- The ordered complement mode map is the order enumeration of the modes outside the wire mask. -/
theorem orderedMaskComplementMode_eq_orderEmbOfFin
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hremaining : (Finset.univ \ mask).card = remaining) :
    orderedMaskComplementMode mask hremaining =
      (modesOutsideWireMask mask).orderEmbOfFin
        (modesOutsideWireMask_card mask hremaining) := by
  apply Finset.orderEmbOfFin_unique
    (modesOutsideWireMask_card mask hremaining)
  · exact orderedMaskComplementMode_mem mask hremaining
  · exact orderedMaskComplementMode_strictMono mask hremaining

/-- Transport the cardinality of a principal mode set into the
coordinate type used to enumerate its entries. -/
theorem pfaffian_occupiedQuadratic_eq_explicit
    {K : Type} [Field K] {N n : ℕ}
    (matrix : Matrix (Fin N) (Fin N) K)
    (occupied : Finset (Fin N))
    (hcard : occupied.card = n)
    (enumeration : Fin n → Fin N)
    (horder : enumeration = occupied.orderEmbOfFin hcard) :
    pfaffian
        (SymPlGH.Core.Gaussian.occupiedQuadratic
          matrix occupied) =
      pfaffian (fun i j : Fin n =>
        matrix (enumeration i) (enumeration j)) := by
  subst n
  subst enumeration
  rfl

/-- The arbitrary-mask intrinsic coefficient is the Pfaffian of the
principal local submatrix in the increasing Fock mode order. -/
theorem canonicalLocalMatchingIntrinsicCoefficient_fockPrincipal
    {K : Type} [Field K] [CharZero K]
    {remaining selected : ℕ}
    (matrix : Matrix
      (Fin (2 * (remaining + selected)))
      (Fin (2 * (remaining + selected))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining) :
    canonicalLocalMatchingIntrinsicCoefficient
        (skewMatrixEdges matrix) mask =
      pfaffian
        (SymPlGH.Core.Gaussian.occupiedQuadratic
          matrix (modesOutsideWireMask mask)) := by
  have hprincipal :=
    canonicalLocalMatchingIntrinsicCoefficient_orderedPrincipal
      matrix hskew mask hselected hremaining
  have horder :=
    orderedMaskComplementMode_eq_orderEmbOfFin
      mask hremaining
  have hcard := modesOutsideWireMask_card
    mask hremaining
  exact hprincipal.trans
    (pfaffian_occupiedQuadratic_eq_explicit
      matrix (modesOutsideWireMask mask)
      hcard (orderedMaskComplementMode mask hremaining)
      horder).symm

/-- The number of unselected pair slots follows from the selected
mask's cardinality. -/
theorem remainingPairCount_of_selectedCard
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected) :
    (Finset.univ \ mask).card = remaining := by
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ mask)
  rw [Finset.card_univ, Fintype.card_fin,
    hselected] at h
  omega

/-- Every arbitrary canonical cup mask has the Fock principal-minor
coefficient, once its selected cardinality is specified. -/
theorem canonicalLocalMatchingIntrinsicCoefficient_fockPrincipal_of_card
    {K : Type} [Field K] [CharZero K]
    {remaining selected : ℕ}
    (matrix : Matrix
      (Fin (2 * (remaining + selected)))
      (Fin (2 * (remaining + selected))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected) :
    canonicalLocalMatchingIntrinsicCoefficient
        (skewMatrixEdges matrix) mask =
      pfaffian
        (SymPlGH.Core.Gaussian.occupiedQuadratic
          matrix (modesOutsideWireMask mask)) := by
  exact canonicalLocalMatchingIntrinsicCoefficient_fockPrincipal
    matrix hskew mask hselected
    (remainingPairCount_of_selectedCard mask hselected)

end SymPlGH.Algorithm.Pfaffian.Gaussian
