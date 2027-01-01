module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCosetFibreSupport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38OppositeProbe
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38OverlapCap
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFirstZeroCap

/-!
# The nonaffine-support descent with arbitrary vacuum

Disjoint fibres transfer the support of the weighted cap to their
union. Overlapping unequal fibres have both a double and a singleton
entry. A cancellation in the first trace gives the opposite
physical probe, whose trace has unequal fourth powers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (IsBinaryAffineSupport IsCFGWBinaryAffine)

/-- Affine support is preserved and reflected by field embeddings. -/
theorem caiFuIsBinaryAffineSupport_map_iff {K L : Type} [Field K] [Field L]
    (source : SymPlGH.Statement.Signature K 2) (embed : K →+* L) :
    IsBinaryAffineSupport (source.map embed) ↔ IsBinaryAffineSupport source := by
  constructor
  · rintro ⟨rows, exactRows⟩
    exact ⟨rows, fun word => (map_ne_zero embed).symm.trans (exactRows word)⟩
  · rintro ⟨rows, exactRows⟩
    exact ⟨rows, fun word => (map_ne_zero embed).trans (exactRows word)⟩

/-- A boundary with nonaffine support has a smaller child with nonaffine support. -/
theorem CaiFuLemma38PinResources.nonaffineSupport_exists_smallerChild
    {P : Presentation 2} (resources : CaiFuLemma38PinResources P.palette) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (probe : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (weight scale common : P.K) (root : weight ^ 4 = 1) (scaleNe : scale ≠ 0)
    (probeRead : ∀ bit : Fin 2, probe.sourceValue ![bit] = scale * (if bit = 0 then 1 else weight))
    (present : ∃ word, source.sourceValue word ≠ 0)
    (outside : ¬ IsBinaryAffineSupport (⟨n + 2, source.sourceValue⟩ : SymPlGH.Statement.Signature P.K 2))
    (affine : ∀ bit : Fin 2, IsBinaryAffineSupport
      (⟨n + 1, fun word => source.sourceValue (Fin.cons bit word)⟩ : SymPlGH.Statement.Signature P.K 2))
    (uniform : ∀ word, source.sourceValue word ≠ 0 → source.sourceValue word ^ 4 = common ^ 4) :
    ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false),
      ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let low (tail : Fin (n + 1) → Fin 2) := source.sourceValue (Fin.cons 0 tail)
  let high (tail : Fin (n + 1) → Fin 2) := source.sourceValue (Fin.cons 1 tail)
  let child := caiFuActualFreeUnaryCapAfterRotation P.palette n (n + 1) source probe
  have weightNe : weight ≠ 0 := by
    rintro rfl
    norm_num at root
  have capRead
      (actual : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true)) (w s : P.K)
      (read : ∀ bit : Fin 2, actual.sourceValue ![bit] = s * (if bit = 0 then 1 else w))
      (word : Fin (n + 1) → Fin 2) :
      (caiFuActualFreeUnaryCapAfterRotation P.palette n (n + 1) source actual).sourceValue word =
        s * (low word + w * high word) := by
    rw [caiFuActualFreeUnaryCapAfterRotation_weightedValue P n (n + 1) source actual w s read]
    dsimp only
    rw [cai_fu_rotate_last_bit_to_first, cai_fu_rotate_last_bit_to_first]
  by_cases both : ∃ tail, low tail ≠ 0 ∧ high tail ≠ 0
  · obtain ⟨overlap, overlapLive⟩ := both
    have unequal : ¬ ∀ tail, low tail ≠ 0 ↔ high tail ≠ 0 := fun equal =>
      outside (caiFuCosetSupport_of_equalAffineFibres source.sourceValue present (affine 0) equal)
    obtain ⟨single, singleLive⟩ : ∃ tail, (low tail ≠ 0 ∧ high tail = 0) ∨ (low tail = 0 ∧ high tail ≠ 0) := by
      obtain ⟨tail, unequalAt⟩ := not_forall.mp unequal
      refine ⟨tail, ?_⟩
      by_cases lowLive : low tail ≠ 0
      · exact Or.inl ⟨lowLive, not_ne_iff.mp (fun highLive =>
          unequalAt ⟨fun _ => highLive, fun _ => lowLive⟩)⟩
      · exact Or.inr ⟨not_ne_iff.mp lowLive, fun highZero => unequalAt
          ⟨fun live => False.elim (lowLive live), fun live => False.elim (live highZero)⟩⟩
    have probeResult (actual : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
        (w s : P.K) (wRoot : w ^ 4 = 1) (sNe : s ≠ 0)
        (read : ∀ bit : Fin 2, actual.sourceValue ![bit] = s * (if bit = 0 then 1 else w)) :
        (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P
          (caiFuActualFreeUnaryCapAfterRotation P.palette n (n + 1) source actual))) ∨
          low overlap + w * high overlap = 0 :=
      caiFuWeightedTrace_nonaffine_or_cancel_of_overlap P low high _ w s common wRoot sNe
        (fun _ live => uniform _ live) (fun _ live => uniform _ live)
        (capRead actual w s read) overlap single overlapLive singleLive
    rcases probeResult probe weight scale root scaleNe probeRead with bad | cancel
    · exact ⟨child, bad⟩
    obtain ⟨opposite, scalar, scalarNe, read⟩ :=
      resources.oppositeProbe_of_cancellation (n + 1) source overlap weight overlapLive.2 cancel
    have negRoot : (-weight) ^ 4 = 1 := calc
      _ = weight ^ 4 := by ring
      _ = _ := root
    rcases probeResult opposite (-weight) scalar negRoot scalarNe read with bad | cancelOpposite
    · exact ⟨_, bad⟩
    have double : 2 * low overlap = 0 := by linear_combination cancel + cancelOpposite
    exact False.elim (mul_ne_zero two_ne_zero overlapLive.1 double)
  · have disjoint (word : Fin (n + 1) → Fin 2) : low word = 0 ∨ high word = 0 := by
      by_contra! rem
      exact both ⟨word, rem⟩
    have same (word : Fin (n + 1) → Fin 2) :
        child.sourceValue word ≠ 0 ↔ low word + high word ≠ 0 := by
      rw [capRead probe weight scale probeRead]
      rcases disjoint word with lowZero | highZero
      · simp [lowZero, scaleNe, weightNe]
      · simp [highZero, scaleNe]
    have unionPresent : ∃ tail, low tail + high tail ≠ 0 := by
      obtain ⟨word, live⟩ := present
      have restore : source.sourceValue (Fin.cons (word 0) (Fin.tail word)) ≠ 0 := by
        rw [Fin.cons_self_tail]
        exact live
      refine ⟨Fin.tail word, ?_⟩
      rcases (by decide : ∀ bit : Fin 2, bit = 0 ∨ bit = 1) (word 0) with head | head
      · rw [head] at restore
        change low (Fin.tail word) ≠ 0 at restore
        simpa [(disjoint _).resolve_left restore] using restore
      · rw [head] at restore
        change high (Fin.tail word) ≠ 0 at restore
        simpa [(disjoint _).resolve_right restore] using restore
    let childSignature := caiFuComplexBoundarySignature P child
    let embed := presentationComplexEmbedding P
    obtain ⟨tail, tailLive⟩ := unionPresent
    refine ⟨child, fun inside => outside
      (caiFuCosetSupport_of_disjointAffineFibres source.sourceValue present affine disjoint ?_)⟩
    have childLive : childSignature.table tail ≠ 0 :=
      (map_ne_zero embed).mpr ((same tail).mpr tailLive)
    obtain ⟨rows, exactRows⟩ := inside.is_binary_affine_support Complex.I Complex.I_sq childSignature ⟨tail, childLive⟩
    refine ⟨rows, fun word => ?_⟩
    exact (same word).symm.trans ((map_ne_zero embed).symm.trans (exactRows word))

end SymPlGH.Bridge
