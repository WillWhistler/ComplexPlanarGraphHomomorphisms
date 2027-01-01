module

public import SymPlGH.Core.GaussianEvenAuxiliaryWordShuffle

/-!
# The phase of arbitrary bordered auxiliary blocks

The ordinary Boolean matchgate chart may have odd auxiliary rank.
Moving its local auxiliary modes into the global suffix can then
change the Pfaffian permutation sign. This is the exact correction
suppressed by the earlier even-auxiliary shuffle theorem. It is
stated for finite words, independently of any chart or graph.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian


open SymPlGH.Statement.OddInversions

variable {α : Type}

/-- For each vertex, count its auxiliary modes crossing all later
vertices' occupied physical modes. The source word alternates
physical and auxiliary blocks; the destination word puts every
physical block first. -/
def auxiliaryPlacementCrossPhase :
    List (List α × List α) → ZMod 2
  | [] => 0
  | block :: rest =>
      ((block.2.length * (physicalModeBlocks rest).length : ℕ) :
        ZMod 2) + auxiliaryPlacementCrossPhase rest

/-- Under the same numeric-order hypotheses as the
even-auxiliary lemma, arbitrary auxiliary ranks contribute exactly
the displayed crossing count. No evenness or nonzero chart
coefficient is assumed. -/
theorem listOddPhase_interleaved_eq_physical_add_auxiliary
    (rank : α → ℕ)
    (blocks : List (List α × List α))
    (hphysicalAux :
      ∀ physical ∈ physicalModeBlocks blocks,
        ∀ auxiliary ∈ auxiliaryModeBlocks blocks,
          rank physical < rank auxiliary)
    (hauxOrder : AuxiliaryModeBlocksOrdered rank blocks) :
    listOddPhase (fun _ : α => true) rank
        (interleavedModeBlocks blocks) =
      listOddPhase (fun _ : α => true) rank
        (physicalModeBlocks blocks) +
      auxiliaryPlacementCrossPhase blocks := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      obtain ⟨hauxZero, hauxCross, hauxTail⟩ := hauxOrder
      have hphysicalAuxRest :
          ∀ physical ∈ physicalModeBlocks rest,
            ∀ auxiliary ∈ auxiliaryModeBlocks rest,
              rank physical < rank auxiliary := by
        intro physical hp auxiliary ha
        exact hphysicalAux physical (by
          change physical ∈ block.1 ++ physicalModeBlocks rest
          simp [hp]) auxiliary (by
          change auxiliary ∈ block.2 ++ auxiliaryModeBlocks rest
          simp [ha])
      have hphysAuxFirst :
          ∀ physical ∈ block.1,
            ∀ auxiliary ∈ block.2,
              rank physical ≤ rank auxiliary := by
        intro physical hp auxiliary ha
        exact (hphysicalAux physical (by
          change physical ∈ block.1 ++ physicalModeBlocks rest
          simp [hp]) auxiliary (by
          change auxiliary ∈ block.2 ++ auxiliaryModeBlocks rest
          simp [ha])).le
      have hphysAuxLater :
          ∀ physical ∈ block.1,
            ∀ auxiliary ∈ auxiliaryModeBlocks rest,
              rank physical ≤ rank auxiliary := by
        intro physical hp auxiliary ha
        exact (hphysicalAux physical (by
          change physical ∈ block.1 ++ physicalModeBlocks rest
          simp [hp]) auxiliary (by
          change auxiliary ∈ block.2 ++ auxiliaryModeBlocks rest
          simp [ha])).le
      have hauxPhysLater :
          ∀ auxiliary ∈ block.2,
            ∀ physical ∈ physicalModeBlocks rest,
              rank auxiliary > rank physical := by
        intro auxiliary ha physical hp
        exact hphysicalAux physical (by
          change physical ∈ block.1 ++ physicalModeBlocks rest
          simp [hp]) auxiliary (by
          change auxiliary ∈ block.2 ++ auxiliaryModeBlocks rest
          simp [ha])
      have hcrossPA :
          listCrossPhase (fun _ : α => true) rank
            block.1 block.2 = 0 :=
        listCrossPhase_of_all_rank_le _ _ _ _ hphysAuxFirst
      have hcrossPLA :
          listCrossPhase (fun _ : α => true) rank
            block.1 (auxiliaryModeBlocks rest) = 0 :=
        listCrossPhase_of_all_rank_le _ _ _ _ hphysAuxLater
      have hcrossAPL :
          listCrossPhase (fun _ : α => true) rank
            block.2 (physicalModeBlocks rest) =
          ((block.2.length * (physicalModeBlocks rest).length : ℕ) :
            ZMod 2) :=
        listCrossPhase_const_true_of_all_rank_gt
          rank block.2 (physicalModeBlocks rest) hauxPhysLater
      have hrest := ih hphysicalAuxRest hauxTail
      change listOddPhase (fun _ : α => true) rank
          ((block.1 ++ block.2) ++ interleavedModeBlocks rest) =
        listOddPhase (fun _ : α => true) rank
          (block.1 ++ physicalModeBlocks rest) +
        (((block.2.length *
          (physicalModeBlocks rest).length : ℕ) : ZMod 2) +
          auxiliaryPlacementCrossPhase rest)
      rw [listOddPhase_append, listOddPhase_append,
        listOddPhase_append, listCrossPhase_append_left,
        listCrossPhase_interleavedModeBlocks,
        listCrossPhase_interleavedModeBlocks,
        hrest, hauxZero, hcrossPA, hcrossPLA,
        hcrossAPL]
      simp only [hauxCross, add_zero]
      ring

/-- The same crossing count with later auxiliary lengths in place
of later physical lengths. This depends only on the palette's
per-vertex auxiliary ranks. -/
def auxiliaryPairCrossPhase :
    List (List α × List α) → ZMod 2
  | [] => 0
  | block :: rest =>
      ((block.2.length * (auxiliaryModeBlocks rest).length : ℕ) :
        ZMod 2) + auxiliaryPairCrossPhase rest

/-- On a list of even total local blocks, total occupied physical
and auxiliary lengths have equal parity. -/
private theorem physical_auxiliary_length_mod_two_eq
    (blocks : List (List α × List α))
    (heven : ∀ block ∈ blocks,
      (block.1.length + block.2.length) % 2 = 0) :
    (physicalModeBlocks blocks).length % 2 =
      (auxiliaryModeBlocks blocks).length % 2 := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      have hblock : block.1.length % 2 =
          block.2.length % 2 := by
        have h := heven block (by simp)
        omega
      have hrest : ∀ b ∈ rest,
          (b.1.length + b.2.length) % 2 = 0 := by
        intro b hb
        exact heven b (by simp [hb])
      have ht := ih hrest
      change (List.flatMap Prod.fst rest).length % 2 =
        (List.flatMap Prod.snd rest).length % 2 at ht
      simp only [physicalModeBlocks, auxiliaryModeBlocks,
        List.flatMap_cons, List.length_append]
      omega

/-- A nonzero bordered chart term has even occupied-plus-auxiliary
size at each vertex. Under those parity equations, the auxiliary
placement correction is a fixed phase of the palette's auxiliary
rank word, independent of the selected edge assignment. -/
theorem auxiliaryPlacementCrossPhase_eq_pairCrossPhase
    (blocks : List (List α × List α))
    (heven : ∀ block ∈ blocks,
      (block.1.length + block.2.length) % 2 = 0) :
    auxiliaryPlacementCrossPhase blocks =
      auxiliaryPairCrossPhase blocks := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      have hrest : ∀ b ∈ rest,
          (b.1.length + b.2.length) % 2 = 0 := by
        intro b hb
        exact heven b (by simp [hb])
      have hlength := physical_auxiliary_length_mod_two_eq
        rest hrest
      have hcast :
          ((physicalModeBlocks rest).length : ZMod 2) =
          ((auxiliaryModeBlocks rest).length : ZMod 2) :=
        (ZMod.natCast_eq_natCast_iff' _ _ 2).2 hlength
      change
        ((block.2.length *
          (physicalModeBlocks rest).length : ℕ) : ZMod 2) +
          auxiliaryPlacementCrossPhase rest =
        ((block.2.length *
          (auxiliaryModeBlocks rest).length : ℕ) : ZMod 2) +
          auxiliaryPairCrossPhase rest
      rw [Nat.cast_mul, Nat.cast_mul, hcast, ih hrest]

end SymPlGH.Core.Gaussian
