module

public import SymPlGH.Evaluation.Odd.Structure.RaisedMask
public import SymPlGH.Problem.Placed.PlacedChargedCarrierSupport
public import SymPlGH.Problem.Placed.PlacedAnchorTransparency
public import SymPlGH.Problem.Masked.MaskedNeutralOriginalPlacement

/-!
# The complex entrance at a placed mask with two moduli (Section 15)

Theorem 15.11 (the copied point is transparent through its neutral
shore; the blocks of the charged passage are normal and their Gram projections form a
magic array; the source square at every power and the period seam).

The library statements `chargedCarrierSupport_of_finiteRays`, `chargedCycle_source_and_period` and
`transparentAtMask_of_commonPeriod` hold at a palette with one modulus and a marked mirror.
Here they are obtained for every class numbering `C` with
double Hadamard form `F` of a placed neutral right mask `1_S` at a palette `R` with two moduli
dividing a period `N` of the interaction and with finite raw type, by reading the gadgets at
`raisedMaskPalette` (RaisedMask). The statements are matrix identities in the original colours,
so they do not depend on the palette at which the gadgets are read.

* `placedFormAt`: the placed masked form `PlacedMaskedHadamardForm` at the raised palette with
  the given chart.
* `chargedBlocks_normal_magic`: **(Theorem 15.11)** on the right shore.
* `chargedBlocks_source_period`: **(Theorem 15.11)**: the source square at every power
  `M^L[n] H^(∘n) = H^(∘n) M^R[n]` and the period seam at `N` on both shores.
* `neutralPassage_transparent`: **(Theorem 15.11)** for `O_R`: the copied point of the code passes
  every carrier colour through the neutral passage literally.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition
open SymPlGH.TwoSorted.PlacedUnaryPalette (singletonNeutralRight)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "read" => P.field.complexEmbedding
local notation "H₀" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))

/-- The hypotheses: a placed neutral right mask `1_S` at a palette whose two moduli divide a
period `N` of the interaction, with finite raw type at every ordered word. -/
structure RaisedMaskData (R : ResiduePalette P) (S : Finset (Fin q)) where
  table : Fin q → P.field.K
  placed : PlacedUnaryField R true 0 (table ∘ rightUnaryIndex)
  maskRead : ∀ j, read (table j) = if j ∈ S then 1 else 0
  live : S.Nonempty
  N : ℕ
  positive : 0 < N
  leftDivides : R.leftOrder ∣ N
  rightDivides : R.rightOrder ∣ N
  torsion : ∀ a b, P.block a b ^ N = 1
  hadamard : (Matrix.of fun a b : Fin q => read (P.block a b)).IsHadamard
  finite : ∀ {n : ℕ} (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite

namespace RaisedMaskData

variable {S : Finset (Fin q)} (X : RaisedMaskData R S)

/-- The raised palette of the data. -/
abbrev palette : ResiduePalette (singletonNeutralRight X.table X.placed).presentation :=
  raisedMaskPalette X.table X.placed X.N X.positive X.leftDivides X.rightDivides

/-- For every word, the set of rays of the boundary gadgets of the palette is finite. -/
theorem palette_finite {n : ℕ} (word : Fin n → Bool) :
    (ResidueBoundaryGadget.rays X.palette word).Finite :=
  raisedMask_finite X.table X.placed X.N X.positive X.leftDivides X.rightDivides (X.finite word)

/-- The presentation blocks of the singleton neutral right form are roots of unity of order
    dividing the left order of the palette. -/
theorem embed_torsion (a b : Fin q) :
    read ((singletonNeutralRight X.table X.placed).presentation.block a b) ^ X.palette.leftOrder = 1 := by
  change read (P.block a b) ^ X.N = 1
  rw [← map_pow, X.torsion, map_one]

/-- The marked mirror of the raised palette. -/
abbrev mirror : MarkedMirrorPlacement X.palette :=
  raisedMaskMirror X.table X.placed X.N X.positive X.leftDivides X.rightDivides

/-- The blocks of the singleton neutral presentation have period the left order. -/
theorem periodic (a b : Fin q) :
    (singletonNeutralRight X.table X.placed).presentation.block a b ^ X.palette.leftOrder = 1 :=
  raisedMask_periodic (placed := X.placed) (positive := X.positive) (leftDivides := X.leftDivides)
    (rightDivides := X.rightDivides) X.torsion a b

/-- The edge power of each block reads as the conjugate of the block. -/
theorem edge (a b : Fin q) :
    read ((singletonNeutralRight X.table X.placed).presentation.block a b ^ (X.mirror.period - 1)) =
      star (read ((singletonNeutralRight X.table X.placed).presentation.block a b)) :=
  raisedMask_edge (placed := X.placed) (positive := X.positive) (leftDivides := X.leftDivides)
    (rightDivides := X.rightDivides) X.torsion a b

/-- The left mirror labels read the left fields as their conjugates. -/
theorem left_mirror (m : Fin (singletonNeutralRight X.table X.placed).presentation.leftFields.length)
    (a : Fin q) :
    read ((singletonNeutralRight X.table X.placed).presentation.leftFields.get (X.mirror.leftLabel m) a) =
      star (read ((singletonNeutralRight X.table X.placed).presentation.leftFields.get m a)) :=
  Fin.elim0 m

/-- The right mirror labels read the right fields as their conjugates. -/
theorem right_mirror (m : Fin (singletonNeutralRight X.table X.placed).presentation.rightFields.length)
    (b : Fin q) :
    read ((singletonNeutralRight X.table X.placed).presentation.rightFields.get (X.mirror.rightLabel m) b) =
      star (read ((singletonNeutralRight X.table X.placed).presentation.rightFields.get m b)) :=
  raisedMask_rightMirror (positive := X.positive) (leftDivides := X.leftDivides)
    (rightDivides := X.rightDivides) X.maskRead m b

/-- A placed masked form at the raised palette (with its own chart). -/
theorem nonempty_placedForm :
    Nonempty (PlacedMaskedHadamardForm X.palette
      (singletonNeutralRight X.table X.placed).presentation.field.complexEmbedding S) :=
  nonempty_placedMaskedHadamardForm _ X.embed_torsion X.hadamard rfl X.table
    (raisedMaskPlacement X.table X.placed X.N X.positive X.leftDivides X.rightDivides) S X.live
    X.maskRead (X.palette_finite _) (X.palette_finite _)

/-- The placed masked form at the raised palette, with the given class numbering and double
Hadamard form (the placed class mean, class support and charged correlation do not depend on
the chart). -/
def placedFormAt (C : MaskedHadamardClassNumbering H₀ S) (F : MaskedDoubleHadamardForm C) :
    PlacedMaskedHadamardForm X.palette
      (singletonNeutralRight X.table X.placed).presentation.field.complexEmbedding S :=
  let A := Classical.choice X.nonempty_placedForm
  ⟨C, F, A.classMean, A.classSupport, A.charged⟩

/-- The placed double-Hadamard form at a numbering has that numbering. -/
@[simp] theorem placedFormAt_numbering (C : MaskedHadamardClassNumbering H₀ S)
    (F : MaskedDoubleHadamardForm C) : (X.placedFormAt C F).numbering = C := rfl

include X in
/-- **(Theorem 15.11)** on the right shore Theorem 15.11: at finite raw type the blocks
`M_yx` of the charged passage are normal, and their Gram projections `M_yx^* M_yx` form a magic
array. -/
theorem chargedBlocks_normal_magic (C : MaskedHadamardClassNumbering H₀ S)
    (F : MaskedDoubleHadamardForm C) :
    let c := carrierCodePassageBlock C.chargedPassage
    (∀ a b, (c a b)ᴴ * c a b = c a b * (c a b)ᴴ) ∧
      CheckerboardBlockProjections (carrierSupportPassage c) :=
  (X.placedFormAt C F).chargedCarrierSupport_of_finiteRays rfl X.periodic X.hadamard X.mirror
    X.edge X.left_mirror X.right_mirror (X.palette_finite _)

include X in
/-- **(Theorem 15.11)** (Theorem 15.11 with the source): the transport `L` of the charged passage `T`
by the normalized source satisfies the source square at every power,
`M^L[n] H^(∘n) = H^(∘n) M^R[n]`, and at the period `N` every powered block is its Gram
projection on both shores (the period seam: the power `N` equals the power `0`). -/
theorem chargedBlocks_source_period (C : MaskedHadamardClassNumbering H₀ S)
    (F : MaskedDoubleHadamardForm C) :
    let T := C.chargedPassage
    let L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H₀) T
    (∀ n : ℕ, let Hn := Matrix.map H₀ (· ^ n)
      carrierPowerPassage L n * ((1 : Matrix (Fin (Fintype.card (Fin q) / S.card))
          (Fin (Fintype.card (Fin q) / S.card)) ℂ) ⊗ₖ Hn) =
        (Hn ⊗ₖ (1 : Matrix (Fin (Fintype.card (Fin q) / S.card))
          (Fin (Fintype.card (Fin q) / S.card)) ℂ)) * carrierPowerPassage T n) ∧
      carrierPowerPassage T X.N = carrierPowerPassage T 0 ∧
      carrierPowerPassage L X.N = carrierPowerPassage L 0 :=
  (X.placedFormAt C F).chargedCycle_source_and_period rfl X.periodic X.hadamard X.mirror
    X.edge X.left_mirror X.right_mirror (X.palette_finite _)

include X in
/-- **(Theorem 15.11)** for `O_R` Theorem 15.11: the cap `(I ⊗ p_0^*) T_R (p_0 ⊗ I)` of the
neutral passage at the copied point `p_0` (the reference class) is the identity, so the point
passes every carrier colour literally: the block of the neutral passage from `p_0` to a code
`j` is `[j = p_0] I`. -/
theorem neutralPassage_transparent (C : MaskedHadamardClassNumbering H₀ S)
    (F : MaskedDoubleHadamardForm C) (j : Fin (Fintype.card (Fin q) / S.card)) :
    passageBlock C.neutralPassage j C.referenceClass = if j = C.referenceClass then 1 else 0 := by
  let A := X.placedFormAt C F
  obtain ⟨G⟩ := PlacedMaskedHadamardForm.nonempty_placedNeutralClassRectangle A rfl X.periodic
    X.hadamard
  exact G.transparentAtMask_of_commonPeriod F X.hadamard A.classSupport
    (raisedMaskPlacement X.table X.placed X.N X.positive X.leftDivides X.rightDivides) X.maskRead rfl
    X.periodic (X.palette_finite _) j

end RaisedMaskData

end SymPlGH.TwoSorted
