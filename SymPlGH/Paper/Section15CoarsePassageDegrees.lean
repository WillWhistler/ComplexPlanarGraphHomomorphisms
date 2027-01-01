module

public import SymPlGH.Evaluation.Odd.Structure.ChargedNormal
public import SymPlGH.Problem.Placed.PlacedCyclicClassCarriers

/-!
# The passage of the coarse classes through the wire, and its powers at every degree
(Theorem 15.11(b), (d))

Let `W` have finite type, with a realisable neutral right mask `1_S` and a period `N` of its
entries (`RaisedMaskData`), and let `C` be a class numbering of the mask. The passage `σ` of the
label wire of the coarse classes of columns through the right leg of degree `-1` is the charged
passage `T = C.chargedPassage`: its entry at the coarse classes `(J', J)` is the array `Q_{JJ'}` of
Theorem 15.11(a), and its entries on the other factor are the matrices `M_{yx}` on the coarse
classes.

* `coarsePassage_isPassage`: **Theorem 15.11(b), the passage**: `T` is unitary, it commutes with
  the copying tensor of the coarse classes and its adjoint, and it carries the vector `𝟙` of the
  coarse classes past every vector; when `W` has finite type its entries `M_{yx}` are normal and
  their Gram projections `M_{yx}^* M_{yx}` form a magic array; and it is realisable on the right
  leg of degree `-1`: an original graph with the mask substituted has the table of `T`, up to a
  nonzero scalar of the field, in the charts of the coarse classes and of the colours.
* `coarsePassage_degree_realisable`: **Theorem 15.11(d), the passages at every degree**: for every
  `n` the power `T^[n]` (entries `M_{yx}^n`, and `P_{yx}` at `n = 0`) is unitary and realisable on
  the right leg of degree `-n`, and the left passage, the transport of `T` by the normalized
  source, has its power `n` unitary and realisable on the left leg of degree `n`.
* `coarsePassage_degree_copy`: the powers commute with the copying maps between the legs: the
  passage through two legs of degrees `n` and `m` in turn, followed by the copying of the colours,
  is the copying followed by the passage of degree `n + m`, on both sides of the copying.
* `coarsePassage_period`: the passages agree at the period: `T^[N] = T^[0]`, on both sides, and
  the powers depend on the degree modulo `N` only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.CoarsePassage

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator (PlacedCarrierRead)
open SymPlGH.TwoSorted.PlacedMaskedHadamardForm (rightCyclicCharge leftCyclicCharge)
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open SymPlGH.TwoSorted.PlacedUnaryPalette (singletonNeutralRight)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}


/-- The coarse classes of a set `S` of columns: the indices of the classes of a class numbering
of the mask `1_S`. -/
abbrev CoarseClasses (q : ℕ) (S : Finset (Fin q)) : Type := Fin (Fintype.card (Fin q) / S.card)

/-- The matrix of the entries of a presentation, read in the complex numbers. -/
abbrev entryMatrix (P : Presentation q q) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun a b => P.field.complexEmbedding (P.block a b)

/-- The power one of a passage with normal entries whose Gram projections form a magic array is
the passage itself. -/
theorem carrierPowerPassage_one_of_magic {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
    [DecidableEq D] (T : Matrix (X × D) (D × X) ℂ)
    (normal : ∀ a b, (carrierCodePassageBlock T a b)ᴴ * carrierCodePassageBlock T a b =
      carrierCodePassageBlock T a b * (carrierCodePassageBlock T a b)ᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock T))) :
    carrierPowerPassage T 1 = T := by
  ext ⟨x, j⟩ ⟨i, y⟩
  exact congrFun (congrFun (supportedCarrierPower_one (carrierCodePassageBlock T x y) (normal x y)
    (magic.idempotent x y)) j) i

section Raised

variable (X : RaisedMaskData R S) (C : MaskedHadamardClassNumbering (entryMatrix P) S)

/-- **The passage of the coarse classes through the wire** (Theorem 15.11(b)): the charged passage
`T` of the coarse classes of columns through the right leg of degree `-1` is unitary; the copying
tensor of the coarse classes and its adjoint are natural for it; the vector `𝟙` of the coarse
classes passes it; its entries on the coarse classes are normal and their Gram projections form a
magic array; and it is realisable on the right leg of degree `-1`, by an original graph with the
mask substituted, read in the charts of the coarse classes and of the colours up to a nonzero
scalar. -/
theorem coarsePassage_isPassage :
    let T := C.chargedPassage
    (Tᴴ * T = 1 ∧ T * Tᴴ = 1) ∧
      (MatrixPassNatural (successiveCablePassage T T) T (coordinateCopy (C := (CoarseClasses q S)))ᴴ ∧
        MatrixPassNatural T (successiveCablePassage T T) (coordinateCopy (C := (CoarseClasses q S)))) ∧
      MatrixPassNatural unitCarrierPassage T (Matrix.of fun (_ : (CoarseClasses q S)) (_ : Unit) => (1 : ℂ)) ∧
      (∀ a b, (carrierCodePassageBlock T a b)ᴴ * carrierCodePassageBlock T a b =
        carrierCodePassageBlock T a b * (carrierCodePassageBlock T a b)ᴴ) ∧
      CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock T)) ∧
      Nonempty (PlacedCarrierRead (code := fun _ : Fin 1 => true) (g := 0) (side := true)
        (singletonNeutralRight X.table X.placed).presentation.field.complexEmbedding
        (physicalPinChart (controlEmbedding q q) * C.classInclusion)
        (physicalPinChart (controlEmbedding q q)) (rightCyclicCharge X.palette 1) T) := by
  intro T
  obtain ⟨F⟩ := nonempty_maskedDoubleHadamardForm C X.hadamard
  obtain ⟨normal, magic⟩ := X.chargedBlocks_normal_magic C F
  have carriers := (X.placedFormAt C F).nonempty_cyclicClassCarriers rfl X.periodic X.hadamard X.mirror
    X.edge X.left_mirror X.right_mirror (X.palette_finite _) 1
  have one : carrierPowerPassage T 1 = T := carrierPowerPassage_one_of_magic T normal magic
  refine ⟨C.chargedPassage_unitary F X.hadamard, C.chargedPassage_copyNatural F X.hadamard,
    C.chargedPassage_unitNatural F X.hadamard, normal, magic, ?_⟩
  rw [← one]
  exact carriers.1

/-- **The passages at every degree** (Theorem 15.11(d)): for every `n`, the power `n` of the
passage `T` of the coarse classes of columns is unitary and realisable on the right leg of degree
`-n`, and the power `n` of the left passage, the transport of `T` by the normalized source, is
unitary and realisable on the left leg of degree `n`; both by original graphs with the mask
substituted, read in the charts of the coarse classes and of the colours up to nonzero scalars. -/
theorem coarsePassage_degree_realisable (n : ℕ) :
    let T := C.chargedPassage
    let U := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (entryMatrix P)) T
    let J := physicalPinChart (controlEmbedding q q) * C.classInclusion
    ((carrierPowerPassage T n)ᴴ * carrierPowerPassage T n = 1 ∧
        carrierPowerPassage T n * (carrierPowerPassage T n)ᴴ = 1) ∧
      ((carrierPowerPassage U n)ᴴ * carrierPowerPassage U n = 1 ∧
        carrierPowerPassage U n * (carrierPowerPassage U n)ᴴ = 1) ∧
      Nonempty (PlacedCarrierRead (code := fun _ : Fin 1 => true) (g := 0) (side := true)
        (singletonNeutralRight X.table X.placed).presentation.field.complexEmbedding J
        (physicalPinChart (controlEmbedding q q)) (rightCyclicCharge X.palette n) (carrierPowerPassage T n)) ∧
      Nonempty (PlacedCarrierRead (code := fun _ : Fin 1 => true) (g := 0) (side := false)
        (singletonNeutralRight X.table X.placed).presentation.field.complexEmbedding J
        (physicalPinChart (leftColourEmbedding q q)) (leftCyclicCharge X.palette n) (carrierPowerPassage U n)) := by
  intro T U J
  obtain ⟨F⟩ := nonempty_maskedDoubleHadamardForm C X.hadamard
  obtain ⟨normal, magic⟩ := X.chargedBlocks_normal_magic C F
  obtain ⟨normalU, magicU⟩ := F.chargedSourceTransport_support X.hadamard
  have carriers := (X.placedFormAt C F).nonempty_cyclicClassCarriers rfl X.periodic X.hadamard X.mirror
    X.edge X.left_mirror X.right_mirror (X.palette_finite _) n
  exact ⟨carrierPowerPassage_unitary T normal magic n, carrierPowerPassage_unitary U normalU magicU n,
    carriers.1, carriers.2⟩

include X in
/-- **The passages commute with the copying between the legs** (Theorem 15.11(d)): the passages
of degrees `n` and `m` in turn, followed by the copying of the colours, are the copying followed by
the passage of degree `n + m`, and likewise for the adjoint of the copying; on the right side and
on the left side. -/
theorem coarsePassage_degree_copy (n m : ℕ) :
    let T := C.chargedPassage
    let U := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (entryMatrix P)) T
    let Cp := coordinateCopy (C := Fin q)
    let I := (1 : Matrix (CoarseClasses q S) (CoarseClasses q S) ℂ)
    (carrierPowerPassage T (n + m) * (I ⊗ₖ Cpᴴ) =
        (Cpᴴ ⊗ₖ I) * successiveCarrierPassage (carrierPowerPassage T n) (carrierPowerPassage T m) ∧
      successiveCarrierPassage (carrierPowerPassage T n) (carrierPowerPassage T m) * (I ⊗ₖ Cp) =
        (Cp ⊗ₖ I) * carrierPowerPassage T (n + m)) ∧
    (carrierPowerPassage U (n + m) * (I ⊗ₖ Cpᴴ) =
        (Cpᴴ ⊗ₖ I) * successiveCarrierPassage (carrierPowerPassage U n) (carrierPowerPassage U m) ∧
      successiveCarrierPassage (carrierPowerPassage U n) (carrierPowerPassage U m) * (I ⊗ₖ Cp) =
        (Cp ⊗ₖ I) * carrierPowerPassage U (n + m)) := by
  intro T U Cp I
  obtain ⟨F⟩ := nonempty_maskedDoubleHadamardForm C X.hadamard
  obtain ⟨normal, magic⟩ := X.chargedBlocks_normal_magic C F
  obtain ⟨normalU, magicU⟩ := F.chargedSourceTransport_support X.hadamard
  exact ⟨⟨carrierPowerPassage_copyProduct T normal magic n m, carrierPowerPassage_copyCoproduct T normal magic n m⟩,
    ⟨carrierPowerPassage_copyProduct U normalU magicU n m,
      carrierPowerPassage_copyCoproduct U normalU magicU n m⟩⟩

/-- **The passages agree at the period** (Theorem 15.11(d)): at the period `N` of the entries the
passage of the coarse classes is its power zero, on the right and on the left, so that every power
depends on the degree modulo `N` only. -/
theorem coarsePassage_period :
    let T := C.chargedPassage
    let U := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (entryMatrix P)) T
    carrierPowerPassage T X.N = carrierPowerPassage T 0 ∧
      carrierPowerPassage U X.N = carrierPowerPassage U 0 ∧
      ∀ n, carrierPowerPassage T (n % X.N) = carrierPowerPassage T n ∧
        carrierPowerPassage U (n % X.N) = carrierPowerPassage U n := by
  intro T U
  obtain ⟨F⟩ := nonempty_maskedDoubleHadamardForm C X.hadamard
  obtain ⟨-, seamT, seamU⟩ := X.chargedBlocks_source_period C F
  obtain ⟨normal, magic⟩ := X.chargedBlocks_normal_magic C F
  obtain ⟨normalU, magicU⟩ := F.chargedSourceTransport_support X.hadamard
  have modOf : ∀ (V : Matrix (Fin q × (CoarseClasses q S)) ((CoarseClasses q S) × Fin q) ℂ),
      (∀ a b, (carrierCodePassageBlock V a b)ᴴ * carrierCodePassageBlock V a b =
        carrierCodePassageBlock V a b * (carrierCodePassageBlock V a b)ᴴ) →
      CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock V)) →
      carrierPowerPassage V X.N = carrierPowerPassage V 0 →
      ∀ n, carrierPowerPassage V (n % X.N) = carrierPowerPassage V n := by
    intro V hn hm seam n
    ext ⟨x, j⟩ ⟨i, y⟩
    have hseam : supportedCarrierPower (carrierCodePassageBlock V x y) X.N =
        (carrierCodePassageBlock V x y)ᴴ * carrierCodePassageBlock V x y := by
      have e := congrArg (fun W => carrierCodePassageBlock W x y) seam
      simpa only [carrierPowerPassage_block, supportedCarrierPower_zero] using e
    exact congrFun (congrFun (supportedCarrierPower_mod _ (hn x y) (hm.idempotent x y) X.N hseam n) j) i
  exact ⟨seamT, seamU, fun n => ⟨modOf T normal magic seamT n, modOf U normalU magicU seamU n⟩⟩

end Raised

end SymPlGH.Paper.CoarsePassage
