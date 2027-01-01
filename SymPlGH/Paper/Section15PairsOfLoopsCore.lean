module

public import SymPlGH.Paper.Section15BundlesPartCFamily
public import SymPlGH.Paper.Section15Lemma1567Datum
public import SymPlGH.Evaluation.Odd.Codes.FrobCoordinates

/-!
# Lemma 15.66 ((5b) the pairs of loops are an even equality structure), the laws and the coordinates of `J` and `J′`

The structure `J` of piece labels is the object of grade zero of the pairs of loops (`pairLoopsRange`), with the
product `m_J = c^{-1/2} ι^* v (ι ⊗ ι)` and the unit `u_J = c^{1/2} ι^* 𝟙` (`pairLoopsBundleMul`, `pairLoopsBundleUnit`),
`c` the Gram of `ι^* v (ι ⊗ ι)`; its conjugate `J′ = J̄` has the inclusion `ῑ`, the product `conj(m_J)` and the unit
`conj(u_J)` (`conjPairsBundle`, `conjPairsBundleMul`, `conjPairsBundleUnit`). With the label wires of the grades
and the centre they are codes of one family (`jointFamily` of `partCFamily`), and the code diagrams of the family have
signed coordinates (`FrobCodeFamily.nonempty_coords`, Theorem 15.11): finite sets of labels, one for each code, in
which every product is COPY, every unit the constant column and every crossing the literal exchange.

* `pairLoopsFamily`, `pairLoopsSort`: the family and the sort of `J` (`b = true`) and of `J′` (`b = false`);
* `lemma_15_66_printed_core`, `lemma_15_66_printed_core_conj`: **Lemma 15.66**, the laws and the coordinates, for `J`
  and for `J′`: with their products and units they are special dagger Frobenius algebras, `m m^* = 1`, whose product is unchanged when preceded by the passage of the object through itself
  (commutative); they are the codes of their sorts in the family; and in signed coordinates each is even and
  commutative, an equality structure whose labels are its summands: its product is COPY of a finite set of labels,
  its unit the sum of the labels, its passage through itself the literal exchange (the labels are even), and the
  number of the labels is the squared norm of the unit;
* `lemma_15_66_printed_core_at_datum`, `lemma_15_66_printed_core_conj_at_datum`: the same at the datum of the odd
  branch, at every place of `𝒪`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- The sort of `J` (`b = true`) and of `J′` (`b = false`) in the family of the coarse label wires, the label wires
of the grades, the centre, `J` and `J′`. -/
abbrev pairLoopsSort (b : Bool) : Bool ⊕ PartCIndex := Sum.inr (Sum.inr (Sum.inr b))

/-- **The family of codes of `J` and `J′`** (Lemmas 15.66, 15.67): the coarse label wires, the label wires of the
grades, the centre, `J` and `J′`, with their products, units and passages. -/
abbrev pairLoopsFamily (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    FrobCodeFamily (Bool ⊕ PartCIndex) :=
  jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-- **Lemma 15.66** ((5b) the pairs of loops are an even equality structure), for `J`:
(1) on the object `J` of grade zero, the product `m_J = c^{-1/2} ι^* v (ι ⊗ ι)` and the unit `u_J = c^{1/2} ι^* 𝟙`
form a special dagger Frobenius algebra, with `m_J m_J^* = 1`;
(2) `m_J` is unchanged when it is preceded by the passage of `J` through itself: `J` is commutative;
(3) `J` with `m_J` and `u_J` is the code of its sort in the family of the label wires of the grades, the centre,
`J` and `J′`, whose passage through itself fixes the copying tensor `m_J^*`;
(4) the code diagrams of the family have signed coordinates, and in every signed coordinates `J` is even and
commutative, an equality structure whose labels are its summands: a finite set `X` of labels, the product read as
COPY on `X`, the unit as the sum of the labels, the passage of `J` through itself as the literal exchange of two
labels, and the number of the labels the squared norm of the unit. -/
theorem lemma_15_66_printed_core (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    (SpecialDaggerFrobeniusMatrix (pairLoopsBundleMul M xfer roots conj keep positive d hpc true)
        (pairLoopsBundleUnit M xfer roots conj keep positive d hpc true) 1 ∧
      pairLoopsBundleMul M xfer roots conj keep positive d hpc true *
        (pairLoopsBundleMul M xfer roots conj keep positive d hpc true)ᴴ = 1) ∧
    pairLoopsBundleMul M xfer roots conj keep positive d hpc true *
        (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.cross
          (pairLoopsBundle M xfer roots conj keep positive d hpc true).X =
      pairLoopsBundleMul M xfer roots conj keep positive d hpc true ∧
    ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort true) =
        (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code ∧
      (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).T (pairLoopsSort true) (pairLoopsSort true) *
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort true)).mᴴ =
        ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort true)).mᴴ) ∧
    Nonempty (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).Coords ∧
    ∀ Cd : (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).Coords,
      Cd.read [pairLoopsSort true, pairLoopsSort true] [pairLoopsSort true]
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).mul (pairLoopsSort true)) =
        (copyProduct (Cd.X (pairLoopsSort true))).submatrix (wordOne Cd.X (pairLoopsSort true))
          (wordTwo Cd.X (pairLoopsSort true) (pairLoopsSort true)) ∧
      Cd.read [] [pairLoopsSort true]
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).unit (pairLoopsSort true)) =
        (unitColumn (Cd.X (pairLoopsSort true))).submatrix (wordOne Cd.X (pairLoopsSort true)) id ∧
      Cd.read [pairLoopsSort true, pairLoopsSort true] [pairLoopsSort true, pairLoopsSort true]
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).sym (pairLoopsSort true) (pairLoopsSort true)) =
        (coordinateCodeExchange (D := Cd.X (pairLoopsSort true)) (X := Cd.X (pairLoopsSort true))).submatrix
          (wordTwo Cd.X (pairLoopsSort true) (pairLoopsSort true)) (wordTwo Cd.X (pairLoopsSort true) (pairLoopsSort true)) ∧
      (Fintype.card (Cd.X (pairLoopsSort true)) : ℂ) =
        (((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort true)).ηᴴ *
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort true)).η) () () :=
  ⟨⟨pairLoopsBundle_laws M xfer roots conj keep positive d hpc true,
      (pairLoopsBundle_laws M xfer roots conj keep positive d hpc true).special⟩,
    pairLoopsBundle_self M xfer roots conj keep positive d hpc true,
    ⟨rfl, (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).fixesCopy (pairLoopsSort true)⟩,
    (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).nonempty_coords,
    fun Cd => ⟨Cd.read_mul _, Cd.read_unit _, Cd.read_sym _ _, Cd.card_eq _⟩⟩

/-- **Lemma 15.66** ((5b) the pairs of loops are an even equality structure), for the conjugate `J′ = J̄`:
(1) on the object `J′` of grade zero, the product `conj(m_J)` and the unit `conj(u_J)` form a special dagger
Frobenius algebra, with `m m^* = 1`;
(2) the product is unchanged when it is preceded by the passage of `J′` through itself: `J′` is commutative;
(3) `J′` with its product and unit is the code of its sort in the family of the label wires of the grades, the centre,
`J` and `J′`, whose passage through itself fixes the copying tensor `m^*`;
(4) the code diagrams of the family have signed coordinates, and in every signed coordinates `J′` is even and
commutative, an equality structure whose labels are its summands: a finite set `X` of labels, the product read as
COPY on `X`, the unit as the sum of the labels, the passage of `J′` through itself as the literal exchange of two
labels, and the number of the labels the squared norm of the unit. -/
theorem lemma_15_66_printed_core_conj (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    (SpecialDaggerFrobeniusMatrix (conjPairsBundleMul M xfer roots conj keep positive d hpc)
        (conjPairsBundleUnit M xfer roots conj keep positive d hpc) 1 ∧
      conjPairsBundleMul M xfer roots conj keep positive d hpc *
        (conjPairsBundleMul M xfer roots conj keep positive d hpc)ᴴ = 1) ∧
    conjPairsBundleMul M xfer roots conj keep positive d hpc *
        (conjPairsBundle M xfer roots conj keep positive d hpc).X.cross
          (conjPairsBundle M xfer roots conj keep positive d hpc).X =
      conjPairsBundleMul M xfer roots conj keep positive d hpc ∧
    ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort false) =
        (conjPairsWithProduct M xfer roots conj keep positive d hpc).code ∧
      (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).T (pairLoopsSort false) (pairLoopsSort false) *
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort false)).mᴴ =
        ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort false)).mᴴ) ∧
    Nonempty (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).Coords ∧
    ∀ Cd : (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).Coords,
      Cd.read [pairLoopsSort false, pairLoopsSort false] [pairLoopsSort false]
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).mul (pairLoopsSort false)) =
        (copyProduct (Cd.X (pairLoopsSort false))).submatrix (wordOne Cd.X (pairLoopsSort false))
          (wordTwo Cd.X (pairLoopsSort false) (pairLoopsSort false)) ∧
      Cd.read [] [pairLoopsSort false]
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).unit (pairLoopsSort false)) =
        (unitColumn (Cd.X (pairLoopsSort false))).submatrix (wordOne Cd.X (pairLoopsSort false)) id ∧
      Cd.read [pairLoopsSort false, pairLoopsSort false] [pairLoopsSort false, pairLoopsSort false]
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).sym (pairLoopsSort false) (pairLoopsSort false)) =
        (coordinateCodeExchange (D := Cd.X (pairLoopsSort false)) (X := Cd.X (pairLoopsSort false))).submatrix
          (wordTwo Cd.X (pairLoopsSort false) (pairLoopsSort false)) (wordTwo Cd.X (pairLoopsSort false) (pairLoopsSort false)) ∧
      (Fintype.card (Cd.X (pairLoopsSort false)) : ℂ) =
        (((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort false)).ηᴴ *
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort false)).η) () () :=
  ⟨⟨conjPairsBundle_laws M xfer roots conj keep positive d hpc,
      (conjPairsBundle_laws M xfer roots conj keep positive d hpc).special⟩,
    conjPairsBundle_self M xfer roots conj keep positive d hpc,
    ⟨rfl, (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).fixesCopy (pairLoopsSort false)⟩,
    (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).nonempty_coords,
    fun Cd => ⟨Cd.read_mul _, Cd.read_unit _, Cd.read_sym _ _, Cd.card_eq _⟩⟩

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record

variable {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **Lemma 15.66** ((5b) the pairs of loops are an even equality structure) at the datum of the odd branch at the
odd replica of an outcome of Lemma 45.1, at every place of `𝒪`, for `J`. -/
theorem lemma_15_66_printed_core_at_datum {P : SymPlGH.Decision.Branch.PrimaryData F B} (X : OddRNatDatum P)
    {pc : (shoreFamily X.M).Tup bundleSort → ℂ} (hpc : IsPlace X.M bundleSort pc) :
    type_of% (lemma_15_66_printed_core X.M X.xfer X.roots X.conj X.keep OddRNatDatum.colours_pos X.d hpc X.lxfer) :=
  lemma_15_66_printed_core X.M X.xfer X.roots X.conj X.keep OddRNatDatum.colours_pos X.d hpc X.lxfer

/-- **Lemma 15.66** ((5b) the pairs of loops are an even equality structure) at the datum of the odd branch at the
odd replica of an outcome of Lemma 45.1, at every place of `𝒪`, for `J′ = J̄`. -/
theorem lemma_15_66_printed_core_conj_at_datum {P : SymPlGH.Decision.Branch.PrimaryData F B} (X : OddRNatDatum P)
    {pc : (shoreFamily X.M).Tup bundleSort → ℂ} (hpc : IsPlace X.M bundleSort pc) :
    type_of% (lemma_15_66_printed_core_conj X.M X.xfer X.roots X.conj X.keep OddRNatDatum.colours_pos X.d hpc X.lxfer) :=
  lemma_15_66_printed_core_conj X.M X.xfer X.roots X.conj X.keep OddRNatDatum.colours_pos X.d hpc X.lxfer

end SymPlGH.Paper.Section15Steps
