module

public import SymPlGH.Paper.Section13LabelWireConjugation
public import SymPlGH.Paper.Section13LabelWirePasses

@[expose] public section

attribute [local simp] Function.swap

/-!
# The labels of a label wire closed under conjugation pass every packet the wire passes

Corollary 13.8 of the paper for a label wire as in Theorem 13.6, closed under conjugation, with no
reality assumption on its basis (`exists_labelCodePassage_of_conjugate`, and
`FramedProductData.exists_labelCodePassage_of_conjugate` in the setting of framed product tables).
With the mirror data that make adjoints realisable, the adjoint of the cup of the wire is realisable
once the cup is. The cup itself is the copying tensor of the equality structure applied to the
vector `1` (`wireCup_mem_bank_of_copy`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.Paper.LabelWirePasses SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Paper.CableOfPassage SymPlGH.Evaluation.Frames
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {u : Fin b → Bool} {p : Fin b → R.PortCurrent}
  {A : NativePacketCut R P.field.complexEmbedding u p X} {side : Bool}
  {J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "bank" => R.currentCodeMapBank word word 0 0 pair pair

/-- The copying tensor `e_a ↦ e_a ⊗ e_a` of an equality structure, as a matrix. -/
def copyingTensor (I : Type) [DecidableEq I] : Matrix (I × I) I ℂ :=
  Matrix.of fun q a => if q.1 = a ∧ q.2 = a then 1 else 0

/-- **The cup of a label wire is realisable**: it is the copying tensor applied to the vector `1`
of the equality structure. -/
theorem wireCup_mem_bank_of_copy (iso : Jᴴ * J = 1)
    (copy : copyingTensor I ∈ R.currentCodeMapBank site word 0 0 J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J) :
    (coordinateCupColumn : Matrix (I × I) Unit ℂ) ∈
      R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair := by
  have h := R.currentCodeMapBank_series (by convert iso) ones copy
  convert h using 1
  ext ⟨x, y⟩ v
  simp only [coordinateCupColumn, copyingTensor, Matrix.mul_apply, Matrix.of_apply, mul_one]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    by_cases hx : x = a
    · subst hx
      have hyx : y ≠ x := fun h => hxy h.symm
      simp [hyx]
    · simp [hx]

local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

/-- **Corollary 13.8 for a label wire closed under conjugation.** Let the label wire `W` be the range
of a realisable projection on one leg of the degree class `0`, with an isometric chart `J` given by
its basis and a realisable cup, closed under conjugation, with finitely many lines at four legs, and
let `W` pass a packet `A` by a realisable passage `W.operator`. Then for the least expectation `E` of
Theorem 13.6, with its split model `D` and the atom `root` whose projection fixes `1`, the passage
applied to both factors of `W ⊗ W` restricts, through the atom chart, to a realisable passage `f` of
the label wire of `W` through the packet, and the basis vector of the label `root` passes unchanged.
The mirror data `Mi` make adjoints of realisable maps realisable. -/
theorem exists_labelCodePassage_of_conjugate [Nonempty X] (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (conjugate : ∀ Y, Y ∈ bank → Y.map (starRingEnd ℂ) ∈ bank)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (seed : ∃ A', SupportedAnchoredExpectation (I := I) R word 0 pair A')
    (Mi : BankAdjointData R) (W : LabelPacketPassage A side J) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) R word 0 pair A' → E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := restrictToAtoms D root T
          T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ R.currentCodeMapBank (Fin.append word u) (Fin.append u word) (Fin.append 0 p)
              (Fin.append p 0) (orderedProductChart (pair * D.uniformAtomChart root) A.chart)
              (orderedProductChart A.chart (pair * D.uniformAtomChart root)) := by
  have := inhabited
  have cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart :=
    Mi.adjoint_mem cup
  obtain ⟨E, actual, common, transpose, D, one, size, placed, root, vac, _⟩ :=
    exists_supportedFineUniformCode_labels_of_conjugate J iso inhabited wire cup cap conjugate
      finite seed
  have uniform : ∀ a, D.size a = D.size root := fun a => size a root
  refine ⟨E, actual, common, D, one, size, placed, root, vac, ?_⟩
  intro T f
  set Q := D.commutantChannel
  have proj : IsOrthProjection Q := ⟨D.commutantChannel_idempotent.eq, D.commutantChannel_hermitian⟩
  have rays := W.finitePowerRays_transportedProjection Mi iso finite placed
  have hB := successiveCable_conj_projection (I := I) W.blocks proj (vector_identity_fixed D)
    (by exact rays)
  obtain ⟨conj, proj', _, traceEq⟩ := hB
  set Q' := transportedProjection (mirrorCable T) Q
  have bankQ' : Q' ∈ bank := W.transportedProjection_mem_bank Mi iso placed
  have choi := adjacentChoiOperator_four Q'
  obtain ⟨herm, idem, kraus, ident, unif⟩ :=
    SymPlGH.Paper.TransportedCommutant.transportedCommutant_expectation
      D one size W.blocks proj' conj actual.uniform _ choi
  have nI : Fintype.card I ≠ 0 := Fintype.card_ne_zero
  have nd : D.blockCount ≠ 0 := by
    intro z; exact (Fin.elim0 (z ▸ root))
  have turn : ∀ Y, Y ∈ bank → adjacentChoiOperator Y ∈ bank := fun Y hY =>
    adjacentChoi_mem_bank_of_wireCup J iso wire cup cap hY
  have member : adjacentChoiOperator (adjacentChoiOperator (adjacentChoiOperator Q')) ∈ bank :=
    turn _ (turn _ (turn _ bankQ'))
  have mem := ratio_smul_mem_bank member nI nd
  have anchored : SupportedAnchoredExpectation (I := I) R word 0 pair
      (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • adjacentChoiOperator
        (adjacentChoiOperator (adjacentChoiOperator Q'))) :=
    ⟨mem, herm, idem, kraus, ident, unif⟩
  have equal : Q' = Q := SymPlGH.Paper.TransportedCommutant.transportedCommutant_eq_of_absorbs
    D one size W.blocks proj' conj traceEq transpose _ choi (common _ anchored).1
  rw [equal] at conj
  obtain ⟨tB, blocks, rootRow⟩ :=
    labels_pass_of_transport D root one uniform W.operator W.blocks vac conj
  exact ⟨tB, blocks, rootRow, W.restrictToAtoms_mem_bank Mi iso D root one uniform placed⟩

section Framed

variable {b' : ℕ} {u' : Fin b' → Bool}
variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {p' : Fin b' → D₀.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}

/-- **Corollary 13.8 for a label wire closed under conjugation**, in the setting of the paper: the
palette of framed product tables whose entries have a common period, with a coefficient field
closed under complex conjugation, which supplies the mirror data. -/
theorem FramedProductData.exists_labelCodePassage_of_conjugate [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P₀.field.K →+* P₀.field.K,
      ∀ z, P₀.field.complexEmbedding (conj z) = star (P₀.field.complexEmbedding z))
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ D₀.residuePalette.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (conjugate : ∀ Y, Y ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair →
      Y.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair)
    (finite : (ResidueBoundaryGadget.rays D₀.residuePalette (operatorContour word word)).Finite)
    (seed : ∃ A', SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair A')
    (W : LabelPacketPassage A₀ side J) :
    ∃ E, SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair A' →
        E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧
        D.commutantChannel ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := restrictToAtoms D root T
          T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
              (Fin.append 0 p') (Fin.append p' 0)
              (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
              (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) := by
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData entryPeriod positive periodic conjugation
  exact SymPlGH.TwoSorted.exists_labelCodePassage_of_conjugate iso inhabited wire cup conjugate
    finite seed Mi W

end Framed

end SymPlGH.TwoSorted
