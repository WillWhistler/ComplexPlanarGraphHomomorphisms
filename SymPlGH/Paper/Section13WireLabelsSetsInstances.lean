module

public import SymPlGH.Paper.Section13WireLabelsSets
public import SymPlGH.Paper.Section13LabelWireLabels

@[expose] public section

attribute [local simp] Function.swap

/-!
# Theorem 13.6 with its last sentence, for the colour wire and for a label wire

* `classCodeAtoms_wire_labels_sets`: the colour wire of an ordinary sheet of finite raw type; the
  atoms of the code of its class library fall into the sets of the last sentence of Theorem 13.6.
* `labelWire_labels_sets`: Theorem 13.6 for a label wire closed under conjugation, with the last
  sentence in full: under the torsion of every realisable map of the wire to itself, the labels fall
  into `n / d` disjoint sets of `d` elements each (`d` the number of the minimal projections), the
  minimal projection fixing `1` is the sum of the averaging projections of these sets, and every
  minimal projection has diagonal entries `1 / d`, entries of absolute value `1 / d` inside a set and
  zero between sets.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

open Classical in
/-- **Theorem 13.6, last sentence, for the colour wire of an ordinary sheet**: at finite raw type,
with `n` the number of colours and `s` the number of atoms of the code of the class library, the
colours fall into `n / s` disjoint sets of `s` elements each such that the atom fixing `1` is the sum
of the averaging projections of these sets, every atom has diagonal entries `1 / s`, entries of
absolute value `1 / s` at two elements of one set, and entries zero at elements of two different
sets. -/
theorem classCodeAtoms_wire_labels_sets (frt : OrdinaryFRT M)
    (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ)) :
    ∃ Q : Finpartition (Finset.univ : Finset (Fin L.order)),
      Q.parts.card = L.order / (codeAtomsOf S).s ∧ Q.parts.card = (codeAtomsOf S).d ∧
      (∀ T ∈ Q.parts, T.card = (codeAtomsOf S).s) ∧
      (codeAtomsOf S).P (codeAtomsOf S).vac = ∑ T ∈ Q.parts, averagingProjection T ∧
      (∀ a x, (codeAtomsOf S).P a x x = 1 / (codeAtomsOf S).s) ∧
      (∀ a, ∀ T ∈ Q.parts, ∀ x ∈ T, ∀ y ∈ T, ‖(codeAtomsOf S).P a x y‖ = 1 / (codeAtomsOf S).s) ∧
      (∀ a, ∀ T ∈ Q.parts, ∀ T' ∈ Q.parts, T ≠ T' → ∀ x ∈ T, ∀ y ∈ T',
        (codeAtomsOf S).P a x y = 0) := by
  simpa using (codeAtomsOf S).wire_labels_sets (classFlatInput L frt S)

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Structural
  SymPlGH.Paper.LabelWireLabels
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "bank" => R.currentCodeMapBank word word 0 0 pair pair
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

open Classical in
/-- **Theorem 13.6 with its last sentence, for a label wire closed under conjugation.** Under the
hypotheses of `labelWire_labels`: among the realisable expectations there is a least one `E`; it
equals its transpose; its split model has multiplicity one and one block size; the projection onto
the commutant is realisable; and exactly one minimal projection `P_{a₀}` fixes `1`. If moreover every
realisable map of `V` to itself is torsion, then, with `n` the dimension of `V` and `d` the number of
the minimal projections, the `n` labels fall into `n / d` disjoint sets of `d` elements each such that
`P_{a₀}` is the sum of the averaging projections of these sets, and every minimal projection has
every diagonal entry `1 / d`, every entry at two elements of one set of absolute value `1 / d`, and
every entry at elements of two different sets zero. -/
theorem labelWire_labels_sets_core (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank site word 0 0 J pair)
    (copyAdj : (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word site 0 0 pair J)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E ∧ A * E = E) ∧
      Eᵀ = E ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃ a₀ : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0) ∧
          (∀ b : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = b then 1 else 0) →
            b = a₀) ∧
          ((∀ M : Matrix I I ℂ, M ∈ R.currentCodeMapBank site site 0 0 J J →
              SymPlGH.HasTorsionRatios (fun p : I × I => M p.1 p.2)) →
            ∃ Q : Finpartition (Finset.univ : Finset I),
              Q.parts.card = Fintype.card I / D.blockCount ∧
              (∀ T ∈ Q.parts, T.card = D.blockCount) ∧
              D.codeAtom a₀ = ∑ T ∈ Q.parts, averagingProjection T ∧
              (∀ a x, D.codeAtom a x x = 1 / D.blockCount) ∧
              (∀ a, ∀ T ∈ Q.parts, ∀ x ∈ T, ∀ y ∈ T, ‖D.codeAtom a x y‖ = 1 / D.blockCount) ∧
              (∀ a, ∀ T ∈ Q.parts, ∀ T' ∈ Q.parts, T ≠ T' → ∀ x ∈ T, ∀ y ∈ T',
                D.codeAtom a x y = 0)) := by
  have cup := wireCup_mem_bank_of_copy iso copy ones
  obtain ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, only⟩ :=
    exists_supportedFineUniformCode_labels_of_conjugate J iso inhabited wire cup cap conjugate
      finite ⟨1, SupportedAnchoredExpectation.ofWire J wire⟩
  refine ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, fun b hb => only b hb,
    fun torsion => ?_⟩
  have := inhabited
  have pairIso := orderedProductChart_isometry J J iso iso
  let C := splitCodeAtoms D one size a₀ line
  have hQ := commutantChannel_apply_atoms D one a₀ (fun a => size a a₀)
  have sandwich : ∀ {X : Matrix (I × I) (I × I) ℂ}, X ∈ bank →
      (copyingTensor I)ᴴ * X * copyingTensor I ∈ R.currentCodeMapBank site site 0 0 J J := by
    intro X hX
    have h1 := R.currentCodeMapBank_series (B := pair) (by convert pairIso) copy hX
    have h2 := R.currentCodeMapBank_series (B := pair) (by convert pairIso) h1 copyAdj
    simpa only [Matrix.mul_assoc] using h2
  have diag : ∀ a (y : I), star (D.codeAtom a y y) = D.codeAtom a y y := by
    intro a y
    have := congrFun (congrFun (D.codeAtom_hermitian a).eq y) y
    simpa [Matrix.conjTranspose_apply] using this
  have bmEq : (fun p : I × I => ((copyingTensor I)ᴴ * D.commutantChannel * copyingTensor I) p.1 p.2) =
      C.bm := by
    funext p
    rw [copyingTensor_sandwich_apply, hQ]
    simp only [CodeAtoms.bm, C, splitCodeAtoms, diag]
    rfl
  have fmEq : (fun p : I × I =>
      ((copyingTensor I)ᴴ * adjacentChoiOperator D.commutantChannel * copyingTensor I) p.2 p.1) =
      C.fm := by
    funext p
    rw [copyingTensor_sandwich_apply]
    simp only [adjacentChoiOperator, Matrix.of_apply]
    rw [hQ]
    simp only [CodeAtoms.fm, C, splitCodeAtoms]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  have flat : C.FlatInput := by
    constructor
    · rw [← bmEq]
      exact finitePointwiseRays_of_hasTorsionRatios (torsion _ (sandwich placed))
    · rw [← fmEq]
      exact finitePointwiseRays_of_hasTorsionRatios (hasTorsionRatios_comp (torsion _
        (sandwich (adjacentChoi_mem_bank_of_wireCup J iso wire cup cap placed))) Prod.swap)
  obtain ⟨Q, h1, _, h3, h4, h5, h6, h7⟩ := C.wire_labels_sets flat
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h1
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h3
  · simpa [C, splitCodeAtoms] using h4
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h5
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h6
  · simpa [C, splitCodeAtoms] using h7

end SymPlGH.TwoSorted
