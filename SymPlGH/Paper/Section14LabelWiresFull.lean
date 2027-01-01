module

public import SymPlGH.Paper.Section14LabelWires
public import SymPlGH.Paper.Section14WireSystemPrinted

/-!
# Lemma 14.24 as printed

Lemma 14.24 (label wires and their passages) at every even datum of finite raw type, with no condition on the field.
As for Lemma 14.42 (`lemma_14_42_printed`), the datum is read at a frame `D′` that presents its weighted matrix at the
degrees modulo the period (`CarriesWeights`, the replica of order one at roots of the frame at the full degrees),
which is even, has framed orders dividing the period, entries roots of unity of the period, a Hadamard matrix,
encoder controls of both sides and finite type at every boundary. There the statement is `LabelWires.label_wires`:

* the wire `𝔻` of the square classes has finitely many realisable passages `c ∈ 𝒱` through the colour wire of the
  left side, among them the `c_u` for every odd `u`;
* (a) `𝔻_c` passes `W^{(a)}` by `τ^{(a)}`, independent of `c`, with `τ^{(a)}(e_J ⊗ e^{(-1)}_J) = e^{(-1)}_J ⊗ e_J`;
  a displacement wire of the left side by the compression of `ĉ`; one of the right side by the compression of the
  passage induced by `c'`, independent of `c`; a dual factor by the transposed arrays and a string by the composite;
* (b) for label wires `A`, `B`, a realisable passage `S` between label wires and realisable passages `f`, `g`
  through a wire `X`, there is exactly one `S^X` with `F_{BA}(S ⊗ 1) = (1 ⊗ S^X) F_{AB}`, a realisable passage between
  label wires, and `S ↦ S^X` is injective;
* (c) `c ↦ c^X` maps `𝒱` to itself bijectively, sends `c_a` to `c_{a-2}` for `X = W^{(a)}`, and is the identity for
  a displacement wire of either side and its dual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

open SymPlGH SymPlGH.TwoSorted SymPlGH.Paper.StepsSystemDatum SymPlGH.TwoSorted.FullDegree SymPlGH.Paper.StepsFiveWire

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **Lemma 14.24 (label wires and their passages)**, as printed, at every even datum of finite raw type: at a frame
`D′` presenting the weighted matrix of the datum at the degrees modulo the period, even, with framed orders dividing
the period, entries roots of unity of the period, a Hadamard matrix, encoder controls of both sides and finite type at
every boundary, the clauses of `LabelWires.label_wires`: the finitely many passages `𝒱` of the wire of the square
classes through the colour wire of the left side, among them the `c_u`; (a) the passages `τ^X_c` of the factors with
their explicit forms (`τ^{(a)}` with `τ^{(a)}(e_J ⊗ e^{(-1)}_J) = e^{(-1)}_J ⊗ e_J`, the compressions of `ĉ` and of
the passage induced by `c'`, the transposed arrays at a dual and the composite at a string); (b) exactly one carried
passage `S^X`, realisable between label wires, injective in `S`; (c) the permutation `c ↦ c^X` of `𝒱`, sending `c_a`
to `c_{a-2}` at `W^{(a)}` and fixing every element at a displacement wire of either side and at its dual. -/
theorem lemma_14_24_printed_full {period : ℕ} (C : FramedCyclicPresentation D period)
    (even : FramedCyclicPresentation.IsEvenDatum D period) (raw : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R'),
      CarriesWeights D period D' ∧
      ∃ (even' : FramedCyclicPresentation.IsEvenDatum D' period)
        (leftDivides : D'.residuePalette.leftOrder ∣ period) (rightDivides : D'.residuePalette.rightOrder ∣ period)
        (positive : 0 < q ^ 1) (torsion : ∀ i j, D'.presentation.block i j ^ period = 1)
        (had : (blockMatrix D').IsHadamard)
        (lc : CheckerboardEncoderControl D'.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
          D'.presentation.field.complexEmbedding)
        (rc : CheckerboardEncoderControl D'.residuePalette true (FieldReaderCycle.rightCarryColour (q ^ 1) (q ^ 1))
          D'.presentation.field.complexEmbedding)
        (finiteType : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D'.residuePalette w).Finite),
        letI : Nonempty (Fin (q ^ 1)) := ⟨⟨0, positive⟩⟩
        type_of% (LabelWires.label_wires D' even' leftDivides rightDivides positive torsion had lc rc finiteType) := by
  obtain ⟨CE⟩ := exists_fullDegreeCyclic C
  have evE := isEvenDatum_fullDegreeFrame C even
  have rawE := hasFiniteRawType_fullDegree C raw CE
  obtain ⟨pos, ⟨lc⟩, ⟨rc⟩, torsion, had, finite⟩ := replicaAtRoots_inputs CE evE rawE
  have hev' := FramedCyclicPresentation.isEvenDatum_replica one_pos (CE.rootCoefficients 1) evE
  have : Nonempty (Fin (q ^ 1)) := ⟨⟨0, pos⟩⟩
  exact ⟨_, _, _, carriesWeights_fullDegree C CE, hev', dvd_refl period, dvd_refl period, pos, torsion, had, lc, rc,
    finite, LabelWires.label_wires _ hev' (dvd_refl period) (dvd_refl period) pos torsion had lc rc finite⟩

/-- **Lemma 14.24 (label wires and their passages).** The printed statement: `lemma_14_24_printed_full`. -/
alias lemma_14_24_printed := lemma_14_24_printed_full

end SymPlGH.Paper.PrintedFirstB
