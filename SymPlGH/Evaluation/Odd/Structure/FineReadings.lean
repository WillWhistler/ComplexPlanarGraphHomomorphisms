module

public import SymPlGH.Evaluation.Odd.Structure.FinePalette
public import SymPlGH.Problem.Placed.PlacedMixedClassExchange

/-!
# The readings of the literal mixed exchange and of the fine self-passages (Theorem 15.11 and Lemma 15.16)

Theorem 15.11 (the mixed passage of `O_L` and `O_R` is the literal exchange) and Lemma 15.16 (the self-passage
`R_R` of `D_R`). The odd evaluator
consumes gadget readings: for each, an actual gadget of a palette with finite raw type, a known
nonzero scalar and the complex table of the gadget, together with the transfer of every gadget of
that palette to the local palette with the same reading up to a known nonzero scalar
(`OddSupportPair.exists_supportFinePalette_of_cyclic`).

* `SupportFinePalette.mixedExchange`: **(Section 15)**, the literal exchange of the two outer codes
  is paid at the fine palette, for charts whose fine classes on the right refine the outer classes
  on the left (Corollary 15.10).
* `OddSupportPair.mixedExchange_of_cyclic`: the same at a support pair of a cyclic datum.
* `OddSupportPair.fineSelfPassages_of_cyclic`: **(Lemma 15.16)** as readings, each self-passage
  with its placement, its nonzero scalar and its complex table at the fine palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix

variable {q : ℕ}

set_option maxHeartbeats 2000000 in
/-- **(for Lemma 15.17)** at the fine palette of a support pair: the literal exchange of the outer codes
of `S` and `T` is the complex table of an actual gadget, up to a known nonzero scalar. -/
theorem SupportFinePalette.mixedExchange {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL)
    (refines : ∀ a b, (CR.row a).2 = (CR.row b).2 → (CL.column a).1 = (CL.column b).1) :
    let J := physicalPinChart (controlEmbedding q q) * CR.classInclusion
    let W := physicalPinChart (leftColourEmbedding q q) * CL.classInclusion
    ∃ G : MarkedRectangularOperator X.palette
      (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false))
      (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true))
      (Fin.append (0 : Fin 1 → X.palette.PortCurrent) (0 : Fin 1 → X.palette.PortCurrent))
      (Fin.append (0 : Fin 1 → X.palette.PortCurrent) (0 : Fin 1 → X.palette.PortCurrent)),
      ∃ s : X.presentation.field.K, s ≠ 0 ∧
        G.table.map X.presentation.field.complexEmbedding = X.presentation.field.complexEmbedding s •
          (orderedProductChart W J *
            coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card))
              (X := Fin (Fintype.card (Fin q) / T.card)) *
            (orderedProductChart J W)ᴴ) := by
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, _, _, _, _, maskR, placedMaskR, readMaskR, _, _, _, _, maskL, placedMaskL, readMaskL, _, _, _,
    _⟩ := X
  subst core
  have periodicT : ∀ a b, Q.transpose.block a b ^ R.transpose.leftOrder = 1 := by
    intro a b
    change Q.block b a ^ R.rightOrder = 1
    rw [common]
    exact periodic b a
  have embedTorsion (a b : Fin q) : Q.field.complexEmbedding (Q.block a b) ^ R.leftOrder = 1 := by
    rw [← map_pow, periodic, map_one]
  have finiteT {n : ℕ} (word : Fin n → Bool) : (ResidueBoundaryGadget.rays R.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finite _)
  have commonT : R.transpose.rightOrder = R.transpose.leftOrder := common.symm
  have embedTorsionT (a b : Fin q) :
      Q.transpose.field.complexEmbedding (Q.transpose.block a b) ^ R.transpose.leftOrder = 1 := by
    rw [← map_pow, periodicT, map_one]
  let maskT := placedMaskL.swapShores
  obtain ⟨A₀⟩ := nonempty_placedMaskedHadamardForm (R := R) Q.field.complexEmbedding embedTorsion
    hadamard common maskR placedMaskR S sLive readMaskR (finite _) (finite _)
  obtain ⟨B₀⟩ := nonempty_placedMaskedHadamardForm (R := R.transpose) Q.transpose.field.complexEmbedding
    embedTorsionT hadamard.transpose commonT maskL maskT T tLive readMaskL (finiteT _) (finiteT _)
  let A : PlacedMaskedHadamardForm R Q.field.complexEmbedding S :=
    ⟨CR, FR, A₀.classMean, A₀.classSupport, A₀.charged⟩
  let B : PlacedMaskedHadamardForm R.transpose Q.transpose.field.complexEmbedding T :=
    ⟨CL, FL, B₀.classMean, B₀.classSupport, B₀.charged⟩
  obtain ⟨G⟩ := nonempty_placedMaskedReturn (R := R) common periodic maskR placedMaskR S readMaskR
  obtain ⟨QL⟩ := G.nonempty_fineClassProjection CR FR hadamard M edge left right
  exact A.exists_placedMixedClassExchange B QL refines hadamard common periodic M edge left right

/-- A placed exchange along equal sites and charts, with the same exchange matrix. -/
theorem NativeProbeExchange.exists_transport {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {embed : P.field.K →+* ℂ} {A : Type} [Fintype A] [DecidableEq A] {s s' : Fin a → Bool}
    {J J' : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} (sites : s = s') (charts : J = J')
    (E : NativeProbeExchange R embed s s J J) :
    ∃ E' : NativeProbeExchange R embed s' s' J' J', E'.exchange = E.exchange := by
  subst sites charts
  exact ⟨E, rfl⟩

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

end SymPlGH.Evaluation.Odd
