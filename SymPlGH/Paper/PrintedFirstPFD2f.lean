module

public import SymPlGH.Paper.CarryBack
public import SymPlGH.Paper.CarryBackBipartite
public import SymPlGH.Paper.Section25CarryForward

/-!
# Lemma 25.6 (carrying the form through purification), as one theorem

The theorem below states Lemma 25.6 of the paper clause by clause, as a conjunction, for
nonbipartite and for bipartite blocks, and proves it from the theorems that state its clauses.

* `lemma_25_6_printed`: Lemma 25.6.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstPFD2

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula
  SymPlGH.Paper.Choices SymPlGH.Paper SymPlGH.Paper.Procedure
open scoped BigOperators

/-- The bipartite normal form of a reduced presentation of a lift by admissible multiplicities,
with the magnitudes of the row `x₀` and the column `y₀` first, has the data of the presentation
read through the embedding: the bit vectors and indices of both sides, the images of the
phases, of the Hadamard factor and of the couplings. -/
theorem sortedRunFormAt_data {l r : ℕ} {A : Fin l → Fin r → Qbar} {ι : Qbar →+* ℂ}
    (hA : ∀ x y, ι (A x y) ≠ 0) {B : Fin l → Fin r → ℂ}
    (hP : IsPurification (fun x y => ι (A x y)) B) (pass : ProfileLaws B) (L : CopyLift B)
    (hl : 0 < l) (hr : 0 < r) (G : GridPresentation L.table) (red : G.Reduced)
    (x₀ : Fin l) (y₀ : Fin r) :
    let S := sortedRowRunWith hA hP pass L hl hr G
    let S' := sortedColRunWith hA hP pass L hl hr G
    let F := sortedRunFormAt hA hP pass L hl hr G red x₀ y₀
    (∀ x, (F.rowColour x).1 = S.word x ∧ (F.rowColour x).2.1 = S.index x ∧
        ι (F.rowPhase (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2) = S.θ x) ∧
      (∀ y, (F.colColour y).1 = S'.word y ∧ (F.colColour y).2.1 = S'.index y ∧
        ι (F.colPhase (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2) = S'.θ y) ∧
      (∀ a b, ι (F.hadamard a b) = S.G.core (S.eC.symm a) (S.eC.symm b)) ∧
      ∀ j, ι (F.coupling j) = transport S.T.π S.T.γ (S.G.axis (S.eA.symm j)) := by
  intro S S' F
  have hroots := exists_preimage_of_isOfFinOrder ι
  have hr' : ∀ {z : ℂ}, IsOfFinOrder z → z ∈ ι.fieldRange := fun h =>
    NormalForm.mem_range_of_isOfFinOrder hroots h
  set Fc := sortedComplexFormWith hA hP pass L hl hr G red (S.shoreFormAt x₀) (S'.shoreFormAt y₀)
  obtain ⟨hrow, hcol, hcore, -, hcoup⟩ :=
    sortedComplexForm_correspondenceWith hA hP pass L hl hr G red (S.shoreFormAt x₀)
      (S'.shoreFormAt y₀)
  refine ⟨fun x => ?_, fun y => ?_, fun a b => ?_, fun j => ?_⟩
  · obtain ⟨h1, h2, -, h4⟩ := hrow x
    exact ⟨h1, h2, (map_pre (hr' (Fc.rowPhase_root _ _ _))).trans h4⟩
  · obtain ⟨h1, h2, -, h4⟩ := hcol y
    exact ⟨h1, h2, (map_pre (hr' (Fc.colPhase_root _ _ _))).trans h4⟩
  · exact (map_pre (hr' (Fc.hadamard_isRootHadamard.1 a b))).trans (hcore a b)
  · exact (map_pre (Fc.mem_range_coupling hroots j)).trans (hcoup j)

/-- **Lemma 25.6 (carrying the form through purification)**, as printed. Let `B` be a
purification of a block `A` (over the algebraic numbers, read through an embedding `ι`), by the
homomorphism `φ` of Lemma 18.4, whose inverse on the purified numbers is the map back
`(hP.backTransport hA)`.
(i) If `B` satisfies the profile law and `B̂` (the lift of `B` by admissible multiplicities) has a
factorisation with the sign law in which no coupling is `±i` (a reduced presentation `G`), then
`A` has a normal form (its first twin a colour of least level) with the indices, bit vectors,
Hadamard factor and phases of the factorisation (those of the chosen copies in the lift), whose
couplings and magnitudes are the images under `φ⁻¹` of those of the factorisation and of `B`; a
normal form satisfies the sign law for its profiles by definition. This holds for nonbipartite
blocks (an ordinary presentation) and for bipartite blocks.
(ii) Conversely, if `A` has a normal form, then `B` has a normal form with the same colours, bit
vectors, indices, twin numbers and Hadamard factor, with the couplings `φ(κ_j)`, with positive
rational magnitudes `r_k`, and with phases `ζ_k θ_x`, where `ζ_k` is a root of unity, and `r_k`
and `ζ_k` depend on the magnitude of the twin `k` of `A` alone; for nonbipartite and for
bipartite blocks. -/
theorem lemma_25_6_printed :
    (∀ {q : ℕ} {A : Fin q → Fin q → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
      {B : Fin q → Fin q → ℂ} (hP : IsPurification (fun x y => ι (A x y)) B)
      (pass : ProfileLaws B) (L : OrdinaryCopyLift B) (hq : 0 < q) (G : GridPresentation L.table)
      (ord : G.IsOrdinary) (red : G.Reduced) (x₀ : Fin q),
      rowLevel B x₀ = Magnitudes.minRowLevel B →
      let S := ordinaryShoreRunWith hA hP pass L hq G
      let F := ordinaryRunFormAt hA hP pass L hq G ord red x₀
      (∀ x, (F.colour x).1 = S.word x ∧ (F.colour x).2.1 = S.index x ∧
          ι (F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2) = S.θ x ∧
          ι (F.magnitude (F.colour x).2.2) =
            transport (hP.backTransport hA).π (hP.backTransport hA).γ
              ((Magnitudes.magnitude B x : ℝ) : ℂ)) ∧
        (∀ a b, ι (F.hadamard a b) = S.G.core (S.eC.symm a) (S.eC.symm b)) ∧
        (∀ j, ι (F.coupling j) = transport S.T.π S.T.γ (S.G.axis (S.eA.symm j))) ∧
        ∀ x, S.word x = S.wordBits (S.G.leftWord (S.ι x)) ∧
          S.index x = S.eC (S.G.leftCore (S.ι x)) ∧ S.θ x = S.G.leftPhase (S.ι x)) ∧
    (∀ {l r : ℕ} {A : Fin l → Fin r → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
      {B : Fin l → Fin r → ℂ} (hP : IsPurification (fun x y => ι (A x y)) B)
      (pass : ProfileLaws B) (L : CopyLift B) (hl : 0 < l) (hr : 0 < r)
      (G : GridPresentation L.table) (red : G.Reduced) (x₀ : Fin l) (y₀ : Fin r),
      rowLevel B x₀ = Magnitudes.minRowLevel B →
      rowLevel (transposeTable B) y₀ = Magnitudes.minRowLevel (transposeTable B) →
      let S := sortedRowRunWith hA hP pass L hl hr G
      let S' := sortedColRunWith hA hP pass L hl hr G
      let F := sortedRunFormAt hA hP pass L hl hr G red x₀ y₀
      (∀ x, (F.rowColour x).1 = S.word x ∧ (F.rowColour x).2.1 = S.index x ∧
          ι (F.rowPhase (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2) = S.θ x ∧
          ι (F.rowMagnitude (F.rowColour x).2.2) =
            transport (hP.backTransport hA).π (hP.backTransport hA).γ
              ((Magnitudes.magnitude B x : ℝ) : ℂ)) ∧
        (∀ y, (F.colColour y).1 = S'.word y ∧ (F.colColour y).2.1 = S'.index y ∧
          ι (F.colPhase (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2) = S'.θ y ∧
          ι (F.colMagnitude (F.colColour y).2.2) =
            transport (hP.backTransport hA).π (hP.backTransport hA).γ
              ((Magnitudes.magnitude (transposeTable B) y : ℝ) : ℂ)) ∧
        (∀ a b, ι (F.hadamard a b) = S.G.core (S.eC.symm a) (S.eC.symm b)) ∧
        ∀ j, ι (F.coupling j) = transport S.T.π S.T.γ (S.G.axis (S.eA.symm j))) ∧
    (∀ {q : ℕ} {A B : Fin q → Fin q → ℂ} (F : NormalForm A) (hA : ∀ x y, A x y ≠ 0)
      (hP : IsPurification A B),
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colour = F.colour ∧
        (F.forwardForm hA hP.1 hP.2.1 hP.2.2).hadamard = F.hadamard ∧
        (∀ j, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).coupling j =
          Procedure.transfer A B (F.coupling j)) ∧
        (∀ k, ∃ c : ℚ, 0 < c ∧ (F.forwardForm hA hP.1 hP.2.1 hP.2.2).magnitude k = c) ∧
        (∀ k l, F.magnitude k = F.magnitude l →
          (F.forwardForm hA hP.1 hP.2.1 hP.2.2).magnitude k =
            (F.forwardForm hA hP.1 hP.2.1 hP.2.2).magnitude l) ∧
        ∃ ζ : Fin F.twins → ℂ, (∀ k, IsOfFinOrder (ζ k)) ∧
          (∀ k l, F.magnitude k = F.magnitude l → ζ k = ζ l) ∧
          ∀ s a k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).phase s a k = ζ k * F.phase s a k) ∧
    (∀ {l r : ℕ} {A B : Fin l → Fin r → ℂ} (F : BipartiteNormalForm A) (hA : ∀ x y, A x y ≠ 0)
      (hP : IsPurification A B),
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowColour = F.rowColour ∧
        (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colColour = F.colColour ∧
        (F.forwardForm hA hP.1 hP.2.1 hP.2.2).hadamard = F.hadamard ∧
        (∀ j, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).coupling j =
          Procedure.transfer A B (F.coupling j)) ∧
        (∀ k, ∃ c : ℚ, 0 < c ∧ (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowMagnitude k = c) ∧
        (∀ k, ∃ c : ℚ, 0 < c ∧ (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colMagnitude k = c) ∧
        (∀ k k', F.rowMagnitude k = F.rowMagnitude k' →
          (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowMagnitude k =
            (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowMagnitude k') ∧
        (∀ k k', F.colMagnitude k = F.colMagnitude k' →
          (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colMagnitude k =
            (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colMagnitude k') ∧
        (∃ ζ : Fin F.rowTwins → ℂ, (∀ k, IsOfFinOrder (ζ k)) ∧
          (∀ k k', F.rowMagnitude k = F.rowMagnitude k' → ζ k = ζ k') ∧
          ∀ s a k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowPhase s a k = ζ k * F.rowPhase s a k) ∧
        ∃ ζ : Fin F.colTwins → ℂ, (∀ k, IsOfFinOrder (ζ k)) ∧
          (∀ k k', F.colMagnitude k = F.colMagnitude k' → ζ k = ζ k') ∧
          ∀ s a k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colPhase s a k = ζ k * F.colPhase s a k) := by
  refine ⟨?_, ?_, fun F hA hP => F.carryForward_printed hA hP,
    fun F hA hP => F.carryForward_printed hA hP⟩
  · intro q A ι hA B hP pass L hq G ord red x₀ hmin S F
    obtain ⟨hcol, hcore, -, hcoup⟩ :=
      ordinaryRunFormOf_correspondence hA hP pass L hq G ord red (ordinaryShoreAt hA hP pass L hq G x₀)
    refine ⟨fun x => ⟨(hcol x).1, (hcol x).2.1, (hcol x).2.2.1,
      ordinaryRunFormAt_magnitude hA hP pass L hq G ord red x₀ hmin x⟩, hcore, hcoup,
      fun x => ordinaryShoreRun_labelsWith hA hP pass L hq G x⟩
  · intro l r A ι hA B hP pass L hl hr G red x₀ y₀ hmin hmin' S S' F
    obtain ⟨hrow, hcol, hcore, hcoup⟩ := sortedRunFormAt_data hA hP pass L hl hr G red x₀ y₀
    obtain ⟨hm, hm'⟩ := sortedRunFormAt_magnitude hA hP pass L hl hr G red x₀ hmin y₀ hmin'
    exact ⟨fun x => ⟨(hrow x).1, (hrow x).2.1, (hrow x).2.2, hm x⟩,
      fun y => ⟨(hcol y).1, (hcol y).2.1, (hcol y).2.2, hm' y⟩, hcore, hcoup⟩

end SymPlGH.Paper.PrintedFirstPFD2
