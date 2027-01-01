module

public import SymPlGH.Hardness.Ordinary.MomentAtomAccess
public import SymPlGH.Hardness.Sorted.CyclesExtractFactor
public import SymPlGH.Hardness.Sorted.CyclesAssemble
public import SymPlGH.Hardness.Sorted.CutBinariesProof
public import SymPlGH.Hardness.Sorted.Writer.Main
public import SymPlGH.Hardness.Sorted.Writer.OpenPlaced
public import SymPlGH.Hardness.Sorted.HolantInterpolation

/-!
# Theorem 27.1 at a host, from atom access

For Lemma 32.4. Let a host that is not #P-hard have atom access to a palette
over an exact field closed under conjugation, and let a strict Ising point lie
in the tied-free frame of the palette. Then the tied binary frame of Theorem
27.1 exists, with tie classes `grp`, and every nonzero atom of positive arity
has a Walsh transform of matchgate product form over the tie classes
(`prodMG_of_atomAccess`). The proof follows Theorem 27.1: the uniform half
point and the positive tests of the frame (Lemma 31.7) give the frame; base
access of Lemma 27.12 comes from the two payments of Lemma 21.5 by product
interpolation (Lemma 21.2); the matchgate extraction and the cut binaries give
the product form.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SymPlGH.Paper.CrossingTestPrinted

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Hardness.Ordinary.Moments
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes
local notation "Cube" => PlanarHom.Boolean.Cube
open scoped ComplexConjugate

/-- **The open graph writer** (Lemma 21.5): the binary table of a plane
two-terminal graph over binary labels, with its terminals on the outer face,
is realized over every palette holding the labels and `eq3` on the left and
the identity on the right. -/
theorem openGraphWriter' : OpenGraphWriter :=
  fun cube emb palette Ms hM heq I _ hB =>
    Writer.realized_of_placedBinaryValue cube emb palette Ms hM heq I hB

/-- **Theorem 27.1 at a host, from atom access.** If the host is not #P-hard
and has atom access to a palette over an exact field closed under
conjugation, and the tied-free frame of the palette holds a strict Ising
point, then there are tie classes `grp` such that every nonzero atom of
positive arity has a Walsh transform of matchgate product form over them. -/
theorem prodMG_of_atomAccess {h e d : ℕ} {host : SymPlGH.GHStatement.Presentation h}
    (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host) (he : 0 < e) (F : ExactFieldPresentation)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e)
    (access : AtomAccess host F pal cube)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    (T : CubeMatrix e F.K) (member : T ∈ frameZero F pal) (r : Fin e → ℝ)
    (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (PlanarHom.Boolean.tensor r x y : ℂ)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m), ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal (n + 1) →
      (∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) →
        ProdMG grp (n + 1) (fun as => walshL as f) := by
  have half := uniformHalf_mem_frameZero F pal T member r strict read
  have chart := chart_frameZero_of_atoms host nonhard F pal cube (Writer.graphHolantWriter F cube)
    access hS hpal half
  obtain ⟨m, grp, frame, -, hframe⟩ := exists_frame_frameZero F pal half chart
  have base := baseAccess_of_atoms
    (holantPointPayment_of HolantLadder.holantProductInterpolation openGraphWriter')
    (holantTiedPayment_of HolantLadder.holantProductInterpolation)
    host he F pal cube access hS hpal grp frame hframe
  let C := PlaneClass.ofFrame F pal hS hpal frame hframe
  have hmg := Extract.matchgateExtraction host nonhard grp C pal (fun _ _ => Iff.rfl) F rfl cube
    base (cut_binaries C)
  refine ⟨m, grp, fun {n f} hf hnz => ?_⟩
  exact (C.prodMG_of_cut he (cut_binaries C) (fun _ => hmg (n + 1)) (GenMem.atom hf) hnz).1

end SymPlGH.Paper.CrossingTestPrinted
