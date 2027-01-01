module

public import SymPlGH.Paper.Standalone.CSPHard.Main
public import SymPlGH.Paper.Standalone.MatchgateCSP

/-!
# A dichotomy for planar #CSP on a cube with tied Ising interactions

Theorem 27.1 and Lemma 21.5. Let `atoms` be a finite signature set on the
domain `𝔽₂ᵉ` (`e ≥ 1`) over an exact number field whose image in `ℂ` is closed under
conjugation. Assume the set is closed under conjugate reflection, and that its binary gadgets
contain a strict Ising interaction (first form) or have a tied Ising family as their frame
(second form). Then the planar #CSP `CSPHard.cspPresentation F atoms` is #P-hard under
polynomial-time Turing reductions or in FP. Two criteria decide which:

* **gadgets** (`CSPHard.MatchgateProducts`): every nonzero gadget of positive arity has a
  Hadamard transform that is, over the tie classes of the frame, a product of Boolean matchgate
  signatures, equal within a tie class. If so, the problem is in FP; otherwise it is #P-hard
  (`cubeCSP_dichotomy_strictIsing`, `cubeCSP_dichotomy_tiedFrame`);
* **atoms** (`AtomMatchgateProducts`): every nonzero atom of positive arity has this form over
  some partition of the bits into tie classes. If so, the problem is in FP; otherwise it is
  #P-hard (`cubeCSP_dichotomy_strictIsing_atoms`, `cubeCSP_dichotomy_tiedFrame_atoms`).

Hence the problem is #P-hard or in FP (`cubeCSP_hard_or_fp_strictIsing`,
`cubeCSP_hard_or_fp_tiedFrame`). Each criterion separates the two cases, so the criteria agree on
every problem that is not both #P-hard and in FP. To say that the problem is in FP exactly when
a criterion holds one would also need that no #P-hard problem is in FP.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube)
open CSPHard
open scoped ComplexConjugate

variable {e d : ℕ}

/-- **Matchgate atoms**: every nonzero atom of positive arity has a Hadamard transform that is,
over the tie classes `grp`, a product of Boolean matchgate signatures. -/
def AtomMatchgateProducts {G : Type} (grp : Fin e → G) (F : ExactFieldPresentation)
    (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d)) : Prop :=
  ∀ σ ∈ atoms, 0 < σ.arity → (∃ x, σ.table x ≠ 0) →
    ProdMG grp σ.arity (fun as => walshL as (signatureTensor F.complexEmbedding cube σ))

/-- The binary gadgets of the signature set contain a **strict Ising interaction**
`c ∏ⱼ rⱼ^[xⱼ ≠ yⱼ]` with `c ≠ 0` in the coefficient field and `0 < rⱼ < 1`. -/
def HasStrictIsingGadget (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) : Prop :=
  ∃ f : Cycles.Tensor e, GenPal (coeffField F) (atomTensors F cube atoms) 2 f ∧
    ∃ (c : ℂ) (r : Fin e → ℝ), c ∈ coeffField F ∧ c ≠ 0 ∧ (∀ j, 0 < r j ∧ r j < 1) ∧
      ∀ x y : Cube e, f [x, y] = c * (PlanarHom.Boolean.tensor r x y : ℂ)

/-- The tie classes `grp` give **the frame of the binary gadgets**: `grp` is onto and some
tied Ising family over `grp` is the frame (`frameZero`) of the binary gadgets. -/
def IsGadgetFrame {m : ℕ} (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) (grp : Fin e → Fin m) : Prop :=
  Function.Surjective grp ∧ ∃ frame : TiedBinaryFrame grp F.K,
    frame.matrices = frameZero F (atomTensors F cube atoms)

/-- Matchgate products among the gadgets give matchgate atoms. -/
theorem atomMatchgateProducts_of_matchgateProducts {G : Type} (F : ExactFieldPresentation)
    (cube : Fin d ≃ Cube e) (grp : Fin e → G) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (h : MatchgateProducts grp (coeffField F) (atomTensors F cube atoms)) :
    AtomMatchgateProducts grp F cube atoms := by
  intro σ hσ hpos hz
  obtain ⟨n, hn⟩ : ∃ n, σ.arity = n + 1 := ⟨σ.arity - 1, by omega⟩
  have hmem : signatureTensor F.complexEmbedding cube σ ∈ atomTensors F cube atoms (n + 1) :=
    ⟨σ, hσ, hn, rfl⟩
  have hp := (h (GenMem.atom hmem)
    (exists_signatureTensor_ne_zero F.complexEmbedding cube σ hn hz)).1
  rw [hn]
  exact hp

/-- **Planar #CSP on a cube with tied Ising interactions, the gadget criterion.** For a finite
signature set on `𝔽₂ᵉ`, `e ≥ 1`, over an exact field whose image is closed under conjugation,
closed under conjugate reflection, whose binary gadgets contain a strict Ising interaction:
either there are tie classes giving the frame of the binary gadgets over which every nonzero
gadget is a matchgate product, and the planar #CSP is in FP; or there are none, and the planar
#CSP is #P-hard. -/
theorem cubeCSP_dichotomy_strictIsing (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) (he : 0 < e)
    (hconj : ∀ z ∈ coeffField F, conj z ∈ coeffField F) (hmirror : MirrorClosed F cube atoms)
    (hstrict : HasStrictIsingGadget F cube atoms) :
    ((∃ (m : ℕ) (grp : Fin e → Fin m), IsGadgetFrame F cube atoms grp ∧
        MatchgateProducts grp (coeffField F) (atomTensors F cube atoms)) ∧
      SymPlGH.Statement.HasPolynomialTimeAlgorithm (cspPresentation F atoms)) ∨
    ((¬ ∃ (m : ℕ) (grp : Fin e → Fin m), IsGadgetFrame F cube atoms grp ∧
        MatchgateProducts grp (coeffField F) (atomTensors F cube atoms)) ∧
      SymPlGH.Statement.IsTuringHard (cspPresentation F atoms)) := by
  by_cases hmg : ∃ (m : ℕ) (grp : Fin e → Fin m), IsGadgetFrame F cube atoms grp ∧
      MatchgateProducts grp (coeffField F) (atomTensors F cube atoms)
  · obtain ⟨m, grp, hfr, h⟩ := hmg
    exact Or.inl ⟨⟨m, grp, hfr, h⟩, cspPresentation_hasPolynomialTimeAlgorithm F cube grp atoms h⟩
  · refine Or.inr ⟨hmg, ?_⟩
    by_contra nh
    obtain ⟨m, grp, frame, surj, hframe, h⟩ := strictIsing F cube atoms he hconj hmirror hstrict nh
    exact hmg ⟨m, grp, ⟨surj, frame, hframe⟩, h⟩

/-- **Planar #CSP on a cube with tied Ising interactions, the atom criterion.** Under the
hypotheses of `cubeCSP_dichotomy_strictIsing`: either every nonzero atom of positive arity is a
matchgate product over some tie classes of the bits, and the planar #CSP is in FP; or not, and
the planar #CSP is #P-hard. -/
theorem cubeCSP_dichotomy_strictIsing_atoms (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) (he : 0 < e)
    (hconj : ∀ z ∈ coeffField F, conj z ∈ coeffField F) (hmirror : MirrorClosed F cube atoms)
    (hstrict : HasStrictIsingGadget F cube atoms) :
    ((∃ (m : ℕ) (grp : Fin e → Fin m), AtomMatchgateProducts grp F cube atoms) ∧
      SymPlGH.Statement.HasPolynomialTimeAlgorithm (cspPresentation F atoms)) ∨
    ((¬ ∃ (m : ℕ) (grp : Fin e → Fin m), AtomMatchgateProducts grp F cube atoms) ∧
      SymPlGH.Statement.IsTuringHard (cspPresentation F atoms)) := by
  by_cases hmg : ∃ (m : ℕ) (grp : Fin e → Fin m), AtomMatchgateProducts grp F cube atoms
  · obtain ⟨m, grp, h⟩ := hmg
    exact Or.inl ⟨⟨m, grp, h⟩,
      cspPresentation_hasPolynomialTimeAlgorithm_of_atoms F cube grp atoms h⟩
  · refine Or.inr ⟨hmg, ?_⟩
    by_contra nh
    obtain ⟨m, grp, -, -, -, h⟩ := strictIsing F cube atoms he hconj hmirror hstrict nh
    exact hmg ⟨m, grp, atomMatchgateProducts_of_matchgateProducts F cube grp atoms h⟩

/-- **Planar #CSP on a cube with tied Ising interactions is #P-hard or in FP**, under the
hypotheses of `cubeCSP_dichotomy_strictIsing`. -/
theorem cubeCSP_hard_or_fp_strictIsing (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) (he : 0 < e)
    (hconj : ∀ z ∈ coeffField F, conj z ∈ coeffField F) (hmirror : MirrorClosed F cube atoms)
    (hstrict : HasStrictIsingGadget F cube atoms) :
    SymPlGH.Statement.IsTuringHard (cspPresentation F atoms) ∨
      SymPlGH.Statement.HasPolynomialTimeAlgorithm (cspPresentation F atoms) := by
  rcases cubeCSP_dichotomy_strictIsing F cube atoms he hconj hmirror hstrict with h | h
  · exact Or.inr h.2
  · exact Or.inl h.2

/-- **Planar #CSP on a cube with a tied Ising frame, the gadget criterion.** For a finite
signature set on `𝔽₂ᵉ`, `e ≥ 1`, over an exact field whose image is closed under conjugation,
closed under conjugate reflection, whose frame of binary gadgets is the tied Ising family with
tie classes `grp`: either every nonzero gadget is a matchgate product over `grp`, and the planar
#CSP is in FP; or not, and the planar #CSP is #P-hard. -/
theorem cubeCSP_dichotomy_tiedFrame (F : ExactFieldPresentation) {m : ℕ} (cube : Fin d ≃ Cube e)
    (grp : Fin e → Fin m) (atoms : List (SymPlGH.Statement.Signature F.K d)) (he : 0 < e)
    (hconj : ∀ z ∈ coeffField F, conj z ∈ coeffField F) (hmirror : MirrorClosed F cube atoms)
    (frame : TiedBinaryFrame grp F.K)
    (hframe : frame.matrices = frameZero F (atomTensors F cube atoms)) :
    (MatchgateProducts grp (coeffField F) (atomTensors F cube atoms) ∧
      SymPlGH.Statement.HasPolynomialTimeAlgorithm (cspPresentation F atoms)) ∨
    (¬ MatchgateProducts grp (coeffField F) (atomTensors F cube atoms) ∧
      SymPlGH.Statement.IsTuringHard (cspPresentation F atoms)) := by
  by_cases hmg : MatchgateProducts grp (coeffField F) (atomTensors F cube atoms)
  · exact Or.inl ⟨hmg, cspPresentation_hasPolynomialTimeAlgorithm F cube grp atoms hmg⟩
  · refine Or.inr ⟨hmg, ?_⟩
    by_contra nh
    exact hmg (tied_frame F cube grp atoms he hconj hmirror frame hframe nh)

/-- **Planar #CSP on a cube with a tied Ising frame, the atom criterion.** Under the hypotheses
of `cubeCSP_dichotomy_tiedFrame`: either every nonzero atom of positive arity is a matchgate
product over `grp`, and the planar #CSP is in FP; or not, and the planar #CSP is #P-hard. -/
theorem cubeCSP_dichotomy_tiedFrame_atoms (F : ExactFieldPresentation) {m : ℕ}
    (cube : Fin d ≃ Cube e) (grp : Fin e → Fin m) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (he : 0 < e) (hconj : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hmirror : MirrorClosed F cube atoms) (frame : TiedBinaryFrame grp F.K)
    (hframe : frame.matrices = frameZero F (atomTensors F cube atoms)) :
    (AtomMatchgateProducts grp F cube atoms ∧
      SymPlGH.Statement.HasPolynomialTimeAlgorithm (cspPresentation F atoms)) ∨
    (¬ AtomMatchgateProducts grp F cube atoms ∧
      SymPlGH.Statement.IsTuringHard (cspPresentation F atoms)) := by
  by_cases hmg : AtomMatchgateProducts grp F cube atoms
  · exact Or.inl ⟨hmg, cspPresentation_hasPolynomialTimeAlgorithm_of_atoms F cube grp atoms hmg⟩
  · refine Or.inr ⟨hmg, ?_⟩
    by_contra nh
    exact hmg (atomMatchgateProducts_of_matchgateProducts F cube grp atoms
      (tied_frame F cube grp atoms he hconj hmirror frame hframe nh))

/-- **Planar #CSP on a cube with a tied Ising frame is #P-hard or in FP**, under the hypotheses
of `cubeCSP_dichotomy_tiedFrame`. -/
theorem cubeCSP_hard_or_fp_tiedFrame (F : ExactFieldPresentation) {m : ℕ} (cube : Fin d ≃ Cube e)
    (grp : Fin e → Fin m) (atoms : List (SymPlGH.Statement.Signature F.K d)) (he : 0 < e)
    (hconj : ∀ z ∈ coeffField F, conj z ∈ coeffField F) (hmirror : MirrorClosed F cube atoms)
    (frame : TiedBinaryFrame grp F.K)
    (hframe : frame.matrices = frameZero F (atomTensors F cube atoms)) :
    SymPlGH.Statement.IsTuringHard (cspPresentation F atoms) ∨
      SymPlGH.Statement.HasPolynomialTimeAlgorithm (cspPresentation F atoms) := by
  rcases cubeCSP_dichotomy_tiedFrame F cube grp atoms he hconj hmirror frame hframe with h | h
  · exact Or.inr h.2
  · exact Or.inl h.2

end SymPlGH.Paper.Standalone
