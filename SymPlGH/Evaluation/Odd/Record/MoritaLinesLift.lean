module

public import SymPlGH.Evaluation.Odd.Record.LetterLinesCount
public import SymPlGH.Evaluation.Odd.Record.MoritaLines
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCovering

/-!
# The Morita lines of a lifted record datum

Lemma 13.23, Section 14, Section 15
(the record is read in one exact field containing the entries of its tensors).

The matrix units and the letter lines of complex record data (`ComplexRecordData.ReferenceUnits`,
`ComplexRecordData.LetterLines`) have algebraic entries (`moritaEntries`). In any exact field `L`
whose section `f` of the complex embedding covers the entries of the datum and these entries, they
are read as `MoritaLines` of the lifted datum `C.lift L f conj` (`LetterLines.toMoritaLines`): every
law is an identity between polynomials in the entries and their conjugates, and the complex
embedding of `L` is injective. The coordinates of an element `z` are `n_b⁻¹ ⟨e_(b,j,k), z⟩`. The
letters read as lines are any predicate on letters for which the multiplicities form a partial
bijection of blocks with multiplicities at most one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix

variable {C : ComplexRecordData} {U : C.ReferenceUnits}

/-- **The entries of the matrix units and of the letter lines.** -/
def moritaEntries (U : C.ReferenceUnits) (M : C.LetterLines U) : Finset ℂ :=
  (Finset.univ.biUnion fun b => Finset.univ.biUnion fun j => Finset.univ.biUnion fun k =>
      Finset.univ.image (U.unit b j k)) ∪
    Finset.univ.biUnion fun a => Finset.univ.biUnion fun i => Finset.univ.biUnion fun b =>
      Finset.univ.biUnion fun c => Finset.univ.biUnion fun μ => Finset.univ.biUnion fun j =>
        Finset.univ.biUnion fun k => Finset.univ.image (M.line a i b c μ j k)

/-- Every unit entry is a Morita entry. -/
theorem unit_mem_moritaEntries (M : C.LetterLines U) (b : Fin U.blocks) (j k : Fin (U.size b))
    (p : Fin C.rdim) : U.unit b j k p ∈ moritaEntries U M := by
  refine Finset.mem_union_left _ ?_
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨b, j, k, p, rfl⟩

/-- Every line entry is a Morita entry. -/
theorem line_mem_moritaEntries (M : C.LetterLines U) (a : Fin C.letters)
    (i : Fin (C.slots (C.letterSort a))) (b c : Fin U.blocks) (μ : Fin (M.mult a i b c))
    (j : Fin (U.size b)) (k : Fin (U.size c)) (p : Fin C.rdim × Fin (C.letterDim a)) :
    M.line a i b c μ j k p ∈ moritaEntries U M := by
  refine Finset.mem_union_right _ ?_
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨a, i, b, c, μ, j, k, p, rfl⟩

/-- Every Morita entry is algebraic over `ℚ`. -/
theorem moritaEntries_algebraic (M : C.LetterLines U) : ∀ z ∈ moritaEntries U M, IsAlgebraic ℚ z := by
  intro z hz
  simp only [moritaEntries, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
    true_and] at hz
  rcases hz with ⟨b, j, k, p, rfl⟩ | ⟨a, i, b, c, μ, j, k, p, rfl⟩
  · exact isAlgebraic_of_mem_algebraicImage (U.algebraic b j k p)
  · exact isAlgebraic_of_mem_algebraicImage (M.algebraic a i b c μ j k p)

variable (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (hf : ∀ z ∈ C.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hc in
/-- The complex image of the lifted inner product is the complex inner product of the images. -/
theorem emb_inner {X : Type} [Fintype X] (v w : X → L.K) :
    L.complexEmbedding ((C.lift L f conj).inner v w) =
      cinner (fun p => L.complexEmbedding (v p)) (fun p => L.complexEmbedding (w p)) := by
  change L.complexEmbedding (∑ p, conj (v p) * w p) = _
  simp only [map_sum, map_mul, hc, cinner]

include hf in
/-- The complex image of the lifted left action is the left action applied to the images. -/
theorem emb_actLeft (a : Fin C.letters) (z : Fin C.rdim → L.K)
    (v : Fin C.rdim × Fin (C.letterDim a) → L.K) (p : Fin C.rdim × Fin (C.letterDim a)) :
    L.complexEmbedding ((C.lift L f conj).actLeft a z v p) =
      (C.lam a (fun q => L.complexEmbedding (z q)) *ᵥ fun q => L.complexEmbedding (v q)) p := by
  rw [lam_mulVec_apply]
  change L.complexEmbedding (∑ q, (C.lift L f conj).leftMul z p.1 q * v (q, p.2)) = _
  simp only [map_sum, map_mul, emb_leftMul C L f conj hf]

include hf hc in
/-- The complex image of the lifted right action is the right action applied to the images. -/
theorem emb_actRight (a : Fin C.letters) (v : Fin C.rdim × Fin (C.letterDim a) → L.K)
    (z : Fin C.rdim → L.K) (p : Fin C.rdim × Fin (C.letterDim a)) :
    L.complexEmbedding ((C.lift L f conj).actRight a v z p) =
      (C.rho a (fun q => L.complexEmbedding (z q)) *ᵥ fun q => L.complexEmbedding (v q)) p := by
  rw [rho_mulVec_apply]
  change L.complexEmbedding (∑ q, ∑ s, (C.lift L f conj).rightAct a p (q, s) * v q * z s) = _
  simp only [map_sum, map_mul, emb_rightAct C L f conj hf hc]

include hf in
/-- The complex image of the lifted reader applied to a vector is the reader applied to the image.
-/
theorem emb_reader_mulVec (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a)))
    (v : Fin C.rdim × Fin (C.letterDim a) → L.K) (p : Fin C.rdim × Fin (C.letterDim a)) :
    L.complexEmbedding (((C.lift L f conj).reader a i *ᵥ v) p) =
      (C.reader a i *ᵥ fun q => L.complexEmbedding (v q)) p := by
  change L.complexEmbedding (∑ q, f (C.reader a i p q) * v q) = _
  simp only [map_sum, map_mul, emb_reader C L f hf, mulVec, dotProduct]

/-- **The Morita lines of the lifted datum** (Lemma 13.23): the matrix units and letter lines of
the complex data, read in an exact field covering their entries. -/
def LetterLines.toMoritaLines (M : C.LetterLines U) (isLine : Fin C.letters → Prop)
    (line_partial : ∀ a, isLine a → ∀ i b b' c, 0 < M.mult a i b c → 0 < M.mult a i b' c → b = b')
    (line_rankOne : ∀ a, isLine a → ∀ i b c, M.mult a i b c ≤ 1)
    (hM : ∀ z ∈ moritaEntries U M, L.complexEmbedding (f z) = z)
    (rlaws : (C.lift L f conj).Laws) : MoritaLines (C.lift L f conj) rlaws := by
  have hu : ∀ b j k p, L.complexEmbedding (f (U.unit b j k p)) = U.unit b j k p :=
    fun b j k p => hM _ (unit_mem_moritaEntries M b j k p)
  have hl : ∀ a i b c μ j k p, L.complexEmbedding (f (M.line a i b c μ j k p)) = M.line a i b c μ j k p :=
    fun a i b c μ j k p => hM _ (line_mem_moritaEntries M a i b c μ j k p)
  have inj := L.complexEmbedding.injective
  exact
  { blocks := U.blocks
    size := U.size
    unit := fun b j k p => f (U.unit b j k p)
    unit_mul := by
      intro b j k b' j' k'
      funext i
      apply inj
      rw [emb_prod C L f conj hf]
      simp only [hu]
      rw [U.unit_mul]
      split_ifs <;> simp [hu]
    unit_star := by
      intro b j k
      funext i
      apply inj
      rw [emb_star C L f conj hf hc]
      simp only [hu]
      rw [U.unit_star]
    unit_sum := by
      funext i
      apply inj
      have := congrFun U.unit_sum i
      simp only [Finset.sum_apply] at this
      simp only [Finset.sum_apply, map_sum, hu, this]
      exact (emb_unit C L f hf i).symm
    coord := fun z b j k => ((U.size b : ℕ) : L.K)⁻¹ * (C.lift L f conj).inner (fun p => f (U.unit b j k p)) z
    expand := by
      intro z
      funext p
      apply inj
      have := congrFun (U.expand fun q => L.complexEmbedding (z q)) p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_inv₀, map_natCast,
        emb_inner L f conj hc, hu]
      exact this
    coord_unit := by
      intro b j k b' j' k'
      apply inj
      simp only [map_mul, map_inv₀, map_natCast, emb_inner L f conj hc, hu]
      rw [U.unit_inner]
      have pos : ∀ b, ((U.size b : ℕ) : ℂ) ≠ 0 := fun b => by exact_mod_cast (U.size_pos b).ne'
      by_cases hb : b = b'
      · subst hb
        simp only [dite_true]
        split_ifs <;> simp_all [eq_comm]
      · simp [hb, Ne.symm hb]
    unit_ne := by
      intro b j k h
      have hz : U.unit b j k = 0 := by
        funext p
        rw [← hu b j k p, congrFun h p]
        simp
      have hi := U.unit_inner b j k b j k
      simp only [dite_true, and_self, ite_true, hz] at hi
      have h0 : cinner (0 : Fin C.rdim → ℂ) 0 = 0 := by simp [cinner]
      rw [h0] at hi
      exact (Nat.cast_ne_zero.mpr (U.size_pos b).ne') hi.symm
    size_pos := U.size_pos
    unit_inner := by
      intro b j k b' j' k'
      apply inj
      rw [emb_inner L f conj hc]
      simp only [hu]
      rw [U.unit_inner]
      split_ifs <;> simp
    mult := M.mult
    isLine := isLine
    line_partial := line_partial
    line_rankOne := line_rankOne
    line := fun a i b c μ j k p => f (M.line a i b c μ j k p)
    line_reader := by
      intro a i b c μ j k
      funext p
      apply inj
      rw [emb_reader_mulVec L f conj hf]
      simp only [hl]
      exact congrFun (M.line_reader a i b c μ j k) p
    line_left := by
      intro a i b c μ j k b' j' j''
      funext p
      apply inj
      rw [emb_actLeft L f conj hf]
      simp only [hu, hl]
      rw [M.line_left]
      split_ifs <;> simp [hl]
    line_right := by
      intro a i b c μ j k c' k' k''
      funext p
      apply inj
      rw [emb_actRight L f conj hf hc]
      simp only [hu, hl]
      rw [M.line_right]
      split_ifs <;> simp [hl]
    line_orthonormal := by
      intro a i b c μ j k b' c' μ' j' k'
      apply inj
      rw [emb_inner L f conj hc]
      simp only [hl]
      rw [M.line_orthonormal]
      split_ifs <;> simp
    reader_expand := by
      intro a i v
      funext p
      apply inj
      rw [emb_reader_mulVec L f conj hf, M.reader_expand]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, emb_inner L f conj hc, hl] }


/-- **The Morita lines of the lifted datum with the two-sided letters of rank one as lines**
(Lemma 13.23). -/
def LetterLines.toMoritaLinesOfTwoSided (M : C.LetterLines U) (isLine : Fin C.letters → Prop)
    (hline : ∀ a, isLine a → TwoSidedLine U a)
    (hM : ∀ z ∈ moritaEntries U M, L.complexEmbedding (f z) = z)
    (rlaws : (C.lift L f conj).Laws) : MoritaLines (C.lift L f conj) rlaws :=
  M.toMoritaLines L f conj hf hc isLine
    (fun a ha i => (M.partialPerm_of_twoSided (hline a ha) i).2)
    (fun a ha i => (M.partialPerm_of_twoSided (hline a ha) i).1) hM rlaws

omit hf hc in
/-- **The record datum in an exact field with its Morita lines** (for Lemma 13.23): complex
record data with algebraic entries satisfying the laws, whose letters `isLine` are two-sided of
rank one for every choice of matrix units, is read in an exact field containing a given one and
finitely many further algebraic numbers `S`, with Morita lines whose line letters are `isLine`. -/
theorem exists_lift_moritaLines (C : ComplexRecordData) (claws : C.Laws)
    (alg : ∀ z ∈ C.entries, IsAlgebraic ℚ z) (isLine : Fin C.letters → Prop)
    (hline : ∀ (U : C.ReferenceUnits) a, isLine a → TwoSidedLine U a)
    (F : ExactFieldPresentation) (S : Finset ℂ) (algS : ∀ z ∈ S, IsAlgebraic ℚ z) :
    ∃ (L : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] L.K) (f : ℂ → L.K) (conj : L.K →+* L.K),
      (∀ x, L.complexEmbedding (φ x) = F.complexEmbedding x) ∧
      (∀ z ∈ C.entries, L.complexEmbedding (f z) = z) ∧ (∀ z ∈ S, L.complexEmbedding (f z) = z) ∧
      ∃ rlaws : (C.lift L f conj).Laws, ∃ ML : MoritaLines (C.lift L f conj) rlaws, ML.isLine = isLine := by
  classical
  obtain ⟨U⟩ := C.exists_referenceUnits claws alg
  obtain ⟨M⟩ := C.exists_letterLines claws alg U
  obtain ⟨L, φ, f, conj, hφ, hf, hc⟩ := C.exists_lift_covering F (moritaEntries U M ∪ S) (by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact alg z h
    · rcases Finset.mem_union.mp h with h | h
      · exact moritaEntries_algebraic M z h
      · exact algS z h)
  have hf' : ∀ z ∈ C.entries, L.complexEmbedding (f z) = z := fun z h => hf z (Finset.mem_union_left _ h)
  have hM : ∀ z ∈ moritaEntries U M, L.complexEmbedding (f z) = z :=
    fun z h => hf z (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hS : ∀ z ∈ S, L.complexEmbedding (f z) = z :=
    fun z h => hf z (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have rlaws := C.lift_laws L f conj hf' hc claws
  exact ⟨L, φ, f, conj, hφ, hf', hS, rlaws,
    M.toMoritaLinesOfTwoSided L f conj hf' hc isLine (hline U) hM rlaws, rfl⟩

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
