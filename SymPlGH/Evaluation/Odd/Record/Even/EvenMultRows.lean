module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMultAppend
public import SymPlGH.Evaluation.Odd.Record.RowsExpr

/-!
# Rows of labelled expressions in the bases of all slot choices

Lemma 14.37 (for a composition the output line of the completed first child forces the middle block; a tensor `f ⊗
f'` reads the second child at `c` and the first at `w(c)`, the input word of `f` being read at the positions moved by
the list of the second branch; the enlarged disks, the rail indices being contracted inside the bounded local map),
Lemmas 13.25 and 13.27.

The row of a labelled expression at a twist `h` is the matrix, in the bases of `EvenMultBasis` (every slot choice,
every multiplicity index), of its value at the unit after `α_h ⊗ I` on the input (`MultLines.trow`). It is defined for
every word, rails included, and needs no selection hypothesis:

* `MultLines.trow_comp`: the row of a composite is the product of the rows, the second map at the twist `1`;
* `MultLines.trow_split`: the row at the twist `h` is the row of the identity of the input word at `h`, followed by the
  row at the twist `1`;
* `MultLines.image_tensor`, `MultLines.trow_tensor`: at basis indices of the two concatenations given as pairs of basis
  data (`MoritaLines.BasisPair`), the row of a tensor product is the contraction, over the index at the middle block,
  of the row of the first map at the twist of the second branch times `h` with the row of the second map at `h`.

The row of an expression whose output words are lines vanishes off the block forced by the output word, so a tensor
product of such maps reads each factor at one column: this is the coherence of Lemma 14.37.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace MoritaLines

variable {M : MoritaLines R laws} (hsize : ∀ b, 0 < M.size b)
/-- The middle block of a pair of basis data. -/
def pairMid {u u' : List (Fin R.letters)} (x : M.BasisPair u u') : Fin M.blocks := x.2.2.2.1


/-- **The basis index of the first word of a pair**, with the right index `m` at the middle block. -/
def pairLeft {u u' : List (Fin R.letters)} (x : M.BasisPair u u') (m : Fin (M.size x.2.2.2.1)) : M.BasisIdx u :=
  ⟨x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, m⟩

/-- **The basis index of the second word of a pair**, with the left index `m` at the middle block. -/
def pairRight {u u' : List (Fin R.letters)} (x : M.BasisPair u u') (m : Fin (M.size x.2.2.2.1)) : M.BasisIdx u' :=
  ⟨x.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2.1, m, x.2.2.2.2.2.2.2.2⟩

end MoritaLines

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The row of a twisted node** (Lemma 14.37): the matrix, in the bases of all slot choices, of the value at
the unit of the labelled expression after `α_h ⊗ I` on its input. -/
def trow {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (p : M.BasisIdx u) (q : M.BasisIdx v) : L.K :=
  ML.basisRow (R.unitOf laws e ℓ *
    (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) p q

/-- **The image of a basis vector under a twisted node** is the combination of the basis with its row. -/
theorem image_trow {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (p : M.BasisIdx u) :
    (R.unitOf laws e ℓ * (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *ᵥ
        M.basisVec hsize p = ∑ q : M.BasisIdx v, ML.trow e ℓ h p q • M.basisVec hsize q :=
  ML.image_basisVec _ p

/-- **The row of a composite** (Section 14): the product of the rows, the second map at the twist `1`, summed over the
basis of the middle word. -/
theorem trow_comp {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) (hc : R.ConsistentNode laws (Expr.comp f g) ℓ)
    (h : R.Perms) (p : M.BasisIdx u) (q : M.BasisIdx w) :
    ML.trow (Expr.comp f g) ℓ h p q = ∑ r : M.BasisIdx v, ML.trow g ℓ.2.2 1 r q * ML.trow f ℓ.2.1 h p r := by
  have h1 : R.unitOf laws g ℓ.2.2 *
      (R.slotAction 1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) = R.unitOf laws g ℓ.2.2 := by
    rw [laws.slotAction_one, Matrix.one_kronecker_one, Matrix.mul_one]
  unfold trow
  rw [R.unitOf_comp laws f g ℓ hc, Matrix.mul_assoc, ML.basisRow_mul, h1]

/-! ## The tensor rule -/

/-- The input pairs of basis data of a tensor product, reindexed by the basis index of the first word. -/
def tensorPairEquiv (v v' : List (Fin R.letters)) :
    (Σ (q₁ : M.BasisIdx v) (s₂ : SelOver R v') (c : Fin M.blocks), M.MIdx s₂.1 q₁.2.2.1 c × Fin (M.size c)) ≃
      Σ (y : M.BasisPair v v'), Fin (M.size y.2.2.2.1) where
  toFun z := ⟨⟨z.1.1, z.2.1, z.1.2.1, z.1.2.2.1, z.2.2.1, z.1.2.2.2.1, z.2.2.2.1, z.1.2.2.2.2.1, z.2.2.2.2⟩,
    z.1.2.2.2.2.2⟩
  invFun w := ⟨⟨w.1.1, w.1.2.2.1, w.1.2.2.2.1, w.1.2.2.2.2.2.1, w.1.2.2.2.2.2.2.2.1, w.2⟩,
    w.1.2.1, w.1.2.2.2.2.1, w.1.2.2.2.2.2.2.1, w.1.2.2.2.2.2.2.2.2⟩
  left_inv z := by
    obtain ⟨⟨s₁, b, c₁, ι₁, j, m⟩, s₂, c, ι₂, k⟩ := z
    rfl
  right_inv w := by
    obtain ⟨⟨s₁, s₂, b, c₁, c, ι₁, ι₂, j, k⟩, m⟩ := w
    rfl

include ML in
/-- For a fixed basis vector of the first word, the relative tensor products with the expansion of the second word
keep the terms on its right block with the left index equal to its right index. -/
theorem relTensorP_collapse {v v' : List (Fin R.letters)} (q₁ : M.BasisIdx v) (D₂ : M.BasisIdx v' → L.K) :
    relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (M.basisVec hsize q₁)
        (∑ q₂ : M.BasisIdx v', D₂ q₂ • M.basisVec hsize q₂) =
      ∑ s₂ : SelOver R v', ∑ c : Fin M.blocks, ∑ ι₂ : M.MIdx s₂.1 q₁.2.2.1 c, ∑ k : Fin (M.size c),
        D₂ ⟨s₂, q₁.2.2.1, c, ι₂, q₁.2.2.2.2.2, k⟩ •
          relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) v)
            (M.basisVec hsize ⟨q₁.1, q₁.2.1, q₁.2.2.1, q₁.2.2.2.1, q₁.2.2.2.2.1, ⟨0, hsize _⟩⟩)
            (M.basisVec hsize ⟨s₂, q₁.2.2.1, c, ι₂, ⟨0, hsize _⟩, k⟩) := by
  obtain ⟨s₁, b, c₁, ι₁, j, m⟩ := q₁
  rw [relTensorP_sum_right, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single c₁]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ι₂ _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [relTensorP_smul_right, ML.relTensorP_basisVec s₁ s₂ b c₁ c ι₁ ι₂ j m m ⟨0, hsize c₁⟩ k]
      simp only [↓reduceIte]
    · intro j₂ _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [relTensorP_smul_right, ML.relTensorP_basisVec s₁ s₂ b c₁ c ι₁ ι₂ j m j₂ ⟨0, hsize c₁⟩ k]
      simp only [Ne.symm hj, ↓reduceIte, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b₂ _ hb
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun ι₂ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun k _ => ?_
    rw [relTensorP_smul_right, ML.relTensorP_basisVec_off ⟨s₁, b, c₁, ι₁, j, m⟩ ⟨s₂, b₂, c, ι₂, j₂, k⟩ hb, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

include ML in
/-- **The relative tensor product of two expansions** in the bases (Lemma 14.37): the expansion over
the pairs of basis data,
with the contraction of the right index of the first word with the left index of the second at the middle block. -/
theorem relTensorP_expansions {v v' : List (Fin R.letters)} (D₁ : M.BasisIdx v → L.K) (D₂ : M.BasisIdx v' → L.K) :
    relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) v)
        (∑ q₁ : M.BasisIdx v, D₁ q₁ • M.basisVec hsize q₁) (∑ q₂ : M.BasisIdx v', D₂ q₂ • M.basisVec hsize q₂) =
      ∑ y : M.BasisPair v v', (∑ m, D₁ (M.pairLeft y m) * D₂ (M.pairRight y m)) •
        relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) v)
          (M.basisVec hsize (M.pairLeft y ⟨0, hsize _⟩)) (M.basisVec hsize (M.pairRight y ⟨0, hsize _⟩)) := by
  let G : (Σ (q₁ : M.BasisIdx v) (s₂ : SelOver R v') (c : Fin M.blocks),
      M.MIdx s₂.1 q₁.2.2.1 c × Fin (M.size c)) → (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v') → L.K) :=
    fun z => (D₁ z.1 * D₂ ⟨z.2.1, z.1.2.2.1, z.2.2.1, z.2.2.2.1, z.1.2.2.2.2.2, z.2.2.2.2⟩) •
      relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) v)
        (M.basisVec hsize ⟨z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1, ⟨0, hsize _⟩⟩)
        (M.basisVec hsize ⟨z.2.1, z.1.2.2.1, z.2.2.1, z.2.2.2.1, ⟨0, hsize _⟩, z.2.2.2.2⟩)
  let F : (Σ (y : M.BasisPair v v'), Fin (M.size y.2.2.2.1)) →
      (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v') → L.K) :=
    fun w => (D₁ (M.pairLeft w.1 w.2) * D₂ (M.pairRight w.1 w.2)) •
      relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) v)
        (M.basisVec hsize (M.pairLeft w.1 ⟨0, hsize _⟩)) (M.basisVec hsize (M.pairRight w.1 ⟨0, hsize _⟩))
  have key : ∑ z, G z = ∑ w, F w := Fintype.sum_equiv (tensorPairEquiv v v') G F (fun z => rfl)
  have lhs : relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) v)
      (∑ q₁ : M.BasisIdx v, D₁ q₁ • M.basisVec hsize q₁) (∑ q₂ : M.BasisIdx v', D₂ q₂ • M.basisVec hsize q₂) =
      ∑ z, G z := by
    rw [relTensorP_sum_left]
    conv_rhs => rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [relTensorP_smul_left, ML.relTensorP_collapse, Finset.smul_sum]
    conv_rhs => rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [Finset.smul_sum]
    conv_rhs => rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.smul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ι₂ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
  have rhs : ∑ y : M.BasisPair v v', (∑ m, D₁ (M.pairLeft y m) * D₂ (M.pairRight y m)) •
        relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) v)
          (M.basisVec hsize (M.pairLeft y ⟨0, hsize _⟩)) (M.basisVec hsize (M.pairRight y ⟨0, hsize _⟩)) =
      ∑ w, F w := by
    conv_rhs => rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_smul]
  rw [lhs, rhs, key]

/-- **The image of a basis vector of a concatenation under a tensor node** (Lemmas 13.25, 13.27 and 14.37): the
expansion over the pairs of basis data of the output, with the contraction over the middle index of the row of the
first map at the twist of the second branch times `h` with the row of the second map at `h`. -/
theorem image_tensor {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ)
    (h : R.Perms) (x : M.BasisPair u u') :
    (R.unitOf laws (Expr.tensor f g) ℓ * (R.slotAction h ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (u ++ u')) (WordIdx R.letterDim (u ++ u')) L.K))) *ᵥ
        M.basisVec hsize (M.basisOfPair x) =
      ∑ y : M.BasisPair v v', (∑ m, ML.trow f ℓ.2.1 (R.topLabel g ℓ.2.2 * h) (M.pairLeft x ⟨0, hsize _⟩)
          (M.pairLeft y m) * ML.trow g ℓ.2.2 h (M.pairRight x ⟨0, hsize _⟩) (M.pairRight y m)) •
        M.basisVec hsize (M.basisOfPair y) := by
  have hin : M.basisVec hsize (M.basisOfPair x) = fun q =>
      relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.basisVec hsize (M.pairLeft x ⟨0, hsize _⟩)) (M.basisVec hsize (M.pairRight x ⟨0, hsize _⟩))
        (q.1, appendEquiv R.letterDim u u' q.2) :=
    funext fun q => ML.basisVec_pair x q
  rw [← Matrix.mulVec_mulVec, R.unitOf_tensor laws f g ℓ hc, hin, WordLines.kron_one_mulVec_comp,
    Matrix.submatrix_mulVec_equiv]
  have back : ((fun q : R.Reg × WordIdx R.letterDim (u ++ u') =>
      ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u × WordIdx R.letterDim u')
        (WordIdx R.letterDim u × WordIdx R.letterDim u') L.K)) *ᵥ
        relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
          (M.basisVec hsize (M.pairLeft x ⟨0, hsize _⟩)) (M.basisVec hsize (M.pairRight x ⟨0, hsize _⟩)))
        (q.1, appendEquiv R.letterDim u u' q.2)) ∘
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')).symm) =
      (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u × WordIdx R.letterDim u')
        (WordIdx R.letterDim u × WordIdx R.letterDim u') L.K)) *ᵥ
        relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
          (M.basisVec hsize (M.pairLeft x ⟨0, hsize _⟩)) (M.basisVec hsize (M.pairRight x ⟨0, hsize _⟩)) := by
    funext q
    simp
  rw [back, tensorConj_slot (wordPassage (R.refPassage laws) v) (R.slotNatural_wordPassage laws u)
    _ _ h (R.topLabel g ℓ.2.2) (fun x => R.term_twistedLeft laws g ℓ.2.2 x) (R.term_rightLin laws f ℓ.2.1)]
  rw [slotAction_mul_kron laws, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change (fun q => relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) v)
      ((R.unitOf laws f ℓ.2.1 * (R.slotAction (R.topLabel g ℓ.2.2 * h) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *ᵥ
        M.basisVec hsize (M.pairLeft x ⟨0, hsize _⟩))
      ((R.unitOf laws g ℓ.2.2 * (R.slotAction h ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u') (WordIdx R.letterDim u') L.K))) *ᵥ
        M.basisVec hsize (M.pairRight x ⟨0, hsize _⟩))
      ((Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim v v')) q)) = _
  rw [ML.image_trow f ℓ.2.1, ML.image_trow g ℓ.2.2, ML.relTensorP_expansions]
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ML.basisVec_pair y q]
  rfl

/-- The coefficient at a pair of basis data of an expansion over the pairs of basis data. -/
theorem basisCoef_pairSum {u u' : List (Fin R.letters)} (E : M.BasisPair u u' → L.K) (y₀ : M.BasisPair u u') :
    ML.basisCoef (M.basisOfPair y₀) (∑ y : M.BasisPair u u', E y • M.basisVec hsize (M.basisOfPair y)) = E y₀ := by
  let e := Equiv.ofBijective (M.basisOfPair (u := u) (u' := u')) M.basisOfPair_bijective
  have hsum : ∑ y : M.BasisPair u u', E y • M.basisVec hsize (M.basisOfPair y) =
      ∑ q : M.BasisIdx (u ++ u'), E (e.symm q) • M.basisVec hsize q := by
    rw [← Fintype.sum_equiv e (fun y => E (e.symm (e y)) • M.basisVec hsize (e y))
      (fun q => E (e.symm q) • M.basisVec hsize q) (fun y => rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hsum, ML.basisCoef_sum]
  have : e.symm (M.basisOfPair y₀) = y₀ := e.symm_apply_apply y₀
  rw [this]

/-- **The row of a tensor product** (Lemma 14.37) at basis indices of the two concatenations given as pairs of
basis data: the contraction, over the index at the middle block of the output, of the row of the first map at the twist
of the second branch times `h` with the row of the second map at `h`. -/
theorem trow_tensor {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ)
    (h : R.Perms) (x : M.BasisPair u u') (y : M.BasisPair v v') :
    ML.trow (Expr.tensor f g) ℓ h (M.basisOfPair x) (M.basisOfPair y) =
      ∑ m, ML.trow f ℓ.2.1 (R.topLabel g ℓ.2.2 * h) (M.pairLeft x ⟨0, hsize _⟩) (M.pairLeft y m) *
        ML.trow g ℓ.2.2 h (M.pairRight x ⟨0, hsize _⟩) (M.pairRight y m) := by
  unfold trow basisRow
  rw [ML.image_tensor f g ℓ hc h x, ML.basisCoef_pairSum]
  rfl

end MultLines

end SymPlGH.Evaluation.Odd.Record
