module

public import SymPlGH.Paper.Section15CutsTwoLetterEmbedding
public import SymPlGH.Decision.Even.Bound.NameCount

/-!
# Lemma 15.44(iii) with its scale: the root of the Gram of the embedding lies in the field

Step 15.p.9.cuts carries every object of grade zero into a juxtaposition of the two-letter parts by a map `g` of
`𝔉₀` with `g^* g = r 1`, `r > 0` (`twoLetter_embedding`), and lifts the isometry `g / √r` (L2). The scale `r` is a
product of the factors of the proof of Lemma 15.44(iii): the number of fine labels of a side (a unit inserted), the
inverse of the number of blocks of the code of a side (a coproduct), the square of the number of fine labels (the
empty string carried into a two-letter part by the two units), and `1` (the projections, the unitary passages of
Step 1 and the duals turned into letters). Each of these numbers is at most `q`, so a field holding the roots `√n`,
`n ≤ q`, holds `√r`.

* `HasRoot ι r`: `√r` is the image of an element of the field under `ι`; `hasRoot_one`, `HasRoot.mul`,
  `HasRoot.inv`, `hasRoot_of_le`, `hasRoot_mul_self`.
* `card_fineWire_le`, `fineCount_le`: the number of fine labels and the number of blocks of a side are at most `q`.
* `EmbR`: a map of `𝔉₁` from the range of `P` into the range of `Q` with `g^* g = r P`, `r > 0` and `√r` in the field;
  `EmbR.comp`, `EmbR.juxt`, `EmbR.ofProj`, `EmbR.ofUnitary`, `EmbR.ofGram`.
* `twoLetter_embedding_root`: **Lemma 15.44(iii) with its scale**: every object of grade zero is carried into a
  juxtaposition of the two-letter parts by a map `f` of `𝔉₀` with `f^* f = r 1`, `r > 0`, and `√r = ι t` for an
  element `t` of the field; `twoLetter_embedding_normalized`: the normalised map `(ι t)⁻¹ f` is an isometry.

Paper: Lemma 15.44(iii); step 15.p.9.cuts; rule (L2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Roots in a field -/

section Roots

variable {K : Type} [Field K] (ι : K →+* ℂ)

/-- **The root `√r` lies in the field**: it is the image of an element under `ι`. -/
def HasRoot (r : ℝ) : Prop := ∃ t : K, ι t = (Real.sqrt r : ℂ)

variable {ι}

theorem hasRoot_one : HasRoot ι 1 := ⟨1, by simp⟩

theorem HasRoot.mul {r s : ℝ} (hr : 0 ≤ r) (h : HasRoot ι r) (h' : HasRoot ι s) : HasRoot ι (r * s) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  exact ⟨t * t', by rw [map_mul, ht, ht', Real.sqrt_mul hr, Complex.ofReal_mul]⟩

theorem HasRoot.inv {r : ℝ} (h : HasRoot ι r) : HasRoot ι r⁻¹ := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t⁻¹, by rw [map_inv₀, ht, Real.sqrt_inv, Complex.ofReal_inv]⟩

theorem hasRoot_of_le {q : ℕ} (roots : ∀ n ≤ q, ∃ t : K, ι t = balancedCopyScale n) {n : ℕ} (hn : n ≤ q) :
    HasRoot ι n := by
  obtain ⟨t, ht⟩ := roots n hn
  exact ⟨t, ht⟩

theorem hasRoot_mul_self (n : ℕ) : HasRoot ι ((n : ℝ) * n) :=
  ⟨n, by rw [Real.sqrt_mul_self (Nat.cast_nonneg n)]; simp⟩

end Roots

/-! ### The numbers of fine labels and of blocks -/

section Counts

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The number of fine labels of a side is at most `q`.** -/
theorem card_fineWire_le (b : Bool) : Fintype.card (fineWire d b) ≤ q := by
  cases b
  · exact (Fintype.card_le_of_injective (fun x : ↥S => (x : Fin q)) Subtype.val_injective).trans_eq
      (Fintype.card_fin q)
  · exact (Fintype.card_le_of_injective (fun x : ↥T => (x : Fin q)) Subtype.val_injective).trans_eq
      (Fintype.card_fin q)

/-- **The number of blocks of the code of a side is at most the number of fine labels**: the blocks index disjoint
parts of the unitary split of the labels. -/
theorem fineCount_le_card (b : Bool) : fineCount d b ≤ Fintype.card (fineWire d b) := by
  classical
  have h1 := SymPlGH.Decision.Even.Bound.card_le_of_isometry (d.D b).unitary (d.D b).isometry
  have h2 : Fintype.card (Fin (d.D b).blockCount) ≤
      Fintype.card (SymPlGH.SplitBlockCarrier (d.D b).size (d.D b).multiplicity) := by
    refine Fintype.card_le_of_injective (fun a => ⟨a, ⟨0, (d.D b).size_pos a⟩, ⟨0, (d.D b).multiplicity_pos a⟩⟩) ?_
    intro a a' h
    exact (Sigma.mk.inj_iff.mp h).1
  rw [Fintype.card_fin] at h2
  exact h2.trans h1

/-- **The number of blocks of the code of a side is at most `q`.** -/
theorem fineCount_le (b : Bool) : fineCount d b ≤ q := (fineCount_le_card d b).trans (card_fineWire_le d b)

end Counts

/-! ### Maps of `𝔉₁` isometric up to a factor with a root in the field -/

section Maps

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {K : Type} [Field K] {ι : K →+* ℂ}

variable (M d sort pc FP ι) in
/-- **A map of `𝔉₁` from the range of `P` into the range of `Q`, isometric up to a positive factor with a root in the
field**: `Q g = g = g P` and `g^* g = r P` with `r > 0` and `√r = ι t`. -/
def EmbR (w v : List FineLetter) (P : Matrix (stringWire d w) (stringWire d w) ℂ)
    (Q : Matrix (stringWire d v) (stringWire d v) ℂ) (g : Matrix (stringWire d v) (stringWire d w) ℂ) : Prop :=
  FineMap M d sort pc FP w v g ∧ Q * g = g ∧ g * P = g ∧ ∃ r : ℝ, 0 < r ∧ HasRoot ι r ∧ gᴴ * g = (r : ℂ) • P

theorem EmbR.toEmb {w v : List FineLetter} {P : Matrix (stringWire d w) (stringWire d w) ℂ}
    {Q : Matrix (stringWire d v) (stringWire d v) ℂ} {g : Matrix (stringWire d v) (stringWire d w) ℂ}
    (h : EmbR M d sort pc FP ι w v P Q g) : Emb M d sort pc FP w v P Q g := by
  obtain ⟨h1, h2, h3, r, hr, -, h4⟩ := h
  exact ⟨h1, h2, h3, r, hr, h4⟩

theorem EmbR.comp {w v u : List FineLetter} {P : Matrix (stringWire d w) (stringWire d w) ℂ}
    {Q : Matrix (stringWire d v) (stringWire d v) ℂ} {R : Matrix (stringWire d u) (stringWire d u) ℂ}
    {g : Matrix (stringWire d v) (stringWire d w) ℂ} {h : Matrix (stringWire d u) (stringWire d v) ℂ}
    (hg : EmbR M d sort pc FP ι w v P Q g) (hh : EmbR M d sort pc FP ι v u Q R h) :
    EmbR M d sort pc FP ι w u P R (h * g) := by
  obtain ⟨g1, g2, g3, r, hr, gr, g4⟩ := hg
  obtain ⟨h1, h2, h3, s, hs, sr, h4⟩ := hh
  refine ⟨FineMap.comp g1 h1, by rw [← Matrix.mul_assoc, h2], by rw [Matrix.mul_assoc, g3], s * r, mul_pos hs hr,
    sr.mul hs.le gr, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc hᴴ, h4, Matrix.smul_mul, Matrix.mul_smul, g2, g4,
    smul_smul]
  push_cast
  ring_nf

theorem EmbR.juxt {w₁ v₁ w₂ v₂ : List FineLetter} {P₁ : Matrix (stringWire d w₁) (stringWire d w₁) ℂ}
    {Q₁ : Matrix (stringWire d v₁) (stringWire d v₁) ℂ} {g₁ : Matrix (stringWire d v₁) (stringWire d w₁) ℂ}
    {P₂ : Matrix (stringWire d w₂) (stringWire d w₂) ℂ} {Q₂ : Matrix (stringWire d v₂) (stringWire d v₂) ℂ}
    {g₂ : Matrix (stringWire d v₂) (stringWire d w₂) ℂ}
    (h₁ : EmbR M d sort pc FP ι w₁ v₁ P₁ Q₁ g₁) (h₂ : EmbR M d sort pc FP ι w₂ v₂ P₂ Q₂ g₂) :
    EmbR M d sort pc FP ι (w₁ ++ w₂) (v₁ ++ v₂)
      ((P₁ ⊗ₖ P₂).submatrix (stringAppendEquiv d w₁ w₂) (stringAppendEquiv d w₁ w₂))
      ((Q₁ ⊗ₖ Q₂).submatrix (stringAppendEquiv d v₁ v₂) (stringAppendEquiv d v₁ v₂))
      ((g₁ ⊗ₖ g₂).submatrix (stringAppendEquiv d v₁ v₂) (stringAppendEquiv d w₁ w₂)) := by
  obtain ⟨a1, a2, a3, r, hr, ar, a4⟩ := h₁
  obtain ⟨b1, b2, b3, s, hs, br, b4⟩ := h₂
  obtain ⟨-, -, -, -, -, e⟩ := Emb.juxt (M := M) (sort := sort) (pc := pc) (FP := FP)
    ⟨a1, a2, a3, r, hr, a4⟩ ⟨b1, b2, b3, s, hs, b4⟩
  refine ⟨FineMap.juxt a1 b1, ?_, ?_, r * s, mul_pos hr hs, ar.mul hr.le br, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, a2, b2]
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, a3, b3]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, a4, b4, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring

theorem EmbR.ofProj {v : List FineLetter} {Q : Matrix (stringWire d v) (stringWire d v) ℂ}
    (hQ : Anchored M d sort pc FP v Q) : EmbR M d sort pc FP ι v v Q Q Q := by
  obtain ⟨h1, h2, h3, r, hr, h4⟩ := Emb.ofProj (M := M) (sort := sort) (pc := pc) (FP := FP) hQ
  refine ⟨h1, h2, h3, 1, one_pos, hasRoot_one, ?_⟩
  rw [hQ.2.1, hQ.2.2.1]
  simp

theorem EmbR.ofUnitary {w v : List FineLetter} {S : Matrix (stringWire d v) (stringWire d w) ℂ}
    (hS : FineMap M d sort pc FP w v S) (hu : Sᴴ * S = 1)
    (hc : S * gradeZeroProj d w * Sᴴ = gradeZeroProj d v) (hA : Anchored M d sort pc FP w (gradeZeroProj d w)) :
    EmbR M d sort pc FP ι w v (gradeZeroProj d w) (gradeZeroProj d v) (S * gradeZeroProj d w) := by
  obtain ⟨h1, h2, h3, -⟩ := Emb.ofUnitary hS hu hc hA
  have hP := gradeZeroProj_idem d w
  refine ⟨h1, h2, h3, 1, one_pos, hasRoot_one, ?_⟩
  rw [Matrix.conjTranspose_mul, gradeZeroProj_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hu, Matrix.one_mul, hP]
  simp

theorem EmbR.ofGram {w v : List FineLetter} {P : Matrix (stringWire d w) (stringWire d w) ℂ}
    {Q : Matrix (stringWire d v) (stringWire d v) ℂ} {H : Matrix (stringWire d v) (stringWire d w) ℂ}
    (hH : FineMap M d sort pc FP w v H) (hP : Anchored M d sort pc FP w P) (hQ : Anchored M d sort pc FP v Q)
    {r : ℝ} (hr : 0 < r) (hroot : HasRoot ι r) (hG : P * (Hᴴ * Q * H) * P = (r : ℂ) • P) :
    EmbR M d sort pc FP ι w v P Q (Q * (H * P)) := by
  obtain ⟨h1, h2, h3, -⟩ := Emb.ofGram hH hP hQ hr hG
  refine ⟨h1, h2, h3, r, hr, hroot, ?_⟩
  rw [← hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.2.1, hQ.2.1]
  calc P * Hᴴ * Q * (Q * (H * P)) = P * Hᴴ * (Q * Q) * (H * P) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ.2.2.1]; simp only [Matrix.mul_assoc]

end Maps

/-! ### The embeddings of Lemma 15.44(iii) with their scales -/

section Embeddings

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {K : Type} [Field K] {ι : K →+* ℂ}

theorem card_stringWire_two (b : Bool) :
    Fintype.card (stringWire d [(b, false), (b, false)]) = Fintype.card (fineWire d b) * Fintype.card (fineWire d b) := by
  show Fintype.card (fineWire d b × (fineWire d b × Unit)) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_unit, mul_one]

/-- **The empty string is carried into the part of grade zero of two letters by the two units**, with the scale the
square of the number of fine labels. -/
theorem empty_embR (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr) (b : Bool) :
    ∃ g, EmbR M d sort pc FP ι [] [(b, false), (b, false)] (gradeZeroProj d [])
      (gradeZeroProj d [(b, false), (b, false)]) g := by
  have hpos : 0 < (Fintype.card (stringWire d [(b, false), (b, false)]) : ℝ) := by
    have := stringWire_nonempty d [(b, false), (b, false)]
    exact_mod_cast Fintype.card_pos
  have hroot : HasRoot ι (Fintype.card (stringWire d [(b, false), (b, false)]) : ℝ) := by
    rw [card_stringWire_two, Nat.cast_mul]
    exact hasRoot_mul_self _
  refine ⟨_, EmbR.ofGram (fineMap_twoUnits b) (anchored_gradeZeroProj xfer []) (anchored_gradeZeroProj xfer _) hpos
    hroot ?_⟩
  rw [Matrix.mul_assoc (twoUnits d b)ᴴ, twoUnits_proj, twoUnits_gram, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, gradeZeroProj_idem]
  push_cast
  rfl

/-- **The part of grade zero of a string of `N` letters of one side** is carried into a juxtaposition of two-letter
parts, with a scale whose root lies in the field. -/
theorem oneSide_embR (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ t : K, ι t = balancedCopyScale n) (b : Bool) :
    ∀ n : ℕ, ∃ (v : List FineLetter) (Q : Matrix (stringWire d v) (stringWire d v) ℂ)
      (g : Matrix (stringWire d v) (stringWire d (List.replicate (n + 1) (b, false))) ℂ), PairProj d v Q ∧
        EmbR M d sort pc FP ι (List.replicate (n + 1) (b, false)) v
          (gradeZeroProj d (List.replicate (n + 1) (b, false))) Q g
  | 0 => by
    show ∃ (v : List FineLetter) (Q : Matrix (stringWire d v) (stringWire d v) ℂ)
      (g : Matrix (stringWire d v) (stringWire d [(b, false)]) ℂ), PairProj d v Q ∧
        EmbR M d sort pc FP ι [(b, false)] v (gradeZeroProj d [(b, false)]) Q g
    have hpos : 0 < (Fintype.card (fineWire d b) : ℝ) := by
      have := FineCodeData.nonempty d b
      exact_mod_cast Fintype.card_pos
    refine ⟨_, _, _, PairProj.two b, EmbR.ofGram (fineMap_unitSecond b) (anchored_gradeZeroProj xfer _)
      (anchored_gradeZeroProj xfer _) hpos (hasRoot_of_le roots (card_fineWire_le d b)) ?_⟩
    have hi : sideProjOne d b * sideProjOne d b = sideProjOne d b := sideZeroProj_idem d b _
    have key : sideProjOne d b * ((unitSecond d b)ᴴ * sideProjTwo d b * unitSecond d b) * sideProjOne d b =
        (Fintype.card (fineWire d b) : ℂ) • sideProjOne d b := by
      rw [unit_gram_side, Matrix.mul_smul, Matrix.smul_mul, hi, hi]
    have e1 : gProjOne d b = sideProjOne d b := gradeZeroProj_eq_side d b [(b, false)] (by simp)
    have e2 : gProjTwo d b = sideProjTwo d b := gradeZeroProj_eq_side d b [(b, false), (b, false)] (by simp)
    have key' : gProjOne d b * ((unitSecond d b)ᴴ * gProjTwo d b * unitSecond d b) * gProjOne d b =
        (((Fintype.card (fineWire d b) : ℝ) : ℂ)) • gProjOne d b := by
      rw [e1, e2, key]; push_cast; rfl
    exact key'
  | 1 => ⟨_, _, _, PairProj.two b, EmbR.ofProj (anchored_gradeZeroProj xfer _)⟩
  | n + 2 => by
    obtain ⟨v, Q, g, hPQ, hE⟩ := oneSide_embR xfer roots b (n + 1)
    set L := List.replicate (n + 1) (b, false)
    have hL : ∀ l ∈ (b, false) :: L, l.1 = b := fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · rfl
      · rw [List.eq_of_mem_replicate hl]
    have hpos : 0 < ((fineCount d b : ℝ))⁻¹ := inv_pos.mpr (by exact_mod_cast fineCount_pos b)
    have E1 := EmbR.ofGram (M := M) (sort := sort) (pc := pc) (FP := FP) (ι := ι) (fineMap_coproductSecond b L)
      (anchored_gradeZeroProj xfer _) (anchored_juxtProj xfer [(b, false), (b, false)] ((b, false) :: L)) hpos
      (hasRoot_of_le roots (fineCount_le d b)).inv (by
        have key := coproduct_gram_side (d := d) b L
        have hX : ∀ l ∈ (b, false) :: (b, false) :: L, l.1 = b := fun l hl => by
          rcases List.mem_cons.mp hl with rfl | hl
          · rfl
          · exact hL l hl
        have e1 : gProjX (d := d) b L = sideProjX (d := d) b L := gradeZeroProj_eq_side d b _ hX
        have e2 : gPairTail (d := d) b L = pairTailProj (d := d) b L := by
          unfold gPairTail juxtProj
          rw [gradeZeroProj_eq_side d b [(b, false), (b, false)] (by simp),
            gradeZeroProj_eq_side d b ((b, false) :: L) hL]
          rfl
        have key' : gProjX (d := d) b L * ((coproductSecond d b L)ᴴ * gPairTail (d := d) b L *
            coproductSecond d b L) * gProjX (d := d) b L =
              (((((fineCount d b : ℝ))⁻¹ : ℝ) : ℂ)) • gProjX (d := d) b L := by
          rw [e1, e2, key]; push_cast; rfl
        exact key')
    have E2 := EmbR.juxt (EmbR.ofProj (M := M) (sort := sort) (pc := pc) (FP := FP) (ι := ι)
      (anchored_gradeZeroProj xfer [(b, false), (b, false)])) hE
    exact ⟨_, _, _, PairProj.juxt (PairProj.two b) hPQ, E1.comp E2⟩

/-- **A string whose letters of `F_R` come first**, without duals, is carried into a juxtaposition of two-letter parts,
with a scale whose root lies in the field. -/
theorem sorted_embR (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ t : K, ι t = balancedCopyScale n) (A B : List FineLetter)
    (hA : ∀ l ∈ A, l = (true, false)) (hB : ∀ l ∈ B, l = (false, false)) :
    ∃ (v : List FineLetter) (Q : Matrix (stringWire d v) (stringWire d v) ℂ)
      (g : Matrix (stringWire d v) (stringWire d (A ++ B)) ℂ), PairProj d v Q ∧
        EmbR M d sort pc FP ι (A ++ B) v (gradeZeroProj d (A ++ B)) Q g := by
  rw [eq_replicate_of_forall hA, eq_replicate_of_forall hB]
  generalize A.length = k
  generalize B.length = m
  rcases k with _ | k <;> rcases m with _ | m
  · obtain ⟨g, hg⟩ := empty_embR (M := M) (sort := sort) (pc := pc) (FP := FP) (ι := ι) xfer false
    exact ⟨_, _, g, PairProj.two false, hg⟩
  · exact oneSide_embR xfer roots false m
  · rw [List.replicate_zero, List.append_nil]
    exact oneSide_embR xfer roots true k
  · obtain ⟨v, Q, g, hP, hE⟩ := oneSide_embR (M := M) (sort := sort) (pc := pc) (FP := FP) xfer roots true k
    obtain ⟨v', Q', g', hP', hE'⟩ := oneSide_embR (M := M) (sort := sort) (pc := pc) (FP := FP) xfer roots false m
    rw [gradeZeroProj_sorted _ _ (fun l hl => by rw [List.eq_of_mem_replicate hl])
      (fun l hl => by rw [List.eq_of_mem_replicate hl]), appendSplit_eq]
    exact ⟨_, _, _, PairProj.juxt hP hP', EmbR.juxt hE hE'⟩

/-- **Every string of fine classes of both sides and their duals is carried into a juxtaposition of two-letter
parts** by a map of `𝔉₁` that is isometric up to a positive factor with a root in the field. -/
theorem exists_embR (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ t : K, ι t = balancedCopyScale n) (w : List FineLetter) :
    ∃ (v : List FineLetter) (Q : Matrix (stringWire d v) (stringWire d v) ℂ)
      (g : Matrix (stringWire d v) (stringWire d w) ℂ), PairProj d v Q ∧
        EmbR M d sort pc FP ι w v (gradeZeroProj d w) Q g := by
  have E1 := EmbR.ofUnitary (M := M) (sort := sort) (pc := pc) (FP := FP) (ι := ι) (fineMap_unflagMat w)
    (unflagMat_iso w) (unflagMat_conj w) (anchored_gradeZeroProj xfer w)
  obtain ⟨A, B, S, hA, hB, hS⟩ := swaps_sort (d := d) (unflag w) (fun l hl => by
    obtain ⟨l', -, rfl⟩ := List.mem_map.mp hl
    rfl)
  obtain ⟨h1, h2, h3⟩ := hS.props (M := M) (sort := sort) (pc := pc) (FP := FP)
  have E2 := EmbR.ofUnitary (ι := ι) h1 h2 h3 (anchored_gradeZeroProj xfer _)
  obtain ⟨v, Q, g, hPQ, E3⟩ := sorted_embR (M := M) (sort := sort) (pc := pc) (FP := FP) xfer roots A B hA hB
  exact ⟨v, Q, _, hPQ, (E1.comp E2).comp E3⟩

/-- **Lemma 15.44(iii) with its scale** (step 15.p.9.cuts): every object of grade zero is carried into a
juxtaposition of the parts of grade zero of the two-letter strings `F_L F_L` and `F_R F_R` by a map `f` of `𝔉₀` with
`f^* f = r 1`, `r > 0`, and `√r` in every field holding the roots `√n`, `n ≤ q`. -/
theorem twoLetter_embedding_root (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ t : K, ι t = balancedCopyScale n) (X : GradeZeroRange M d sort pc FP) :
    ∃ Z : GradeZeroRange M d sort pc FP, TwoLetterGenerated Z ∧
      ∃ (f : Matrix Z.Xo X.Xo ℂ) (r : ℝ), 0 < r ∧ HasRoot ι r ∧ F0Map X Z f ∧
        fᴴ * f = (r : ℂ) • (1 : Matrix X.Xo X.Xo ℂ) := by
  obtain ⟨v, Q, g, hPQ, hg, hQg, hgP, r, hr, hroot, hgg⟩ :=
    exists_embR (M := M) (sort := sort) (pc := pc) (FP := FP) xfer roots X.word
  obtain ⟨Z, hZ, hw, hinc⟩ := exists_range_of_pairProj (sort := sort) (pc := pc) (FP := FP) xfer conj keep hPQ
  subst hw
  simp only [Equiv.cast_refl, Equiv.coe_refl, Matrix.submatrix_id_id] at hinc
  obtain ⟨qX, hqX⟩ : ∃ q, q = X.incl * X.inclᴴ := ⟨_, rfl⟩
  have hqi : qX * X.incl = X.incl := by rw [hqX, Matrix.mul_assoc, X.iso, Matrix.mul_one]
  have hq2 : qX * qX = qX := by rw [hqX, Matrix.mul_assoc, ← Matrix.mul_assoc X.inclᴴ, X.iso, Matrix.one_mul]
  have hqh : qXᴴ = qX := by rw [hqX, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hA : FineMap M d sort pc FP X.word X.word qX ∧ gradeZeroProj d X.word * qX = qX := by
    rcases X.admitted with h | ⟨h1, h2, h3⟩
    · rw [hqX, h, X.part.eq]
      exact ⟨FineMap.anchored _ _ (anchored_gradeZeroProj xfer _), gradeZeroProj_idem d _⟩
    · refine ⟨?_, ?_⟩
      · rw [hqX]
        exact FineMap.objProj X.word X.part _ (by rw [← hqX]; exact hqh) (by rw [← hqX]; exact hq2) h1 h2 h3
      · rw [X.part.eq] at h1
        rw [hqX]
        exact h1
  have hPi : gradeZeroProj d X.word * X.incl = X.incl := by rw [← hqi, ← Matrix.mul_assoc, hA.2]
  refine ⟨Z, hZ, Z.inclᴴ * (g * qX) * X.incl, r, hr, hroot, ⟨g * qX, FineMap.comp hA.1 hg, ?_, rfl⟩, ?_⟩
  · rw [← hqX, Matrix.mul_assoc g qX qX, hq2, hinc, ← Matrix.mul_assoc Q g qX, hQg]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hqi, ← Matrix.mul_assoc Z.incl, hinc, ← Matrix.mul_assoc Q, hQg, ← Matrix.mul_assoc gᴴ, hgg, Matrix.smul_mul,
      hPi, Matrix.mul_smul, hqh, hqi, Matrix.mul_smul, X.iso]

/-- **The normalised map `g / √r` of step 15.p.9.cuts is an isometry, with `√r` in the field** (Lemma 15.44(iii);
rule (L2)): every object of grade zero is carried into a juxtaposition of the two-letter parts by a map `f` of `𝔉₀`
and an element `t` of the field with `ι t = √r`, `f^* f = r 1` and `((ι t)⁻¹ f)^* ((ι t)⁻¹ f) = 1`. -/
theorem twoLetter_embedding_normalized (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ t : K, ι t = balancedCopyScale n) (X : GradeZeroRange M d sort pc FP) :
    ∃ Z : GradeZeroRange M d sort pc FP, TwoLetterGenerated Z ∧
      ∃ (f : Matrix Z.Xo X.Xo ℂ) (r : ℝ) (t : K), 0 < r ∧ ι t = (Real.sqrt r : ℂ) ∧ F0Map X Z f ∧
        fᴴ * f = (r : ℂ) • (1 : Matrix X.Xo X.Xo ℂ) ∧
        ((ι t)⁻¹ • f)ᴴ * ((ι t)⁻¹ • f) = 1 := by
  obtain ⟨Z, hZ, f, r, hr, ⟨t, ht⟩, hf, hff⟩ := twoLetter_embedding_root xfer conj keep roots X
  refine ⟨Z, hZ, f, r, t, hr, ht, hf, hff, ?_⟩
  have hs : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hff, smul_smul, smul_smul, ht]
  have e : star (Real.sqrt r : ℂ)⁻¹ * (Real.sqrt r : ℂ)⁻¹ * (r : ℂ) = 1 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have h2 : ((Real.sqrt r : ℂ)) * (Real.sqrt r : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    rw [← h2]
    field_simp
  rw [e, one_smul]

end Embeddings

end SymPlGH.Paper.Section15Steps
