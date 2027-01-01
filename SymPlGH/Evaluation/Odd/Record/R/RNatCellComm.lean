module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlotK

/-!
# The self-crossing of a new code of the cell fixes its coproduct

Lemma 15.17 (the code is braided commutative: at the matching p the induced neutral crossing is the original
self-passage on the fine factors, whose cable restricts to the code symmetry of Lemma 15.16, for which the
product after the crossing is the product, the cable preserving the code projection, product and unit), and
its proof: the base change of free words (the right action moves the new coefficient back across T and the old
one by the inverse passages), the product of the two slot pairs (m_A : K -> A is a coisometric algebra map
whose initial projection is the central summand of equal slots), and the identities r_X c_(A, X_) = l_X and
m_A c_(A,A) = m_A.

The product of a realized code at its opened word is the reading of its product as a map of the word after the base
change and the copy product of the two pins (`pinMerge`, Lemma 15.17 of (b)). The merged pins have the entries
`δ(a, a₁) δ(y, y₂) B(a₂, a)(x, x₁)`, `B` the magic blocks of the passage of the pins through the word
(`pinMerge_apply`). For a reading of the actual maps diagonal in the pins (`OnePairRead.PinLinear`: the realisation
carries the opened actions of the one-slot algebra):

* the merged pins carry the range of the code on both opened words to the reading of the range tensored with itself
  (`RealizedCode.pinMerge_range`), from the old naturality of the range and the passage of the pins through a constant
  pin (the copy product fixed by the crossing of the pins, `pinPassage_diag`);
* the merged pins carry the passage of the opened word of the code through its own opened word to the reading of the
  cabled passage of the code through its word (`RealizedCode.pinMerge_openedCable`), the inverse passage of the pins
  through the opened word passing a constant pin by the passage through the word (`oldCarrier_pass_pin`).

So the passage of the code through its own word, fixing the product on the range, gives at the opened word
`mulW C (Π ⊗ Π) = mulW (Π ⊗ Π)` for the opened cable `C` and the range `Π` (`RealizedMul.mulW_openedCable`). When the
passage of the code through its word keeps its range on the carrier, the product after the self-crossing is the
product (`RealizedMul.mul_newCross`), and the self-crossing, unitary on the code, fixes the coproduct
(`RealizedMul.comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

/-! ### Magic blocks and matrices diagonal in the pins -/

section Blocks

variable {A W Y Y' Z : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]

/-- The blocks of a magic passage are Hermitian, entrywise. -/
theorem magic_block_star {c : Matrix (W × A) (A × W) ℂ} (hc : CheckerboardBlockProjections c) (b a : A)
    (x y : W) : star (passageBlock c b a x y) = passageBlock c b a y x :=
  (hc.hermitian b a).apply y x

/-- **A matrix diagonal in the pins**: its entries between different points of the first factor vanish. -/
def IsPinDiagonal (M : Matrix (A × Y) (A × Y') ℂ) : Prop :=
  ∀ (a a' : A) (y : Y) (y' : Y'), a ≠ a' → M (a, y) (a', y') = 0

/-- **The left tensor rule of a map diagonal in the pins through a magic passage** (Lemma 13.25, the tensor rule of
opened maps): moved past the word by the passage, the map vanishes between different pins and reads at the pin `ρ`
as the sum over the pins `τ` of the map at `τ` beside the block `B(τ, ρ)` (the row products of the magic blocks). -/
theorem ltensorMat_apply_of_pinDiag {c : Matrix (Z × A) (A × Z) ℂ} (hc : CheckerboardBlockProjections c)
    {g : Matrix (A × Y') (A × Y) ℂ} (hg : IsPinDiagonal g) (ρ : A) (z : Z) (y : Y') (ρ' : A) (z' : Z) (y'' : Y) :
    Fine.ltensorMat c g (ρ, (z, y)) (ρ', (z', y'')) =
      if ρ = ρ' then ∑ τ, g (τ, y) (τ, y'') * passageBlock c τ ρ z z' else 0 := by
  have hH : ∀ τ σ, (passageBlock c τ σ)ᴴ = passageBlock c τ σ := fun τ σ => (hc.hermitian τ σ).eq
  have h1 : ∀ τ, (∑ τ', g (τ, y) (τ', y'') * ((passageBlock c τ ρ)ᴴ * passageBlock c τ' ρ') z z') =
      g (τ, y) (τ, y'') * ((passageBlock c τ ρ)ᴴ * passageBlock c τ ρ') z z' := fun τ =>
    Finset.sum_eq_single τ (fun τ' _ h => by rw [hg τ τ' y y'' (Ne.symm h), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)
  rw [Fine.ltensorMat_apply, Finset.sum_congr rfl fun τ _ => h1 τ]
  simp only [hH, hc.rowProduct]
  by_cases h : ρ = ρ'
  · simp [h]
  · simp [h]

/-- **The left tensor rule in other coordinates of the word and of the map.** -/
theorem ltensorMat_submatrix {Z' Yo Yo' : Type} [Fintype Z'] [DecidableEq Z'] [Fintype Yo] [DecidableEq Yo]
    [Fintype Yo'] [DecidableEq Yo'] (c : Matrix (Z × A) (A × Z) ℂ) (g : Matrix (A × Y') (A × Y) ℂ) (e : Z' ≃ Z)
    (f' : Yo' ≃ Y') (f : Yo ≃ Y) :
    (Fine.ltensorMat c g).submatrix (Prod.map id (Prod.map e f')) (Prod.map id (Prod.map e f)) =
      Fine.ltensorMat (c.submatrix (Prod.map e id) (Prod.map id e)) (g.submatrix (Prod.map id f') (Prod.map id f)) := by
  ext ⟨ρ, z, y⟩ ⟨ρ', z', y''⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Fine.ltensorMat_apply]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun τ' _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock, Matrix.submatrix_apply, Prod.map_apply, id]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

/-- **The pins moved back across a word after a map**, entrywise: the entry at the pin `a` is the sum over the pins
`b` and the coordinates of the word of the blocks `B(b, a)` against the map (a magic passage). -/
theorem passInMat_adj_mul_apply {c : Matrix (W × A) (A × W) ℂ} (hc : CheckerboardBlockProjections c)
    (K : Matrix (W × (A × Y)) Z ℂ) (a : A) (y : W) (x : Y) (z : Z) :
    ((Fine.passInMat c Y)ᴴ * K) (a, (y, x)) z = ∑ b, ∑ y', passageBlock c b a y y' * K (y', (b, x)) z := by
  have hB := magic_block_star hc
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fine.passInMat, Matrix.of_apply, Fintype.sum_prod_type,
    star_mul', Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [show star (c (y', b) (a, y)) = passageBlock c b a y y' from hB b a y' y]

/-- **Two products of matrices reindexed in the middle along a product with an equivalence.** -/
theorem submatrix_mul_prodMap {l n l' n' B B' : Type} [Fintype B] [Fintype B'] (M : Matrix l (A × B) ℂ)
    (N : Matrix (A × B) n ℂ) (e₁ : l' → l) (f : B' ≃ B) (e₃ : n' → n) :
    M.submatrix e₁ (Prod.map id f) * N.submatrix (Prod.map id f) e₃ = (M * N).submatrix e₁ e₃ :=
  Matrix.submatrix_mul_equiv M N e₁ ((Equiv.refl A).prodCongr f) e₃

/-- **The product after a map fixing it on a range, against a unitary on the range** (the algebra of Lemma 15.17):
for an isometry `E` with range `P = E Eᴴ`, a passage `C` keeping `P` on the passing object, its compression
`X = (1 ⊗ E)ᴴ C (E ⊗ 1)` keeping `P` on the carrier, and a product `μ` with `μ C (P ⊗ P) = μ (P ⊗ P)`, the compressed
product `Eᴴ μ (E ⊗ E)` is fixed by the crossing `(Eᴴ ⊗ 1) X (1 ⊗ E)`. -/
theorem compressed_mul_cross {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (E : Matrix V H ℂ) (hE : E * Eᴴ * E = E) (μ : Matrix V (V × V) ℂ) (C : Matrix (V × V) (V × V) ℂ)
    (X : Matrix (V × H) (H × V) ℂ) (hX : X = ((1 : Matrix V V ℂ) ⊗ₖ E)ᴴ * C * (E ⊗ₖ (1 : Matrix V V ℂ)))
    (hkeep : C * ((E * Eᴴ) ⊗ₖ (1 : Matrix V V ℂ)) = ((1 : Matrix V V ℂ) ⊗ₖ (E * Eᴴ)) * C)
    (hkeepX : X * ((1 : Matrix H H ℂ) ⊗ₖ (E * Eᴴ)) = ((E * Eᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * X)
    (hμ : μ * C * ((E * Eᴴ) ⊗ₖ (E * Eᴴ)) = μ * ((E * Eᴴ) ⊗ₖ (E * Eᴴ))) :
    Eᴴ * μ * (E ⊗ₖ E) * ((Eᴴ ⊗ₖ (1 : Matrix H H ℂ)) * X * ((1 : Matrix H H ℂ) ⊗ₖ E)) = Eᴴ * μ * (E ⊗ₖ E) := by
  have h1 : (E ⊗ₖ E) * (Eᴴ ⊗ₖ (1 : Matrix H H ℂ)) =
      ((1 : Matrix V V ℂ) ⊗ₖ E) * ((E * Eᴴ) ⊗ₖ (1 : Matrix H H ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h2 : ((1 : Matrix H H ℂ) ⊗ₖ (E * Eᴴ)) * ((1 : Matrix H H ℂ) ⊗ₖ E) = (1 : Matrix H H ℂ) ⊗ₖ E := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hE]
  have h3 : (E ⊗ₖ (1 : Matrix V V ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ E) = E ⊗ₖ E := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h4 : ((E * Eᴴ) ⊗ₖ (E * Eᴴ)) * (E ⊗ₖ E) = E ⊗ₖ E := by
    rw [← Matrix.mul_kronecker_mul, hE]
  have hslide : ((1 : Matrix V V ℂ) ⊗ₖ E) * X = C * (E ⊗ₖ (1 : Matrix V V ℂ)) := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hkeep, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hE,
      Matrix.one_mul]
  calc Eᴴ * μ * (E ⊗ₖ E) * ((Eᴴ ⊗ₖ (1 : Matrix H H ℂ)) * X * ((1 : Matrix H H ℂ) ⊗ₖ E))
      = Eᴴ * μ * ((E ⊗ₖ E) * (Eᴴ ⊗ₖ (1 : Matrix H H ℂ)) * X * ((1 : Matrix H H ℂ) ⊗ₖ E)) := by
        simp only [Matrix.mul_assoc]
    _ = Eᴴ * μ * (((1 : Matrix V V ℂ) ⊗ₖ E) * (((E * Eᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * X) *
          ((1 : Matrix H H ℂ) ⊗ₖ E)) := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = Eᴴ * μ * (((1 : Matrix V V ℂ) ⊗ₖ E) * (X * (((1 : Matrix H H ℂ) ⊗ₖ (E * Eᴴ)) *
          ((1 : Matrix H H ℂ) ⊗ₖ E)))) := by
        rw [← hkeepX]; simp only [Matrix.mul_assoc]
    _ = Eᴴ * μ * (((1 : Matrix V V ℂ) ⊗ₖ E) * X * ((1 : Matrix H H ℂ) ⊗ₖ E)) := by
        rw [h2]; simp only [Matrix.mul_assoc]
    _ = Eᴴ * μ * (C * ((E ⊗ₖ (1 : Matrix V V ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ E))) := by
        rw [hslide]; simp only [Matrix.mul_assoc]
    _ = Eᴴ * μ * (C * (((E * Eᴴ) ⊗ₖ (E * Eᴴ)) * (E ⊗ₖ E))) := by
        rw [h3, h4]
    _ = Eᴴ * (μ * C * ((E * Eᴴ) ⊗ₖ (E * Eᴴ))) * (E ⊗ₖ E) := by
        simp only [Matrix.mul_assoc]
    _ = Eᴴ * (μ * ((E * Eᴴ) ⊗ₖ (E * Eᴴ))) * (E ⊗ₖ E) := by
        rw [hμ]
    _ = Eᴴ * μ * (E ⊗ₖ E) := by
        simp only [Matrix.mul_assoc, h4]

/-- **A coisometry fixing a row matrix on the right fixes its adjoint on the left.** -/
theorem coiso_fix_adjoint {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] (N : Matrix n n ℂ)
    (m : Matrix k n ℂ) (hN : N * Nᴴ = 1) (hm : m * N = m) : N * mᴴ = mᴴ :=
  calc N * mᴴ = N * (m * N)ᴴ := by rw [hm]
    _ = N * Nᴴ * mᴴ := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = mᴴ := by rw [hN, Matrix.one_mul]

end Blocks

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-! ### The pins merged after the base change -/

section Merge

variable (S)

/-- **The pins of two opened words merged after the base change** (Lemma 15.17 of (b): the base change moves the
second pins back across the first word by the inverse passage, and the copy product `m_A` of the one-slot algebra
restricts to the summand of equal slots). -/
def pinMerge (w : List (Fin (Charged.dLetters period))) :
    Matrix (oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)) (openedIdx S w × openedIdx S w) ℂ :=
  (pinMul S ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ)) * baseChange S w w

/-- **The entries of the merged pins**: the second pin `a₂` passes the first word back to the first pin `a`, by the
block `B(a₂, a)` of the passage of the pins through the word. -/
theorem pinMerge_apply (w : List (Fin (Charged.dLetters period))) (a : oneSlotPt S)
    (x y : WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) (a₁ : oneSlotPt S)
    (x₁ : WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) (a₂ : oneSlotPt S)
    (y₂ : WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) :
    pinMerge S w (a, (x, y)) ((a₁, x₁), (a₂, y₂)) =
      if a = a₁ ∧ y = y₂ then passageBlock (pairPassage (oldWordCarrier S w)) a₂ a x x₁ else 0 := by
  have hB := magic_block_star (pairPassage_magic (oldWordCarrier S w))
  unfold pinMerge
  rw [Matrix.mul_apply, Finset.sum_eq_single ((a, a), (x, y))]
  · simp only [baseChange, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, pinMul, Matrix.of_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, openedPairTarget, openedPairSource, Equiv.coe_fn_mk, ite_true,
      one_mul]
    rw [show star (pairPassage (oldWordCarrier S w) (x₁, a₂) (a, x)) =
      passageBlock (pairPassage (oldWordCarrier S w)) a₂ a x x₁ from hB a₂ a x₁ x]
    by_cases h1 : a = a₁ <;> by_cases h2 : y = y₂ <;> simp [h1, h2]
  · rintro ⟨⟨p₁, p₂⟩, x', y'⟩ _ hne
    rw [Matrix.kroneckerMap_apply]
    by_cases h1 : (p₁, p₂) = (a, a)
    · by_cases h2 : (x, y) = (x', y')
      · exact absurd (by rw [h1, ← h2]) hne
      · rw [Matrix.one_apply_ne h2, mul_zero, zero_mul]
    · simp only [pinMul, Matrix.of_apply, h1, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The merged pins after a matrix of two opened words**, entrywise. -/
theorem pinMerge_mul_apply {Zt : Type} (w : List (Fin (Charged.dLetters period)))
    (N : Matrix (openedIdx S w × openedIdx S w) Zt ℂ) (a : oneSlotPt S)
    (x y : WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) (z : Zt) :
    (pinMerge S w * N) (a, (x, y)) z =
      ∑ a₂, ∑ x₁, passageBlock (pairPassage (oldWordCarrier S w)) a₂ a x x₁ * N ((a, x₁), (a₂, y)) z := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type (α₁ := openedIdx S w) (α₂ := openedIdx S w),
    Fintype.sum_prod_type (α₁ := oneSlotPt S) (α₂ := WordIdx (fun _ : Fin (Charged.dLetters period) => q) w),
    pinMerge_apply, ite_and, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_comm

/-- **A matrix after the merged pins**, entrywise. -/
theorem mul_pinMerge_apply {Zt : Type} (w : List (Fin (Charged.dLetters period)))
    (N : Matrix Zt (oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)) ℂ) (z : Zt) (a₁ : oneSlotPt S)
    (x₁ : WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) (a₂ : oneSlotPt S)
    (y₂ : WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) :
    (N * pinMerge S w) z ((a₁, x₁), (a₂, y₂)) =
      ∑ x, N z (a₁, (x, y₂)) * passageBlock (pairPassage (oldWordCarrier S w)) a₂ a₁ x x₁ := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type (α₁ := oneSlotPt S) (α₂ := WordIdx (fun _ : Fin (Charged.dLetters period) => q) w ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) w),
    Fintype.sum_prod_type (α₁ := WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)
      (α₂ := WordIdx (fun _ : Fin (Charged.dLetters period) => q) w),
    pinMerge_apply, ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The pins pass a constant pin literally** (Lemma 13.19: every self-passage fixes the copy map, `R Δ = Δ`; the two
outer codes cross literally): the passage of the pins through the pins sends `a ⊗ a` to `a ⊗ a`. -/
theorem pinPassage_diag (x h z : oneSlotPt S) :
    pairPassage (pinCarrier S) (x, h) (z, z) = if x = z ∧ h = z then 1 else 0 := by
  have hc : ∀ (o : Bool) (u v t : S.outer.X o),
      S.outer.cross o o (u, v) (t, t) = if u = t ∧ v = t then 1 else 0 := by
    intro o u v t
    have f := congrFun (congrFun (S.outer.fixesCopy o) (u, v)) t
    rw [Matrix.mul_apply, Finset.sum_eq_single (t, t)] at f
    · simpa [copyMatrix] using f
    · rintro ⟨r, y⟩ _ hne
      have hr : ¬ (r = t ∧ y = t) := fun hh => hne (by rw [hh.1, hh.2])
      simp [copyMatrix, hr]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨z₁, z₂⟩ := z
  have e := linePins_cable_apply S.outer (outer_mixed_block S (by decide)) (outer_mixed_block S (by decide))
    x₁ x₂ h₁ h₂ z₁ z₂ z₁ z₂
  refine e.trans ?_
  rw [hc, hc]
  by_cases a₁ : x₁ = z₁ <;> by_cases a₂ : x₂ = z₂ <;> by_cases b₁ : h₁ = z₁ <;> by_cases b₂ : h₂ = z₂ <;>
    simp [a₁, a₂, b₁, b₂]

/-- **The pins passing an opened word, from the constant pin** (Lemma 15.17: the old passage past the
first `A` with `m_A c_(A,A) = m_A`, then past the word): from the pin `a` at the first pins `a` the passage of the
pins through the opened word is their passage through the word, and it vanishes at other first pins. -/
theorem oldCarrier_pass_pin (w : List (Fin (Charged.dLetters period))) (a₁ : oneSlotPt S)
    (x : WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) (c a : oneSlotPt S)
    (z : WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) :
    pairPassage (oldCarrier S w) ((a₁, x), c) (a, (a, z)) =
      if a₁ = a then passageBlock (pairPassage (oldWordCarrier S w)) c a x z else 0 := by
  have hpS : pairPassage (oldCarrier S w) =
      successiveCarrierPassage (pairPassage (pinCarrier S)) (pairPassage (oldWordCarrier S w)) :=
    pairPassage_carrierTensor _ _
  rw [hpS, successiveCarrierPassage_apply]
  simp only [pinPassage_diag]
  rw [Finset.sum_eq_single a]
  · by_cases h : a₁ = a <;> simp [h, passageBlock]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

end Merge

/-! ### The reading of the code tensored with itself -/

/-- **The reading at the pair is left linear over the one-slot algebra** (Lemma 15.17 of (b): the realisation
`X^1 := F_B(U X)` of a lift carries the opened `A`-actions, and actual maps are bimodule maps): every actual map
reads as a matrix diagonal in the points of the pair. -/
def OnePairRead.PinLinear (R : OnePairRead S) : Prop :=
  ∀ {U V : R.𝒜} (g : U ⟶ V), R.act g → ∀ (a a' : oneSlotPt S) (u : R.idx U) (v : R.idx V), a' ≠ a →
    R.read g (a', v) (a, u) = 0

/-- A tensor product of actual maps is actual. -/
theorem OnePairRead.act_tensorHom (R : OnePairRead S) {U V U' V' : R.𝒜} {f : U ⟶ V} {g : U' ⟶ V'}
    (hf : R.act f) (hg : R.act g) : R.act (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact R.act_comp (R.act_whiskerRight hf _) (R.act_whiskerLeft _ hg)

namespace RealizedCode

variable {R : OnePairRead S} {O : OpenedCode S} (X : RealizedCode R O)

/-- The coordinates of the word of a realized code tensored with itself. -/
def pairCoords : R.idx (R.wire X.l ⊗ R.wire X.l) ≃
    WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word :=
  (R.tensorEquiv (R.wire X.l) (R.wire X.l)).trans
    ((wireWordCoords R X.l X.word).prodCongr (wireWordCoords R X.l X.word))

/-- **The reading at the pair of a map of the word of a realized code tensored with itself**, in the coordinates of
the word. -/
def read2 (g : R.wire X.l ⊗ R.wire X.l ⟶ R.wire X.l ⊗ R.wire X.l) :
    Matrix (oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word))
      (oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word)) ℂ :=
  (R.read g).submatrix (Prod.map id X.pairCoords.symm) (Prod.map id X.pairCoords.symm)

/-- The two-slot reading of a composite of acting maps is the product of the readings in the reverse
order. -/
theorem read2_comp {f g : R.wire X.l ⊗ R.wire X.l ⟶ R.wire X.l ⊗ R.wire X.l} (hf : R.act f) (hg : R.act g) :
    X.read2 (f ≫ g) = X.read2 g * X.read2 f := by
  unfold read2
  rw [R.read_comp hf hg, submatrix_mul_prodMap]

/-- **The range on the first factor, read at the pair** (the right tensor rule): the range of the code beside the
identity of the second word. -/
theorem read2_whiskerRight :
    X.read2 (X.range ▷ R.wire X.l) =
      Fine.rtensorMat (O.emb * O.embᴴ) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word) := by
  rw [X.range_read]
  unfold read2
  rw [R.read_whiskerRight X.range_act]
  ext ⟨c, x, y⟩ ⟨c', x', y'⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Fine.rtensorMat, Matrix.of_apply, pairCoords,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.apply_symm_apply, Matrix.one_apply,
    (wireWordCoords R X.l X.word).symm.injective.eq_iff]

/-- **The range on the second factor, read at the pair** (the left tensor rule): the range of the code moved past
the first word by the passage of the pins. -/
theorem read2_whiskerLeft :
    X.read2 (R.wire X.l ◁ X.range) =
      Fine.ltensorMat (pairPassage (oldWordCarrier S O.word)) (O.emb * O.embᴴ) := by
  rw [← pass_wireWordCoords R X.l X.word, X.range_read, ← ltensorMat_submatrix]
  unfold read2
  rw [R.read_whiskerLeft _ X.range_act, Matrix.submatrix_submatrix]
  congr 1 <;> (funext ⟨c, x, y⟩; simp only [pairCoords, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Function.comp_apply, Prod.map_apply, Equiv.prodCongr_apply, Equiv.apply_symm_apply, id_eq])

/-- **The cable of the code through its own word, read at the pair** (Lemma 15.17 of the base change): the
passage of the opened word through the letters of the word, the pins moved back across the word. -/
theorem read2_cab :
    X.read2 (R.cab X.pass (WireTree.ofList X.l)) =
      ((Fine.passInMat (pairPassage (oldWordCarrier S O.word))
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word))ᴴ *
        listCable O.letterPassA O.word).submatrix id
        (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word ×
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word) => ((p.1, p.2.1), p.2.2)) :=
  X.cab_read_passive (codePassive O X.l X.word) (listCable O.letterPassA O.word)
    (treeCable_word O.letterPassA _ (fun _ => rfl) X.l X.word)

include X in
/-- For a reading left linear over the one-slot algebra the range of the code is diagonal in the pins. -/
theorem range_pinDiag (hlin : R.PinLinear) : IsPinDiagonal (O.emb * O.embᴴ) := by
  intro a a' x y h
  rw [X.range_read]
  exact hlin X.range X.range_act a' a _ _ h

/-- For a reading left linear over the one-slot algebra an actual map of the word tensored with itself reads
diagonally in the pins. -/
theorem read2_pinDiag (hlin : R.PinLinear) {g : R.wire X.l ⊗ R.wire X.l ⟶ R.wire X.l ⊗ R.wire X.l} (hg : R.act g) :
    IsPinDiagonal (X.read2 g) :=
  fun a a' _ _ h => hlin g hg a' a _ _ h

end RealizedCode

/-! ### The range and the cable through the merged pins -/

namespace OpenedCode

variable (O : OpenedCode S)

/-- **The range of a code diagonal in the pins commutes with the blocks of the pins at its pin** (Lemma 15.17, old
naturality, with the pins passing a constant pin literally): `B(c, a) Π_a = Π_a B(c, a)`. -/
theorem range_block_comm (hP : IsPinDiagonal (O.emb * O.embᴴ)) (c a : oneSlotPt S)
    (x x' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word) :
    ∑ z, passageBlock (pairPassage (oldWordCarrier S O.word)) c a x z * (O.emb * O.embᴴ) (a, z) (a, x') =
      ∑ z, (O.emb * O.embᴴ) (a, x) (a, z) * passageBlock (pairPassage (oldWordCarrier S O.word)) c a z x' := by
  have h := pairPassage_natural O.oldE
  have e := congrFun (congrFun h ((a, x), c)) (a, (a, x'))
  have lhs : (pairPassage (oldCarrier S O.word) * ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
      (O.emb * O.embᴴ))) ((a, x), c) (a, (a, x')) =
      ∑ z, passageBlock (pairPassage (oldWordCarrier S O.word)) c a x z * (O.emb * O.embᴴ) (a, z) (a, x') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [oldCarrier_pass_pin, ite_eq_left rfl, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      · intro b _ hb
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [Matrix.kroneckerMap_apply, hP b a z x' hb, mul_zero, mul_zero]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · intro p _ hp
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp, zero_mul, mul_zero]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  have rhs : (((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) *
      pairPassage (oldCarrier S O.word)) ((a, x), c) (a, (a, x')) =
      ∑ z, (O.emb * O.embᴴ) (a, x) (a, z) * passageBlock (pairPassage (oldWordCarrier S O.word)) c a z x' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single c]
      · rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, oldCarrier_pass_pin, ite_eq_left rfl]
      · intro p _ hp
        rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp), mul_zero, zero_mul]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · intro b _ hb
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun p _ => ?_
      rw [Matrix.kroneckerMap_apply, hP a b x z (Ne.symm hb), zero_mul, zero_mul]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  exact lhs.symm.trans (e.trans rhs)

/-- **The merged pins carry the range on the first opened word** to the range on the first word, read at the pair. -/
theorem pinMerge_range_left (hP : IsPinDiagonal (O.emb * O.embᴴ)) :
    pinMerge S O.word * ((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ)) =
      Fine.rtensorMat (O.emb * O.embᴴ) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word) *
        pinMerge S O.word := by
  ext ⟨a, x, y⟩ ⟨⟨a₁, x₁⟩, a₂, y₂⟩
  rw [pinMerge_mul_apply, mul_pinMerge_apply]
  by_cases ha : a = a₁
  · subst ha
    by_cases hy : y = y₂
    · subst hy
      have e1 : ∀ (b : oneSlotPt S) (x₁' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word),
          ((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ)) ((a, x₁'), (b, y))
            ((a, x₁), (a₂, y)) = if b = a₂ then (O.emb * O.embᴴ) (a, x₁') (a, x₁) else 0 := by
        intro b x₁'
        by_cases h : b = a₂
        · subst h; simp [Matrix.kroneckerMap_apply]
        · simp [Matrix.kroneckerMap_apply, h]
      have e2 : ∀ x' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word,
          Fine.rtensorMat (O.emb * O.embᴴ) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word)
            (a, (x, y)) (a, (x', y)) = (O.emb * O.embᴴ) (a, x) (a, x') := by
        intro x'
        simp [Fine.rtensorMat]
      simp only [e1, e2, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      exact O.range_block_comm hP a₂ a x x₁
    · have e1 : ∀ (b : oneSlotPt S) (x₁' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word),
          ((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ)) ((a, x₁'), (b, y))
            ((a, x₁), (a₂, y₂)) = 0 := by
        intro b x₁'
        simp [Matrix.kroneckerMap_apply, hy]
      have e2 : ∀ x' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word,
          Fine.rtensorMat (O.emb * O.embᴴ) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word)
            (a, (x, y)) (a, (x', y₂)) = 0 := by
        intro x'
        simp [Fine.rtensorMat, hy]
      simp only [e1, e2, mul_zero, zero_mul, Finset.sum_const_zero]
  · have e1 : ∀ (b : oneSlotPt S) (x₁' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word),
        ((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ)) ((a, x₁'), (b, y))
          ((a₁, x₁), (a₂, y₂)) = 0 := by
      intro b x₁'
      rw [Matrix.kroneckerMap_apply, hP a a₁ x₁' x₁ ha, zero_mul]
    have e2 : ∀ x' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word,
        Fine.rtensorMat (O.emb * O.embᴴ) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word)
          (a, (x, y)) (a₁, (x', y₂)) = 0 := by
      intro x'
      simp only [Fine.rtensorMat, Matrix.of_apply, hP a a₁ x x' ha, zero_mul]
    simp only [e1, e2, mul_zero, zero_mul, Finset.sum_const_zero]

/-- **The merged pins carry the range on the second opened word** to the range on the second word moved past the
first word by the passage of the pins, read at the pair. -/
theorem pinMerge_range_right (hP : IsPinDiagonal (O.emb * O.embᴴ)) :
    pinMerge S O.word * ((1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ) ⊗ₖ (O.emb * O.embᴴ)) =
      Fine.ltensorMat (pairPassage (oldWordCarrier S O.word)) (O.emb * O.embᴴ) * pinMerge S O.word := by
  have hc := pairPassage_magic (oldWordCarrier S O.word)
  ext ⟨a, x, y⟩ ⟨⟨a₁, x₁⟩, a₂, y₂⟩
  rw [pinMerge_mul_apply, mul_pinMerge_apply]
  simp only [ltensorMat_apply_of_pinDiag hc hP]
  by_cases ha : a = a₁
  · subst ha
    have e1 : ∀ (b : oneSlotPt S) (x₁' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word),
        ((1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ) ⊗ₖ (O.emb * O.embᴴ)) ((a, x₁'), (b, y))
          ((a, x₁), (a₂, y₂)) = if x₁' = x₁ then (O.emb * O.embᴴ) (b, y) (a₂, y₂) else 0 := by
      intro b x₁'
      by_cases h : x₁' = x₁
      · subst h; simp [Matrix.kroneckerMap_apply]
      · simp [Matrix.kroneckerMap_apply, h]
    have hcol : ∀ τ : oneSlotPt S, (∑ x', passageBlock (pairPassage (oldWordCarrier S O.word)) τ a x x' *
        passageBlock (pairPassage (oldWordCarrier S O.word)) a₂ a x' x₁) =
        if τ = a₂ then passageBlock (pairPassage (oldWordCarrier S O.word)) τ a x x₁ else 0 := by
      intro τ
      have e := congrFun (congrFun (hc.columnProduct a τ a₂) x) x₁
      rw [Matrix.mul_apply] at e
      rw [e]
      by_cases h : τ = a₂ <;> simp [h]
    simp only [e1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ↓reduceIte]
    rw [Finset.sum_eq_single a₂ (fun b _ hb => by rw [hP b a₂ y y₂ hb, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hcol, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · have e1 : ∀ (b : oneSlotPt S) (x₁' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word),
        ((1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ) ⊗ₖ (O.emb * O.embᴴ)) ((a, x₁'), (b, y))
          ((a₁, x₁), (a₂, y₂)) = 0 := by
      intro b x₁'
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (fun e => ha (Prod.mk.inj e).1), zero_mul]
    simp only [e1, mul_zero, Finset.sum_const_zero, ha, ↓reduceIte, zero_mul]

/-- The passage of the opened word of a code through an opened word, the inverse passage of the pins through the
opened word of the code at the pins and the half-passages at the letters. -/
theorem openedCable_eq_successive (w : List (Fin (Charged.dLetters period))) :
    O.openedCable w = successiveCarrierPassage (pairPassage (oldCarrier S O.word))ᴴ (listCable O.letterPassA w) := by
  unfold OpenedCode.openedCable
  rw [oldCables_adjoint]

end OpenedCode

namespace RealizedCode

variable {R : OnePairRead S} {O : OpenedCode S} (X : RealizedCode R O)

/-- **(a) The merged pins carry the range on both opened words to the reading of the range tensored with itself**
(Lemma 15.17 of (b): the old balancing projection is carried to the balancing over `K`, and the maps of the
realisation are bimodule maps). -/
theorem pinMerge_range (hlin : R.PinLinear) :
    pinMerge S O.word * ((O.emb * O.embᴴ) ⊗ₖ (O.emb * O.embᴴ)) =
      X.read2 (X.range ⊗ₘ X.range) * pinMerge S O.word := by
  have hP := X.range_pinDiag hlin
  have hsplit : (O.emb * O.embᴴ) ⊗ₖ (O.emb * O.embᴴ) =
      ((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ)) *
        ((1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ) ⊗ₖ (O.emb * O.embᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [tensorHom_def', X.read2_comp (R.act_whiskerLeft _ X.range_act) (R.act_whiskerRight X.range_act _),
    X.read2_whiskerLeft, X.read2_whiskerRight, hsplit, ← Matrix.mul_assoc, O.pinMerge_range_left hP,
    Matrix.mul_assoc, O.pinMerge_range_right hP, Matrix.mul_assoc]

/-- **The merged pins carry the passage of the opened word of the code through its own opened word to the reading
of the cable of the code through its word** (the proof of Lemma 15.17: with an original word `T` one gets
`U_A(X (x)_A F_A(T)) = X_ (x) T`, the old passage of the pins through the first word with `m_A c_(A,A) = m_A`). -/
theorem pinMerge_openedCable (hlin : R.PinLinear) :
    pinMerge S O.word * O.openedCable O.word =
      X.read2 (R.cab X.pass (WireTree.ofList X.l)) * pinMerge S O.word := by
  have hc := pairPassage_magic (oldWordCarrier S O.word)
  have hB := magic_block_star hc
  have hd := X.read2_pinDiag hlin (R.cab_act X.pass_act (WireTree.ofList X.l))
  ext ⟨a, y, x⟩ ⟨⟨a₁, x₁⟩, a₂, y₂⟩
  have hK : ∀ (h₁ : oneSlotPt S) (h₂ : WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word),
      (∑ b₂, ∑ y', passageBlock (pairPassage (oldWordCarrier S O.word)) b₂ a y y' *
        listCable O.letterPassA O.word (y', (b₂, x)) ((h₁, h₂), y₂)) =
      X.read2 (R.cab X.pass (WireTree.ofList X.l)) (a, (y, x)) (h₁, (h₂, y₂)) := by
    intro h₁ h₂
    rw [← passInMat_adj_mul_apply hc (listCable O.letterPassA O.word) a y x ((h₁, h₂), y₂), X.read2_cab]
    rfl
  rw [pinMerge_mul_apply, mul_pinMerge_apply, O.openedCable_eq_successive]
  simp only [successiveCarrierPassage_apply, Matrix.conjTranspose_apply]
  have e1 : (∑ b₂, ∑ y', passageBlock (pairPassage (oldWordCarrier S O.word)) b₂ a y y' *
      ∑ h, star (pairPassage (oldCarrier S O.word) ((a₁, x₁), a₂) (a, h)) *
        listCable O.letterPassA O.word (y', (b₂, x)) (h, y₂)) =
      ∑ h, star (pairPassage (oldCarrier S O.word) ((a₁, x₁), a₂) (a, h)) *
        ∑ b₂, ∑ y', passageBlock (pairPassage (oldWordCarrier S O.word)) b₂ a y y' *
          listCable O.letterPassA O.word (y', (b₂, x)) (h, y₂) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun y' _ => by ring
  rw [e1, Fintype.sum_prod_type (α₁ := oneSlotPt S)
    (α₂ := WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word)]
  simp only [hK]
  rw [Finset.sum_eq_single a]
  · simp only [oldCarrier_pass_pin]
    by_cases h : a₁ = a
    · subst h
      simp only [↓reduceIte, hB]
      exact Finset.sum_congr rfl fun h₂ _ => mul_comm _ _
    · simp only [h, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero fun x' _ => by rw [hd a a₁ _ _ (Ne.symm h), zero_mul]).symm
  · intro b _ hb
    exact Finset.sum_eq_zero fun h₂ _ => by rw [hd a b _ _ (Ne.symm hb), mul_zero]
  · intro hh; exact absurd (Finset.mem_univ _) hh

end RealizedCode

/-! ### The product after the self-crossing -/

namespace RealizedMul

variable {R : OnePairRead S} {O : OpenedCode S} {X : RealizedCode R O} (M : RealizedMul X)

/-- **The passage of the code through its own word fixes the product on the range, read at the pair** (Lemma 15.17:
the code symmetry, for which the product after the crossing is the product, `(Π ⊗ Π) ≫ cab ≫ μ = (Π ⊗ Π) ≫ μ`
for the realized product `μ`, read in the coordinates of the word). -/
theorem read_liftComm :
    (R.read M.mul).submatrix (Prod.map id (wireWordCoords R X.l X.word).symm) (Prod.map id X.pairCoords.symm) *
        X.read2 (R.cab X.pass (WireTree.ofList X.l)) * X.read2 (X.range ⊗ₘ X.range) =
      (R.read M.mul).submatrix (Prod.map id (wireWordCoords R X.l X.word).symm) (Prod.map id X.pairCoords.symm) *
        X.read2 (X.range ⊗ₘ X.range) := by
  have hPP : R.act (X.range ⊗ₘ X.range) := R.act_tensorHom X.range_act X.range_act
  have hcab : R.act (R.cab X.pass (WireTree.ofList X.l)) := R.cab_act X.pass_act _
  have h := congrArg R.read M.liftComm
  rw [R.read_comp hPP (R.act_comp hcab M.mul_act), R.read_comp hcab M.mul_act, R.read_comp hPP M.mul_act] at h
  unfold RealizedCode.read2
  rw [submatrix_mul_prodMap, submatrix_mul_prodMap, submatrix_mul_prodMap, h]

include M in
/-- **The product at the opened word after the opened self-passage on the range** (Lemma 15.17: the product
after the crossing is the product, read through the base change and the merged pins): `mulW C (Π ⊗ Π) = mulW (Π ⊗ Π)`
for the passage `C` of the opened word through itself and the range `Π`. -/
theorem mulW_openedCable (hlin : R.PinLinear) :
    O.mulW * O.openedCable O.word * ((O.emb * O.embᴴ) ⊗ₖ (O.emb * O.embᴴ)) =
      O.mulW * ((O.emb * O.embᴴ) ⊗ₖ (O.emb * O.embᴴ)) := by
  have hmul : O.mulW = (R.read M.mul).submatrix (Prod.map id (wireWordCoords R X.l X.word).symm)
      (Prod.map id X.pairCoords.symm) * pinMerge S O.word := by
    rw [M.mul_read]
    exact Matrix.mul_assoc _ _ _
  have ha := X.pinMerge_range hlin
  have hb := X.pinMerge_openedCable hlin
  have h6 := M.read_liftComm
  rw [hmul]
  calc (R.read M.mul).submatrix (Prod.map id (wireWordCoords R X.l X.word).symm)
          (Prod.map id X.pairCoords.symm) * pinMerge S O.word * O.openedCable O.word *
        ((O.emb * O.embᴴ) ⊗ₖ (O.emb * O.embᴴ))
      = (R.read M.mul).submatrix (Prod.map id (wireWordCoords R X.l X.word).symm)
          (Prod.map id X.pairCoords.symm) * X.read2 (R.cab X.pass (WireTree.ofList X.l)) *
        (pinMerge S O.word * ((O.emb * O.embᴴ) ⊗ₖ (O.emb * O.embᴴ))) := by
        rw [Matrix.mul_assoc _ (pinMerge S O.word), hb]; simp only [Matrix.mul_assoc]
    _ = (R.read M.mul).submatrix (Prod.map id (wireWordCoords R X.l X.word).symm)
          (Prod.map id X.pairCoords.symm) * X.read2 (R.cab X.pass (WireTree.ofList X.l)) *
        X.read2 (X.range ⊗ₘ X.range) * pinMerge S O.word := by
        rw [ha]; simp only [Matrix.mul_assoc]
    _ = (R.read M.mul).submatrix (Prod.map id (wireWordCoords R X.l X.word).symm)
          (Prod.map id X.pairCoords.symm) * X.read2 (X.range ⊗ₘ X.range) * pinMerge S O.word := by
        rw [h6]
    _ = (R.read M.mul).submatrix (Prod.map id (wireWordCoords R X.l X.word).symm)
          (Prod.map id X.pairCoords.symm) * pinMerge S O.word * ((O.emb * O.embᴴ) ⊗ₖ (O.emb * O.embᴴ)) := by
        rw [Matrix.mul_assoc _ (pinMerge S O.word), ha, Matrix.mul_assoc]

include M in
/-- **The product after the self-crossing is the product** (Lemma 15.17), when the passage of the code through its word
keeps the range of the code on the carrier (Lemma 15.17: the cable preserves the code projection, product and unit). -/
theorem mul_newCross (hlin : R.PinLinear)
    (hnat : ∀ b b' : O.code.H, passageBlock (O.cable O.word) b b' * (O.emb * O.embᴴ) =
      (O.emb * O.embᴴ) * passageBlock (O.cable O.word) b b') :
    O.code.m * newCross O O = O.code.m := by
  have hkeepX := (matrixCarrierNaturality_iff_block (O.cable O.word) (O.cable O.word) (O.emb * O.embᴴ)).mpr hnat
  have hX : O.cable O.word = ((1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ) ⊗ₖ O.emb)ᴴ *
      O.openedCable O.word * (O.emb ⊗ₖ (1 : Matrix (openedIdx S O.word) (openedIdx S O.word) ℂ)) :=
    O.cable_eq_compress O.word O.kept
  have hN : newCross O O = (O.embᴴ ⊗ₖ (1 : Matrix O.code.H O.code.H ℂ)) * O.cable O.word *
      ((1 : Matrix O.code.H O.code.H ℂ) ⊗ₖ O.emb) := restrictProbePassage_eq_kron _ _
  rw [← O.mulEq, hN]
  exact compressed_mul_cross O.emb O.E_emb O.mulW (O.openedCable O.word) (O.cable O.word) hX
    (O.openedCable_keep O.word) hkeepX (M.mulW_openedCable hlin)

include M in
/-- **The self-crossing of a new code of the cell fixes its coproduct** (Lemma 15.17: the bundle of a lifted maximal
code is braided commutative): for a reading left linear over the one-slot algebra and a passage of the code through
its word keeping its range on the carrier, `c_(X,X) m^* = m^*`. -/
theorem comm (hlin : R.PinLinear)
    (hnat : ∀ b b' : O.code.H, passageBlock (O.cable O.word) b b' * (O.emb * O.embᴴ) =
      (O.emb * O.embᴴ) * passageBlock (O.cable O.word) b b') :
    newCross O O * (O.code.m)ᴴ = (O.code.m)ᴴ := by
  have hkeepX := (matrixCarrierNaturality_iff_block (O.cable O.word) (O.cable O.word) (O.emb * O.embᴴ)).mpr hnat
  have hlaws := (O.cable_laws O.word).restrictCarrier O.emb O.embIso hkeepX
  exact coiso_fix_adjoint (newCross O O) O.code.m hlaws.coiso (M.mul_newCross hlin hnat)

end RealizedMul

end SymPlGH.Evaluation.Odd.Record
