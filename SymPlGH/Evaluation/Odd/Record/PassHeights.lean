module

public import SymPlGH.Evaluation.Odd.Record.HeightTables
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassage
public import SymPlGH.Evaluation.Odd.Record.PassSplit
public import SymPlGH.Evaluation.Odd.Record.NodeRank
public import SymPlGH.Statement.FieldInverseSemantics

/-!
# The heights of the passages across a word and of the actions on a longer word

Lemma 15.24 (in a diagram of `m` bounded tensors with at most `m` bounded indices, up to a fixed factor,
multiplying any entry by `a^m` makes it integral with all conjugates at most `C^{m+1}`; each saved matrix
element of a test, a comparison, a restricted passage, an action, an inclusion, a generator product or a
projected input is an ambient contraction between columns of this kind, using polynomially many bounded maps
and projectors).

* A product with a column-sparse factor costs the number of nonzero entries of a column instead of the inner dimension
  (`MatBound.mul_colSparse`), and a map tensored with an identity is column-sparse (`colSparse_atUnit_otensor_oid`).
* The restricted passage of a letter across a word splits at the first letter (`passN_append_receiver`): the passage
  across the first letter tensored with the identity of the rest, then the identity of the first letter tensored with
  the passage across the rest. Each factor costs a fixed factor, so the passage across `U` has a coordinate bound
  geometric in `|U|` (`exists_passN_geom`); so do the passage coefficients (`exists_passCoeff_geom`), which are
  therefore keys of level `|U| + 1` (`exists_passCoeff_keyBounded`).
* The passages of the regular module through a word are geometric in its length (`exists_wordC_bound`,
  `exists_wordCinv_bound`), and so are the transported right actions of the basis vectors
  (`exists_passRightAct_bound`).
* The entries of the action of `y ⊗ g` on `A b` are read from the split `sAct_sTen_chainOn` on the test columns
  `e_{(r, i)} ⋆ (1 ⊗ e_j)` (`sAct_sTen_apply`). Hence the action of `y ⊗ g` has the bound of the action of `y`, times
  `c^{|A| + 1}` in the denominator and `c^{2(|A| + 1)}` in the numerator (`exists_sAct_sTen_bound`); the numerator
  carries the larger power because the entries are sums over the coordinates of `F(A)`, so their size grows by the
  dimension of `F(A)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum
open scoped BigOperators Kronecker

namespace Height

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A bound for finitely many natural numbers.** -/
theorem exists_bound_of_fintype {ι : Type} [Fintype ι] (f : ι → ℕ) : ∃ M : ℕ, ∀ i, f i ≤ M :=
  ⟨Finset.univ.sup f, fun i => Finset.le_sup (Finset.mem_univ i)⟩

/-- **A finite family of matrices of varying shapes has one coordinate bound.** -/
theorem exists_matBound_sigma {ι : Type} [Fintype ι] {m n : ι → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (M : (i : ι) → Matrix (m i) (n i) L.K) : ∃ D B : ℕ, 0 < D ∧ ∀ i, MatBound (recPres L) D B (M i) := by
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (Σ i, m i × n i) => M x.1 x.2.1 x.2.2
  exact ⟨D, B, hD, fun i => ⟨hD, fun p q => h ⟨i, p, q⟩⟩⟩

/-! ## Column-sparse products -/

/-- **Column sparsity**: every column vanishes outside a set of at most `s` rows. -/
def ColSparse {k n α : Type} [Zero α] (s : ℕ) (N : Matrix k n α) : Prop :=
  ∀ j, ∃ S : Finset k, S.card ≤ s ∧ ∀ l ∉ S, N l j = 0

/-- Column sparsity is monotone in the bound. -/
theorem ColSparse.mono {k n α : Type} [Zero α] {s s' : ℕ} {N : Matrix k n α} (h : ColSparse s N) (hs : s ≤ s') :
    ColSparse s' N := fun j => by
  obtain ⟨S, hS, h0⟩ := h j
  exact ⟨S, hS.trans hs, h0⟩

/-- Column sparsity is preserved by reindexing. -/
theorem ColSparse.submatrix {k k' n n' α : Type} [Zero α] {s : ℕ} {N : Matrix k n α} (h : ColSparse s N)
    (e₁ : k' ≃ k) (e₂ : n' → n) : ColSparse s (N.submatrix e₁ e₂) := fun j => by
  obtain ⟨S, hS, h0⟩ := h (e₂ j)
  refine ⟨S.map e₁.symm.toEmbedding, by rwa [Finset.card_map], fun l hl => h0 (e₁ l) fun hm => hl ?_⟩
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  exact hm

/-- **A product with a column-sparse factor**: the inner dimension is replaced by the number of nonzero entries of a
column. -/
theorem MatBound.mul_colSparse {m k n : Type} [Fintype k] {D₁ B₁ D₂ B₂ s : ℕ} {M : Matrix m k L.K}
    {N : Matrix k n L.K} (h₁ : MatBound (recPres L) D₁ B₁ M) (h₂ : MatBound (recPres L) D₂ B₂ N)
    (hs : ColSparse s N) :
    MatBound (recPres L) (D₁ * D₂ * sDen (recPres L))
      (s * ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L))) (M * N) := by
  have hpos : 0 < D₁ * D₂ * sDen (recPres L) := Nat.mul_pos (Nat.mul_pos h₁.1 h₂.1) (sDen_pos _)
  refine ⟨hpos, fun i j => ?_⟩
  obtain ⟨S, hS, h0⟩ := hs j
  have hsum : ∑ l, M i l * N l j = ∑ l ∈ S, M i l * N l j :=
    (Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by rw [h0 l hl, mul_zero]).symm
  rw [Matrix.mul_apply, hsum]
  exact (Presentation.CoordinateBound.finset_sum (recPres L) S _ _ _ hpos fun l _ =>
    (h₁.2 i l).mul (recPres L) (h₂.2 l j)).mono_numerator (recPres L) (Nat.mul_le_mul_right _ hS)

/-! ## Maps tensored with identities -/

/-- **A map tensored with an identity keeps the bound of the map.** -/
theorem matBound_otensor_oid {laws : R.Laws} {u v : List (Fin R.letters)} (A : R.OMap u v) (x : List (Fin R.letters))
    {D B : ℕ} (h : MatBound (recPres L) D B (atUnit (R.regAlgebra laws) A)) :
    MatBound (recPres L) D B (atUnit (R.regAlgebra laws) (otensor laws A (oid laws x))) := by
  refine ⟨h.1, fun p q => ?_⟩
  rw [atUnit_otensor_oid]
  split_ifs
  · rw [mul_one]
    exact h.2 _ _
  · rw [mul_zero]
    exact (recPres L).coordinateBound_zero D B h.1

/-- **A map tensored with an identity is column-sparse**: a column meets only the rows with the same coordinates of
the identity factor. -/
theorem colSparse_atUnit_otensor_oid {laws : R.Laws} {u v : List (Fin R.letters)} (A : R.OMap u v)
    (x : List (Fin R.letters)) :
    ColSparse (Fintype.card (R.Reg × WordIdx R.letterDim v))
      (atUnit (R.regAlgebra laws) (otensor laws A (oid laws x))) := fun q => by
  classical
  refine ⟨Finset.univ.image fun k : R.Reg × WordIdx R.letterDim v =>
      ((k.1, (appendEquiv R.letterDim v x).symm (k.2, (appendEquiv R.letterDim u x q.2).2)) :
        R.Reg × WordIdx R.letterDim (v ++ x)),
    Finset.card_image_le.trans_eq Finset.card_univ, fun p hp => ?_⟩
  rw [atUnit_otensor_oid]
  split_ifs with h
  · refine absurd (Finset.mem_image.mpr ⟨(p.1, (appendEquiv R.letterDim v x p.2).1), Finset.mem_univ _, ?_⟩) hp
    simp [← h]
  · exact mul_zero _

/-- **The bound of a second branch carried past a word** (the entries of `tensorConj`): sums over the coordinates of
the word and two registers of products of the three factors. -/
theorem matBound_tensorConj {Λ Y V V' Y' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype Y'] [DecidableEq Y']
    (A : RegAlgebra Λ L.K) (PY : RefPassage Λ Y L.K) (Z : Matrix (Λ × V) ((Λ × Λ) × Y) L.K)
    (X : Matrix (Λ × V') ((Λ × Λ) × Y') L.K) {D₁ B₁ D₂ B₂ D₃ B₃ : ℕ}
    (h₁ : MatBound (recPres L) D₁ B₁ (atUnit A Z * PY.cinv)) (h₂ : MatBound (recPres L) D₂ B₂ (atUnit A X))
    (h₃ : MatBound (recPres L) D₃ B₃ PY.c) :
    MatBound (recPres L) (D₁ * D₂ * sDen (recPres L) * D₃ * sDen (recPres L))
      (Fintype.card Y * (Fintype.card Λ * (Fintype.card Λ * ((recPres L).dimension * (recPres L).dimension *
        ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L)) * B₃ * sNum (recPres L)))))
      (tensorConj A PY Z X) := by
  have hpos : 0 < D₁ * D₂ * sDen (recPres L) * D₃ * sDen (recPres L) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h₁.1 h₂.1) (sDen_pos _)) h₃.1) (sDen_pos _)
  refine ⟨hpos, fun p q => ?_⟩
  simp only [tensorConj, Matrix.of_apply]
  have hterm : ∀ y₁ s s₂, (recPres L).CoordinateBound (D₁ * D₂ * sDen (recPres L) * D₃ * sDen (recPres L))
      ((recPres L).dimension * (recPres L).dimension *
        ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L)) * B₃ * sNum (recPres L))
      ((atUnit A Z * PY.cinv) (p.1, p.2.1) (y₁, s₂) * atUnit A X (s₂, p.2.2) (s, q.2.2) * PY.c (y₁, s) (q.1, q.2.1)) :=
    fun y₁ s s₂ => ((h₁.2 _ _).mul (recPres L) (h₂.2 _ _)).mul (recPres L) (h₃.2 _ _)
  have h3 : ∀ y₁ s, (recPres L).CoordinateBound (D₁ * D₂ * sDen (recPres L) * D₃ * sDen (recPres L))
      (Fintype.card Λ * ((recPres L).dimension * (recPres L).dimension *
        ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L)) * B₃ * sNum (recPres L)))
      (∑ s₂, (atUnit A Z * PY.cinv) (p.1, p.2.1) (y₁, s₂) * atUnit A X (s₂, p.2.2) (s, q.2.2) *
        PY.c (y₁, s) (q.1, q.2.1)) := fun y₁ s => by
    simpa only [Finset.card_univ] using Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ _ _ _ hpos
      fun s₂ _ => hterm y₁ s s₂
  have h2 : ∀ y₁, (recPres L).CoordinateBound (D₁ * D₂ * sDen (recPres L) * D₃ * sDen (recPres L))
      (Fintype.card Λ * (Fintype.card Λ * ((recPres L).dimension * (recPres L).dimension *
        ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L)) * B₃ * sNum (recPres L))))
      (∑ s, ∑ s₂, (atUnit A Z * PY.cinv) (p.1, p.2.1) (y₁, s₂) * atUnit A X (s₂, p.2.2) (s, q.2.2) *
        PY.c (y₁, s) (q.1, q.2.1)) := fun y₁ => by
    simpa only [Finset.card_univ] using Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ _ _ _ hpos
      fun s _ => h3 y₁ s
  simpa only [Finset.card_univ] using Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ _ _ _ hpos
    fun y₁ _ => h2 y₁

/-- **The identity of a word tensored with a map**: the bound of the map times the passage matrices of the word. -/
theorem matBound_oid_otensor {laws : R.Laws} (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (M : R.OMap u' v') {D B Dc Bc Dci Bci : ℕ} (h : MatBound (recPres L) D B (atUnit (R.regAlgebra laws) M))
    (hc : MatBound (recPres L) Dc Bc (wordPassage (R.refPassage laws) w).c)
    (hci : MatBound (recPres L) Dci Bci (wordPassage (R.refPassage laws) w).cinv) :
    MatBound (recPres L) (Dci * D * sDen (recPres L) * Dc * sDen (recPres L))
      (Fintype.card (WordIdx R.letterDim w) * (Fintype.card R.Reg * (Fintype.card R.Reg *
        ((recPres L).dimension * (recPres L).dimension *
          ((recPres L).dimension * (recPres L).dimension * Bci * B * sNum (recPres L)) * Bc * sNum (recPres L)))))
      (atUnit (R.regAlgebra laws) (otensor laws (oid laws w) M)) := by
  rw [atUnit_otensor]
  refine MatBound.submatrix (matBound_tensorConj _ _ _ _ ?_ h hc) _ _
  rw [atUnit_oid_one, Matrix.one_mul]
  exact hci

/-- The bound transported along an opened map cast between equal words. -/
theorem matBound_atUnit_heq {laws : R.Laws} {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {f : R.OMap u v} {f' : R.OMap u' v'} (h : HEq f f') {D B : ℕ}
    (hb : MatBound (recPres L) D B (atUnit (R.regAlgebra laws) f')) :
    MatBound (recPres L) D B (atUnit (R.regAlgebra laws) f) := by
  rw [atUnit_heq hu hv h]
  exact hb.submatrix _ _

/-- The bound of an opened map cast between equal words. -/
theorem matBound_ocast {laws : R.Laws} {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (f : R.OMap u v) {D B : ℕ} (hb : MatBound (recPres L) D B (atUnit (R.regAlgebra laws) f)) :
    MatBound (recPres L) D B (atUnit (R.regAlgebra laws) (ocast R hu hv f)) :=
  matBound_atUnit_heq hu.symm hv.symm (heq_ocast hu hv f) hb

/-- Column sparsity transported along an opened map cast between equal words. -/
theorem colSparse_atUnit_heq {laws : R.Laws} {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {f : R.OMap u v} {f' : R.OMap u' v'} (h : HEq f f') {s : ℕ}
    (hs : ColSparse s (atUnit (R.regAlgebra laws) f')) : ColSparse s (atUnit (R.regAlgebra laws) f) := by
  rw [atUnit_heq hu hv h]
  exact hs.submatrix _ _

/-- Column sparsity of an opened map cast between equal words. -/
theorem colSparse_ocast {laws : R.Laws} {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (f : R.OMap u v) {s : ℕ} (hs : ColSparse s (atUnit (R.regAlgebra laws) f)) :
    ColSparse s (atUnit (R.regAlgebra laws) (ocast R hu hv f)) :=
  colSparse_atUnit_heq hu.symm hv.symm (heq_ocast hu hv f) hs

/-- The identity of a word tensored with a bounded matrix keeps its bound. -/
theorem matBound_one_kron {Y Λ : Type} [DecidableEq Y] {D B : ℕ} {M : Matrix Λ Λ L.K}
    (h : MatBound (recPres L) D B M) : MatBound (recPres L) D B ((1 : Matrix Y Y L.K) ⊗ₖ M) := by
  refine ⟨h.1, fun p q => ?_⟩
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs
  · rw [one_mul]
    exact h.2 _ _
  · rw [zero_mul]
    exact (recPres L).coordinateBound_zero D B h.1

/-! ## Geometric bounds -/

/-- **A geometric coordinate bound is a key bound** at the level one above the exponent. -/
theorem keyBounded_of_geom {E F γ δ n : ℕ} (hE : 0 < E) (hγ : 0 < γ) {m k : Type} {X : Matrix m k L.K}
    (h : MatBound (recPres L) (E * γ ^ n) (F * δ ^ n) X) :
    KeyBounded (E * γ) ((F + 1) * (δ + 1) * E * γ * sDen (recPres L)) 1 (n + 1) X := by
  have hf : 0 < E ^ n * γ * sDen (recPres L) ^ n :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hE) hγ) (Nat.pow_pos (sDen_pos _))
  unfold KeyBounded keyDen keyNum
  rw [Nat.add_sub_cancel]
  refine (h.scale _ hf).of_eq_le (by ring) ?_
  have h1 : F ≤ (F + 1) ^ (n + 1) := (Nat.le_succ F).trans (Nat.le_self_pow (Nat.succ_ne_zero n) _)
  have h2 : δ ^ n ≤ (δ + 1) ^ (n + 1) :=
    (Nat.pow_le_pow_left (Nat.le_succ δ) n).trans (Nat.pow_le_pow_right (Nat.succ_pos δ) (Nat.le_succ n))
  have h3 : E ^ n ≤ E ^ (n + 1) := Nat.pow_le_pow_right hE (Nat.le_succ n)
  have h4 : γ ≤ γ ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) _
  have h5 : sDen (recPres L) ^ n ≤ sDen (recPres L) ^ (n + 1) := Nat.pow_le_pow_right (sDen_pos _) (Nat.le_succ n)
  have h6 : 0 < 1 * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) :=
    Nat.mul_pos (Nat.mul_pos Nat.one_pos (Nat.mul_pos (recPres L).dimension_pos (recPres L).dimension_pos))
      (commonNumeratorBound_pos _)
  calc F * δ ^ n * (E ^ n * γ * sDen (recPres L) ^ n)
      ≤ (F + 1) ^ (n + 1) * (δ + 1) ^ (n + 1) * (E ^ (n + 1) * γ ^ (n + 1) * sDen (recPres L) ^ (n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5)
    _ = ((F + 1) * (δ + 1) * E * γ * sDen (recPres L)) ^ (n + 1) := by simp only [mul_pow]; ring
    _ ≤ ((F + 1) * (δ + 1) * E * γ * sDen (recPres L)) ^ (n + 1) *
          (1 * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L)) ^ n :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos h6)

/-- **A bound geometric in `n` over a given bound `(D, B)`**: with `c = E γ (F + 1)(δ + 1)`, the bound
`(D E γⁿ, B F δⁿ)` gives `(D c^{n+1}, B c^{2(n+1)})`. -/
theorem matBound_pow_of_geom {D B E F γ δ n : ℕ} (hE : 0 < E) (hγ : 0 < γ) {m k : Type} {X : Matrix m k L.K}
    (h : MatBound (recPres L) (D * (E * γ ^ n)) (B * (F * δ ^ n)) X) :
    MatBound (recPres L) (D * (E * γ * (F + 1) * (δ + 1)) ^ (n + 1))
      (B * (E * γ * (F + 1) * (δ + 1)) ^ (2 * (n + 1))) X := by
  have hf : 0 < E ^ n * γ * ((F + 1) * (δ + 1)) ^ (n + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hE) hγ) (Nat.pow_pos (Nat.mul_pos (Nat.succ_pos F) (Nat.succ_pos δ)))
  refine (h.scale _ hf).of_eq_le (by simp only [mul_pow]; ring) ?_
  have h1 : F * δ ^ n ≤ ((F + 1) * (δ + 1)) ^ (n + 1) := by
    rw [mul_pow]
    exact Nat.mul_le_mul ((Nat.le_succ F).trans (Nat.le_self_pow (Nat.succ_ne_zero n) _))
      ((Nat.pow_le_pow_left (Nat.le_succ δ) n).trans (Nat.pow_le_pow_right (Nat.succ_pos δ) (Nat.le_succ n)))
  have h2 : E ^ n * γ ≤ (E * γ) ^ (n + 1) := by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hE (Nat.le_succ n)) (Nat.le_self_pow (Nat.succ_ne_zero n) _)
  calc B * (F * δ ^ n) * (E ^ n * γ * ((F + 1) * (δ + 1)) ^ (n + 1))
      = B * (F * δ ^ n * (E ^ n * γ * ((F + 1) * (δ + 1)) ^ (n + 1))) := by ring
    _ ≤ B * (((F + 1) * (δ + 1)) ^ (n + 1) * ((E * γ) ^ (n + 1) * ((F + 1) * (δ + 1)) ^ (n + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2))
    _ = B * ((E * γ) ^ (n + 1) * ((F + 1) * (δ + 1)) ^ (2 * (n + 1))) := by simp only [mul_pow]; ring
    _ ≤ B * ((E * γ) ^ (2 * (n + 1)) * ((F + 1) * (δ + 1)) ^ (2 * (n + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.mul_pos hE hγ) (by omega)))
    _ = B * (E * γ * (F + 1) * (δ + 1)) ^ (2 * (n + 1)) := by simp only [mul_pow]; ring

/-! ## The passages of the regular module through a word -/

/-- **The passage of the regular module through a word has a coordinate bound geometric in its length.** -/
theorem exists_wordC_bound (laws : R.Laws) : ∃ D₀ B₀ γ δ : ℕ, 0 < D₀ ∧ 0 < γ ∧ ∀ w : List (Fin R.letters),
    MatBound (recPres L) (D₀ * γ ^ w.length) (B₀ * δ ^ w.length) (wordPassage (R.refPassage laws) w).c := by
  obtain ⟨Da, Ba, hDa, ha⟩ := exists_matBound_sigma (L := L) fun a : Fin R.letters => (R.refPassage laws a).c
  obtain ⟨D₀, B₀, hD₀, h₀⟩ := exists_matBound_sigma (L := L)
    fun _ : Unit => wordC (fun a => (R.refPassage laws a).c) ([] : List (Fin R.letters))
  refine ⟨D₀, B₀, Da * sDen (recPres L),
    Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Ba * sNum (recPres L)), hD₀,
    Nat.mul_pos hDa (sDen_pos _), fun w => ?_⟩
  rw [wordPassage_c]
  induction w with
  | nil => simpa only [List.length_nil, pow_zero, mul_one] using h₀ ()
  | cons a w ih =>
    have hpos : 0 < Da * (D₀ * (Da * sDen (recPres L)) ^ w.length) * sDen (recPres L) :=
      Nat.mul_pos (Nat.mul_pos hDa ih.1) (sDen_pos _)
    have hstep : MatBound (recPres L) (Da * (D₀ * (Da * sDen (recPres L)) ^ w.length) * sDen (recPres L))
        (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Ba *
          (B₀ * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Ba * sNum (recPres L))) ^
            w.length) * sNum (recPres L)))
        (wordC (fun a => (R.refPassage laws a).c) (a :: w)) := by
      refine ⟨hpos, fun p q => ?_⟩
      have hs := Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ _ _ _ hpos
        fun t _ => ((ha a).2 (p.1.1, t) (q.1, q.2.1)).mul (recPres L) (ih.2 (p.1.2, p.2) (t, q.2.2))
      rw [Finset.card_univ] at hs
      exact hs
    exact hstep.of_eq_le (by rw [List.length_cons]; ring) (le_of_eq (by rw [List.length_cons]; ring))

/-- **The inverse passage of the regular module through a word has a coordinate bound geometric in its length.** -/
theorem exists_wordCinv_bound (laws : R.Laws) : ∃ D₀ B₀ γ δ : ℕ, 0 < D₀ ∧ 0 < γ ∧ ∀ w : List (Fin R.letters),
    MatBound (recPres L) (D₀ * γ ^ w.length) (B₀ * δ ^ w.length) (wordPassage (R.refPassage laws) w).cinv := by
  obtain ⟨Da, Ba, hDa, ha⟩ := exists_matBound_sigma (L := L) fun a : Fin R.letters => (R.refPassage laws a).cinv
  obtain ⟨D₀, B₀, hD₀, h₀⟩ := exists_matBound_sigma (L := L)
    fun _ : Unit => wordCinv (fun a => (R.refPassage laws a).cinv) ([] : List (Fin R.letters))
  refine ⟨D₀, B₀, Da * sDen (recPres L),
    Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Ba * sNum (recPres L)), hD₀,
    Nat.mul_pos hDa (sDen_pos _), fun w => ?_⟩
  rw [wordPassage_cinv]
  induction w with
  | nil => simpa only [List.length_nil, pow_zero, mul_one] using h₀ ()
  | cons a w ih =>
    have hpos : 0 < Da * (D₀ * (Da * sDen (recPres L)) ^ w.length) * sDen (recPres L) :=
      Nat.mul_pos (Nat.mul_pos hDa ih.1) (sDen_pos _)
    have hstep : MatBound (recPres L) (Da * (D₀ * (Da * sDen (recPres L)) ^ w.length) * sDen (recPres L))
        (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Ba *
          (B₀ * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Ba * sNum (recPres L))) ^
            w.length) * sNum (recPres L)))
        (wordCinv (fun a => (R.refPassage laws a).cinv) (a :: w)) := by
      refine ⟨hpos, fun p q => ?_⟩
      have hs := Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ _ _ _ hpos
        fun t _ => ((ha a).2 (p.1, p.2.1) (q.1.1, t)).mul (recPres L) (ih.2 (t, p.2.2) (q.1.2, q.2))
      rw [Finset.card_univ] at hs
      exact hs
    exact hstep.of_eq_le (by rw [List.length_cons]; ring) (le_of_eq (by rw [List.length_cons]; ring))

/-- **The transported right actions of the basis vectors of `R` on a word** have a coordinate bound geometric in its
length. -/
theorem exists_passRightAct_bound (laws : R.Laws) : ∃ D₀ B₀ γ δ : ℕ, 0 < D₀ ∧ 0 < γ ∧
    ∀ (w : List (Fin R.letters)) (t : R.Reg),
      MatBound (recPres L) (D₀ * γ ^ w.length) (B₀ * δ ^ w.length)
        (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) (Pi.single t 1)) := by
  obtain ⟨Dc, Bc, γc, δc, hDc, hγc, hc⟩ := exists_wordC_bound (R := R) laws
  obtain ⟨Di, Bi, γi, δi, hDi, hγi, hi⟩ := exists_wordCinv_bound (R := R) laws
  obtain ⟨Dr, Br, hDr, hr⟩ := exists_matBound_sigma (L := L)
    fun t : R.Reg => rightMulR (R.regAlgebra laws) (Pi.single t 1)
  obtain ⟨dmax, hdmax⟩ := exists_bound_of_fintype R.letterDim
  refine ⟨Di * Dr * sDen (recPres L) * Dc * sDen (recPres L),
    Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
      (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Bi * Br * sNum (recPres L))) * Bc *
        sNum (recPres L)),
    γi * γc, dmax * dmax * δi * δc,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hDi hDr) (sDen_pos _)) hDc) (sDen_pos _),
    Nat.mul_pos hγi hγc, fun w t => ?_⟩
  have h := ((hi w).mul (matBound_one_kron (Y := WordIdx R.letterDim w) (hr t))).mul (hc w)
  have hcard : Fintype.card (WordIdx R.letterDim w × R.Reg) ≤ dmax ^ w.length * Fintype.card R.Reg := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (card_wordIdx_le R.letterDim hdmax w)
  rw [passRightAct]
  refine h.of_eq_le (by ring) ?_
  calc _ ≤ dmax ^ w.length * Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
          (dmax ^ w.length * Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
            (Bi * δi ^ w.length) * Br * sNum (recPres L))) * (Bc * δc ^ w.length) * sNum (recPres L)) := by
        gcongr
    _ = _ := by ring

/-- The right end of a renewal under a matrix: the transported right action of the basis vector applied to the
value. -/
theorem mul_renew_apply (laws : R.Laws) {w : List (Fin R.letters)}
    (S : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (W : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (q : R.Reg × WordIdx R.letterDim w) (t : R.Reg) :
    (S * renew laws w W) q (t, ()) =
      (S *ᵥ (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) (Pi.single t 1) *ᵥ
        RightLinVec.value W)) q := by
  simp only [renew, RightLinVec.extend, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]

end Height

namespace VerificationData

open SymPlGH.Evaluation.Odd.Record.Height

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ## The restricted passages -/

/-! ## The action of a tensor product with a mover -/

end VerificationData

namespace VerShared

open SymPlGH.Evaluation.Odd.Record.Height
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The coordinates of a word `A B` of pieces split into those of `A` and those of `B`. -/
def pieceSplit (A B : List (Fin V.pieces)) :
    WordIdx R.letterDim ((A ++ B).map V.base) ≃
      WordIdx R.letterDim (A.map V.base) × WordIdx R.letterDim (B.map V.base) :=
  (Equiv.cast (congrArg (WordIdx R.letterDim) (V.mapAppend A B))).trans (appendEquiv R.letterDim _ _)

/-- **The value of a chain composite on a word of pieces.** -/
theorem value_chainOn (A B : List (Fin V.pieces))
    (Y : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (Z : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (q : R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) :
    RightLinVec.value (V.chainOn A B Y Z) q =
      ∑ t, Y (q.1, (V.pieceSplit A B q.2).1) (t, ()) * RightLinVec.value Z (t, (V.pieceSplit A B q.2).2) :=
  RightLinVec.value_chainComp Y Z (q.1, Equiv.cast (congrArg (WordIdx R.letterDim) (V.mapAppend A B)) q.2)

end VerShared

namespace VerificationData

open SymPlGH.Evaluation.Odd.Record.Height
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
