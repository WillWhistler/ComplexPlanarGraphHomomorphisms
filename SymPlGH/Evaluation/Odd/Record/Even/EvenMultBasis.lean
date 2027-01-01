module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMultLines
public import SymPlGH.Evaluation.Odd.Record.SelectedComplete
public import SymPlGH.Evaluation.Odd.Record.MoritaAppend
public import SymPlGH.Evaluation.Odd.Record.MoritaRelTensor

/-!
# The multiplicity lines of all slot choices: an orthogonal basis of every opened word

Lemma 14.37 (the source at an output block is the orthogonal sum, over all pairs `(b', b)` of simple
blocks, of the summands, with multiplicity `V^*_(f(b),f(c)) ⊗ Z_b ⊗ V_(bc)`; the rails are never selected at a
block), Lemma 14.34 (at every other piece the sum over its positions of the selections, which is `I`, is inserted).

The physical rails of an island are not read by the record: on a word containing them every slot of every letter
must be allowed. The selected words with the letters `u` (`SelOver u`: a slot of the sort of every letter) have
transported readers summing to the identity (`sum_selAt_selOver`), and these projections are mutually orthogonal.
With the lines of `MultLines` at every selected word this gives an orthogonal basis of the whole of `F(Y_u)`:

* `MoritaLines.BasisIdx u`: a selected word with the letters `u`, an outer pair of blocks, a multiplicity index and
  the two indices of the matrix unit; `MoritaLines.basisVec`: the line at that index read on `u`;
* `MultLines.basisCoef`: the coefficient of a vector at a basis index (its inner product with the line, after the
  selection of the slot choice, divided by the norm);
* `MultLines.basis_expand`: every vector is the combination of the basis with its coefficients;
  `MultLines.basisCoef_sum`: the coefficients of a combination are read back;
* `MultLines.basisRow`: the matrix of a map between opened words in these bases, and `MultLines.basisRow_mul`: the
  matrix of a product is the product of the matrices.

No hypothesis on the letters is needed: the rows of maps between words with rails are matrices in these bases.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The selected words with given letters -/

namespace SelWord

variable (R) in
/-- **The selected words with the letters `u`**: a slot of the sort of every letter. -/
def onLetters : List (Fin R.letters) → Finset (SelWord R)
  | [] => {[]}
  | a :: u => (Finset.univ ×ˢ onLetters u).image fun p => (⟨a, p.1⟩ : Σ a, Fin (R.readerCount a)) :: p.2

/-- A selected word lies over `u` iff its letters are `u`. -/
theorem mem_onLetters : ∀ {u : List (Fin R.letters)} {sw : SelWord R}, sw ∈ onLetters R u ↔ sw.letters = u
  | [], sw => by
      simp only [onLetters, Finset.mem_singleton]
      constructor
      · rintro rfl; rfl
      · intro h; exact List.map_eq_nil_iff.mp h
  | a :: u, sw => by
      simp only [onLetters, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨i, rest, hr, rfl⟩
        change a :: SelWord.letters rest = a :: u
        rw [(mem_onLetters (u := u)).mp hr]
      · intro h
        cases sw with
        | nil => exact absurd h (List.cons_ne_nil a u).symm
        | cons s rest =>
            obtain ⟨a', i⟩ := s
            have h' : a' :: SelWord.letters rest = a :: u := h
            obtain ⟨rfl, hr⟩ := List.cons.inj h'
            exact ⟨i, rest, (mem_onLetters (u := u)).mpr hr, rfl⟩

/-- Prepending a reader of `a` is injective. -/
theorem cons_injective (a : Fin R.letters) :
    Function.Injective fun p : Fin (R.readerCount a) × SelWord R =>
      ((⟨a, p.1⟩ : Σ a, Fin (R.readerCount a)) :: p.2) := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ h
  simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

end SelWord

variable (R) in
/-- **The selected words over the letters `u`**: every slot choice of `u`. -/
abbrev SelOver (u : List (Fin R.letters)) := {sw : SelWord R // sw.letters = u}

/-- The selections over a word are finite. -/
instance SelOver.instFintype (u : List (Fin R.letters)) : Fintype (SelOver R u) :=
  Fintype.subtype (SelWord.onLetters R u) fun _ => SelWord.mem_onLetters

/-- The positions of a selected word on its first letter and on the rest. -/
theorem posOf_selCons_zero (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (rest : SelWord R) :
    R.posOf (s :: rest) 0 = s.2.val := by
  simp [RecordDatum.posOf]

/-- The positions of `s :: rest` after the first are the positions of `rest`. -/
theorem posOf_selCons_succ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (rest : SelWord R) :
    (fun k => R.posOf (s :: rest) (k + 1)) = R.posOf rest := by
  funext k
  simp [RecordDatum.posOf]

/-- **The transported readers of all the selected words with the letters `u` sum to the identity**
(Lemmas 14.34 and 15.17 letter by letter). -/
theorem sum_selAt_onLetters : ∀ u : List (Fin R.letters),
    ∑ sw ∈ SelWord.onLetters R u, R.selAt laws u (R.posOf sw) = 1
  | [] => by simp [SelWord.onLetters, RecordDatum.selAt]
  | a :: u => by
      rw [SelWord.onLetters, Finset.sum_image (fun p _ q _ h => SelWord.cons_injective a h), Finset.sum_product]
      have hterm : ∀ (i : Fin (R.readerCount a)) (sw : SelWord R),
          R.selAt laws (a :: u) (R.posOf ((⟨a, i⟩ : Σ a, Fin (R.readerCount a)) :: sw)) =
            firstOn (R.reader a i) (WordIdx R.letterDim u) * passOn (R.refPassage laws a) (R.selAt laws u (R.posOf sw)) := by
        intro i sw
        change firstOn (R.readerAt a _) _ * passOn _ (R.selAt laws u fun k => _) = _
        rw [posOf_selCons_zero, posOf_selCons_succ]
        have hr : R.readerAt a i.val = R.reader a i := by simp [RecordDatum.readerAt]
        rw [hr]
      simp only [hterm, ← Matrix.mul_sum, ← RecordDatum.passOn_sum, sum_selAt_onLetters u, passOn_one, Matrix.mul_one]
      rw [← RecordDatum.firstOn_sum, laws.reader_sum, RecordDatum.firstOn_one]

/-- **The transported readers of the selected words over `u` sum to the identity.** -/
theorem sum_selAt_selOver (u : List (Fin R.letters)) :
    ∑ s : SelOver R u, R.selAt laws u (R.posOf s.1) = 1 := by
  rw [← sum_selAt_onLetters (laws := laws) u]
  exact (Finset.sum_subtype (SelWord.onLetters R u) (fun _ => SelWord.mem_onLetters)
    (fun sw => R.selAt laws u (R.posOf sw))).symm

/-- Two selected words with the same letters and the same positions on those letters are equal. -/
theorem selWord_eq_of_agree : ∀ {u : List (Fin R.letters)} (s s' : SelWord R), s.letters = u → s'.letters = u →
    R.Agree u (R.posOf s) (R.posOf s') → s = s'
  | [], s, s', h, h', _ => by
      rw [List.map_eq_nil_iff.mp h, List.map_eq_nil_iff.mp h']
  | a :: u, s, s', h, h', hA => by
      cases s with
      | nil => exact absurd h (List.cons_ne_nil a u).symm
      | cons x rest =>
          cases s' with
          | nil => exact absurd h' (List.cons_ne_nil a u).symm
          | cons x' rest' =>
              obtain ⟨b, i⟩ := x
              obtain ⟨b', i'⟩ := x'
              have e : b :: SelWord.letters rest = a :: u := h
              have e' : b' :: SelWord.letters rest' = a :: u := h'
              obtain ⟨rfl, hr⟩ := List.cons.inj e
              obtain ⟨rfl, hr'⟩ := List.cons.inj e'
              have h0 := hA 0 (by simp)
              rw [posOf_selCons_zero, posOf_selCons_zero] at h0
              have hi : i = i' := Fin.ext h0
              subst hi
              have hrest : R.Agree u (R.posOf rest) (R.posOf rest') := by
                intro k hk
                have := hA (k + 1) (by simp; omega)
                rwa [← congrFun (posOf_selCons_succ _ rest) k, ← congrFun (posOf_selCons_succ _ rest') k]
              rw [selWord_eq_of_agree rest rest' hr hr' hrest]

/-- The transported readers of two different selected words over `u` are orthogonal. -/
theorem selAt_mul_selOver_ne {u : List (Fin R.letters)} {s s' : SelOver R u} (h : s ≠ s') :
    R.selAt laws u (R.posOf s.1) * R.selAt laws u (R.posOf s'.1) = 0 := by
  classical
  rw [RecordDatum.selAt_mul]
  have hn : ¬ R.Agree u (R.posOf s.1) (R.posOf s'.1) := fun hA =>
    h (Subtype.ext (selWord_eq_of_agree s.1 s'.1 s.2 s'.2 hA))
  simp [hn]

/-! ## The basis of an opened word -/

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **The basis indices of `F(Y_u)`**: a selected word over `u`, an outer pair of blocks `(b, c)`, a multiplicity index
of the word at the pair, and the indices `(j, k)` of the matrix unit. -/
abbrev BasisIdx (u : List (Fin R.letters)) :=
  Σ (s : SelOver R u) (b : Fin M.blocks) (c : Fin M.blocks), M.MIdx s.1 b c × Fin (M.size b) × Fin (M.size c)

variable {M} (hsize : ∀ b, 0 < M.size b)

/-- **The basis vector at an index**: the multiplicity line of the selected word at the index, read on `u`. -/
def basisVec {u : List (Fin R.letters)} (p : M.BasisIdx u) : R.Reg × WordIdx R.letterDim u → L.K :=
  fun q => M.mline hsize p.1.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 (q.1, castIdx p.1.2.symm q.2)

/-- The basis vector at a multiplicity index and two positions. -/
theorem basisVec_mk {sw : SelWord R} (b c : Fin M.blocks) (ι : M.MIdx sw b c) (j : Fin (M.size b))
    (k : Fin (M.size c)) :
    M.basisVec hsize (⟨⟨sw, rfl⟩, b, c, ι, j, k⟩ : M.BasisIdx sw.letters) = M.mline hsize sw b c ι j k := by
  funext q
  rfl

end MoritaLines

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- The norm of the line at a basis index. -/
def basisNorm {u : List (Fin R.letters)} (p : M.BasisIdx u) : L.K := ML.norm p.1.1 p.2.1 p.2.2.1 p.2.2.2.1

include ML in
/-- **A basis vector is selected at the positions of its selected word.** -/
theorem selAt_basisVec {u : List (Fin R.letters)} (p : M.BasisIdx u) :
    R.selAt laws u (R.posOf p.1.1) *ᵥ M.basisVec hsize p = M.basisVec hsize p := by
  obtain ⟨⟨sw, rfl⟩, b, c, ι, j, k⟩ := p
  rw [MoritaLines.basisVec_mk, ← R.selProj_eq_selAt laws sw, ML.line_sel]

include ML in
/-- **A basis vector is killed by the readers of another selected word.** -/
theorem selAt_basisVec_ne {u : List (Fin R.letters)} (p : M.BasisIdx u) {s : SelOver R u} (h : s ≠ p.1) :
    R.selAt laws u (R.posOf s.1) *ᵥ M.basisVec hsize p = 0 := by
  rw [← ML.selAt_basisVec p, Matrix.mulVec_mulVec, selAt_mul_selOver_ne h, Matrix.zero_mulVec]

/-- Equality of basis indices of one selected word at one pair of blocks. -/
theorem basisIdx_mk_eq_iff {u : List (Fin R.letters)} (s : SelOver R u) (b c : Fin M.blocks) (ι ι' : M.MIdx s.1 b c)
    (j j' : Fin (M.size b)) (k k' : Fin (M.size c)) :
    (⟨s, b, c, ι, j, k⟩ : M.BasisIdx u) = ⟨s, b, c, ι', j', k'⟩ ↔ ι = ι' ∧ j = j' ∧ k = k' := by
  simp

/-- **Two basis vectors of one selected word**: orthogonal off the same index, the norm at it. -/
theorem inner_basisVec_same {u : List (Fin R.letters)} (s : SelOver R u) (b c b' c' : Fin M.blocks)
    (ι : M.MIdx s.1 b c) (ι' : M.MIdx s.1 b' c') (j : Fin (M.size b)) (k : Fin (M.size c)) (j' : Fin (M.size b'))
    (k' : Fin (M.size c')) :
    R.inner (M.basisVec hsize ⟨s, b, c, ι, j, k⟩) (M.basisVec hsize ⟨s, b', c', ι', j', k'⟩) =
      if (⟨s, b, c, ι, j, k⟩ : M.BasisIdx u) = ⟨s, b', c', ι', j', k'⟩ then ML.norm s.1 b c ι else 0 := by
  obtain ⟨sw, rfl⟩ := s
  rw [MoritaLines.basisVec_mk, MoritaLines.basisVec_mk]
  by_cases hp : b = b' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := hp
    rw [ML.line_orth]
    by_cases hi : ι = ι' ∧ j = j' ∧ k = k'
    · obtain ⟨rfl, rfl, rfl⟩ := hi
      simp
    · have hne : ¬ ((⟨⟨sw, rfl⟩, b, c, ι, j, k⟩ : M.BasisIdx sw.letters) = ⟨⟨sw, rfl⟩, b, c, ι', j', k'⟩) :=
        fun e => hi ((basisIdx_mk_eq_iff _ b c ι ι' j j' k k').mp e)
      simp only [hi, hne, ↓reduceIte]
  · have hne : ¬ ((⟨⟨sw, rfl⟩, b, c, ι, j, k⟩ : M.BasisIdx sw.letters) = ⟨⟨sw, rfl⟩, b', c', ι', j', k'⟩) :=
      fun e => hp ⟨congrArg (fun x : M.BasisIdx sw.letters => x.2.1) e,
        congrArg (fun x : M.BasisIdx sw.letters => x.2.2.1) e⟩
    rw [ML.line_orth_pair sw b c b' c' ι ι' j k j' k' hp]
    simp only [hne, ↓reduceIte]

/-- **The coefficient of a vector at a basis index**: the inner product of the basis vector with the vector after the
readers of its selected word, divided by the norm. -/
def basisCoef {u : List (Fin R.letters)} (p : M.BasisIdx u) (y : R.Reg × WordIdx R.letterDim u → L.K) : L.K :=
  R.inner (M.basisVec hsize p) (R.selAt laws u (R.posOf p.1.1) *ᵥ y) / ML.basisNorm p

/-- The inner product is linear in the right argument. -/
theorem inner_smul_right' {X : Type} [Fintype X] (w x : X → L.K) (a : L.K) :
    R.inner w (a • x) = a * R.inner w x := by
  simp only [RecordDatum.inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The inner product is additive over finite sums in the right argument. -/
alias inner_sum_right' := SymPlGH.Evaluation.Odd.Record.MoritaRel.inner_sum_right

/-- **Every vector is the combination of the basis with its coefficients.** -/
theorem basis_expand {u : List (Fin R.letters)} (y : R.Reg × WordIdx R.letterDim u → L.K) :
    y = ∑ p : M.BasisIdx u, ML.basisCoef p y • M.basisVec hsize p := by
  have hsum : y = ∑ s : SelOver R u, R.selAt laws u (R.posOf s.1) *ᵥ y := by
    rw [← Matrix.sum_mulVec, sum_selAt_selOver, Matrix.one_mulVec]
  conv_lhs => rw [hsum]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨sw, rfl⟩ := s
  have hsel : selProj R laws sw *ᵥ (R.selAt laws sw.letters (R.posOf sw) *ᵥ y) =
      R.selAt laws sw.letters (R.posOf sw) *ᵥ y := by
    rw [R.selProj_eq_selAt laws sw, Matrix.mulVec_mulVec, RecordDatum.selAt_idem]
  rw [← hsel, ML.sel_expand]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MoritaLines.basisVec_mk]
  unfold basisCoef basisNorm
  rw [MoritaLines.basisVec_mk]

include ML in
/-- The readers of a selected word on a combination of the basis keep the terms of that word. -/
theorem selAt_sum_basis {u : List (Fin R.letters)} (s : SelOver R u) (D : M.BasisIdx u → L.K) :
    R.selAt laws u (R.posOf s.1) *ᵥ (∑ p : M.BasisIdx u, D p • M.basisVec hsize p) =
      ∑ p : M.BasisIdx u, (if p.1 = s then D p else 0) • M.basisVec hsize p := by
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mulVec_smul]
  by_cases h : p.1 = s
  · subst h
    rw [ML.selAt_basisVec]
    simp only [↓reduceIte]
  · rw [ML.selAt_basisVec_ne p (Ne.symm h)]
    simp only [h, ↓reduceIte, smul_zero, zero_smul]

/-- **The coefficients of a combination of the basis are read back.** -/
theorem basisCoef_sum {u : List (Fin R.letters)} (D : M.BasisIdx u → L.K) (p₀ : M.BasisIdx u) :
    ML.basisCoef p₀ (∑ p : M.BasisIdx u, D p • M.basisVec hsize p) = D p₀ := by
  unfold basisCoef
  rw [ML.selAt_sum_basis, inner_sum_right', Finset.sum_eq_single p₀]
  · rw [inner_smul_right']
    simp only [↓reduceIte]
    obtain ⟨s, b, c, ι, j, k⟩ := p₀
    rw [ML.inner_basisVec_same]
    simp only [↓reduceIte]
    unfold basisNorm
    field_simp [ML.norm_ne s.1 b c ι]
  · intro p _ hp
    rw [inner_smul_right']
    by_cases hs : p.1 = p₀.1
    · simp only [hs, ↓reduceIte]
      obtain ⟨s, b, c, ι, j, k⟩ := p
      obtain ⟨s₀, b₀, c₀, ι₀, j₀, k₀⟩ := p₀
      simp only at hs
      subst hs
      rw [ML.inner_basisVec_same]
      simp only [Ne.symm hp, ↓reduceIte, mul_zero]
    · simp only [hs, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The coefficients of a vector determine it. -/
theorem eq_of_basisCoef {u : List (Fin R.letters)} {y y' : R.Reg × WordIdx R.letterDim u → L.K}
    (h : ∀ p, ML.basisCoef p y = ML.basisCoef p y') : y = y' := by
  rw [ML.basis_expand y, ML.basis_expand y']
  exact Finset.sum_congr rfl fun p _ => by rw [h p]

/-- The basis coefficients are homogeneous. -/
theorem basisCoef_smul {u : List (Fin R.letters)} (p : M.BasisIdx u) (a : L.K) (y : R.Reg × WordIdx R.letterDim u → L.K) :
    ML.basisCoef p (a • y) = a * ML.basisCoef p y := by
  unfold basisCoef
  rw [Matrix.mulVec_smul, inner_smul_right', mul_div_assoc]

/-- The basis coefficients are additive over finite sums. -/
theorem basisCoef_finsetSum {u : List (Fin R.letters)} (p : M.BasisIdx u) {ι : Type} (S : Finset ι)
    (y : ι → R.Reg × WordIdx R.letterDim u → L.K) :
    ML.basisCoef p (∑ i ∈ S, y i) = ∑ i ∈ S, ML.basisCoef p (y i) := by
  unfold basisCoef
  rw [Matrix.mulVec_sum, inner_sum_right', Finset.sum_div]

/-! ## Matrices of maps in the bases -/

/-- **The matrix of a map between opened words in the bases**: the coefficient at the output index `q` of the image of
the basis vector at the input index `p`. -/
def basisRow {u v : List (Fin R.letters)} (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (p : M.BasisIdx u) (q : M.BasisIdx v) : L.K :=
  ML.basisCoef q (X *ᵥ M.basisVec hsize p)

/-- **The image of a basis vector** is the combination of the basis with the row of the map. -/
theorem image_basisVec {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p : M.BasisIdx u) :
    X *ᵥ M.basisVec hsize p = ∑ q : M.BasisIdx v, ML.basisRow X p q • M.basisVec hsize q :=
  ML.basis_expand _

/-- **The matrix of a product is the product of the matrices** (Lemma 14.37: the middle word is expanded in
its basis, rails included). -/
theorem basisRow_mul {u v w : List (Fin R.letters)}
    (Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p : M.BasisIdx u)
    (q : M.BasisIdx w) :
    ML.basisRow (Y * X) p q = ∑ r : M.BasisIdx v, ML.basisRow Y r q * ML.basisRow X p r := by
  unfold basisRow
  rw [← Matrix.mulVec_mulVec, ML.image_basisVec X p, Matrix.mulVec_sum, ML.basisCoef_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mulVec_smul, ML.basisCoef_smul, ML.basisCoef_sum]
  exact mul_comm _ _

end MultLines

end SymPlGH.Evaluation.Odd.Record
