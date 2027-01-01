module

public import SymPlGH.Evaluation.Odd.Record.MoritaRelTensor

/-!
# The lines of every selected word from the Morita lines of the letters

Lemma 13.23 (a relative tensor product over a simple block of partial Morita lines is a partial Morita line,
`(C^l ⊗ (C^d)^*) ⊗_(Mat_d) (C^d ⊗ (C^r)^*)` being `C^l ⊗ (C^r)^*`), Lemmas 13.19 and 15.16, Section 14 (the
multiplicity spaces of the rails).

The lines `MoritaLines.mline` of a selected word (the relative tensor products of the lines of its letters at the
copies of a multiplicity index, contracted at the first index of every middle block) satisfy the laws of
`MultLines`, with the norm `mnorm`: `n_c` at the empty word, divided by the size `n_(c')` of the block to the right of
every letter (`MoritaLines.multLines`). The proof is by induction on the word:

* left multiplication and the readers act on the first factor, the right action of the word and the passed selection
  of the rest on the second (`MoritaRel.firstOn_relTensor`, `MoritaRel.passOn_relTensor`,
  `passRightAct_cable_relTensorP`);
* with a line of a letter in front, the Hermitian product of two lines is that of the lines of the letter times that
  of the coordinates of the rest at the row `0` of the middle block, which is the product of the rest divided by the
  size of that block (`MoritaLines.relTensor_line`, `MoritaLines.inner_eq_sum_ucoord`, `MoritaLines.ucoord_leftMul`);
* every vector of the selected part is a combination of lines (`MoritaLines.mline_span`): the vector is a sum of
  relative tensor products, the reader of the first letter is the sum over its lines and the selection of the rest
  the sum over the lines of the rest, and the relative tensor product of a line of the letter with a line of the
  rest is a line of the word or zero; the coefficients are then the Hermitian products divided by the norms, the
  selection being self-adjoint.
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

variable (M : MoritaLines R laws)

/-- **The norm of the lines of a selected word at a multiplicity index**: `n_c` at the empty word, and the norm of
the rest divided by the size of the block to the right of a letter in front. -/
def mnorm : (sw : SelWord R) → (b c : Fin M.blocks) → M.MIdx sw b c → L.K
  | [], _, c, _ => (M.size c : L.K)
  | ⟨_, _⟩ :: rest, _, c, ⟨c', _, ι⟩ => mnorm rest c' c ι / (M.size c' : L.K)

/-- The norm of every multiplicity line of a selected word is nonzero. -/
theorem mnorm_ne : ∀ (sw : SelWord R) (b c : Fin M.blocks) (ι : M.MIdx sw b c), M.mnorm sw b c ι ≠ 0
  | [], _, c, _ => M.size_ne c
  | ⟨_, _⟩ :: rest, _, c, ⟨c', _, ι⟩ => div_ne_zero (mnorm_ne rest c' c ι) (M.size_ne c')

/-- The Hermitian product on the coordinates of the empty word is that of `R`. -/
theorem inner_nil (f g : R.Reg → L.K) :
    R.inner (fun p : SelWord.Coords ([] : SelWord R) => f p.1) (fun p => g p.1) = R.inner f g := by
  show (∑ p : R.Reg × Unit, R.conj (f p.1) * g p.1) = ∑ t, R.conj (f t) * g t
  rw [Fintype.sum_prod_type]
  simp

/-- The Hermitian product of two lines of a letter at the same pair of blocks. -/
theorem line_inner_same (a : Fin R.letters) (i : Fin (R.readerCount a)) (b c : Fin M.blocks)
    (μ μ' : Fin (M.mult a i b c)) (j j' : Fin (M.size b)) (k k' : Fin (M.size c)) :
    R.inner (M.line a i b c μ j k) (M.line a i b c μ' j' k') = if μ = μ' ∧ j = j' ∧ k = k' then 1 else 0 := by
  rw [M.line_orthonormal, dite_eq_left ⟨rfl, rfl⟩]

/-- Letter lines between different pairs of blocks are orthogonal. -/
theorem line_inner_ne (a : Fin R.letters) (i : Fin (R.readerCount a)) {b c b' c' : Fin M.blocks}
    (h : ¬ (b = b' ∧ c = c')) (μ : Fin (M.mult a i b c)) (μ' : Fin (M.mult a i b' c')) (j : Fin (M.size b))
    (k : Fin (M.size c)) (j' : Fin (M.size b')) (k' : Fin (M.size c')) :
    R.inner (M.line a i b c μ j k) (M.line a i b' c' μ' j' k') = 0 := by
  rw [M.line_orthonormal, dite_eq_right h]

variable {M} (hsize : ∀ b, 0 < M.size b)

/-- The line of a selected word `⟨a, i⟩ :: rest` is the relative tensor product of the letter line
of `⟨a, i⟩` with the line of `rest`. -/
theorem mline_cons (a : Fin R.letters) (i : Fin (R.readerCount a)) (rest : SelWord R) (b c c' : Fin M.blocks)
    (μ : Fin (M.mult a i b c')) (ι : M.MIdx rest c' c) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    M.mline hsize (⟨a, i⟩ :: rest) b c ⟨c', μ, ι⟩ j k =
      relTensor R laws a (M.line a i b c' μ j ⟨0, hsize c'⟩) (M.mline hsize rest c' c ι ⟨0, hsize c'⟩ k) :=
  rfl

/-- The line of the empty selected word is the matrix unit of the block. -/
theorem mline_nil (b : Fin M.blocks) (j k : Fin (M.size b)) :
    M.mline hsize [] b b ⟨rfl⟩ j k = fun p => M.unit b j k p.1 :=
  rfl

/-- The right action on the empty word is right multiplication. -/
theorem passRightAct_nil_mulVec (z : R.Reg → L.K) (v : R.Reg × Unit → L.K) :
    passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z *ᵥ v =
      fun p => R.prod (fun t => v (t, ())) z p.1 := by
  funext ⟨p, u⟩
  rw [← MoritaRel.rightMulR_mulVec laws]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, R.passRightAct_trivial laws, Fintype.sum_unique]

/-! ### The actions on the lines -/

/-- **The reference acts on the left as on the matrix units of the left block.** -/
theorem mline_left : ∀ (sw : SelWord R) (b c : Fin M.blocks) (ι : M.MIdx sw b c) (j : Fin (M.size b))
    (k : Fin (M.size c)) (b' : Fin M.blocks) (j' j'' : Fin (M.size b')),
    (leftMulR (R.regAlgebra laws) (M.unit b' j' j'') ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters)
        (WordIdx R.letterDim sw.letters) L.K)) *ᵥ M.mline hsize sw b c ι j k =
      if h : b' = b then (if (h ▸ j'') = j then M.mline hsize sw b c ι (h ▸ j') k else 0) else 0
  | [], b, c, ι, j, k, b', j', j'' => by
      obtain ⟨rfl⟩ := ι
      have key : (leftMulR (R.regAlgebra laws) (M.unit b' j' j'') ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim (SelWord.letters ([] : SelWord R)))
            (WordIdx R.letterDim (SelWord.letters ([] : SelWord R))) L.K)) *ᵥ M.mline hsize [] b b ⟨rfl⟩ j k =
          fun p => R.prod (M.unit b' j' j'') (M.unit b j k) p.1 := by
        funext p
        rw [kron_one_right_mulVec, ← MoritaRel.leftMulR_mulVec laws]
        rfl
      by_cases h : b' = b
      · subst h
        by_cases hj : j'' = j
        · subst hj
          rw [dite_eq_left rfl, ite_eq_left rfl, key, M.unit_mul, dite_eq_left rfl, ite_eq_left rfl]
          rfl
        · rw [dite_eq_left rfl, ite_eq_right hj, key, M.unit_mul, dite_eq_left rfl, ite_eq_right hj]
          rfl
      · rw [dite_eq_right h, key, M.unit_mul, dite_eq_right h]
        rfl
  | ⟨a, i⟩ :: rest, b, c, ⟨c', μ, ι⟩, j, k, b', j', j'' => by
      have e : (leftMulR (R.regAlgebra laws) (M.unit b' j' j'') ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim (SelWord.letters (⟨a, i⟩ :: rest)))
            (WordIdx R.letterDim (SelWord.letters (⟨a, i⟩ :: rest))) L.K)) =
          firstOn (leftMulR (R.regAlgebra laws) (M.unit b' j' j'') ⊗ₖ
            (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K))
            (WordIdx R.letterDim (SelWord.letters rest)) :=
        R.kron_one_eq_firstOn _
      rw [mline_cons, e, MoritaRel.firstOn_relTensor laws a _
        (fun z => leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) _ (R.passLeft_letter laws a) _ z),
        ← MoritaRel.actLeft_eq laws, M.line_left]
      split_ifs
      · rfl
      · exact MoritaRel.relTensor_zero_left laws a _
      · exact MoritaRel.relTensor_zero_left laws a _

/-- **The reference acts on the right through the passage of the word as on the matrix units of the right block.** -/
theorem mline_right : ∀ (sw : SelWord R) (b c : Fin M.blocks) (ι : M.MIdx sw b c) (j : Fin (M.size b))
    (k : Fin (M.size c)) (c' : Fin M.blocks) (k' k'' : Fin (M.size c')),
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters) (M.unit c' k' k'') *ᵥ
        M.mline hsize sw b c ι j k =
      if h : c' = c then (if (h ▸ k') = k then M.mline hsize sw b c ι j (h ▸ k'') else 0) else 0
  | [], b, c, ι, j, k, c', k', k'' => by
      obtain ⟨rfl⟩ := ι
      have key : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (SelWord.letters ([] : SelWord R)))
          (M.unit c' k' k'') *ᵥ M.mline hsize [] b b ⟨rfl⟩ j k =
          fun p => R.prod (M.unit b j k) (M.unit c' k' k'') p.1 :=
        passRightAct_nil_mulVec _ _
      by_cases h : c' = b
      · subst h
        by_cases hk : k' = k
        · subst hk
          rw [dite_eq_left rfl, ite_eq_left rfl, key, M.unit_mul, dite_eq_left rfl, ite_eq_left rfl]
          rfl
        · rw [dite_eq_left rfl, ite_eq_right hk, key, M.unit_mul, dite_eq_left rfl, ite_eq_right (Ne.symm hk)]
          rfl
      · rw [dite_eq_right h, key, M.unit_mul, dite_eq_right (Ne.symm h)]
        rfl
  | ⟨a, i⟩ :: rest, b, c, ⟨c₁, μ, ι⟩, j, k, c', k', k'' => by
      rw [mline_cons]
      change passRightAct (R.regAlgebra laws) ((R.refPassage laws a).cable
          (wordPassage (R.refPassage laws) (SelWord.letters rest))) (M.unit c' k' k'') *ᵥ
        relTensorP (R.regAlgebra laws) (R.refPassage laws a) _ _ = _
      rw [passRightAct_cable_relTensorP _ (R.regAlgebra_assoc laws) _ _ (R.passLeft_wordPassage laws _),
        mline_right rest]
      split_ifs
      · rfl
      · exact MoritaRel.relTensor_zero_right laws a _
      · exact MoritaRel.relTensor_zero_right laws a _

/-- **The lines lie in the selected part.** -/
theorem mline_sel : ∀ (sw : SelWord R) (b c : Fin M.blocks) (ι : M.MIdx sw b c) (j : Fin (M.size b))
    (k : Fin (M.size c)), selProj R laws sw *ᵥ M.mline hsize sw b c ι j k = M.mline hsize sw b c ι j k
  | [], _, _, _, _, _ => by simp [selProj]
  | ⟨a, i⟩ :: rest, b, c, ⟨c₁, μ, ι⟩, j, k => by
      rw [R.selProj_cons laws a i rest, ← Matrix.mulVec_mulVec, mline_cons,
        MoritaRel.passOn_relTensor laws a _ (fun x => R.selProj_leftLinear laws rest x),
        MoritaRel.firstOn_relTensor laws a _ (R.reader_rightLin_letter laws a i), M.line_reader, mline_sel rest]

/-! ### Orthogonality -/

/-- The Hermitian product of two vectors fixed by `e_(c,0,0)` on the left is `n_c` times that of their coordinates at
the row `0` of the block `c`. -/
theorem inner_of_fixed {W : Type} [Fintype W] [DecidableEq W] (c : Fin M.blocks) (X X' : R.Reg × W → L.K)
    (hX : (leftMulR (R.regAlgebra laws) (M.unit c ⟨0, hsize c⟩ ⟨0, hsize c⟩) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X = X) :
    R.inner X X' =
      (M.size c : L.K) * ∑ l, R.inner (M.ucoord X c ⟨0, hsize c⟩ l) (M.ucoord X' c ⟨0, hsize c⟩ l) := by
  rw [M.inner_eq_sum_ucoord, Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single ⟨0, hsize c⟩, Finset.mul_sum]
    · intro l _ hl
      refine Finset.sum_eq_zero fun l' _ => ?_
      rw [← hX, M.ucoord_leftMul_ne_row _ _ _ _ (Ne.symm hl), MoritaRel.inner_zero_left, mul_zero]
    · simp
  · intro d _ hd
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
    rw [← hX, M.ucoord_leftMul_ne _ _ _ _ (Ne.symm hd), MoritaRel.inner_zero_left, mul_zero]
  · simp

/-- The lines of a word at the row `0` of its left block are fixed on the left by `e_(c,0,0)`. -/
theorem mline_fixed (rest : SelWord R) (c' c : Fin M.blocks) (ι : M.MIdx rest c' c) (k : Fin (M.size c)) :
    (leftMulR (R.regAlgebra laws) (M.unit c' ⟨0, hsize c'⟩ ⟨0, hsize c'⟩) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim rest.letters) (WordIdx R.letterDim rest.letters) L.K)) *ᵥ
        M.mline hsize rest c' c ι ⟨0, hsize c'⟩ k = M.mline hsize rest c' c ι ⟨0, hsize c'⟩ k := by
  rw [mline_left, dite_eq_left rfl, ite_eq_left rfl]

/-- **The Hermitian product of two relative tensor products of letter lines at index `0`**, the second factors
fixed by `e_(c,0,0)`. -/
theorem inner_relTensor_line (a : Fin R.letters) (i : Fin (R.readerCount a)) (b c : Fin M.blocks)
    (μ μ' : Fin (M.mult a i b c)) (j j' : Fin (M.size b)) {W : Type} [Fintype W] [DecidableEq W]
    (X X' : R.Reg × W → L.K)
    (hX : (leftMulR (R.regAlgebra laws) (M.unit c ⟨0, hsize c⟩ ⟨0, hsize c⟩) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X = X) :
    R.inner (relTensor R laws a (M.line a i b c μ j ⟨0, hsize c⟩) X)
        (relTensor R laws a (M.line a i b c μ' j' ⟨0, hsize c⟩) X') =
      if μ = μ' ∧ j = j' then R.inner X X' / M.size c else 0 := by
  rw [M.relTensor_line, M.relTensor_line]
  simp only [MoritaRel.inner_sum_left, MoritaRel.inner_sum_right, MoritaRel.inner_stens, M.line_inner_same]
  by_cases h : μ = μ' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩, M.inner_of_fixed hsize c X X' hX, mul_div_cancel_left₀ _ (M.size_ne c)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl
      simp [hl]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
    have : ¬ (μ = μ' ∧ j = j' ∧ l' = l) := fun h' => h ⟨h'.1, h'.2.1⟩
    rw [ite_eq_right this, zero_mul]

/-- Relative tensor products with letter lines between different pairs of blocks are orthogonal. -/
theorem inner_relTensor_line_ne (a : Fin R.letters) (i : Fin (R.readerCount a)) {b c b' c' : Fin M.blocks}
    (h : ¬ (b = b' ∧ c = c')) (μ : Fin (M.mult a i b c)) (μ' : Fin (M.mult a i b' c')) (j : Fin (M.size b))
    (j' : Fin (M.size b')) {W : Type} [Fintype W] (X X' : R.Reg × W → L.K) :
    R.inner (relTensor R laws a (M.line a i b c μ j ⟨0, hsize c⟩) X)
        (relTensor R laws a (M.line a i b' c' μ' j' ⟨0, hsize c'⟩) X') = 0 := by
  rw [M.relTensor_line, M.relTensor_line]
  simp only [MoritaRel.inner_sum_left, MoritaRel.inner_sum_right, MoritaRel.inner_stens, M.line_inner_ne a i h,
    zero_mul, Finset.sum_const_zero]

/-- **Lines at different outer pairs are orthogonal.** -/
theorem mline_inner_pair : ∀ (sw : SelWord R) (b c b' c' : Fin M.blocks) (ι : M.MIdx sw b c) (ι' : M.MIdx sw b' c')
    (j : Fin (M.size b)) (k : Fin (M.size c)) (j' : Fin (M.size b')) (k' : Fin (M.size c')),
    ¬ (b = b' ∧ c = c') → R.inner (M.mline hsize sw b c ι j k) (M.mline hsize sw b' c' ι' j' k') = 0
  | [], b, c, b', c', ι, ι', j, k, j', k', h => by
      obtain ⟨rfl⟩ := ι
      obtain ⟨rfl⟩ := ι'
      have hb : b ≠ b' := fun e => h ⟨e, e⟩
      rw [mline_nil, mline_nil, inner_nil, M.unit_inner_ne hb]
  | ⟨a, i⟩ :: rest, b, c, b', c', ⟨c₁, μ, ι⟩, ⟨c₁', μ', ι'⟩, j, k, j', k', h => by
      rw [mline_cons, mline_cons]
      by_cases hp : b = b' ∧ c₁ = c₁'
      · obtain ⟨rfl, rfl⟩ := hp
        rw [M.inner_relTensor_line hsize a i b c₁ μ μ' j j' _ _ (M.mline_fixed hsize rest c₁ c ι k)]
        have hc : c ≠ c' := fun e => h ⟨rfl, e⟩
        rw [mline_inner_pair rest c₁ c c₁ c' ι ι' _ _ _ _ (fun e => hc e.2), zero_div, ite_self]
      · exact M.inner_relTensor_line_ne hsize a i hp μ μ' j j' _ _

/-- Two multiplicity indices of a word with a letter in front, at the same middle block, are equal exactly when their
copies and the indices of the rest are. -/
theorem midx_cons_eq_iff (a : Fin R.letters) (i : Fin (R.readerCount a)) (rest : SelWord R) (b c c₁ : Fin M.blocks)
    (μ μ' : Fin (M.mult a i b c₁)) (ι ι' : M.MIdx rest c₁ c) :
    (⟨c₁, μ, ι⟩ : M.MIdx (⟨a, i⟩ :: rest) b c) = ⟨c₁, μ', ι'⟩ ↔ μ = μ' ∧ ι = ι' := by
  constructor
  · intro e
    exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  · rintro ⟨rfl, rfl⟩
    rfl


/-- **At one outer pair the lines are orthogonal with the norm of their index.** -/
theorem mline_inner : ∀ (sw : SelWord R) (b c : Fin M.blocks) (ι ι' : M.MIdx sw b c) (j j' : Fin (M.size b))
    (k k' : Fin (M.size c)),
    R.inner (M.mline hsize sw b c ι j k) (M.mline hsize sw b c ι' j' k') =
      if ι = ι' ∧ j = j' ∧ k = k' then M.mnorm sw b c ι else 0
  | [], b, c, ι, ι', j, j', k, k' => by
      obtain ⟨rfl⟩ := ι
      have hι : ι' = ⟨rfl⟩ := rfl
      subst hι
      rw [mline_nil, mline_nil, inner_nil, M.unit_inner_same]
      by_cases H : j = j' ∧ k = k'
      · refine Eq.trans ?_
          (ite_eq_left (show (⟨rfl⟩ : M.MIdx [] b b) = ⟨rfl⟩ ∧ j = j' ∧ k = k' from ⟨rfl, H⟩)).symm
        exact ite_eq_left H
      · refine Eq.trans ?_
          (ite_eq_right (show ¬ ((⟨rfl⟩ : M.MIdx [] b b) = ⟨rfl⟩ ∧ j = j' ∧ k = k') from fun h => H h.2)).symm
        exact ite_eq_right H
  | ⟨a, i⟩ :: rest, b, c, ⟨c₁, μ, ι⟩, ⟨c₁', μ', ι'⟩, j, j', k, k' => by
      rw [mline_cons, mline_cons]
      by_cases hc : c₁ = c₁'
      · subst hc
        rw [M.inner_relTensor_line hsize a i b c₁ μ μ' j j' _ _ (M.mline_fixed hsize rest c₁ c ι k),
          mline_inner rest]
        by_cases H : μ = μ' ∧ ι = ι' ∧ j = j' ∧ k = k'
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := H
          refine Eq.trans ?_ (ite_eq_left (show (⟨c₁, μ, ι⟩ : M.MIdx (⟨a, i⟩ :: rest) b c) = ⟨c₁, μ, ι⟩ ∧
            j = j ∧ k = k from ⟨rfl, rfl, rfl⟩)).symm
          rw [ite_eq_left (show μ = μ ∧ j = j from ⟨rfl, rfl⟩),
            ite_eq_left (show ι = ι ∧ (⟨0, hsize c₁⟩ : Fin (M.size c₁)) = ⟨0, hsize c₁⟩ ∧ k = k from
              ⟨rfl, rfl, rfl⟩)]
          rfl
        · have hR : ¬ ((⟨c₁, μ, ι⟩ : M.MIdx (⟨a, i⟩ :: rest) b c) = ⟨c₁, μ', ι'⟩ ∧ j = j' ∧ k = k') := by
            rintro ⟨e, hj, hk⟩
            have e' := (M.midx_cons_eq_iff a i rest b c c₁ μ μ' ι ι').mp e
            exact H ⟨e'.1, e'.2, hj, hk⟩
          refine Eq.trans ?_ (ite_eq_right hR).symm
          split_ifs with h₁ h₂
          · exact absurd ⟨h₁.1, h₂.1, h₁.2, h₂.2.2⟩ H
          · rw [zero_div]
          · rfl
      · rw [M.inner_relTensor_line_ne hsize a i (fun e => hc e.2) μ μ' j j' _ _]
        have : ¬ ((⟨c₁, μ, ι⟩ : M.MIdx (⟨a, i⟩ :: rest) b c) = ⟨c₁', μ', ι'⟩ ∧ j = j' ∧ k = k') := by
          rintro ⟨e, -, -⟩
          exact hc (congrArg Sigma.fst e)
        exact (ite_eq_right this).symm

/-! ### Spanning the selected part -/

variable (M) in
/-- **All indices of the lines of a selected word**: the outer pair, the multiplicity index and the two matrix
indices. -/
abbrev LIdx (sw : SelWord R) :=
  Σ bc : Fin M.blocks × Fin M.blocks, M.MIdx sw bc.1 bc.2 × Fin (M.size bc.1) × Fin (M.size bc.2)

/-- The line of a word at an index. -/
def mlineF (sw : SelWord R) (x : M.LIdx sw) : sw.Coords → L.K :=
  M.mline hsize sw x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2

variable (M) in
/-- The norm of the line of a word at an index. -/
def mnormF (sw : SelWord R) (x : M.LIdx sw) : L.K :=
  M.mnorm sw x.1.1 x.1.2 x.2.1

variable (M) in
/-- A sum over the line indices of a selected word splits into sums over blocks, multiplicity
indices and unit positions. -/
theorem sum_LIdx (sw : SelWord R) {β : Type} [AddCommMonoid β] (f : M.LIdx sw → β) :
    ∑ x, f x = ∑ b, ∑ c, ∑ ι : M.MIdx sw b c, ∑ j, ∑ k, f ⟨(b, c), ι, j, k⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Fintype.sum_prod_type]

/-- **The lines of a word are orthogonal, with their norms.** -/
theorem inner_mlineF (sw : SelWord R) (x y : M.LIdx sw) :
    R.inner (M.mlineF hsize sw x) (M.mlineF hsize sw y) = if x = y then M.mnormF sw x else 0 := by
  obtain ⟨⟨b, c⟩, ι, j, k⟩ := x
  obtain ⟨⟨b', c'⟩, ι', j', k'⟩ := y
  simp only [mlineF, mnormF]
  by_cases h : b = b' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := h
    rw [M.mline_inner hsize]
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and]
  · rw [M.mline_inner_pair hsize sw b c b' c' ι ι' j k j' k' h]
    have : ¬ ((⟨(b, c), ι, j, k⟩ : M.LIdx sw) = ⟨(b', c'), ι', j', k'⟩) := by
      intro e
      have e' := congrArg Sigma.fst e
      simp only [Prod.mk.injEq] at e'
      exact h e'
    rw [ite_eq_right this]

/-- A vector in the span of the lines of a word is the combination of the lines with its Hermitian products with
them divided by their norms. -/
theorem expand_of_mem (sw : SelWord R) (w : sw.Coords → L.K)
    (hw : w ∈ Submodule.span L.K (Set.range (M.mlineF hsize sw))) :
    w = ∑ x, (R.inner (M.mlineF hsize sw x) w / M.mnormF sw x) • M.mlineF hsize sw x := by
  obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hw
  have coef : ∀ y, R.inner (M.mlineF hsize sw y) w / M.mnormF sw y = cf y := by
    intro y
    rw [← hcf, MoritaRel.inner_sum_right]
    simp only [MoritaRel.inner_smul_right, M.inner_mlineF hsize, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    have hn : M.mnormF sw y ≠ 0 := M.mnorm_ne sw _ _ _
    rw [mul_div_assoc, div_self hn, mul_one]
  conv_lhs => rw [← hcf]
  exact Finset.sum_congr rfl fun y _ => by rw [coef y]

/-- The relative tensor product of a line of a letter with a line of the rest is a line of the word or zero. -/
theorem relTensor_line_mline_mem (a : Fin R.letters) (i : Fin (R.readerCount a)) (rest : SelWord R)
    (b c₁ : Fin M.blocks) (μ : Fin (M.mult a i b c₁)) (j : Fin (M.size b)) (k₁ : Fin (M.size c₁))
    (x : M.LIdx rest) :
    relTensor R laws a (M.line a i b c₁ μ j k₁) (M.mlineF hsize rest x) ∈
      Submodule.span L.K (Set.range (M.mlineF hsize (⟨a, i⟩ :: rest))) := by
  obtain ⟨⟨c₁', c⟩, ι, j₁, k⟩ := x
  simp only [mlineF]
  have hY : M.mline hsize rest c₁' c ι j₁ k =
      (leftMulR (R.regAlgebra laws) (M.unit c₁' j₁ ⟨0, hsize c₁'⟩) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim rest.letters) (WordIdx R.letterDim rest.letters) L.K)) *ᵥ
          M.mline hsize rest c₁' c ι ⟨0, hsize c₁'⟩ k := by
    rw [mline_left, dite_eq_left rfl, ite_eq_left rfl]
  rw [M.relTensor_line, hY]
  by_cases h : c₁' = c₁
  · subst h
    by_cases hj : j₁ = k₁
    · subst hj
      simp only [M.ucoord_leftMul_same]
      rw [← M.relTensor_line]
      exact Submodule.subset_span ⟨⟨(b, c), ⟨c₁', μ, ι⟩, j, k⟩, rfl⟩
    · simp only [M.ucoord_leftMul_ne_row _ _ _ _ hj, MoritaRel.stens_zero_right, Finset.sum_const_zero]
      exact Submodule.zero_mem _
  · simp only [M.ucoord_leftMul_ne _ _ _ _ h, MoritaRel.stens_zero_right, Finset.sum_const_zero]
    exact Submodule.zero_mem _

/-- **The selected part of every vector lies in the span of the lines of the word.** -/
theorem mline_span : ∀ (sw : SelWord R) (u : sw.Coords → L.K),
    selProj R laws sw *ᵥ u ∈ Submodule.span L.K (Set.range (M.mlineF hsize sw))
  | [], u => by
      rw [show selProj R laws ([] : SelWord R) = 1 from rfl, Matrix.one_mulVec]
      have hu : u = ∑ b, ∑ j, ∑ k, (R.inner (M.unit b j k) (fun t => u (t, ())) / M.size b) •
          M.mlineF hsize [] ⟨(b, b), ⟨rfl⟩, j, k⟩ := by
        funext ⟨t, v⟩
        have h := congrFun (M.expand_inner fun t => u (t, ())) t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
        exact h
      rw [hu]
      exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | ⟨a, i⟩ :: rest, u => by
      rw [MoritaRel.sum_relTensor_split laws a u, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun y _ => ?_
      rw [R.selProj_cons laws a i rest, ← Matrix.mulVec_mulVec,
        MoritaRel.passOn_relTensor laws a _ (fun x => R.selProj_leftLinear laws rest x),
        MoritaRel.firstOn_relTensor laws a _ (R.reader_rightLin_letter laws a i)]
      obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp (mline_span rest _)
      rw [M.reader_expand, ← hβ]
      simp only [MoritaRel.relTensor_sum_left, MoritaRel.relTensor_smul_left, MoritaRel.relTensor_sum_right,
        MoritaRel.relTensor_smul_right]
      repeat' first
        | exact M.relTensor_line_mline_mem hsize a i rest _ _ _ _ _ _
        | (apply Submodule.sum_mem; intro _ _)
        | apply Submodule.smul_mem

/-- **The lines span the selected part**, with the Hermitian products divided by the norms as coefficients. -/
theorem mline_sel_expand (sw : SelWord R) (u : sw.Coords → L.K) :
    selProj R laws sw *ᵥ u = ∑ b, ∑ c, ∑ ι : M.MIdx sw b c, ∑ j, ∑ k,
      (R.inner (M.mline hsize sw b c ι j k) u / M.mnorm sw b c ι) • M.mline hsize sw b c ι j k := by
  rw [M.expand_of_mem hsize sw _ (M.mline_span hsize sw u), M.sum_LIdx]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ι _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [mlineF, mnormF]
  rw [MoritaRel.inner_selProj laws, M.mline_sel hsize]

variable (M) in
/-- **The lines with multiplicities of every selected word from the Morita lines of the letters** (Lemma 13.23 and
Section 14): the relative tensor products `MoritaLines.mline` of the lines of the letters satisfy the laws
of `MultLines`, with the norm `n_c` at the empty word divided by the size of the block to the right of every letter
(`mnorm`). -/
def multLines : MultLines M hsize where
  norm := M.mnorm
  norm_ne := M.mnorm_ne
  line_sel := M.mline_sel hsize
  line_orth_pair := fun sw b c b' c' ι ι' j k j' k' h => M.mline_inner_pair hsize sw b c b' c' ι ι' j k j' k' h
  line_orth := fun sw b c ι ι' j k j' k' => M.mline_inner hsize sw b c ι ι' j j' k k'
  sel_expand := M.mline_sel_expand hsize
  line_left := M.mline_left hsize
  line_right := M.mline_right hsize

end MoritaLines

end SymPlGH.Evaluation.Odd.Record
