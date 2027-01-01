module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMultBasis
public import SymPlGH.Evaluation.Odd.Record.TwistedRow
public import SymPlGH.Evaluation.Odd.Record.TransportAppend

/-!
# The basis of a concatenation

Lemma 14.37 (ordered relative tensor products of partial Morita lines; each relative tensor product over `K`
is the orthogonal sum over one simple block at its cut; the cup and the cap at the common cut of two child ports),
Lemma 13.19.

A multiplicity index of `sw sw'` at `(b, c)` is a middle block `c₁` with indices of `sw` at `(b, c₁)` and of `sw'` at
`(c₁, c)` (`MoritaLines.midxAppend`, `MoritaLines.midxSplit`, `MoritaLines.midxAppendEquiv`). The line of the
concatenation at such an index is the relative tensor product of the line of `sw` in its first right index and the line
of `sw'` in its first left index (`MultLines.mline_append`), by the associativity of relative tensor products, as for
`WordLines.line_append` but with no partial bijection.

The selected words over `u u'` are the concatenations of selected words over `u` and `u'` (`selOverAppendEquiv`), so
the basis of `F(Y_(u u'))` is indexed by pairs of basis data meeting at a middle block (`MoritaLines.BasisPair`,
`MoritaLines.basisPairEquiv`), and the basis vector at a pair is the relative tensor product of the two basis vectors
(`MultLines.basisVec_pair`). Basis vectors multiply through the relative tensor product as matrix units
(`MultLines.relTensorP_basisVec`, `MultLines.relTensorP_basisVec_off`).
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

/-- **The multiplicity index of a concatenation** from indices of its two words at a common middle block. -/
def midxAppend : (sw sw' : SelWord R) → (b c₁ c : Fin M.blocks) → M.MIdx sw b c₁ → M.MIdx sw' c₁ c →
    M.MIdx (sw ++ sw') b c
  | [], _, _, _, _, ⟨rfl⟩, ι' => ι'
  | ⟨a, i⟩ :: rest, sw', b, c₁, c, ⟨c', μ, ι⟩, ι' =>
      (⟨c', μ, midxAppend rest sw' c' c₁ c ι ι'⟩ : M.MIdx (⟨a, i⟩ :: (rest ++ sw')) b c)

/-- **The split of a multiplicity index of a concatenation** at the middle block. -/
def midxSplit : (sw sw' : SelWord R) → (b c : Fin M.blocks) → M.MIdx (sw ++ sw') b c →
    Σ c₁ : Fin M.blocks, M.MIdx sw b c₁ × M.MIdx sw' c₁ c
  | [], _, b, _, ι => ⟨b, ⟨rfl⟩, ι⟩
  | ⟨a, i⟩ :: rest, sw', b, c, ⟨c', μ, ι⟩ =>
      ⟨(midxSplit rest sw' c' c ι).1,
        (⟨c', μ, (midxSplit rest sw' c' c ι).2.1⟩ : M.MIdx (⟨a, i⟩ :: rest) b (midxSplit rest sw' c' c ι).1),
        (midxSplit rest sw' c' c ι).2.2⟩

/-- Splitting a multiplicity index of a concatenation and joining it back gives it. -/
theorem midxAppend_split : ∀ (sw sw' : SelWord R) (b c : Fin M.blocks) (ι : M.MIdx (sw ++ sw') b c),
    M.midxAppend sw sw' b (M.midxSplit sw sw' b c ι).1 c (M.midxSplit sw sw' b c ι).2.1
      (M.midxSplit sw sw' b c ι).2.2 = ι
  | [], _, _, _, _ => rfl
  | ⟨a, i⟩ :: rest, sw', b, c, ⟨c', μ, ι⟩ => by
      simp only [midxSplit, midxAppend]
      rw [midxAppend_split rest sw' c' c ι]

/-- Joining two multiplicity indices and splitting gives them back. -/
theorem midxSplit_append : ∀ (sw sw' : SelWord R) (b c₁ c : Fin M.blocks) (ι : M.MIdx sw b c₁)
    (ι' : M.MIdx sw' c₁ c), M.midxSplit sw sw' b c (M.midxAppend sw sw' b c₁ c ι ι') = ⟨c₁, ι, ι'⟩
  | [], _, _, _, _, ⟨rfl⟩, _ => rfl
  | ⟨a, i⟩ :: rest, sw', b, c₁, c, ⟨c', μ, ι⟩, ι' => by
      simp only [midxAppend, midxSplit]
      rw [midxSplit_append rest sw' c' c₁ c ι ι']

end MoritaLines

/-! ## Selected words over a concatenation -/

/-- The first part of a selected word over a concatenation has the first letters. -/
theorem letters_take_of {u u' : List (Fin R.letters)} {sw : SelWord R} (hs : sw.letters = u ++ u') :
    SelWord.letters (sw.take u.length) = u := by
  simp only [SelWord.letters] at hs ⊢
  rw [List.map_take, hs, List.take_left' rfl]

/-- The second part of a selected word over a concatenation has the second letters. -/
theorem letters_drop_of {u u' : List (Fin R.letters)} {sw : SelWord R} (hs : sw.letters = u ++ u') :
    SelWord.letters (sw.drop u.length) = u' := by
  simp only [SelWord.letters] at hs ⊢
  rw [List.map_drop, hs, List.drop_left' rfl]

/-- **The selected words over `u u'`** are the concatenations of selected words over `u` and over `u'`. -/
def selOverAppendEquiv (u u' : List (Fin R.letters)) : SelOver R (u ++ u') ≃ SelOver R u × SelOver R u' where
  toFun s := (⟨s.1.take u.length, letters_take_of s.2⟩, ⟨s.1.drop u.length, letters_drop_of s.2⟩)
  invFun x := ⟨x.1.1 ++ x.2.1, by rw [SelWord.letters_append, x.1.2, x.2.2]⟩
  left_inv s := Subtype.ext (List.take_append_drop _ _)
  right_inv x := by
    obtain ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩ := x
    have hl : s₁.length = u.length := by rw [← h₁, SelWord.letters, List.length_map]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact List.take_left' hl
    · exact List.drop_left' hl

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **The basis data of a concatenation**: selected words over the two parts, an outer pair of blocks with a middle
block, multiplicity indices of the two words, and the indices of the matrix unit. -/
abbrev BasisPair (u u' : List (Fin R.letters)) :=
  Σ (s₁ : SelOver R u) (s₂ : SelOver R u') (b c₁ c : Fin M.blocks),
    M.MIdx s₁.1 b c₁ × M.MIdx s₂.1 c₁ c × Fin (M.size b) × Fin (M.size c)

/-- **The basis index of a concatenation at a pair of basis data.** -/
def basisOfPair {u u' : List (Fin R.letters)} (x : M.BasisPair u u') : M.BasisIdx (u ++ u') :=
  ⟨(selOverAppendEquiv u u').symm (x.1, x.2.1), x.2.2.1, x.2.2.2.2.1,
    M.midxAppend x.1.1 x.2.1.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2⟩

/-- Equal basis indices over one selected word of a concatenation have equal components. -/
theorem basisIdx_eq_components {u u' : List (Fin R.letters)} (s₁ : SelOver R u) (s₂ : SelOver R u')
    (b c : Fin M.blocks) (A A' : M.MIdx (s₁.1 ++ s₂.1) b c) (j j' : Fin (M.size b)) (k k' : Fin (M.size c))
    (e : (⟨(selOverAppendEquiv u u').symm (s₁, s₂), b, c, A, j, k⟩ : M.BasisIdx (u ++ u')) =
        ⟨(selOverAppendEquiv u u').symm (s₁, s₂), b, c, A', j', k'⟩) : A = A' ∧ j = j' ∧ k = k' := by
  have e1 := eq_of_heq (Sigma.mk.inj_iff.mp e).2
  have e2 := eq_of_heq (Sigma.mk.inj_iff.mp e1).2
  have e3 := eq_of_heq (Sigma.mk.inj_iff.mp e2).2
  obtain ⟨h4, h5⟩ := Prod.mk.inj e3
  obtain ⟨h6, h7⟩ := Prod.mk.inj h5
  exact ⟨h4, h6, h7⟩

/-- The index of a concatenation determines its middle block and its two indices. -/
theorem midxAppend_inj (s₁ s₂ : SelWord R) (b c c₁ c₁' : Fin M.blocks) (ι₁ : M.MIdx s₁ b c₁)
    (ι₂ : M.MIdx s₂ c₁ c) (κ₁ : M.MIdx s₁ b c₁') (κ₂ : M.MIdx s₂ c₁' c)
    (h : M.midxAppend s₁ s₂ b c₁ c ι₁ ι₂ = M.midxAppend s₁ s₂ b c₁' c κ₁ κ₂) :
    (⟨c₁, ι₁, ι₂⟩ : Σ c₁, M.MIdx s₁ b c₁ × M.MIdx s₂ c₁ c) = ⟨c₁', κ₁, κ₂⟩ := by
  have h6 := congrArg (M.midxSplit s₁ s₂ b c) h
  rw [M.midxSplit_append, M.midxSplit_append] at h6
  exact h6

/-- The basis of a concatenation from pairs is injective. -/
theorem basisOfPair_injective {u u' : List (Fin R.letters)} :
    Function.Injective (M.basisOfPair (u := u) (u' := u')) := by
  intro x y h
  obtain ⟨s₁, s₂, b, c₁, c, ι₁, ι₂, j, k⟩ := x
  obtain ⟨t₁, t₂, b', c₁', c', κ₁, κ₂, j', k'⟩ := y
  have hs : (s₁, s₂) = (t₁, t₂) :=
    (selOverAppendEquiv u u').symm.injective (congrArg (fun p : M.BasisIdx (u ++ u') => p.1) h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
  have hb : b = b' := congrArg (fun p : M.BasisIdx (u ++ u') => p.2.1) h
  subst hb
  have hc : c = c' := congrArg (fun p : M.BasisIdx (u ++ u') => p.2.2.1) h
  subst hc
  obtain ⟨h4, rfl, rfl⟩ := M.basisIdx_eq_components s₁ s₂ b c _ _ j j' k k' h
  have h6 := M.midxAppend_inj s₁.1 s₂.1 b c c₁ c₁' ι₁ ι₂ κ₁ κ₂ h4
  obtain ⟨rfl, h7⟩ := Sigma.mk.inj_iff.mp h6
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h7)
  rfl

/-- The basis of a concatenation from pairs is surjective. -/
theorem basisOfPair_surjective {u u' : List (Fin R.letters)} :
    Function.Surjective (M.basisOfPair (u := u) (u' := u')) := by
  rintro ⟨⟨sw, hs⟩, b, c, ι, j, k⟩
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ : ∃ s₁ s₂ : SelWord R, sw = s₁ ++ s₂ ∧ s₁.letters = u ∧ s₂.letters = u' :=
    ⟨sw.take u.length, sw.drop u.length, (List.take_append_drop _ _).symm, letters_take_of hs, letters_drop_of hs⟩
  refine ⟨⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩, b, (M.midxSplit s₁ s₂ b c ι).1, c, (M.midxSplit s₁ s₂ b c ι).2.1,
    (M.midxSplit s₁ s₂ b c ι).2.2, j, k⟩, ?_⟩
  unfold basisOfPair
  simp only
  rw [M.midxAppend_split]
  rfl

/-- The basis of a concatenation from pairs is bijective. -/
theorem basisOfPair_bijective {u u' : List (Fin R.letters)} :
    Function.Bijective (M.basisOfPair (u := u) (u' := u')) :=
  ⟨M.basisOfPair_injective, M.basisOfPair_surjective⟩

end MoritaLines

/-- A cast of the coordinates of a word there and back is the identity. -/
theorem castIdx_cancel {n : ℕ} {dim : Fin n → ℕ} {l l' : List (Fin n)} (e : l = l') (e' : l' = l)
    (i : WordIdx dim l) : castIdx e' (castIdx e i) = i := by
  subst e
  rfl

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

include ML in
/-- **The line of a concatenation** (Lemma 14.37): the relative tensor product of the line of the
first word in its first
right index and the line of the second word in its first left index, at the middle block of the index. -/
theorem mline_append : ∀ (sw sw' : SelWord R) (b c₁ c : Fin M.blocks) (ι : M.MIdx sw b c₁) (ι' : M.MIdx sw' c₁ c)
    (j : Fin (M.size b)) (k : Fin (M.size c)) (p : R.Reg) (idx : WordIdx R.letterDim (sw ++ sw').letters),
    M.mline hsize (sw ++ sw') b c (M.midxAppend sw sw' b c₁ c ι ι') j k (p, idx) =
      relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters)
        (M.mline hsize sw b c₁ ι j ⟨0, hsize c₁⟩) (M.mline hsize sw' c₁ c ι' ⟨0, hsize c₁⟩ k)
        (p, appendEquiv R.letterDim sw.letters sw'.letters (castIdx (SelWord.letters_append sw sw') idx))
  | [], sw', b, _, c, ⟨rfl⟩, ι', j, k, p, idx => by
      change M.mline hsize sw' b c ι' j k (p, idx) = relTensorP (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K)
        (fun q => M.unit b j ⟨0, hsize b⟩ q.1) (M.mline hsize sw' b c ι' ⟨0, hsize b⟩ k) (p, ((), idx))
      have left := congrFun (ML.line_left sw' b c ι' ⟨0, hsize b⟩ k b j ⟨0, hsize b⟩) (p, idx)
      simp only [↓reduceDIte, ↓reduceIte] at left
      rw [← left, kron_one_right_mulVec]
      simp only [relTensorP]
      refine Finset.sum_congr rfl fun t _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, R.passRightAct_trivial laws,
        rightMulR_single, leftMulR, Matrix.of_apply]
      simp
  | ⟨a, i⟩ :: rest, sw', b, c₁, c, ⟨c', μ, ι⟩, ι', j, k, p, idx => by
      obtain ⟨y, idx'⟩ := idx
      change relTensor R laws a (M.line a i b c' μ j ⟨0, hsize c'⟩)
          (M.mline hsize (rest ++ sw') c' c (M.midxAppend rest sw' c' c₁ c ι ι') ⟨0, hsize c'⟩ k) (p, (y, idx')) = _
      rw [castIdx_cons _ (SelWord.letters_append rest sw')]
      erw [appendEquiv_cons_apply]
      change _ = relTensorP (R.regAlgebra laws) ((R.refPassage laws a).cable
        (wordPassage (R.refPassage laws) (SelWord.letters rest)))
        (relTensorP (R.regAlgebra laws) (R.refPassage laws a) (M.line a i b c' μ j ⟨0, hsize c'⟩)
          (M.mline hsize rest c' c₁ ι ⟨0, hsize c'⟩ ⟨0, hsize c₁⟩)) _ (p, ((y, _), _))
      rw [relTensorP_assoc _ (R.regAlgebra_assoc laws) _ _ (R.passLeft_wordPassage laws (SelWord.letters rest))]
      simp only [relTensor, relTensorP]
      refine Finset.sum_congr rfl fun t _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact mline_append rest sw' c' c₁ c ι ι' ⟨0, hsize c'⟩ k t idx'

include ML in
/-- **The basis vector of a concatenation at a pair of basis data** is the relative tensor product of the two basis
vectors, the first in its first right index and the second in its first left index. -/
theorem basisVec_pair {u u' : List (Fin R.letters)} (x : M.BasisPair u u') (q : R.Reg × WordIdx R.letterDim (u ++ u')) :
    M.basisVec hsize (M.basisOfPair x) q =
      relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.basisVec hsize ⟨x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, ⟨0, hsize _⟩⟩)
        (M.basisVec hsize ⟨x.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2.1, ⟨0, hsize _⟩, x.2.2.2.2.2.2.2.2⟩)
        (q.1, appendEquiv R.letterDim u u' q.2) := by
  obtain ⟨⟨s₁, rfl⟩, ⟨s₂, rfl⟩, b, c₁, c, ι₁, ι₂, j, k⟩ := x
  obtain ⟨p, idx⟩ := q
  have e := ML.mline_append s₁ s₂ b c₁ c ι₁ ι₂ j k p (castIdx (SelWord.letters_append s₁ s₂).symm idx)
  rw [castIdx_cancel] at e
  exact e

include ML in
/-- **Basis vectors on different common blocks multiply to zero.** -/
theorem relTensorP_basisVec_off {u u' : List (Fin R.letters)} (p : M.BasisIdx u) (p' : M.BasisIdx u')
    (h : p'.2.1 ≠ p.2.2.1) :
    relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.basisVec hsize p) (M.basisVec hsize p') = 0 := by
  obtain ⟨⟨s, rfl⟩, b, c₁, ι, j, k⟩ := p
  obtain ⟨⟨s', rfl⟩, b₂, c₂, ι', j₂, k₂⟩ := p'
  simp only at h
  rw [MoritaLines.basisVec_mk, MoritaLines.basisVec_mk]
  have e : M.mline hsize s b c₁ ι j k = passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) s.letters)
      (M.unit c₁ k k) *ᵥ M.mline hsize s b c₁ ι j k := by
    rw [ML.line_right]; simp
  rw [e, relTensorP_balanced _ (R.regAlgebra_assoc laws), ML.line_left]
  simp only [show ¬ (c₁ = b₂) from fun e => h e.symm, ↓reduceDIte]
  exact relTensorP_zero_right _ _ _

include ML in
/-- **Basis vectors on the common block multiply as matrix units**: the right index of the first meets the left index
of the second, and the common index moves to any `m`. -/
theorem relTensorP_basisVec {u u' : List (Fin R.letters)} (s : SelOver R u) (s' : SelOver R u') (b c₁ c₂ : Fin M.blocks)
    (ι : M.MIdx s.1 b c₁) (ι' : M.MIdx s'.1 c₁ c₂) (j : Fin (M.size b)) (k j₂ m : Fin (M.size c₁)) (k₂ : Fin (M.size c₂)) :
    relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.basisVec hsize ⟨s, b, c₁, ι, j, k⟩)
        (M.basisVec hsize ⟨s', c₁, c₂, ι', j₂, k₂⟩) =
      if k = j₂ then relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.basisVec hsize ⟨s, b, c₁, ι, j, m⟩) (M.basisVec hsize ⟨s', c₁, c₂, ι', m, k₂⟩) else 0 := by
  obtain ⟨sw, rfl⟩ := s
  obtain ⟨sw', rfl⟩ := s'
  rw [MoritaLines.basisVec_mk, MoritaLines.basisVec_mk, MoritaLines.basisVec_mk, MoritaLines.basisVec_mk]
  have e : M.mline hsize sw' c₁ c₂ ι' j₂ k₂ = (leftMulR (R.regAlgebra laws) (M.unit c₁ j₂ m) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim sw'.letters) (WordIdx R.letterDim sw'.letters) L.K)) *ᵥ
        M.mline hsize sw' c₁ c₂ ι' m k₂ := by
    rw [ML.line_left]; simp
  rw [e, ← relTensorP_balanced _ (R.regAlgebra_assoc laws), ML.line_right]
  by_cases hk : k = j₂
  · subst hk; simp
  · simp only [↓reduceDIte, show ¬ (j₂ = k) from fun h => hk h.symm, ↓reduceIte, hk]
    funext q
    simp [relTensorP]

end MultLines

end SymPlGH.Evaluation.Odd.Record
