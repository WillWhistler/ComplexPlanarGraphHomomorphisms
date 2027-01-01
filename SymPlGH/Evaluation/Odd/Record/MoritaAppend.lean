module

public import SymPlGH.Evaluation.Odd.Record.MoritaColumns
public import SymPlGH.Evaluation.Odd.Record.RelativeTensor
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient

/-!
# The identifications of a concatenation of selected words

Lemmas 13.19 and 13.23 (ordered relative tensor products of partial Morita lines).

The identification of `u u'` at the pair `(b, c)` is the relative tensor product of the
identification of `u` at `(b, c₁)` in the first right index and the identification of `u'` at
`(c₁, c)` in the first left index, `c₁` the left block of `u'` at `c` (`WordLines.line_append`). It
follows from the one-letter rule `line_cons` by the associativity of relative tensor products.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {n : ℕ} {dim : Fin n → ℕ}

/-- The coordinates of a word along an equality of words. -/
def castIdx : {l l' : List (Fin n)} → l = l' → WordIdx dim l → WordIdx dim l'
  | _, _, rfl, i => i

/-- Casting a word index along `rfl` is the identity. -/
@[simp] theorem castIdx_rfl {l : List (Fin n)} (i : WordIdx dim l) : castIdx rfl i = i := rfl

/-- Casting a word index of `a :: l` along an equality keeps the head and casts the tail. -/
theorem castIdx_cons {a : Fin n} {l l' : List (Fin n)} (h : a :: l = a :: l') (h' : l = l')
    (y : Fin (dim a)) (i : WordIdx dim l) : castIdx h (y,i) = (y,castIdx h' i) := by
  subst h'
  rfl

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}

/-- The letters of a concatenation of selected words are the concatenation of their letters. -/
theorem SelWord.letters_append (sw sw' : SelWord R) : (sw ++ sw').letters = sw.letters ++ sw'.letters :=
  List.map_append

/-- The left block of a concatenation is obtained by following the left blocks through the second
word, then the first. -/
theorem MoritaLines.leftOf_append (sw sw' : SelWord R) (c : Fin M.blocks) :
    M.leftOf (sw ++ sw') c = (M.leftOf sw' c).bind (M.leftOf sw) := by
  induction sw with
  | nil =>
      rw [List.nil_append]
      cases M.leftOf sw' c <;> rfl
  | cons s rest ih =>
      obtain ⟨a,i⟩ := s
      simp only [List.cons_append, MoritaLines.leftOf, ih]
      cases M.leftOf sw' c <;> rfl

/-- If no left block of `l` at `c` carries a line of the selected letter into `b`, then `b` is not
the left block of `⟨a, i⟩ :: l` at `c`. -/
theorem MoritaLines.leftOf_cons_ne (a : Fin R.letters) (i : Fin (R.readerCount a)) (l : SelWord R)
    (c b : Fin M.blocks) (h : ∀ m, M.leftOf l c = some m → ¬ 0 < M.mult a i b m) :
    M.leftOf (⟨a,i⟩ :: l) c ≠ some b := by
  classical
  simp only [MoritaLines.leftOf]
  cases hl : M.leftOf l c with
  | none => simp
  | some m =>
      simp only [Option.bind_some]
      split_ifs with hex
      · intro e
        have spec := Classical.choose_spec hex
        rw [Option.some.inj e] at spec
        exact h m hl spec
      · simp

namespace WordLines

variable (W : WordLines M)

/-- **The identification of a concatenation** (Lemma 13.23): the relative tensor product of the
identification of the first word in its first right index and that of the second word in its first
left index, at the left block `c₁` of the second word. -/
theorem line_append (hsize : ∀ b, 0 < M.size b) :
    ∀ (sw sw' : SelWord R) (_hl : ∀ s ∈ sw, M.isLine s.1) (b c c₁ : Fin M.blocks) (_h₁ : M.leftOf sw' c = some c₁)
      (j : Fin (M.size b))
      (k : Fin (M.size c)) (p : R.Reg) (idx : WordIdx R.letterDim (sw ++ sw').letters),
      W.line (sw ++ sw') b c j k (p,idx) =
        relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters)
          (W.line sw b c₁ j ⟨0,hsize c₁⟩) (W.line sw' c₁ c ⟨0,hsize c₁⟩ k)
          (p,appendEquiv R.letterDim sw.letters sw'.letters (castIdx (SelWord.letters_append sw sw') idx))
  | [], sw', _, b, c, c₁, h₁, j, k, p, idx => by
      change W.line sw' b c j k (p,idx) = relTensorP (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K)
        (W.line [] b c₁ j ⟨0,hsize c₁⟩) (W.line sw' c₁ c ⟨0,hsize c₁⟩ k) (p,((),idx))
      rw [W.line_nil]
      by_cases hb : b = c₁
      · subst hb
        simp only [↓reduceDIte]
        have left := congrFun (W.line_left sw' b c ⟨0,hsize b⟩ k b j ⟨0,hsize b⟩) (p,idx)
        simp only [↓reduceDIte, ↓reduceIte] at left
        rw [← left, kron_one_right_mulVec]
        simp only [relTensorP]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, R.passRightAct_trivial laws,
          rightMulR_single, leftMulR, Matrix.of_apply]
        simp
      · simp only [hb, ↓reduceDIte]
        rw [W.line_off sw' b c j k (by rw [h₁]; exact fun e => hb (Option.some.inj e).symm)]
        symm
        refine Finset.sum_eq_zero fun t _ => ?_
        simp [Matrix.mulVec, dotProduct]
  | ⟨a,i⟩ :: rest, sw', hl, b, c, c₁, h₁, j, k, p, idx => by
      obtain ⟨y,idx'⟩ := idx
      have hm : M.leftOf (rest ++ sw') c = M.leftOf rest c₁ := by
        rw [MoritaLines.leftOf_append, h₁]
        rfl
      change W.line (⟨a,i⟩ :: (rest ++ sw')) b c j k (p,(y,idx')) = _
      by_cases good : ∃ m, M.leftOf rest c₁ = some m ∧ 0 < M.mult a i b m
      · obtain ⟨m,hmid,hmult⟩ := good
        let μ : Fin (M.mult a i b m) := ⟨0,hmult⟩
        rw [W.line_cons a i (rest ++ sw') b c j k m (hl _ List.mem_cons_self) (by rw [hm, hmid]) (hsize m) μ,
          W.line_cons a i rest b c₁ j ⟨0,hsize c₁⟩ m (hl _ List.mem_cons_self) hmid (hsize m) μ]
        rw [castIdx_cons _ (SelWord.letters_append rest sw')]
        erw [appendEquiv_cons_apply]
        change _ = relTensorP (R.regAlgebra laws) ((R.refPassage laws a).cable
          (wordPassage (R.refPassage laws) (SelWord.letters rest)))
          (relTensorP (R.regAlgebra laws) (R.refPassage laws a) _ _) _ (p,((y,_),_))
        rw [relTensorP_assoc _ (R.regAlgebra_assoc laws) _ _ (R.passLeft_wordPassage laws (SelWord.letters rest))]
        simp only [relTensor, relTensorP]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        exact line_append hsize rest sw' (fun s hs => hl s (List.mem_cons_of_mem _ hs)) m c c₁ h₁ ⟨0,hsize m⟩ k t idx'
      · have hgood : ∀ m, M.leftOf rest c₁ = some m → ¬ 0 < M.mult a i b m := fun m h hm' => good ⟨m,h,hm'⟩
        rw [W.line_off _ b c j k (M.leftOf_cons_ne a i _ c b (by rw [hm]; exact hgood)),
          W.line_off (⟨a,i⟩ :: rest) b c₁ j ⟨0,hsize c₁⟩ (M.leftOf_cons_ne a i rest c₁ b hgood)]
        simp [relTensorP, Matrix.mulVec, dotProduct]

end WordLines

end SymPlGH.Evaluation.Odd.Record
