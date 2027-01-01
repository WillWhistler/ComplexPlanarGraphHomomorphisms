module

public import SymPlGH.Evaluation.Odd.Codes.WordAppendLeft
public import SymPlGH.Evaluation.Odd.Codes.FrobWordCarrierCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# Centrality at the second part of an appended word (Theorem 13.16 and Lemma 13.19)

Section 13 (the factors are multiplied slotwise, interleaved by the symmetries; the crossings are
natural for the code diagrams), Lemma 13.19 (the right action through the cable of a carrier).

For an appended word `b ++ a` of codes on their whole spaces:

* `cableAct_unitLeft`: the full right action of the unit of `b` beside a vector `x` of `a` through the cable of a
  carrier is the identity of `b` beside the right action of `x` through the cable over `a`;
* `wordSwap_natural_right`, `mat_wordSwap_unitLeft_mulVec`: the crossing of `a` and `b` is natural for the code
  diagrams of the second word, and carries the unit of `a` beside a vector of `b` to the vector beside the unit;
* `rightMulM_append_mulVec_unitLeft`: `(1 ⊗ x)(n ⊗ y)` is the crossing of `x ⊗ n` followed by the right
  multiplication by `y` on the second part.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The right action of the unit of the first part beside a vector of the second, through a cable**, is the
identity of the first part beside the right action of the vector through the cable over the second part, for codes
on their whole spaces. -/
theorem cableAct_unitLeft (hc : ∀ s, (F.code s).P = 1) {Y : Type} [Fintype Y] [DecidableEq Y] (W : F.Carrier Y)
    (b a : List σ) (x : F.word a → ℂ) :
    cableAct W (b ++ a) (F.appVec b a (F.wordUnitVec b) x) =
      ((1 : Matrix (F.word b) (F.word b) ℂ) ⊗ₖ cableAct W a x).submatrix (F.appRegroup b a Y)
        (F.appRegroup b a Y) := by
  have h := F.cable_rightMulM_append_unitLeft W b a x
  rw [mat_wordUnitRight, F.wordProj_eq_one hc b] at h
  exact h

/-- **The crossing of two words is natural for the code diagrams of the second word.** -/
theorem wordSwap_natural_right (a : List σ) {u v : List σ} (D : (⟨u⟩ : F.Diag) ⟶ ⟨v⟩) :
    (𝟙 (⟨a⟩ : F.Diag) ⊗ₘ D) ≫ F.wordSwap a v = F.wordSwap a u ≫ (D ⊗ₘ 𝟙 (⟨a⟩ : F.Diag)) := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_comp]
  show C.read (a ++ v) (v ++ a) (F.wordSwap a v) * C.read (a ++ u) (a ++ v) (𝟙 (⟨a⟩ : F.Diag) ⊗ₘ D) =
    C.read (u ++ a) (v ++ a) (D ⊗ₘ 𝟙 (⟨a⟩ : F.Diag)) * C.read (a ++ u) (u ++ a) (F.wordSwap a u)
  rw [read_wordSwap, read_wordSwap, C.read_kron, C.read_kron, C.read_id,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul, SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv]
  ext p q
  obtain ⟨⟨pv, pa⟩, rfl⟩ := (wordAppend C.X v a).symm.surjective p
  obtain ⟨⟨qa, qu⟩, rfl⟩ := (wordAppend C.X a u).symm.surjective q
  have h1 : (wordSwapRead C a v).symm ((wordAppend C.X v a).symm (pv, pa)) =
      (wordAppend C.X a v).symm (pa, pv) := by
    rw [Equiv.symm_apply_eq, wordSwapRead_apply]
  simp only [Matrix.submatrix_apply, id, h1, wordSwapRead_apply, Equiv.apply_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp [mul_comm]

/-- The matrix of the identity of a word beside a code diagram. -/
theorem mat_id_tensor (a : List σ) {u v : List σ} (D : (⟨u⟩ : F.Diag) ⟶ ⟨v⟩) :
    mat (𝟙 (⟨a⟩ : F.Diag) ⊗ₘ D) = wordKron (F.wordProj a) (mat D) :=
  rfl

/-- The matrix of a code diagram beside the identity of a word. -/
theorem mat_tensor_id (a : List σ) {u v : List σ} (D : (⟨u⟩ : F.Diag) ⟶ ⟨v⟩) :
    mat (D ⊗ₘ 𝟙 (⟨a⟩ : F.Diag)) = wordKron (mat D) (F.wordProj a) :=
  rfl

/-- **The crossing of two words on a vector of the first word beside the image of a code diagram**, for codes on
their whole spaces. -/
theorem mat_wordSwap_kron_mulVec (hc : ∀ s, (F.code s).P = 1) (a : List σ) {u v : List σ}
    (D : (⟨u⟩ : F.Diag) ⟶ ⟨v⟩) (x : F.word a → ℂ) (m : F.word u → ℂ) :
    mat (F.wordSwap a v) *ᵥ F.appVec a v x (mat D *ᵥ m) =
      wordKron (mat D) (1 : Matrix (F.word a) (F.word a) ℂ) *ᵥ (mat (F.wordSwap a u) *ᵥ F.appVec a u x m) := by
  have e := congrArg mat (F.wordSwap_natural_right a D)
  rw [mat_comp, mat_comp, mat_id_tensor, mat_tensor_id, F.wordProj_eq_one hc a] at e
  have k := wordKron_mulVec_prod F (1 : Matrix (F.word a) (F.word a) ℂ) (mat D) x m
  rw [Matrix.one_mulVec] at k
  rw [show F.appVec a v x (mat D *ᵥ m) = wordKron (1 : Matrix (F.word a) (F.word a) ℂ) (mat D) *ᵥ
    F.appVec a u x m from k.symm, Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]

/-- **The unit of the first word passes the crossing of two words.** -/
theorem wordSwap_unitLeft (w v : List σ) :
    (F.wordUnit w ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)) ≫ F.wordSwap w v = F.nilInv v ≫ (𝟙 (⟨v⟩ : F.Diag) ⊗ₘ F.wordUnit w) := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_comp]
  show C.read (w ++ v) (v ++ w) (F.wordSwap w v) * C.read ([] ++ v) (w ++ v) (F.wordUnit w ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)) =
    C.read (v ++ []) (v ++ w) (𝟙 (⟨v⟩ : F.Diag) ⊗ₘ F.wordUnit w) * C.read v (v ++ []) (F.nilInv v)
  rw [read_wordSwap, C.read_kron, C.read_kron, C.read_id, C.read_wordUnit, C.read_nilInv]
  ext p q
  obtain ⟨⟨y, x⟩, rfl⟩ := (wordAppend C.X v w).symm.surjective p
  have he : (wordSwapRead C w v).symm ((wordAppend C.X v w).symm (y, x)) = (wordAppend C.X w v).symm (x, y) := by
    rw [Equiv.symm_apply_eq, wordSwapRead_apply]
  rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul, SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv]
  simp only [Matrix.submatrix_apply, id, he, Equiv.apply_symm_apply]
  show SymPlGH.Record.Direct.unitColumn (wordOf C.X w) x (wordAppend C.X [] v q).1 *
      (1 : Matrix (wordOf C.X v) (wordOf C.X v) ℂ) y (wordAppend C.X [] v q).2 =
    (1 : Matrix (wordOf C.X v) (wordOf C.X v) ℂ) y (wordAppend C.X v [] ((wordNil C.X v).symm q)).1 *
      SymPlGH.Record.Direct.unitColumn (wordOf C.X w) x (wordAppend C.X v [] ((wordNil C.X v).symm q)).2
  rw [wordAppend_nil, Equiv.apply_symm_apply]
  simp only [SymPlGH.Record.Direct.unitColumn, Matrix.of_apply]
  exact mul_comm _ _

/-- **The crossing of two words carries the unit of the first word beside a vector of the second to the vector beside
the unit**, for codes on their whole spaces. -/
theorem mat_wordSwap_unitLeft_mulVec (hc : ∀ s, (F.code s).P = 1) (a b : List σ) (n : F.word b → ℂ) :
    mat (F.wordSwap a b) *ᵥ F.appVec a b (F.wordUnitVec a) n = F.appVec b a n (F.wordUnitVec a) := by
  have hb := F.wordProj_eq_one hc b
  have e := congrArg mat (F.wordSwap_unitLeft a b)
  rw [mat_comp] at e
  erw [mat_nilInv_comp] at e
  rw [mat_tensor_id, mat_id_tensor, hb] at e
  have hη1 : mat (F.wordUnit a) *ᵥ (fun _ => (1 : ℂ)) = F.wordUnitVec a := by
    funext c
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact Fintype.sum_unique (fun x : Unit => mat (F.wordUnit a) c x)
  have k1 := wordKron_mulVec_prod F (mat (F.wordUnit a)) (1 : Matrix (F.word b) (F.word b) ℂ) (fun _ => (1 : ℂ)) n
  have k2 := wordKron_mulVec_prod F (1 : Matrix (F.word b) (F.word b) ℂ) (mat (F.wordUnit a)) n (fun _ => (1 : ℂ))
  rw [hη1, Matrix.one_mulVec] at k1 k2
  calc mat (F.wordSwap a b) *ᵥ F.appVec a b (F.wordUnitVec a) n
      = mat (F.wordSwap a b) *ᵥ (wordKron (mat (F.wordUnit a)) (1 : Matrix (F.word b) (F.word b) ℂ) *ᵥ
          (fun q => 1 * n (wordAppend _ [] b q).2)) := by rw [k1]
    _ = (wordKron (1 : Matrix (F.word b) (F.word b) ℂ) (mat (F.wordUnit a))).submatrix id
          (wordNil (fun s => (F.code s).H) b).symm *ᵥ (fun q => 1 * n (wordAppend _ [] b q).2) := by
        rw [Matrix.mulVec_mulVec, e]
        rfl
    _ = wordKron (1 : Matrix (F.word b) (F.word b) ℂ) (mat (F.wordUnit a)) *ᵥ
          (fun q => n (wordAppend _ b [] q).1 * 1) := by
        funext p
        simp only [Matrix.mulVec, dotProduct, submatrix_apply, id]
        refine Fintype.sum_equiv (wordNil (fun s => (F.code s).H) b).symm _ _ fun q => ?_
        rw [wordAppend_nil, Equiv.apply_symm_apply, one_mul, mul_one]
        rfl
    _ = _ := k2

/-- **`(1 ⊗ x)(n ⊗ y)` is the crossing of `x ⊗ n` followed by the right multiplication by `y` on the second part**,
for codes on their whole spaces. -/
theorem rightMulM_append_mulVec_unitLeft (hc : ∀ s, (F.code s).P = 1) (b a : List σ) (n : F.word b → ℂ)
    (y x : F.word a → ℂ) :
    rightMulM (F.wordM (b ++ a)) (F.appVec b a n y) *ᵥ F.appVec b a (F.wordUnitVec b) x =
      wordKron (1 : Matrix (F.word b) (F.word b) ℂ) (rightMulM (F.wordM a) y) *ᵥ
        (mat (F.wordSwap a b) *ᵥ F.appVec a b x n) := by
  obtain ⟨C⟩ := F.nonempty_coords
  have ha := F.wordProj_eq_one hc a
  have hb := F.wordProj_eq_one hc b
  have hab := F.wordProj_eq_one hc (a ++ b)
  have hparts := F.rightMulM_append_parts b a n y
  have hU : rightMulM (F.wordM (b ++ a)) (F.appVec b a (F.wordUnitVec b) y) =
      wordKron (1 : Matrix (F.word b) (F.word b) ℂ) (rightMulM (F.wordM a) y) := by
    rw [rightMulM_append_unitLeft, mat_wordUnitRight, hb]
    rfl
  have hm := wordMul_of_read C (F.wordSwap a b) (wordSwapRead C a b) (read_wordSwap C a b)
  have hR := rightMulM_of_mul (F.wordSwap a b) hm (F.appVec a b (F.wordUnitVec a) n)
  rw [F.mat_wordSwap_unitLeft_mulVec hc a b n] at hR
  have hX : mat (F.wordSwap a b) *ᵥ F.appVec a b x (F.wordUnitVec b) = F.appVec b a (F.wordUnitVec b) x := by
    rw [mat_wordSwap_mulVec, ha, Matrix.one_mulVec]
  have hP : rightMulM (F.wordM (a ++ b)) (F.appVec a b (F.wordUnitVec a) n) *ᵥ F.appVec a b x (F.wordUnitVec b) =
      F.appVec a b x n := by
    funext i
    have h := F.wordMul_append_unitVecs a b x n i
    rw [hab, Matrix.one_mulVec] at h
    refine Eq.trans ?_ h
    simp only [Matrix.mulVec, dotProduct, rightMulM, Matrix.of_apply, wordPairMul, Matrix.submatrix_apply, id,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hL : rightMulM (F.wordM (b ++ a)) (F.appVec b a n (F.wordUnitVec a)) *ᵥ
      F.appVec b a (F.wordUnitVec b) x = mat (F.wordSwap a b) *ᵥ F.appVec a b x n := by
    rw [← hX, Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec, hP]
  show rightMulM (wordPairMul (mat (F.wordMul (b ++ a)))) (fun p => n (wordAppend _ b a p).1 * y (wordAppend _ b a p).2)
    *ᵥ _ = _
  rw [hparts, ← Matrix.mulVec_mulVec]
  erw [hL]
  rw [show rightMulM (wordPairMul (mat (F.wordMul (b ++ a))))
      (fun p => mat (F.wordUnit b) (wordAppend _ b a p).1 () * y (wordAppend _ b a p).2) =
      wordKron (1 : Matrix (F.word b) (F.word b) ℂ) (rightMulM (F.wordM a) y) from hU]

/-! ### The crossing of a word with one letter -/

/-- The cable of a code of the family over a word, as a carrier. -/
abbrev letterCodeCable (z : σ) (a : List σ) : Matrix ((F.code z).H × F.word a) (F.word a × (F.code z).H) ℂ :=
  (F.codeLetterCarrier z).cable a

/-- **The crossing of a word with one letter is the cable of the code of the letter over the word**, for codes on
their whole spaces. -/
theorem mat_wordSwap_single (hc : ∀ s, (F.code s).P = 1) (a : List σ) (z : σ) (h₁ : (F.code z).H) (pa qa : F.word a)
    (h : (F.code z).H) :
    mat (F.wordSwap a [z]) ((wordAppend _ [z] a).symm ((wordOne _ z).symm h₁, pa))
        ((wordAppend _ a [z]).symm (qa, (wordOne _ z).symm h)) = F.letterCodeCable z a (h₁, pa) (qa, h) := by
  rw [mat_wordSwap, F.wordProj_eq_one hc, F.wordProj_eq_one hc, Matrix.one_kronecker_one, Matrix.mul_one]
  show passageBlock ((F.codeWordCarrier [z]).cable a) pa qa ((h₁, ()) : F.word [z]) ((h, ()) : F.word [z]) = _
  rw [show (F.codeWordCarrier [z]).cable a = successiveCarrierPassage ((F.codeLetterCarrier z).cable a)
    ((Carrier.unitC F).cable a) from Carrier.cable_tensor _ _ a]
  refine (congrFun (congrFun (passageBlock_successiveCarrierPassage ((F.codeLetterCarrier z).cable a)
    ((Carrier.unitC F).cable a) pa qa) (h₁, ())) (h, ())).trans ?_
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single pa (fun k _ hk => by
    rw [Matrix.kroneckerMap_apply, cable_unitC_block]
    simp [Ne.symm hk]) (by simp)]
  rw [Matrix.kroneckerMap_apply, cable_unitC_block]
  simp [passageBlock]

/-- The vector of a single point. -/
abbrev wordPoint {X : Type} [DecidableEq X] (x : X) : X → ℂ := Pi.single x 1

/-- **The crossing of a word with one letter on two points** is the combination of the pairs of points given by the
cable of the code of the letter over the word, for codes on their whole spaces. -/
theorem mat_wordSwap_single_mulVec (hc : ∀ s, (F.code s).P = 1) (a : List σ) (z : σ) (q : F.word a)
    (h : (F.code z).H) :
    mat (F.wordSwap a [z]) *ᵥ F.appVec a [z] (wordPoint q) (wordPoint ((wordOne _ z).symm h)) =
      ∑ h₁, ∑ q₁, F.letterCodeCable z a (h₁, q₁) (q, h) • F.appVec [z] a (wordPoint ((wordOne _ z).symm h₁))
        (wordPoint q₁) := by
  funext r
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := (wordAppend (fun s => (F.code s).H) [z] a).symm.surjective r
  obtain ⟨h₁, rfl⟩ := (wordOne (fun s => (F.code s).H) z).symm.surjective r₁
  have hv : F.appVec a [z] (wordPoint q) (wordPoint ((wordOne _ z).symm h)) =
      wordPoint ((wordAppend _ a [z]).symm (q, (wordOne _ z).symm h)) := by
    funext t
    obtain ⟨⟨t₁, t₂⟩, rfl⟩ := (wordAppend (fun s => (F.code s).H) a [z]).symm.surjective t
    show wordPoint q (wordAppend _ a [z] ((wordAppend _ a [z]).symm (t₁, t₂))).1 *
      wordPoint ((wordOne _ z).symm h) (wordAppend _ a [z] ((wordAppend _ a [z]).symm (t₁, t₂))).2 = _
    simp only [wordPoint, Equiv.apply_symm_apply, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hv, Matrix.mulVec_single_one, Matrix.col_apply, F.mat_wordSwap_single hc, Finset.sum_apply,
    Finset.sum_eq_single h₁, Finset.sum_apply, Finset.sum_eq_single r₂]
  · simp [appVec, wordPoint]
  · intro q₁ _ hq
    simp [appVec, wordPoint, Pi.single_apply, Ne.symm hq]
  · simp
  · intro h' _ hh
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun q₁ _ => ?_
    simp [appVec, wordPoint, Pi.single_apply, Ne.symm hh]
  · simp

/-! ### The coproduct passing a word -/

/-- **The two legs of a vector passed by every letter of a word pass the cable over the word**: if each letter `s`
of `a` passes the left and then the right leg of `V`, leaving `V` beside the point of `s`, so does the cable of the
code over `a`. -/
theorem letterCodeCable_coproduct_pass (z : σ) (V : Matrix (F.code z).H (F.code z).H ℂ) :
    ∀ a : List σ, (∀ s ∈ a, ∀ p p₂ : (F.code s).H,
      ∑ p₁, passageBlock (F.T s z) p₁ p * V * (passageBlock (F.T s z) p₂ p₁)ᵀ = if p₂ = p then V else 0) →
      ∀ p p₂ : F.word a, ∑ p₁, passageBlock (F.letterCodeCable z a) p₁ p * V *
        (passageBlock (F.letterCodeCable z a) p₂ p₁)ᵀ =
        if p₂ = p then V else 0
  | [], _, p, p₂ => by
    have e : ∀ x y : F.word [], x = y := fun x y => rfl
    have : Unique (F.word []) := inferInstanceAs (Unique Unit)
    obtain rfl : p₂ = p := e p₂ p
    rw [Fintype.sum_unique]
    simp only [ite_true, eq_self_iff_true]
    simp only [letterCodeCable, Carrier.cable_nil_block, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  | s :: w, hs, ⟨u, us⟩, ⟨u₂, us₂⟩ => by
    have ih := letterCodeCable_coproduct_pass z V w fun t ht => hs t (List.mem_cons_of_mem s ht)
    have h0 := hs s (List.mem_cons_self)
    show ∑ p₁ : (F.code s).H × F.word w, _ = _
    rw [Fintype.sum_prod_type]
    simp only [letterCodeCable, Carrier.cable_cons_block, codeLetterCarrier_pass, Matrix.transpose_mul]
    have e : ∀ u₁ : (F.code s).H, ∑ us₁ : F.word w, passageBlock (F.T s z) u₁ u *
        passageBlock ((F.codeLetterCarrier z).cable w) us₁ us * V *
          ((passageBlock ((F.codeLetterCarrier z).cable w) us₂ us₁)ᵀ * (passageBlock (F.T s z) u₂ u₁)ᵀ) =
        passageBlock (F.T s z) u₁ u * (if us₂ = us then V else 0) * (passageBlock (F.T s z) u₂ u₁)ᵀ := by
      intro u₁
      rw [← ih us us₂, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun us₁ _ => ?_
      simp only [letterCodeCable, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun u₁ _ => e u₁]
    by_cases hus : us₂ = us
    · subst hus
      simp only [ite_true, eq_self_iff_true]
      rw [h0 u u₂]
      by_cases hu : u₂ = u
      · subst hu
        simp only [ite_true, eq_self_iff_true]
        split_ifs with hh
        · rfl
        · exact absurd rfl hh
      · have hne : ((u₂, us₂) : F.word (s :: w)) ≠ (u, us₂) := fun hh => by
          injection hh with h1 h2
          exact hu h1
        simp only [hu, ite_false]
        split_ifs with hh
        · exact absurd hh hne
        · rfl
    · have hne : ((u₂, us₂) : F.word (s :: w)) ≠ (u, us) := fun hh => by
        injection hh with h1 h2
        exact hus h2
      simp only [hus, ite_false, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]
      split_ifs with hh
      · exact absurd hh hne
      · rfl

/-- **The two legs of a vector passed by every letter of a word pass the cable over the word**, on the points. -/
theorem letterCodeCable_coproduct_pass_apply (z : σ) (v : (F.code z).H → (F.code z).H → ℂ) (a : List σ)
    (hv : ∀ s ∈ a, ∀ (h₁ h₂ : (F.code z).H) (p p₂ : (F.code s).H),
      ∑ h, ∑ h', ∑ p₁, v h h' * F.T s z (h₁, p₁) (p, h) * F.T s z (h₂, p₂) (p₁, h') =
        v h₁ h₂ * if p₂ = p then 1 else 0)
    (h₁ h₂ : (F.code z).H) (p p₂ : F.word a) :
    ∑ h, ∑ h', ∑ p₁, v h h' * F.letterCodeCable z a (h₁, p₁) (p, h) * F.letterCodeCable z a (h₂, p₂) (p₁, h') =
      v h₁ h₂ * if p₂ = p then 1 else 0 := by
  have conv : ∀ {S : Type} [Fintype S] [DecidableEq S] (P : Matrix ((F.code z).H × S) (S × (F.code z).H) ℂ)
      (p p₂ : S) (h₁ h₂ : (F.code z).H), (∑ p₁, passageBlock P p₁ p * Matrix.of v * (passageBlock P p₂ p₁)ᵀ) h₁ h₂ =
        ∑ h, ∑ h', ∑ p₁, v h h' * P (h₁, p₁) (p, h) * P (h₂, p₂) (p₁, h') := by
    intro S _ _ P p p₂ h₁ h₂
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, passageBlock, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p₁ _ => ?_
    ring
  have hw := F.letterCodeCable_coproduct_pass z (Matrix.of v) a (fun s hs p p₂ => by
    ext h₁ h₂
    have e := hv s hs h₁ h₂ p p₂
    have c := conv (F.T s z) p p₂ h₁ h₂
    rw [c, e]
    split_ifs <;> simp) p p₂
  have e := congrFun (congrFun hw h₁) h₂
  rw [conv] at e
  rw [e]
  split_ifs <;> simp

/-! ### Placements beside the second part -/

/-- A vector read as a column. -/
abbrev wordVecCol {X : Type} (v : X → ℂ) : Matrix X Unit ℂ := Matrix.of fun r _ => v r

/-- The vector of both parts of an appended word with given vectors on the two parts, as a matrix of a vector of the
first part beside the identity of the second. -/
def appPlaceV (b a : List σ) (n : F.word b → ℂ) : Matrix (F.word (b ++ a)) (F.word a) ℂ :=
  Matrix.of fun p q => n (wordAppend _ b a p).1 * (1 : Matrix (F.word a) (F.word a) ℂ) (wordAppend _ b a p).2 q

/-- **The placement of a vector of the first part of an appended word** beside the points of the second part and of
a carrier. -/
abbrev appPlace (Y : Type) [Fintype Y] [DecidableEq Y] (b a : List σ) (n : F.word b → ℂ) :
    Matrix (F.word (b ++ a) × Y) (F.word a × Y) ℂ :=
  F.appPlaceV b a n ⊗ₖ (1 : Matrix Y Y ℂ)

/-- The vector of a code diagram from one letter at a point of its code. -/
abbrev slotVec {z : σ} {b : List σ} (D : (⟨[z]⟩ : F.Diag) ⟶ ⟨b⟩) (h : (F.code z).H) : F.word b → ℂ :=
  fun r => mat D r ((wordOne _ z).symm h)

/-- The slot vector of a one-letter diagram is its matrix applied to a word point. -/
theorem slotVec_eq {z : σ} {b : List σ} (D : (⟨[z]⟩ : F.Diag) ⟶ ⟨b⟩) (h : (F.code z).H) :
    F.slotVec D h = mat D *ᵥ wordPoint ((wordOne _ z).symm h) := by
  funext r
  rw [Matrix.mulVec_single_one]
  rfl

/-- The Kronecker product of two maps of words on a vector of the two parts. -/
theorem wordKron_mulVec_appVec {u u' v v' : List σ} (A : Matrix (F.word u') (F.word u) ℂ)
    (B : Matrix (F.word v') (F.word v) ℂ) (n : F.word u → ℂ) (m : F.word v → ℂ) :
    wordKron A B *ᵥ F.appVec u v n m = F.appVec u' v' (A *ᵥ n) (B *ᵥ m) :=
  wordKron_mulVec_prod F A B n m

/-- The left multiplication by a column on a vector is the right multiplication by the vector on the column. -/
theorem leftAction_col_mulVec {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
    (u : Matrix X Unit ℂ) (w : X → ℂ) :
    frobeniusLeftAction m u *ᵥ w = rightMulM m w *ᵥ fun r => u r () := by
  have h := Fine.leftAction_mul_eq_frobRight_mul (m := m) u (wordVecCol w)
  funext i
  have e := congrFun (congrFun h i) ()
  simp only [Matrix.mul_apply, Matrix.of_apply] at e
  simp only [Matrix.mulVec, dotProduct]
  rw [e]
  rfl

/-- The columns of a placement after a matrix. -/
theorem appPlaceV_mul_apply (b a : List σ) (n : F.word b → ℂ) {Q : Type} (M : Matrix (F.word a) Q ℂ)
    (p : F.word (b ++ a)) (q : Q) :
    (F.appPlaceV b a n * M) p q = F.appVec b a n (fun t => M t q) p := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (wordAppend _ b a p).2]
  · simp [appPlaceV]
  · intro t _ ht
    simp [appPlaceV, Matrix.one_apply, Ne.symm ht]
  · simp

/-- The columns of a matrix after a placement. -/
theorem mul_appPlaceV_apply (b a : List σ) (n : F.word b → ℂ) (M : Matrix (F.word (b ++ a)) (F.word (b ++ a)) ℂ)
    (p : F.word (b ++ a)) (q : F.word a) :
    (M * F.appPlaceV b a n) p q = (M *ᵥ F.appVec b a n (wordPoint q)) p := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, appPlaceV, Matrix.of_apply, Matrix.one_apply,
    appVec, wordPoint, Pi.single_apply]

/-- **The left multiplication by the unit of the first part beside a point of the second, on the image of a code
diagram from one letter beside a point**: the point crosses the letter by the cable of its code, then multiplies on
the second part, for codes on their whole spaces. -/
theorem leftAction_unitLeft_slotVec (hc : ∀ s, (F.code s).P = 1) (b a : List σ) {z : σ}
    (D : (⟨[z]⟩ : F.Diag) ⟶ ⟨b⟩) (q p' : F.word a) (h : (F.code z).H) :
    frobeniusLeftAction (F.wordM (b ++ a)) (appCol b a (mat (F.wordUnit b)) (wordVecCol (wordPoint q))) *ᵥ
        F.appVec b a (F.slotVec D h) (wordPoint p') =
      ∑ h₁, ∑ q₁, F.letterCodeCable z a (h₁, q₁) (q, h) •
        F.appVec b a (F.slotVec D h₁)
          (frobeniusLeftAction (F.wordM a) (wordVecCol (wordPoint q₁)) *ᵥ wordPoint p') := by
  rw [leftAction_col_mulVec]
  have e1 := F.rightMulM_append_mulVec_unitLeft hc b a (F.slotVec D h) (wordPoint p') (wordPoint q)
  rw [show (fun r => appCol b a (mat (F.wordUnit b)) (wordVecCol (wordPoint q)) r ()) =
    F.appVec b a (F.wordUnitVec b) (wordPoint q) from rfl, e1]
  rw [F.slotVec_eq D h, F.mat_wordSwap_kron_mulVec hc a D, F.mat_wordSwap_single_mulVec hc a z q h,
    Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, F.wordKron_mulVec_appVec, Matrix.one_mulVec, ← F.slotVec_eq D h₁,
    F.wordKron_mulVec_appVec, Matrix.one_mulVec, leftAction_col_mulVec]
  rfl

/-- **The left multiplication by the unit of the first part beside a point of the second, on a placement**: the
point crosses the letter by the cable of its code, for codes on their whole spaces. -/
theorem leftAction_unitLeft_appPlaceV (hc : ∀ s, (F.code s).P = 1) (b a : List σ) {z : σ}
    (D : (⟨[z]⟩ : F.Diag) ⟶ ⟨b⟩) (q : F.word a) (h : (F.code z).H) :
    frobeniusLeftAction (F.wordM (b ++ a)) (appCol b a (mat (F.wordUnit b)) (wordVecCol (wordPoint q))) *
        F.appPlaceV b a (F.slotVec D h) =
      ∑ h₁, ∑ q₁, F.letterCodeCable z a (h₁, q₁) (q, h) •
        (F.appPlaceV b a (F.slotVec D h₁) * frobeniusLeftAction (F.wordM a) (wordVecCol (wordPoint q₁))) := by
  ext p p'
  rw [mul_appPlaceV_apply, F.leftAction_unitLeft_slotVec hc b a D q p' h, Matrix.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Matrix.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Matrix.smul_apply, Pi.smul_apply, appPlaceV_mul_apply]
  congr 2
  funext t
  rw [Matrix.mulVec_single_one]
  rfl

/-- The Kronecker product distributes over finite sums in the first factor. -/
theorem sum_kronecker_left {ι m n p r : Type} (s : Finset ι) (A : ι → Matrix m n ℂ) (B : Matrix p r ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext x y
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- **The left multiplication by the unit of the first part beside a point of the second, on a placement beside a
carrier**, for codes on their whole spaces. -/
theorem leftAction_unitLeft_appPlace (hc : ∀ s, (F.code s).P = 1) {Y : Type} [Fintype Y] [DecidableEq Y]
    (b a : List σ) {z : σ} (D : (⟨[z]⟩ : F.Diag) ⟶ ⟨b⟩) (q : F.word a) (h : (F.code z).H) :
    (frobeniusLeftAction (F.wordM (b ++ a)) (appCol b a (mat (F.wordUnit b)) (wordVecCol (wordPoint q))) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * F.appPlace Y b a (F.slotVec D h) =
      ∑ h₁, ∑ q₁, F.letterCodeCable z a (h₁, q₁) (q, h) •
        (F.appPlace Y b a (F.slotVec D h₁) * (frobeniusLeftAction (F.wordM a) (wordVecCol (wordPoint q₁)) ⊗ₖ
          (1 : Matrix Y Y ℂ))) := by
  rw [appPlace, ← Matrix.mul_kronecker_mul, Matrix.one_mul, F.leftAction_unitLeft_appPlaceV hc b a D q h,
    sum_kronecker_left]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [sum_kronecker_left]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The identity of the first part beside a matrix of the second part and a carrier, on a placement**, is the
placement after the matrix. -/
theorem regroup_mul_appPlace {Y : Type} [Fintype Y] [DecidableEq Y] (b a : List σ) (n : F.word b → ℂ)
    (A : Matrix (F.word a × Y) (F.word a × Y) ℂ) :
    ((1 : Matrix (F.word b) (F.word b) ℂ) ⊗ₖ A).submatrix (F.appRegroup b a Y) (F.appRegroup b a Y) *
        F.appPlace Y b a n = F.appPlace Y b a n * A := by
  ext ⟨p, y⟩ ⟨q, y'⟩
  have L : (((1 : Matrix (F.word b) (F.word b) ℂ) ⊗ₖ A).submatrix (F.appRegroup b a Y) (F.appRegroup b a Y) *
      F.appPlace Y b a n) (p, y) (q, y') = n (wordAppend _ b a p).1 * A ((wordAppend _ b a p).2, y) (q, y') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, ← (wordAppend (fun s => (F.code s).H) b a).symm.sum_comp,
      Fintype.sum_prod_type]
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
      Equiv.prodAssoc_apply, id, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, appPlaceV, Matrix.of_apply,
      Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]
  have R : (F.appPlace Y b a n * A) (p, y) (q, y') = n (wordAppend _ b a p).1 * A ((wordAppend _ b a p).2, y) (q, y')
      := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, appPlaceV, Matrix.of_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one,
      one_mul, mul_zero, zero_mul]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [L, R]

/-- A rearrangement of six sums. -/
theorem sum_rearrange_six {M : Type} [AddCommMonoid M] {A B C D E G : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype G] (f : A → B → C → D → E → G → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ c, ∑ e, ∑ g, ∑ a, ∑ b, ∑ d, f a b c d e g := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g
      = ∑ a, ∑ b, ∑ c, ∑ e, ∑ g, ∑ d, f a b c d e g := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ e, ∑ g, ∑ d, f a b c d e g :=
        (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, ∑ g, ∑ d, f a b c d e g :=
        Finset.sum_congr rfl fun c _ => (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ g, ∑ a, ∑ b, ∑ d, f a b c d e g :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
          (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

/-- **A vector of placements is central at the unit of the first part beside every column of the second**, for codes
on their whole spaces: `V = Σ v(h,h') (D e_h ⊗ Φ_{h'})` for a code diagram `D` from one letter `z` into the first part,
when the two legs of `v` pass every letter of the second part (`hv`) and the left multiplication by a point of the
second part on `Φ` is the cable of `z` followed by the right actions through the cable of the carrier (`hΦ`). -/
theorem wordCentral_unitLeft_of_pass (hc : ∀ s, (F.code s).P = 1) {Y Q : Type} [Fintype Y] [DecidableEq Y]
    (W : F.Carrier Y) (b a : List σ) {z : σ} (D : (⟨[z]⟩ : F.Diag) ⟶ ⟨b⟩)
    (v : (F.code z).H → (F.code z).H → ℂ) (Φ : (F.code z).H → Matrix (F.word a × Y) Q ℂ)
    (hv : ∀ s ∈ a, ∀ (h₁ h₂ : (F.code z).H) (p p₂ : (F.code s).H),
      ∑ h, ∑ h', ∑ p₁, v h h' * F.T s z (h₁, p₁) (p, h) * F.T s z (h₂, p₂) (p₁, h') =
        v h₁ h₂ * if p₂ = p then 1 else 0)
    (hΦ : ∀ (q₁ : F.word a) (h' : (F.code z).H),
      (frobeniusLeftAction (F.wordM a) (wordVecCol (wordPoint q₁)) ⊗ₖ (1 : Matrix Y Y ℂ)) * Φ h' =
        ∑ h₂, ∑ q₂, F.letterCodeCable z a (h₂, q₂) (q₁, h') • (cableAct W a (wordPoint q₂) * Φ h₂))
    (x : Matrix (F.word a) Unit ℂ) :
    F.WordCentral W (b ++ a) (∑ h, ∑ h', v h h' • (F.appPlace Y b a (F.slotVec D h) * Φ h'))
      (appCol b a (mat (F.wordUnit b)) x) := by
  have hx : appCol b a (mat (F.wordUnit b)) x =
      ∑ q, x q () • appCol b a (mat (F.wordUnit b)) (wordVecCol (wordPoint q)) := by
    ext r u
    cases u
    simp only [appCol, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, wordPoint, Pi.single_apply]
    rw [Finset.sum_eq_single (wordAppend _ b a r).2 (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp [mul_comm]
  rw [hx]
  refine wordCentral_sum _ _ fun q _ => wordCentral_smul _ ?_
  unfold WordCentral
  have hR : (W.cable (b ++ a))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (F.wordM (b ++ a))
      (fun r => appCol b a (mat (F.wordUnit b)) (wordVecCol (wordPoint q)) r ())) * W.cable (b ++ a) =
        ((1 : Matrix (F.word b) (F.word b) ℂ) ⊗ₖ cableAct W a (wordPoint q)).submatrix (F.appRegroup b a Y)
          (F.appRegroup b a Y) :=
    F.cableAct_unitLeft hc W b a (wordPoint q)
  rw [hR]
  set X : (F.code z).H → (F.code z).H → F.word a → Matrix (F.word (b ++ a) × Y) Q ℂ :=
    fun h₁ h₂ q₂ => F.appPlace Y b a (F.slotVec D h₁) * (cableAct W a (wordPoint q₂) * Φ h₂) with hX
  have hLHS : (frobeniusLeftAction (F.wordM (b ++ a)) (appCol b a (mat (F.wordUnit b)) (wordVecCol (wordPoint q))) ⊗ₖ
      (1 : Matrix Y Y ℂ)) * ∑ h, ∑ h', v h h' • (F.appPlace Y b a (F.slotVec D h) * Φ h') =
        ∑ h, ∑ h', ∑ h₁, ∑ q₁, ∑ h₂, ∑ q₂, (v h h' * F.letterCodeCable z a (h₁, q₁) (q, h) *
          F.letterCodeCable z a (h₂, q₂) (q₁, h')) • X h₁ h₂ q₂ := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, F.leftAction_unitLeft_appPlace hc b a D q h, Matrix.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_assoc, hΦ q₁ h', Matrix.mul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Matrix.mul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Matrix.mul_smul, smul_smul, smul_smul, hX]
  have hRHS : ((1 : Matrix (F.word b) (F.word b) ℂ) ⊗ₖ cableAct W a (wordPoint q)).submatrix (F.appRegroup b a Y)
      (F.appRegroup b a Y) * ∑ h, ∑ h', v h h' • (F.appPlace Y b a (F.slotVec D h) * Φ h') =
        ∑ h₁, ∑ h₂, v h₁ h₂ • X h₁ h₂ q := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, regroup_mul_appPlace, Matrix.mul_assoc]
  rw [hLHS, hRHS, sum_rearrange_six]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single q]
  · rw [F.letterCodeCable_coproduct_pass_apply z v a hv h₁ h₂ q q]
    simp
  · intro q₂ _ hq
    rw [F.letterCodeCable_coproduct_pass_apply z v a hv h₁ h₂ q q₂]
    simp [hq]
  · simp

end FrobCodeFamily

/-! ### The word vector of a copy form as placements -/

namespace FrameChain

open SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {b : List (σ ⊕ τ)}

/-- **The tuples of the opening on the old word**: the decompression of a tuple coordinate, read on the points of the
old word. -/
def oldIota : Matrix ((F.toFrob.sum G M).word (oldWord τ O.sort)) (Fin O.k) ℂ :=
  Matrix.of fun p ξ => O.res.ι (tupWord F G M O.sort p) ξ

/-- **The tuples of the opening beside a column of the new word are the placement of the column after the
decompression of the tuples.** -/
theorem placeMatN_kronecker {Z : Type} [Fintype Z] [DecidableEq Z] (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) :
    placeMatN F G M O n ⊗ₖ (1 : Matrix Z Z ℂ) =
      (F.toFrob.sum G M).appPlace Z b (oldWord τ O.sort) (fun r => n r ()) *
        (oldIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  rw [appPlace, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1
  ext p ξ
  rw [appPlaceV_mul_apply]
  rfl

/-- **The word vector of a copy form as placements**: `Σ_j a_j (n_j ⊗ (ι ⊗ 1) f_j(u ⊗ 1))`. -/
theorem copyWordVec_eq_place {Y Z J : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype J]
    (a : J → ℂ) (n : J → Matrix ((F.toFrob.sum G M).word b) Unit ℂ) (f : J → Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ) :
    copyWordVec F G M O a n f = ∑ j, a j • ((F.toFrob.sum G M).appPlace Z b (oldWord τ O.sort) (fun r => n j r ()) *
      ((oldIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) * (f j * (O.res.unitCol ⊗ₖ (1 : Matrix Y Y ℂ))))) := by
  unfold copyWordVec
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [placeMatN_kronecker, Matrix.mul_assoc]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
