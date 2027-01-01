module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedFamily
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Core.ProbeHalfBraidReversed
public import SymPlGH.Evaluation.Frames.CableBraid

/-!
# The pins of an opened word passing the words of another

In the proof of Lemma 15.17 the relative crossing of Lemma 15.16 between X^1 and Y^2 is transported through the
product of the bundles; it is the restriction to the realisation of the second object of the passage of the first
through the physical word; the unitary `X_ ⊗ Y_ → U_K(X^1 ⊗_K Y^2)` is obtained from the old one by the inverse
passages.

The opened word of a code passes the opened word of another first through its pins, by the inverse of the passage of
the pins through the first opened word, and then through its letters. Read over two independent slot pairs, the pins
of the second word are moved behind the words, the first opened word is cabled through the letters, and its pins are
moved back in front. When the cable is natural for the passages of the pins (old naturality), the two agree after the
pins of the second word are carried around the first opened word (`openedCable_eq_read`).

The passage of the pins through a letter exchanges the passages of an opened word through the letter and through the
pins (`pins_letter_swap`, from the half-braid of the joint code of the pins), also beside a further word
(`successive_swap_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open scoped Kronecker

section Algebra

variable {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **A successive passage is the passage through the first carrier followed by the passage through the second**,
each beside the other carrier. -/
theorem successiveCarrierPassage_eq_mul (c : Matrix (X × U) (U × X) ℂ) (d : Matrix (Y × U) (U × Y) ℂ) :
    successiveCarrierPassage c d =
      ((1 : Matrix X X ℂ) ⊗ₖ d).submatrix (Equiv.prodAssoc X Y U) id *
        (c ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X U Y).symm (Equiv.prodAssoc U X Y).symm := by
  ext ⟨⟨x₁, y₁⟩, u₁⟩ ⟨u₀, x₀, y₀⟩
  rw [successiveCarrierPassage_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x₁]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single y₀]
    · simp [Matrix.one_apply, mul_comm]
    · intro y _ hy
      simp [Matrix.one_apply, hy]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · intro x _ hx
    simp [Matrix.one_apply, Ne.symm hx]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- A matrix reindexed on its rows along an equivalence keeps its Gram matrix. -/
theorem submatrix_left_gram {Z W : Type} [Fintype Z] (M : Matrix Z W ℂ) (e : X ≃ Z) :
    (M.submatrix e id)ᴴ * M.submatrix e id = Mᴴ * M := by
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_id_id (Mᴴ * M), ← Matrix.submatrix_mul_equiv _ _ _ e]

/-- Reindexing the rows of a product reindexes the rows of its first factor. -/
theorem submatrix_rows_mul_eq {Z W V : Type} [Fintype W] (M : Matrix Z W ℂ) (N : Matrix W V ℂ) (e : X → Z) :
    (M * N).submatrix e id = M.submatrix e id * N := by
  ext i j
  simp [Matrix.mul_apply]

/-- The successive passage through a carrier and then a product of two carriers, as the passage through the product
of the first two and then the third. -/
theorem successiveCarrierPassage_assoc' {Z : Type} [Fintype Z] [DecidableEq Z] (c : Matrix (X × U) (U × X) ℂ)
    (d : Matrix (Y × U) (U × Y) ℂ) (e : Matrix (Z × U) (U × Z) ℂ) :
    successiveCarrierPassage c (successiveCarrierPassage d e) =
      (successiveCarrierPassage (successiveCarrierPassage c d) e).submatrix
        (Prod.map (Equiv.prodAssoc X Y Z).symm id) (Prod.map id (Equiv.prodAssoc X Y Z).symm) := by
  rw [successiveCarrierPassage_assocReindex, Matrix.submatrix_submatrix]
  ext ⟨⟨x, y, z⟩, u⟩ ⟨u', x', y', z'⟩
  simp

/-- The blocks of a successive passage commute with a map of the first carrier beside the second when the blocks of
the passages through the first carrier do. -/
theorem successive_blocks_left {X' Z : Type} [Fintype X'] [DecidableEq X'] [Fintype Z] [DecidableEq Z]
    (M₀ : Matrix (X × U) (U × X) ℂ) (M₁ : Matrix (X' × U) (U × X') ℂ) (N : Matrix (Z × U) (U × Z) ℂ)
    (Yc : Matrix X' X ℂ) (h : ∀ a b, passageBlock M₁ a b * Yc = Yc * passageBlock M₀ a b) (a b : U) :
    passageBlock (successiveCarrierPassage M₁ N) a b * (Yc ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (Yc ⊗ₖ (1 : Matrix Z Z ℂ)) * passageBlock (successiveCarrierPassage M₀ N) a b := by
  simp only [passageBlock_successiveCarrierPassage]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.one_mul]

/-- **A letter and the pins exchanged beside a word**: if the passage `c` of the pins through a letter intertwines the
passages of an object through the letter and through the pins, taken in the two orders, then the pins moved forward
across the letter beside a word intertwine the passages of the object through the pins, the letter and the word, with
the letter taken last among the first two or first. -/
theorem successive_swap_word {A Yl W : Type} [Fintype A] [DecidableEq A] [Fintype Yl] [DecidableEq Yl] [Fintype W]
    [DecidableEq W] (pS : Matrix (A × U) (U × A) ℂ) (pa : Matrix (Yl × U) (U × Yl) ℂ) (L : Matrix (W × U) (U × W) ℂ)
    (c : Matrix (Yl × A) (A × Yl) ℂ)
    (hswap : successiveCarrierPassage pa pS * ((1 : Matrix U U ℂ) ⊗ₖ c) =
      (c ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage pS pa) :
    (Fine.passInMat c W ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage pS (successiveCarrierPassage pa L) =
      successiveCarrierPassage pa (successiveCarrierPassage pS L) * ((1 : Matrix U U ℂ) ⊗ₖ Fine.passInMat c W) := by
  have hE := (matrixCarrierNaturality_iff_block (successiveCarrierPassage (successiveCarrierPassage pS pa) L)
    (successiveCarrierPassage (successiveCarrierPassage pa pS) L) (c ⊗ₖ (1 : Matrix W W ℂ))).mpr
    (successive_blocks_left _ _ L c ((matrixCarrierNaturality_iff_block _ _ _).mp hswap))
  have h1 : Fine.passInMat c W ⊗ₖ (1 : Matrix U U ℂ) =
      ((c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix U U ℂ)).submatrix (Prod.map (Equiv.prodAssoc Yl A W).symm id)
        (Prod.map (Equiv.prodAssoc A Yl W).symm id) := by
    ext ⟨⟨y, a, w⟩, u⟩ ⟨⟨a', y', w'⟩, u'⟩
    simp [Fine.passInMat, Matrix.kroneckerMap_apply]
  have h2 : (1 : Matrix U U ℂ) ⊗ₖ Fine.passInMat c W =
      ((1 : Matrix U U ℂ) ⊗ₖ (c ⊗ₖ (1 : Matrix W W ℂ))).submatrix (Prod.map id (Equiv.prodAssoc Yl A W).symm)
        (Prod.map id (Equiv.prodAssoc A Yl W).symm) := by
    ext ⟨u, y, a, w⟩ ⟨u', a', y', w'⟩
    simp [Fine.passInMat, Matrix.kroneckerMap_apply]
  rw [h1, h2, successiveCarrierPassage_assoc' pS pa L, successiveCarrierPassage_assoc' pa pS L,
    ← Matrix.submatrix_mul _ _ _ (Prod.map (Equiv.prodAssoc A Yl W).symm id) _
      ((Equiv.prodAssoc A Yl W).symm.prodCongr (Equiv.refl U)).bijective,
    ← Matrix.submatrix_mul _ _ _ (Prod.map id (Equiv.prodAssoc Yl A W).symm) _
      ((Equiv.refl U).prodCongr (Equiv.prodAssoc Yl A W).symm).bijective, hE]

end Algebra

section OpenedCable

variable {A Ws Wt : Type} [Fintype A] [DecidableEq A] [Fintype Ws] [DecidableEq Ws] [Fintype Wt] [DecidableEq Wt]

/-- **The opened cable from the reading over two slot pairs** (Lemma 15.17, proofs of (a) and (b)). Let `cT` be the
passage of the pins through the letters of the second word, `pS` the passage of the pins through the first opened
word `A × Ws`, and `L` the cable of the first opened word through the letters of the second, natural for the passages
of the pins. Read over two slot pairs, the second pins pass behind the letters (`Q`), the first opened word is cabled
through the letters and its pins moved back in front (`(passInMat cT Ws)ᴴ * L`). Carrying the second pins around the
first opened word and the letters (`Φ`), this is the opened cable: the first opened word passes the second pins by
the inverse of their passage, and then the letters. -/
theorem openedCable_eq_read (cT : Matrix (Wt × A) (A × Wt) ℂ) (pS : Matrix ((A × Ws) × A) (A × (A × Ws)) ℂ)
    (L : Matrix (Wt × (A × Ws)) ((A × Ws) × Wt) ℂ) (hcT : cT * cTᴴ = 1) (hcT' : cTᴴ * cT = 1)
    (hpS : pS * pSᴴ = 1) (hpS' : pSᴴ * pS = 1)
    (hL : successiveCarrierPassage cT pS * ((1 : Matrix A A ℂ) ⊗ₖ L) =
      (L ⊗ₖ (1 : Matrix A A ℂ)) * successiveCarrierPassage pS cT) :
    successiveCarrierPassage pSᴴ L =
      (((Fine.passInMat cT Ws)ᴴ ⊗ₖ (1 : Matrix A A ℂ)) *
          (successiveCarrierPassage cT pS).submatrix id (Equiv.prodAssoc A Wt (A × Ws)))ᴴ *
        (((Fine.passInMat cT Ws)ᴴ * L) ⊗ₖ (1 : Matrix A A ℂ)) *
        ((1 : Matrix (A × Ws) (A × Ws) ℂ) ⊗ₖ cT).submatrix (Equiv.prodAssoc (A × Ws) Wt A) id := by
  obtain ⟨u1, u2⟩ := successiveCarrierPassage_unitary cT pS hcT' hcT hpS' hpS
  obtain ⟨v1, v2⟩ := successiveCarrierPassage_unitary pS cT hpS' hpS hcT' hcT
  -- the naturality of the cable, solved for the cable beside the pins
  have hL' : (successiveCarrierPassage cT pS)ᴴ * (L ⊗ₖ (1 : Matrix A A ℂ)) =
      ((1 : Matrix A A ℂ) ⊗ₖ L) * (successiveCarrierPassage pS cT)ᴴ := by
    have e := congrArg (fun M => (successiveCarrierPassage cT pS)ᴴ * M * (successiveCarrierPassage pS cT)ᴴ) hL
    simp only [← Matrix.mul_assoc] at e
    rw [u1, Matrix.one_mul, Matrix.mul_assoc _ (successiveCarrierPassage pS cT), v2, Matrix.mul_one] at e
    exact e.symm
  -- the second pins pass the letters: the first factor of the successive passage through `A × Ws` and the letters
  have hQ : (successiveCarrierPassage pS cT)ᴴ *
      ((1 : Matrix (A × Ws) (A × Ws) ℂ) ⊗ₖ cT).submatrix (Equiv.prodAssoc (A × Ws) Wt A) id =
      ((pS ⊗ₖ (1 : Matrix Wt Wt ℂ)).submatrix (Equiv.prodAssoc (A × Ws) A Wt).symm
        (Equiv.prodAssoc A (A × Ws) Wt).symm)ᴴ := by
    rw [successiveCarrierPassage_eq_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, submatrix_left_gram,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hcT', Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.mul_one]
  have hP : Fine.passInMat cT Ws * (Fine.passInMat cT Ws)ᴴ = 1 := Fine.passInMat_mul_adj cT hcT
  -- the pins of the first word moved back in front cancel against their passage in the carrying of the second pins
  have h1 : (((Fine.passInMat cT Ws)ᴴ ⊗ₖ (1 : Matrix A A ℂ)) *
      (successiveCarrierPassage cT pS).submatrix id (Equiv.prodAssoc A Wt (A × Ws)))ᴴ *
      (((Fine.passInMat cT Ws)ᴴ * L) ⊗ₖ (1 : Matrix A A ℂ)) =
      ((successiveCarrierPassage cT pS)ᴴ * (L ⊗ₖ (1 : Matrix A A ℂ))).submatrix
        (Equiv.prodAssoc A Wt (A × Ws)) id := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hP,
      Matrix.one_mul, Matrix.one_mul, Matrix.conjTranspose_submatrix, submatrix_rows_mul_eq]
  have h2 := successiveCarrierPassage_eq_mul pSᴴ L
  rw [h1, hL', submatrix_rows_mul_eq, Matrix.mul_assoc, hQ, h2, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- **The base change of two opened words** in abstract coordinates: the second pins are moved back across the first
word by the inverse of their passage `cS` through it. -/
def pinChange (cS : Matrix (Ws × A) (A × Ws) ℂ) :
    Matrix ((A × A) × (Ws × Wt)) ((A × Ws) × (A × Wt)) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ (cSᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ))).submatrix
    (fun p => (p.1.1, ((p.1.2, p.2.1), p.2.2))) (fun p => (p.1.1, ((p.1.2, p.2.1), p.2.2)))

/-- **The second pins moved behind the word** of a tensor of two words, in abstract coordinates: the passage of the
second pins through the word. -/
def pinBehind (c : Matrix (Ws × A) (A × Ws) ℂ) : Matrix ((A × Ws) × A) ((A × A) × Ws) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ c).submatrix (Equiv.prodAssoc A Ws A) (Equiv.prodAssoc A A Ws)

/-- For an isometric pin passage (`cSᴴ cS = 1`), the pin change is a coisometry. -/
theorem pinChange_unitary (cS : Matrix (Ws × A) (A × Ws) ℂ) (hcS : cSᴴ * cS = 1) :
    pinChange (Wt := Wt) cS * (pinChange (Wt := Wt) cS)ᴴ = 1 := by
  unfold pinChange
  rw [Matrix.conjTranspose_submatrix]
  have e1 : (fun p : (A × Ws) × (A × Wt) => (p.1.1, ((p.1.2, p.2.1), p.2.2))) =
      ⇑((Equiv.prodAssoc A Ws (A × Wt)).trans ((Equiv.refl A).prodCongr (Equiv.prodAssoc Ws A Wt).symm)) := by
    funext p
    rfl
  rw [e1, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcS, Matrix.one_mul, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  ext ⟨⟨a, a'⟩, w, w'⟩ ⟨⟨b, b'⟩, v, v'⟩
  simp [Matrix.one_apply, Prod.ext_iff, and_comm, and_assoc, and_left_comm]

/-- For a coisometric pin passage `cS`, the pin behind the successive passage of `cS` and `cT`,
    times the pin change of `cS`, has the entries of `1 ⊗ cT`, reindexed. -/
theorem pinBehind_pinChange_entry (cS : Matrix (Ws × A) (A × Ws) ℂ) (cT : Matrix (Wt × A) (A × Wt) ℂ)
    (hcS : cS * cSᴴ = 1) (a : A) (w : Ws) (w' : Wt) (a' : A) (b : A) (v : Ws) (b' : A) (v' : Wt) :
    (pinBehind (successiveCarrierPassage cS cT) * pinChange (Wt := Wt) cS :
      Matrix ((A × (Ws × Wt)) × A) ((A × Ws) × (A × Wt)) ℂ) ((a, (w, w')), a') ((b, v), (b', v')) =
      (((1 : Matrix (A × Ws) (A × Ws) ℂ) ⊗ₖ cT).submatrix (Equiv.prodAssoc (A × Ws) Wt A) id).submatrix
        (fun p : (A × (Ws × Wt)) × A => (((p.1.1, p.1.2.1), p.1.2.2), p.2)) id ((a, (w, w')), a')
          ((b, v), (b', v')) := by
  have hS : ∀ x y, (∑ p : A × Ws, cS x p * star (cS y p)) = if x = y then 1 else 0 := by
    intro x y
    have := congrFun (congrFun hcS x) y
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [pinBehind, pinChange, Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, successiveCarrierPassage_apply, Matrix.conjTranspose_apply]
  have key : (∑ x₁ : A, ∑ x₂ : Ws, (∑ h, cS (w, h) (x₁, x₂) * cT (w', a') (h, v')) * star (cS (v, b') (x₁, x₂))) =
      if w = v then cT (w', a') (b', v') else 0 := by
    calc (∑ x₁ : A, ∑ x₂ : Ws, (∑ h, cS (w, h) (x₁, x₂) * cT (w', a') (h, v')) * star (cS (v, b') (x₁, x₂)))
        = ∑ p : A × Ws, ∑ h, cT (w', a') (h, v') * (cS (w, h) p * star (cS (v, b') p)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun h _ => by ring
      _ = ∑ h, cT (w', a') (h, v') * ∑ p : A × Ws, cS (w, h) p * star (cS (v, b') p) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun h _ => by rw [Finset.mul_sum]
      _ = ∑ h, cT (w', a') (h, v') * (if (w, h) = (v, b') then 1 else 0) := by simp only [hS]
      _ = if w = v then cT (w', a') (b', v') else 0 := by
          by_cases hw : w = v
          · subst hw
            simp
          · simp [hw]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, one_mul]
  have inner : ∀ (x₁ : A) (x₂ : Ws), (∑ x₃ : Wt, (∑ h, cS (w, h) (x₁, x₂) * cT (w', a') (h, x₃)) *
        ((if a = b then (1 : ℂ) else 0) * (star (cS (v, b') (x₁, x₂)) * if x₃ = v' then 1 else 0))) =
      (if a = b then 1 else 0) * ((∑ h, cS (w, h) (x₁, x₂) * cT (w', a') (h, v')) * star (cS (v, b') (x₁, x₂))) := by
    intro x₁ x₂
    rw [Finset.sum_eq_single v' (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true, mul_one]
    ring
  simp only [inner]
  rw [show (∑ x₁ : A, ∑ x₂ : Ws, (if a = b then (1 : ℂ) else 0) * ((∑ h, cS (w, h) (x₁, x₂) * cT (w', a') (h, v')) *
      star (cS (v, b') (x₁, x₂)))) = (if a = b then (1 : ℂ) else 0) * (∑ x₁ : A, ∑ x₂ : Ws,
      (∑ h, cS (w, h) (x₁, x₂) * cT (w', a') (h, v')) * star (cS (v, b') (x₁, x₂))) by simp only [Finset.mul_sum], key]
  by_cases hab : a = b
  · subst hab
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  · simp [hab]

/-- For a coisometric pin passage (`cS cSᴴ = 1`), the pin change is an isometry. -/
theorem pinChange_unitary' (cS : Matrix (Ws × A) (A × Ws) ℂ) (hcS : cS * cSᴴ = 1) :
    (pinChange (Wt := Wt) cS)ᴴ * pinChange (Wt := Wt) cS = 1 := by
  unfold pinChange
  rw [Matrix.conjTranspose_submatrix]
  have e1 : (fun p : (A × A) × (Ws × Wt) => (p.1.1, ((p.1.2, p.2.1), p.2.2))) =
      ⇑((Equiv.prodAssoc A A (Ws × Wt)).trans ((Equiv.refl A).prodCongr (Equiv.prodAssoc A Ws Wt).symm)) := by
    funext p
    rfl
  rw [e1, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcS, Matrix.one_mul, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  ext ⟨⟨a, w⟩, a', v⟩ ⟨⟨b, w'⟩, b', v'⟩
  simp [Matrix.one_apply, Prod.ext_iff, and_comm, and_assoc, and_left_comm]

/-- **The second pins carried behind both words after the base change pass only the second word.** -/
theorem pinBehind_pinChange (cS : Matrix (Ws × A) (A × Ws) ℂ) (cT : Matrix (Wt × A) (A × Wt) ℂ)
    (hcS : cS * cSᴴ = 1) :
    pinBehind (successiveCarrierPassage cS cT) * pinChange (Wt := Wt) cS =
      (((1 : Matrix (A × Ws) (A × Ws) ℂ) ⊗ₖ cT).submatrix (Equiv.prodAssoc (A × Ws) Wt A) id).submatrix
        (fun p : (A × (Ws × Wt)) × A => (((p.1.1, p.1.2.1), p.1.2.2), p.2)) id := by
  ext ⟨⟨a, w, w'⟩, a'⟩ ⟨⟨b, v⟩, ⟨b', v'⟩⟩
  exact pinBehind_pinChange_entry cS cT hcS a w w' a' b v b' v'

/-- **The first pins moved back across the second opened word**, in abstract coordinates: the inverse of the passage
`pT` of the first pins through the second opened word `A × Wt`, beside the first word. -/
def pinsBack (pT : Matrix ((A × Wt) × A) (A × (A × Wt)) ℂ) :
    Matrix ((A × A) × (Wt × Ws)) ((A × Wt) × (A × Ws)) ℂ :=
  (pTᴴ ⊗ₖ (1 : Matrix Ws Ws ℂ)).submatrix (fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2))
    (fun p => ((p.1, p.2.1), p.2.2))

/-- Given the exchange relation between `κ` and `cT` and a self-adjoint `κ`, the entrywise sum of
    `conj (cT) · cT · κ` equals the sum of `cT · conj (κ · cT)` over the inner indices. -/
theorem pinCarry_core (cT : Matrix (Wt × A) (A × Wt) ℂ) (κ : Matrix (A × A) (A × A) ℂ)
    (hY : successiveCarrierPassage κ cT * ((1 : Matrix A A ℂ) ⊗ₖ cTᴴ) =
      (cTᴴ ⊗ₖ (1 : Matrix A A ℂ)) * successiveCarrierPassage cT κ)
    (hκ : κᴴ = κ) (a' : A) (t' : Wt) (g : A) (ut : A) (t'' : Wt) (us : A) :
    (∑ x : Wt, ∑ x₁ : A, star (cT (x, x₁) (a', t')) * ∑ x₄ : A, cT (x, x₄) (ut, t'') * κ (x₁, g) (x₄, us)) =
      ∑ x₁ : A, ∑ x₂ : Wt, cT (t', g) (x₁, x₂) * star (∑ m : A, κ (ut, m) (a', x₁) * cT (t'', us) (m, x₂)) := by
  have e := congrFun (congrFun hY ((a', t'), g)) (ut, (t'', us))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    successiveCarrierPassage_apply, Matrix.one_apply] at e
  have hκ' : ∀ i j, star (κ j i) = κ i j := fun i j => by
    have := congrFun (congrFun hκ i) j
    simpa only [Matrix.conjTranspose_apply] using this
  have hR : (∑ x : Wt, ∑ x_1 : A, ∑ x_2 : A, (star (cT (x, x_1) (a', t')) * if g = x_2 then (1 : ℂ) else 0) *
      ∑ h, cT (x, h) (ut, t'') * κ (x_1, x_2) (h, us)) =
      ∑ x : Wt, ∑ x₁ : A, star (cT (x, x₁) (a', t')) * ∑ x₄ : A, cT (x, x₄) (ut, t'') * κ (x₁, g) (x₄, us) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single g (fun y _ hy => by simp [Ne.symm hy]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hL : (∑ x : A, ∑ x_1 : A, ∑ x_2 : Wt, (∑ h, κ (a', h) (x, x_1) * cT (t', g) (h, x_2)) *
      ((if x = ut then (1 : ℂ) else 0) * star (cT (t'', us) (x_1, x_2)))) =
      ∑ x₁ : A, ∑ x₂ : Wt, cT (t', g) (x₁, x₂) * star (∑ m : A, κ (ut, m) (a', x₁) * cT (t'', us) (m, x₂)) := by
    rw [Finset.sum_eq_single ut (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true, one_mul, star_sum, star_mul', hκ', Finset.mul_sum, Finset.sum_mul]
    calc (∑ m : A, ∑ x₂ : Wt, ∑ h : A, κ (a', h) (ut, m) * cT (t', g) (h, x₂) * star (cT (t'', us) (m, x₂)))
        = ∑ x₂ : Wt, ∑ m : A, ∑ h : A, κ (a', h) (ut, m) * cT (t', g) (h, x₂) * star (cT (t'', us) (m, x₂)) :=
          Finset.sum_comm
      _ = ∑ x₂ : Wt, ∑ h : A, ∑ m : A, κ (a', h) (ut, m) * cT (t', g) (h, x₂) * star (cT (t'', us) (m, x₂)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h : A, ∑ x₂ : Wt, ∑ m : A, κ (a', h) (ut, m) * cT (t', g) (h, x₂) * star (cT (t'', us) (m, x₂)) :=
          Finset.sum_comm
      _ = ∑ h : A, ∑ x₂ : Wt, ∑ m : A, cT (t', g) (h, x₂) * (κ (a', h) (ut, m) * star (cT (t'', us) (m, x₂))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← hR, ← e, hL]

/-- Carrying the pins through two successive passages factors through the pins of each. -/
theorem pinCarry_eq (cT : Matrix (Wt × A) (A × Wt) ℂ) (cS : Matrix (Ws × A) (A × Ws) ℂ)
    (κ : Matrix (A × A) (A × A) ℂ)
    (hY : successiveCarrierPassage κ cT * ((1 : Matrix A A ℂ) ⊗ₖ cTᴴ) =
      (cTᴴ ⊗ₖ (1 : Matrix A A ℂ)) * successiveCarrierPassage cT κ)
    (hκ : κᴴ = κ) :
    ((Fine.passInMat cT Ws)ᴴ ⊗ₖ (1 : Matrix A A ℂ)) *
        (successiveCarrierPassage cT (successiveCarrierPassage κ cS)).submatrix id
          (Equiv.prodAssoc A Wt (A × Ws)) =
      pinBehind (successiveCarrierPassage cT cS) * pinsBack (Ws := Ws) (successiveCarrierPassage κ cT) := by
  ext ⟨⟨a', t', s'⟩, a₂'⟩ ⟨⟨ut, t''⟩, ⟨us, s''⟩⟩
  simp only [pinBehind, pinsBack, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Fine.passInMat, Matrix.of_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, successiveCarrierPassage_apply, Matrix.one_apply, id_eq]
  have hL : (∑ x : Wt, ∑ x_1 : A, ∑ x_2 : Ws, ∑ x_3 : A,
      (star (cT (x, x_1) (a', t') * if x_2 = s' then (1 : ℂ) else 0) * if a₂' = x_3 then (1 : ℂ) else 0) *
        ∑ x_4 : A, cT (x, x_4) (ut, t'') * ∑ h : A, κ (x_1, h) (x_4, us) * cS (x_2, x_3) (h, s'')) =
      ∑ g : A, cS (s', a₂') (g, s'') *
        (∑ x : Wt, ∑ x₁ : A, star (cT (x, x₁) (a', t')) * ∑ x₄ : A, cT (x, x₄) (ut, t'') * κ (x₁, g) (x₄, us)) := by
    calc (∑ x : Wt, ∑ x_1 : A, ∑ x_2 : Ws, ∑ x_3 : A,
          (star (cT (x, x_1) (a', t') * if x_2 = s' then (1 : ℂ) else 0) * if a₂' = x_3 then (1 : ℂ) else 0) *
            ∑ x_4 : A, cT (x, x_4) (ut, t'') * ∑ h : A, κ (x_1, h) (x_4, us) * cS (x_2, x_3) (h, s''))
        = ∑ x : Wt, ∑ x₁ : A, ∑ x₄ : A, ∑ g : A,
            star (cT (x, x₁) (a', t')) * (cT (x, x₄) (ut, t'') * (κ (x₁, g) (x₄, us) * cS (s', a₂') (g, s''))) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_eq_single s' (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single a₂' (fun y _ hy => by simp [Ne.symm hy]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [ite_true, mul_one, Finset.mul_sum]
      _ = ∑ x : Wt, ∑ x₁ : A, ∑ g : A, ∑ x₄ : A,
            star (cT (x, x₁) (a', t')) * (cT (x, x₄) (ut, t'') * (κ (x₁, g) (x₄, us) * cS (s', a₂') (g, s''))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Wt, ∑ g : A, ∑ x₁ : A, ∑ x₄ : A,
            star (cT (x, x₁) (a', t')) * (cT (x, x₄) (ut, t'') * (κ (x₁, g) (x₄, us) * cS (s', a₂') (g, s''))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ g : A, ∑ x : Wt, ∑ x₁ : A, ∑ x₄ : A,
            star (cT (x, x₁) (a', t')) * (cT (x, x₄) (ut, t'') * (κ (x₁, g) (x₄, us) * cS (s', a₂') (g, s''))) :=
          Finset.sum_comm
      _ = ∑ g : A, cS (s', a₂') (g, s'') *
            (∑ x : Wt, ∑ x₁ : A, star (cT (x, x₁) (a', t')) * ∑ x₄ : A, cT (x, x₄) (ut, t'') * κ (x₁, g) (x₄, us)) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hR : (∑ x : A, ∑ x_1 : A, ∑ x_2 : Wt, ∑ x_3 : Ws,
      ((if a' = x then (1 : ℂ) else 0) * ∑ k : A, cT (t', k) (x_1, x_2) * cS (s', a₂') (k, x_3)) *
        (star (∑ m : A, κ (ut, m) (x, x_1) * cT (t'', us) (m, x_2)) * if x_3 = s'' then (1 : ℂ) else 0)) =
      ∑ g : A, cS (s', a₂') (g, s'') *
        ∑ x₁ : A, ∑ x₂ : Wt, cT (t', g) (x₁, x₂) * star (∑ m : A, κ (ut, m) (a', x₁) * cT (t'', us) (m, x₂)) := by
    rw [Finset.sum_eq_single a' (fun y _ hy => by simp [Ne.symm hy]) (fun h => absurd (Finset.mem_univ _) h)]
    calc (∑ x_1 : A, ∑ x_2 : Wt, ∑ x_3 : Ws,
          ((if a' = a' then (1 : ℂ) else 0) * ∑ k : A, cT (t', k) (x_1, x_2) * cS (s', a₂') (k, x_3)) *
            (star (∑ m : A, κ (ut, m) (a', x_1) * cT (t'', us) (m, x_2)) * if x_3 = s'' then (1 : ℂ) else 0))
        = ∑ x₁ : A, ∑ x₂ : Wt, ∑ g : A,
            cS (s', a₂') (g, s'') *
              (cT (t', g) (x₁, x₂) * star (∑ m : A, κ (ut, m) (a', x₁) * cT (t'', us) (m, x₂))) := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single s'' (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [ite_true, one_mul, mul_one, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x₁ : A, ∑ g : A, ∑ x₂ : Wt,
            cS (s', a₂') (g, s'') * (cT (t', g) (x₁, x₂) * star (∑ m : A, κ (ut, m) (a', x₁) * cT (t'', us) (m, x₂))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ g : A, ∑ x₁ : A, ∑ x₂ : Wt,
            cS (s', a₂') (g, s'') * (cT (t', g) (x₁, x₂) * star (∑ m : A, κ (ut, m) (a', x₁) * cT (t'', us) (m, x₂))) :=
          Finset.sum_comm
      _ = ∑ g : A, cS (s', a₂') (g, s'') *
            ∑ x₁ : A, ∑ x₂ : Wt, cT (t', g) (x₁, x₂) * star (∑ m : A, κ (ut, m) (a', x₁) * cT (t'', us) (m, x₂)) := by
          simp only [Finset.mul_sum]
  rw [hL, hR]
  exact Finset.sum_congr rfl fun g _ => by rw [pinCarry_core cT κ hY hκ a' t' g ut t'' us]

/-- **Moving the first pins back across the second opened word conjugates a map natural for the pins** into that
map beside the first opened word. -/
theorem pinsBack_conj {Wt' : Type} [Fintype Wt'] [DecidableEq Wt']
    (pT : Matrix ((A × Wt) × A) (A × (A × Wt)) ℂ) (pT' : Matrix ((A × Wt') × A) (A × (A × Wt')) ℂ)
    (h : Matrix (A × Wt') (A × Wt) ℂ) (hpT : pT * pTᴴ = 1)
    (hh : pT' * ((1 : Matrix A A ℂ) ⊗ₖ h) = (h ⊗ₖ (1 : Matrix A A ℂ)) * pT) :
    (pinsBack (Ws := Ws) pT')ᴴ *
        (((1 : Matrix A A ℂ) ⊗ₖ h) ⊗ₖ (1 : Matrix Ws Ws ℂ)).submatrix
          (fun p : (A × A) × (Wt' × Ws) => ((p.1.1, (p.1.2, p.2.1)), p.2.2))
          (fun p : (A × A) × (Wt × Ws) => ((p.1.1, (p.1.2, p.2.1)), p.2.2)) *
        pinsBack (Ws := Ws) pT =
      h ⊗ₖ (1 : Matrix (A × Ws) (A × Ws) ℂ) := by
  let E : ∀ W : Type, (A × A) × (W × Ws) ≃ (A × (A × W)) × Ws := fun W =>
    { toFun := fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2)
      invFun := fun p => ((p.1.1, p.1.2.1), (p.1.2.2, p.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e1 : pinsBack (Ws := Ws) pT = (pTᴴ ⊗ₖ (1 : Matrix Ws Ws ℂ)).submatrix (E Wt)
      (fun p => ((p.1, p.2.1), p.2.2)) := rfl
  have e2 : pinsBack (Ws := Ws) pT' = (pT'ᴴ ⊗ₖ (1 : Matrix Ws Ws ℂ)).submatrix (E Wt')
      (fun p => ((p.1, p.2.1), p.2.2)) := rfl
  have e3 : (((1 : Matrix A A ℂ) ⊗ₖ h) ⊗ₖ (1 : Matrix Ws Ws ℂ)).submatrix
      (fun p : (A × A) × (Wt' × Ws) => ((p.1.1, (p.1.2, p.2.1)), p.2.2))
      (fun p : (A × A) × (Wt × Ws) => ((p.1.1, (p.1.2, p.2.1)), p.2.2)) =
      (((1 : Matrix A A ℂ) ⊗ₖ h) ⊗ₖ (1 : Matrix Ws Ws ℂ)).submatrix (E Wt') (E Wt) := rfl
  have hK : pT' * ((1 : Matrix A A ℂ) ⊗ₖ h) * pTᴴ = h ⊗ₖ (1 : Matrix A A ℂ) := by
    rw [hh, Matrix.mul_assoc, hpT, Matrix.mul_one]
  rw [e1, e2, e3, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hK, Matrix.one_mul, Matrix.one_mul]
  ext ⟨⟨a, t⟩, b, w⟩ ⟨⟨a', t'⟩, b', w'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, mul_assoc, ite_and]
  by_cases hw : w = w' <;> by_cases hb : b = b' <;> simp [hw, hb]

end OpenedCable

section Carriers

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {U : Type} [Fintype U] [DecidableEq U]

/-- **The passage of a code through a carrier is natural for the codes passing**: from the braid of the carrier. -/
theorem linePass_hom (C : F.Carrier Y) (s : σ) :
    CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor C) (C.tensor (F.lineCarrier s)) (C.pass s) := by
  intro o a b
  ext ⟨y, x⟩ ⟨x', y'⟩
  have h := congrFun (congrFun (C.braid o s b a x' x) y) y'
  simp only [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, CodeFamily.lineCarrier_pass,
    Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, passageBlock, Fintype.sum_prod_type,
    Matrix.smul_apply, smul_eq_mul] at h ⊢
  calc (∑ y₁ : Y, ∑ x₁ : F.X s, (∑ h : F.X o, C.pass o (y, h) (b, y₁) * F.cross o s (x, a) (h, x₁)) *
        C.pass s (y₁, x₁) (x', y'))
      = ∑ y₁ : Y, ∑ x₁ : F.X s, ∑ h : F.X o,
          F.cross o s (x, a) (h, x₁) * (C.pass o (y, h) (b, y₁) * C.pass s (y₁, x₁) (x', y')) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y₁ : Y, ∑ h : F.X o, ∑ x₁ : F.X s,
          F.cross o s (x, a) (h, x₁) * (C.pass o (y, h) (b, y₁) * C.pass s (y₁, x₁) (x', y')) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h : F.X o, ∑ y₁ : Y, ∑ x₁ : F.X s,
          F.cross o s (x, a) (h, x₁) * (C.pass o (y, h) (b, y₁) * C.pass s (y₁, x₁) (x', y')) :=
        Finset.sum_comm
    _ = ∑ h : F.X o, ∑ x₁ : F.X s, ∑ y₁ : Y,
          F.cross o s (x, a) (h, x₁) * (C.pass o (y, h) (b, y₁) * C.pass s (y₁, x₁) (x', y')) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h : F.X o, ∑ x₁ : F.X s,
          F.cross o s (x, a) (h, x₁) * ∑ y₁ : Y, C.pass o (y, h) (b, y₁) * C.pass s (y₁, x₁) (x', y') := by
        simp only [Finset.mul_sum]
    _ = ∑ x₂ : F.X s, ∑ h : F.X o,
          F.cross o s (x₂, h) (b, x') * ∑ y₂ : Y, C.pass s (y, x) (x₂, y₂) * C.pass o (y₂, a) (h, y') := h
    _ = ∑ x₂ : F.X s, ∑ y₂ : Y, ∑ h : F.X o,
          C.pass s (y, x) (x₂, y₂) * (F.cross o s (x₂, h) (b, x') * C.pass o (y₂, a) (h, y')) := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x₂ : F.X s, ∑ y₂ : Y, C.pass s (y, x) (x₂, y₂) *
          ∑ h : F.X o, F.cross o s (x₂, h) (b, x') * C.pass o (y₂, a) (h, y') := by
        simp only [Finset.mul_sum]

/-- **A map natural for the codes commutes with the passage of a pair of codes.** -/
theorem lineCable_natural (s₁ s₂ : σ) {P : F.Carrier X} {Q : F.Carrier Y} {M : Matrix Y X ℂ}
    (h : CodeFamily.Carrier.Hom P Q M) :
    successiveCablePassage (Q.pass s₁) (Q.pass s₂) * ((1 : Matrix (F.X s₁ × F.X s₂) (F.X s₁ × F.X s₂) ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix (F.X s₁ × F.X s₂) (F.X s₁ × F.X s₂) ℂ)) * successiveCablePassage (P.pass s₁) (P.pass s₂) := by
  rw [matrixCarrierNaturality_iff_block]
  rintro ⟨u, v⟩ ⟨u', v'⟩
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, Matrix.mul_assoc, h s₂,
    ← Matrix.mul_assoc, h s₁, Matrix.mul_assoc]

/-- The adjoint associator times `B` reads `B` at the reassociated index. -/
theorem assocMat_adjoint_mul_apply {X₁ X₂ X₃ V : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    [Fintype X₃] [DecidableEq X₃] (B : Matrix ((X₁ × X₂) × X₃) V ℂ) (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (v : V) :
    ((CodeFamily.Carrier.assocMat X₁ X₂ X₃)ᴴ * B) (x₁, (x₂, x₃)) v = B ((x₁, x₂), x₃) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x₁, x₂), x₃)]
  · simp [CodeFamily.Carrier.assocMat]
  · rintro ⟨⟨a, b⟩, c⟩ _ h
    simp only [Matrix.conjTranspose_apply, CodeFamily.Carrier.assocMat, Matrix.of_apply]
    split_ifs with h'
    · obtain ⟨rfl, rfl, rfl⟩ := h'
      exact absurd rfl h
    · simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `B` times the adjoint associator reads `B` at the reassociated index. -/
theorem mul_assocMat_adjoint_apply {X₁ X₂ X₃ V : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    [Fintype X₃] [DecidableEq X₃] (B : Matrix V (X₁ × (X₂ × X₃)) ℂ) (v : V) (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) :
    (B * (CodeFamily.Carrier.assocMat X₁ X₂ X₃)ᴴ) v ((x₁, x₂), x₃) = B v (x₁, (x₂, x₃)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x₁, (x₂, x₃))]
  · simp [CodeFamily.Carrier.assocMat]
  · rintro ⟨a, b, c⟩ _ h
    simp only [Matrix.conjTranspose_apply, CodeFamily.Carrier.assocMat, Matrix.of_apply]
    split_ifs with h'
    · obtain ⟨rfl, rfl, rfl⟩ := h'
      exact absurd rfl h
    · simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The points moved forward across a carrier beside a word, as the passage beside the word between associators. -/
theorem passInMat_eq_comp {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    (c : Matrix (Z × X) (X × Z) ℂ) :
    Fine.passInMat c W = (CodeFamily.Carrier.assocMat Z X W)ᴴ *
      ((c ⊗ₖ (1 : Matrix W W ℂ)) * CodeFamily.Carrier.assocMat X Z W) := by
  ext ⟨z, x, w⟩ ⟨x', z', w'⟩
  rw [assocMat_adjoint_mul_apply, CodeFamily.Carrier.mul_assocMat_apply]
  simp [Fine.passInMat, Matrix.kroneckerMap_apply]

/-- The cable of the passages of two codes through a carrier, as a composite of the two passages. -/
theorem lineCable_eq_comp (s₁ s₂ : σ) (C : F.Carrier Y) :
    successiveCablePassage (C.pass s₁) (C.pass s₂) =
      (CodeFamily.Carrier.assocMat Y (F.X s₁) (F.X s₂))ᴴ *
        ((C.pass s₁ ⊗ₖ (1 : Matrix (F.X s₂) (F.X s₂) ℂ)) *
          (CodeFamily.Carrier.assocMat (F.X s₁) Y (F.X s₂) *
            (((1 : Matrix (F.X s₁) (F.X s₁) ℂ) ⊗ₖ C.pass s₂) *
              (CodeFamily.Carrier.assocMat (F.X s₁) (F.X s₂) Y)ᴴ))) := by
  ext ⟨y, u, v⟩ ⟨⟨u', v'⟩, y'⟩
  rw [assocMat_adjoint_mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [CodeFamily.Carrier.assocMat_mul_apply, mul_assocMat_adjoint_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single u' (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single v (fun z _ hz => by simp [Ne.symm hz]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- **The passage of a pair of codes through a carrier is natural for the codes passing**. -/
theorem lineCable_hom (s₁ s₂ : σ) (C : F.Carrier Y) :
    CodeFamily.Carrier.Hom (((F.lineCarrier s₁).tensor (F.lineCarrier s₂)).tensor C)
      (C.tensor ((F.lineCarrier s₁).tensor (F.lineCarrier s₂))) (successiveCablePassage (C.pass s₁) (C.pass s₂)) := by
  have h₁ : CodeFamily.Carrier.Hom (((F.lineCarrier s₁).tensor (F.lineCarrier s₂)).tensor C)
      ((F.lineCarrier s₁).tensor ((F.lineCarrier s₂).tensor C))
      (CodeFamily.Carrier.assocMat (F.X s₁) (F.X s₂) Y)ᴴ := (CodeFamily.Carrier.Hom.assoc _ _ _).adjoint
  have h₂ : CodeFamily.Carrier.Hom ((F.lineCarrier s₁).tensor ((F.lineCarrier s₂).tensor C))
      ((F.lineCarrier s₁).tensor (C.tensor (F.lineCarrier s₂)))
      ((1 : Matrix (F.X s₁) (F.X s₁) ℂ) ⊗ₖ C.pass s₂) := (CodeFamily.Carrier.Hom.id _).kron (linePass_hom C s₂)
  have h₃ : CodeFamily.Carrier.Hom ((F.lineCarrier s₁).tensor (C.tensor (F.lineCarrier s₂)))
      (((F.lineCarrier s₁).tensor C).tensor (F.lineCarrier s₂))
      (CodeFamily.Carrier.assocMat (F.X s₁) Y (F.X s₂)) := CodeFamily.Carrier.Hom.assoc _ _ _
  have h₄ : CodeFamily.Carrier.Hom (((F.lineCarrier s₁).tensor C).tensor (F.lineCarrier s₂))
      ((C.tensor (F.lineCarrier s₁)).tensor (F.lineCarrier s₂))
      (C.pass s₁ ⊗ₖ (1 : Matrix (F.X s₂) (F.X s₂) ℂ)) := (linePass_hom C s₁).kron (CodeFamily.Carrier.Hom.id _)
  have h₅ : CodeFamily.Carrier.Hom ((C.tensor (F.lineCarrier s₁)).tensor (F.lineCarrier s₂))
      (C.tensor ((F.lineCarrier s₁).tensor (F.lineCarrier s₂)))
      (CodeFamily.Carrier.assocMat Y (F.X s₁) (F.X s₂))ᴴ := (CodeFamily.Carrier.Hom.assoc _ _ _).adjoint
  rw [lineCable_eq_comp]
  exact (((h₁.comp h₂).comp h₃).comp h₄).comp h₅

/-- The pins: the lines of the two codes of a family of two codes. -/
abbrev linePins (G : CodeFamily Bool) : G.Carrier (G.X false × G.X true) :=
  (G.lineCarrier false).tensor (G.lineCarrier true)

/-- The entries of the line pins of the cable are products of the crossings of the two sorts. -/
theorem linePins_cable_apply (G : CodeFamily Bool)
    (hft : ∀ e i, passageBlock (G.cross false true) e i = if e = i then 1 else 0)
    (htf : ∀ e i, passageBlock (G.cross true false) e i = if e = i then 1 else 0)
    (x₁ : G.X false) (x₂ : G.X true) (q₁ : G.X false) (q₂ : G.X true) (r₁ : G.X false) (r₂ : G.X true)
    (c₁ : G.X false) (c₂ : G.X true) :
    successiveCablePassage ((linePins G).pass false) ((linePins G).pass true) ((x₁, x₂), (q₁, q₂))
        ((r₁, r₂), (c₁, c₂)) =
      G.cross false false (x₁, q₁) (r₁, c₁) * G.cross true true (x₂, q₂) (r₂, c₂) := by
  have eft : ∀ a e i b, G.cross false true (a, e) (i, b) = if e = i ∧ a = b then 1 else 0 := by
    intro a e i b
    have := congrFun (congrFun (hft e i) a) b
    simp only [passageBlock] at this
    rw [this]
    by_cases h₁ : e = i <;> by_cases h₂ : a = b <;> simp [h₁, h₂, Matrix.one_apply]
  have etf : ∀ a e i b, G.cross true false (a, e) (i, b) = if e = i ∧ a = b then 1 else 0 := by
    intro a e i b
    have := congrFun (congrFun (htf e i) a) b
    simp only [passageBlock] at this
    rw [this]
    by_cases h₁ : e = i <;> by_cases h₂ : a = b <;> simp [h₁, h₂, Matrix.one_apply]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, linePins,
    CodeFamily.Carrier.tensor_pass, successiveCarrierPassage_apply, CodeFamily.lineCarrier_pass, eft, etf]
  have e1 : ∀ (x : G.X false) (x_1 : G.X true), (∑ x_2 : G.X false, G.cross false false (x₁, x_2) (r₁, x) *
      if q₁ = x_2 ∧ x₂ = x_1 then (1 : ℂ) else 0) = if x₂ = x_1 then G.cross false false (x₁, q₁) (r₁, x) else 0 := by
    intro x x_1
    rw [Finset.sum_eq_single q₁ (fun y _ hy => by simp [Ne.symm hy]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : x₂ = x_1 <;> simp [h]
  have e2 : ∀ (x : G.X false) (x_1 : G.X true), (∑ x_2 : G.X true, (if x_2 = r₂ ∧ x = c₁ then (1 : ℂ) else 0) *
      G.cross true true (x_1, q₂) (x_2, c₂)) = if x = c₁ then G.cross true true (x_1, q₂) (r₂, c₂) else 0 := by
    intro x x_1
    rw [Finset.sum_eq_single r₂ (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : x = c₁ <;> simp [h]
  simp only [e1, e2]
  rw [Finset.sum_eq_single c₁ (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single x₂ (fun y _ hy => by simp [Ne.symm hy]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- **The passage of the pins through the pins is self-adjoint** when the mixed crossings are literal: the passages of
the pins of one opened word through those of another and back are the same crossings. -/
theorem linePins_cable_selfAdjoint (G : CodeFamily Bool)
    (hft : ∀ e i, passageBlock (G.cross false true) e i = if e = i then 1 else 0)
    (htf : ∀ e i, passageBlock (G.cross true false) e i = if e = i then 1 else 0) :
    (successiveCablePassage ((linePins G).pass false) ((linePins G).pass true))ᴴ =
      successiveCablePassage ((linePins G).pass false) ((linePins G).pass true) := by
  have sa : ∀ s, (G.cross s s)ᴴ = G.cross s s := fun s => (G.opposite s s).symm
  ext ⟨⟨x₁, x₂⟩, q₁, q₂⟩ ⟨⟨r₁, r₂⟩, c₁, c₂⟩
  rw [Matrix.conjTranspose_apply, linePins_cable_apply G hft htf, linePins_cable_apply G hft htf, star_mul',
    ← Matrix.conjTranspose_apply (G.cross false false), ← Matrix.conjTranspose_apply (G.cross true true), sa, sa]

/-- A successive passage, as the passage through the first carrier followed by the passage through the second, with
the associators of the carriers. -/
theorem successiveCarrierPassage_eq_comp {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (c : Matrix (V × U) (U × V) ℂ) (d : Matrix (Y × U) (U × Y) ℂ) :
    successiveCarrierPassage c d =
      CodeFamily.Carrier.assocMat V Y U * (((1 : Matrix V V ℂ) ⊗ₖ d) *
        ((CodeFamily.Carrier.assocMat V U Y)ᴴ * ((c ⊗ₖ (1 : Matrix Y Y ℂ)) * CodeFamily.Carrier.assocMat U V Y))) := by
  ext ⟨⟨v, y⟩, u⟩ ⟨u', v', y'⟩
  rw [CodeFamily.Carrier.assocMat_mul_apply, Matrix.mul_apply, successiveCarrierPassage_apply]
  simp only [Fintype.sum_prod_type]
  simp only [assocMat_adjoint_mul_apply, CodeFamily.Carrier.mul_assocMat_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single v (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single y' (fun z _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [mul_comm]

/-- **A successive passage of maps natural for the codes is natural**: the passage through `X ⊗ Y` of an object whose
passages through `X` and through `Y` are natural for the codes. -/
theorem successive_hom {P : F.Carrier U} {Cx : F.Carrier X} {Cy : F.Carrier Y} {c : Matrix (X × U) (U × X) ℂ}
    {d : Matrix (Y × U) (U × Y) ℂ} (hc : CodeFamily.Carrier.Hom (P.tensor Cx) (Cx.tensor P) c)
    (hd : CodeFamily.Carrier.Hom (P.tensor Cy) (Cy.tensor P) d) :
    CodeFamily.Carrier.Hom (P.tensor (Cx.tensor Cy)) ((Cx.tensor Cy).tensor P) (successiveCarrierPassage c d) := by
  have h₁ : CodeFamily.Carrier.Hom (P.tensor (Cx.tensor Cy)) ((P.tensor Cx).tensor Cy)
      (CodeFamily.Carrier.assocMat U X Y) := CodeFamily.Carrier.Hom.assoc _ _ _
  have h₂ : CodeFamily.Carrier.Hom ((P.tensor Cx).tensor Cy) ((Cx.tensor P).tensor Cy)
      (c ⊗ₖ (1 : Matrix Y Y ℂ)) := hc.kron (CodeFamily.Carrier.Hom.id _)
  have h₃ : CodeFamily.Carrier.Hom ((Cx.tensor P).tensor Cy) (Cx.tensor (P.tensor Cy))
      (CodeFamily.Carrier.assocMat X U Y)ᴴ := (CodeFamily.Carrier.Hom.assoc _ _ _).adjoint
  have h₄ : CodeFamily.Carrier.Hom (Cx.tensor (P.tensor Cy)) (Cx.tensor (Cy.tensor P))
      ((1 : Matrix X X ℂ) ⊗ₖ d) := (CodeFamily.Carrier.Hom.id _).kron hd
  have h₅ : CodeFamily.Carrier.Hom (Cx.tensor (Cy.tensor P)) ((Cx.tensor Cy).tensor P)
      (CodeFamily.Carrier.assocMat X Y U) := CodeFamily.Carrier.Hom.assoc _ _ _
  rw [successiveCarrierPassage_eq_comp]
  exact (((h₁.comp h₂).comp h₃).comp h₄).comp h₅

/-- **The literal passage through the unit carrier is natural for the codes.** -/
theorem literal_hom (P : F.Carrier U) :
    CodeFamily.Carrier.Hom (P.tensor (CodeFamily.Carrier.unitC F)) ((CodeFamily.Carrier.unitC F).tensor P)
      (coordinateCodeExchange (D := U) (X := Unit)) := by
  intro o a b
  simp only [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, CodeFamily.Carrier.unitC_block]
  ext ⟨⟨⟩, u⟩ ⟨u', ⟨⟩⟩
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    coordinateCodeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap, id, Matrix.one_apply]
  simp [Prod.ext_iff]
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

end Carriers

section Outer

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- **The two outer codes pass each other literally.** -/
theorem outer_mixed_block {b0 b1 : Bool} (h : b0 ≠ b1) (e i : S.outer.X b1) :
    passageBlock (S.outer.cross b1 b0) e i = if e = i then 1 else 0 := by
  cases b0 <;> cases b1
  · exact absurd rfl h
  · exact coordinateCodeExchange_block e i
  · exact coordinateCodeExchange_block e i
  · exact absurd rfl h

variable {S} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A map natural for the outer codes commutes with the passage of the pins.** -/
theorem pairPassage_natural {P : S.outer.Carrier X} {Q : S.outer.Carrier Y} {M : Matrix Y X ℂ}
    (h : CodeFamily.Carrier.Hom P Q M) :
    pairPassage Q * ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * pairPassage P :=
  lineCable_natural false true h

/-- **The passage of the pins through a carrier is natural for the outer codes passing** (the braid of the carrier). -/
theorem pairPassage_hom (C : S.outer.Carrier Y) :
    CodeFamily.Carrier.Hom ((pinCarrier S).tensor C) (C.tensor (pinCarrier S)) (pairPassage C) :=
  lineCable_hom false true C

/-- **The passage of the pins through the pins is self-adjoint**: crossing the pins of one opened word through those
of another is crossing back the second through the first (the outer codes cross literally, and each self-passage is
self-adjoint). -/
theorem pairPassage_pin_selfAdjoint : (pairPassage (pinCarrier S))ᴴ = pairPassage (pinCarrier S) :=
  linePins_cable_selfAdjoint S.outer (outer_mixed_block S (by decide)) (outer_mixed_block S (by decide))

/-- The passage of the pins through a carrier is unitary. -/
theorem pairPassage_unitary (C : S.outer.Carrier Y) :
    (pairPassage C)ᴴ * pairPassage C = 1 ∧ pairPassage C * (pairPassage C)ᴴ = 1 :=
  successiveCablePassage_unitary _ _ (C.unitary false).1 (C.unitary false).2 (C.unitary true).1 (C.unitary true).2

/-- **The pins exchanged with a letter beside an object**: for a passage `f` of an object through a carrier, natural
for the outer codes, the passage of the pins through the carrier intertwines the passages of the object through the
carrier and through the pins (inverse to the passage of the pins through the object), taken in the two orders (the
half-braid of the pins, the joint code of the two outer codes, reversed). -/
theorem pins_letter_swap {P : S.outer.Carrier X} {C : S.outer.Carrier Y} {f : Matrix (Y × X) (X × Y) ℂ}
    (hf : CodeFamily.Carrier.Hom (P.tensor C) (C.tensor P) f) :
    successiveCarrierPassage f (pairPassage P)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ pairPassage C) =
      (pairPassage C ⊗ₖ (1 : Matrix X X ℂ)) * successiveCarrierPassage (pairPassage P)ᴴ f := by
  have hb := (CodeFamily.Carrier.hom_tensor_iff_braid P C f).mp hf
  have hj : ProbeHalfBraid (pairPassage P) (pairPassage C) f :=
    SymPlGH.Evaluation.Frames.ProbeHalfBraid.jointPass (hb false) (hb true)
  have hr := hj.reversed (pairPassage_unitary P).1 (pairPassage_unitary P).2
  exact (matrixCarrierNaturality_iff_block _ _ _).mpr ((successive_hom_iff_braid _ _ _).mpr hr)

/-- **The pins moved forward across a carrier beside a word are natural for the outer codes.** -/
theorem passInMat_hom (C : S.outer.Carrier Y) (Cw : S.outer.Carrier X) :
    CodeFamily.Carrier.Hom ((pinCarrier S).tensor (C.tensor Cw)) (C.tensor ((pinCarrier S).tensor Cw))
      (Fine.passInMat (pairPassage C) X) := by
  rw [passInMat_eq_comp]
  exact ((CodeFamily.Carrier.Hom.assoc (pinCarrier S) C Cw).comp
    ((pairPassage_hom C).kron (CodeFamily.Carrier.Hom.id Cw))).comp
      (CodeFamily.Carrier.Hom.assoc C (pinCarrier S) Cw).adjoint

variable {K : Type} [Fintype K] [DecidableEq K]

/-- **The passage of an object through a word of charged letters is natural for the outer codes** when its passages
through the letters are (old naturality, Lemma 15.17, cabled over the letters). -/
theorem listCable_hom (P : S.outer.Carrier K) (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ) :
    ∀ w : List (Fin (Charged.dLetters period)),
      (∀ a ∈ w, CodeFamily.Carrier.Hom (P.tensor (chargedDCarrier period S.V S.W a))
        ((chargedDCarrier period S.V S.W a).tensor P) (f a)) →
      CodeFamily.Carrier.Hom (P.tensor (oldWordCarrier S w)) ((oldWordCarrier S w).tensor P) (listCable f w)
  | [], _ => literal_hom P
  | a :: w, h => successive_hom (h a List.mem_cons_self)
      (listCable_hom P f w fun b hb => h b (List.mem_cons_of_mem a hb))

end Outer

end SymPlGH.Evaluation.Odd.Record
