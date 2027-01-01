module

public import SymPlGH.Evaluation.Odd.Codes.WordCentral
public import SymPlGH.Evaluation.Odd.Codes.FrobWordSwapRegroup
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedMerges
public import SymPlGH.Evaluation.Odd.Codes.WordCentralOld
public import SymPlGH.Evaluation.Odd.Codes.FrobLinePass

/-!
# The copy of the coproduct of the unit at a slot is central (Theorem 13.16 and Lemma 13.19)

Theorem 13.16 (the slot embeddings, the crossings of words; the coordinate rule: literal exchanges and
coordinate COPY), Lemma 13.19 (carriers, cables, `I ⊗ f` a bimodule map exactly when
`c_V (I ⊗ f) = (f ⊗ I) c_Y`), Lemma 15.17 (the copy `(γ_i ⊗ 1)(m^* η)` of the centre).

For a family of codes on their whole spaces:

* centrality passes along a map of carriers natural for the cable (`wordCentral_of_cable_comm`);
* the cable of the word carrier of `v` over `w` is the crossing of the words (`codeWordCable_eq_wordSwap`), natural in
  `v` for every code diagram (`codeWordCable_natural`);
* the coproduct of the unit of a word is central for the word carrier of the word (`wordCopy_central`): the
  crossing of the word with itself fixes it, and the Frobenius law moves a left and a right multiplication onto its
  input;
* the slot embedding moves the coproduct of the unit of a code into the coproduct of the unit of the word
  (`wordCopy_insertAt`), so **the copy `Σ (m^* η)(h, h') γ(e_h) ⊗ e_h'` of the coproduct of the unit of a code at a
  slot of a word is central for the code as a carrier** (`wordCentral_slotCopy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
  {Y Z Q : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-! ### Centrality along maps of carriers -/

/-- **Centrality passes along a map of carriers natural for the cable**: when `c_{W'} (1 ⊗ M) = (M ⊗ 1) c_W` over the
word, a vector central at a column for `W` gives the central vector `(1 ⊗ M) V` for `W'`. -/
theorem wordCentral_of_cable_comm {W : F.Carrier Y} {W' : F.Carrier Z} {M : Matrix Z Y ℂ} (w : List σ)
    (hc : W'.cable w * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) * W.cable w)
    {V : Matrix (F.word w × Y) Q ℂ} {u : Matrix (F.word w) Unit ℂ} (h : F.WordCentral W w V u) :
    F.WordCentral W' w (((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) * V) u := by
  have hK := cableAct_comm_of_cable w hc (fun q => u q ())
  unfold cableAct at hK
  unfold WordCentral at h ⊢
  have e1 : (frobeniusLeftAction (F.wordM w) u ⊗ₖ (1 : Matrix Z Z ℂ)) *
      ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) =
      ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) *
        (frobeniusLeftAction (F.wordM w) u ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  calc (frobeniusLeftAction (F.wordM w) u ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) * V)
      = ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) *
          ((frobeniusLeftAction (F.wordM w) u ⊗ₖ (1 : Matrix Y Y ℂ)) * V) := by
        rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc]
    _ = ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) * ((W.cable w)ᴴ *
          ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (F.wordM w) (fun q => u q ())) * W.cable w * V) := by rw [h]
    _ = (W'.cable w)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM (F.wordM w) (fun q => u q ())) * W'.cable w *
          (((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) * V) := by
        have hK' : (W'.cable w)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM (F.wordM w) (fun q => u q ())) *
            W'.cable w * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) =
            ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) * ((W.cable w)ᴴ *
              ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (F.wordM w) (fun q => u q ())) * W.cable w) := hK
        rw [← Matrix.mul_assoc _ ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) V, hK']
        simp only [Matrix.mul_assoc]

/-- A vector central at a column stays central after a map of its second index. -/
theorem wordCentral_mul_right {W : F.Carrier Y} {w : List σ} {V : Matrix (F.word w × Y) Q ℂ}
    {u : Matrix (F.word w) Unit ℂ} (h : F.WordCentral W w V u) {Q' : Type} (R : Matrix Q Q' ℂ) [Fintype Q] :
    F.WordCentral W w (V * R) u := by
  unfold WordCentral at h ⊢
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- A vector central at a column stays central after a scalar. -/
theorem wordCentral_smul_vec {W : F.Carrier Y} {w : List σ} {V : Matrix (F.word w × Y) Q ℂ}
    {u : Matrix (F.word w) Unit ℂ} (c : ℂ) (h : F.WordCentral W w V u) : F.WordCentral W w (c • V) u := by
  unfold WordCentral at h ⊢
  rw [Matrix.mul_smul, h, Matrix.mul_smul]

/-! ### The cable of a word carrier is the crossing of the words -/

variable (F)

/-- **The cable of the word carrier of `v` over `w` is the crossing of the words**, for codes on their whole spaces. -/
theorem codeWordCable_eq_wordSwap (hP : ∀ s, (F.code s).P = 1) (w v : List σ) :
    (F.codeWordCarrier v).cable w =
      (mat (F.wordSwap w v)).submatrix (wordAppend _ v w).symm (wordAppend _ w v).symm := by
  rw [mat_wordSwap_eq F w v, F.wordProj_eq_one hP w, F.wordProj_eq_one hP v, Matrix.one_kronecker_one,
    Matrix.mul_one, submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm, submatrix_id_id]

/-- **The cable of a word carrier is natural for every code diagram of the carrier word**, for codes on their whole
spaces: `c_{v'} (1 ⊗ f) = (f ⊗ 1) c_v`. -/
theorem codeWordCable_natural (hP : ∀ s, (F.code s).P = 1) (w : List σ) {v v' : List σ}
    (f : (⟨v⟩ : F.Diag) ⟶ ⟨v'⟩) :
    (F.codeWordCarrier v').cable w * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ mat f) =
      (mat f ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) * (F.codeWordCarrier v).cable w := by
  have e := congrArg mat (F.wordSwap_natural_right w f)
  rw [mat_comp, mat_comp, F.mat_id_tensor, F.mat_tensor_id, F.wordProj_eq_one hP w] at e
  have k1 : ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ mat f) =
      (wordKron (1 : Matrix (F.word w) (F.word w) ℂ) (mat f)).submatrix (wordAppend _ w v').symm
        (wordAppend _ w v).symm := by
    simp only [wordKron, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  have k2 : (mat f ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) =
      (wordKron (mat f) (1 : Matrix (F.word w) (F.word w) ℂ)).submatrix (wordAppend _ v' w).symm
        (wordAppend _ v w).symm := by
    simp only [wordKron, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [F.codeWordCable_eq_wordSwap hP, F.codeWordCable_eq_wordSwap hP, k1, k2, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, e]

/-! ### The coproduct of the unit of a word is central for the word -/

/-- **The crossing of a word with itself fixes the slotwise product** (braided commutativity of the word, Section 13):
in coordinates the crossing exchanges the two parts and the product is COPY. -/
theorem wordSwap_self_wordMul (w : List σ) : F.wordSwap w w ≫ F.wordMul w = F.wordMul w := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, read_wordSwap C w w, Coords.read_wordMul]
  ext z q
  obtain ⟨⟨x, y⟩, rfl⟩ := (wordAppend C.X w w).symm.surjective q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((wordAppend C.X w w).symm (y, x))]
  · simp only [ofEquiv_apply, wordSwapRead_apply, submatrix_apply, id, Equiv.apply_symm_apply, ↓reduceIte,
      mul_one, copyProduct]
    by_cases h1 : x = z <;> by_cases h2 : y = z <;> simp [h1, h2]
  · intro b _ hb
    have hne : ¬ (b = wordSwapRead C w w ((wordAppend C.X w w).symm (x, y))) := fun h =>
      hb (by rw [h, wordSwapRead_apply])
    simp only [ofEquiv_apply, hne, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The cable of a word over itself fixes its slotwise product**, for codes on their whole spaces. -/
theorem wordM_mul_codeWordCable (hP : ∀ s, (F.code s).P = 1) (w : List σ) :
    F.wordM w * (F.codeWordCarrier w).cable w = F.wordM w := by
  have e := congrArg mat (F.wordSwap_self_wordMul w)
  rw [mat_comp] at e
  rw [F.codeWordCable_eq_wordSwap hP]
  show (mat (F.wordMul w)).submatrix id (wordAppend _ w w).symm *
      (mat (F.wordSwap w w)).submatrix (wordAppend _ w w).symm (wordAppend _ w w).symm =
    (mat (F.wordMul w)).submatrix id (wordAppend _ w w).symm
  rw [Matrix.submatrix_mul_equiv, e]

/-- **The cable of a word over itself and its adjoint fix the coproduct.** -/
theorem codeWordCable_mul_wordM_adj (hP : ∀ s, (F.code s).P = 1) (w : List σ) :
    (F.codeWordCarrier w).cable w * (F.wordM w)ᴴ = (F.wordM w)ᴴ ∧
      ((F.codeWordCarrier w).cable w)ᴴ * (F.wordM w)ᴴ = (F.wordM w)ᴴ := by
  have h2 : ((F.codeWordCarrier w).cable w)ᴴ * (F.wordM w)ᴴ = (F.wordM w)ᴴ := by
    rw [← Matrix.conjTranspose_mul, F.wordM_mul_codeWordCable hP w]
  refine ⟨?_, h2⟩
  conv_lhs => rw [← h2]
  rw [← Matrix.mul_assoc, ((F.codeWordCarrier w).cable_unitary w).2, Matrix.one_mul]

variable {F}

section FrobLaws

omit [Fintype σ] [DecidableEq σ] in
/-- A reordering of three sums. -/
private theorem sum_three_rotate {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype σ] [DecidableEq σ] in
private theorem one_apply_mul_sum (f : X → ℂ) (y : X) : ∑ q, (1 : Matrix X X ℂ) y q * f q = f y := by
  rw [Finset.sum_eq_single y (fun b _ hb => by rw [Matrix.one_apply_ne (Ne.symm hb), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), Matrix.one_apply_eq, one_mul]

variable {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix m η 1)
include laws

omit [Fintype σ] [DecidableEq σ] in
/-- The Frobenius law of a special dagger Frobenius algebra, on the points. -/
private theorem frob_entry (x x' a b : X) :
    ∑ c, star (m c (x, x')) * m c (a, b) = ∑ q, m x (a, q) * star (m b (q, x')) := by
  have e := congrFun (congrFun laws.frobenius (x, x')) (a, b)
  have hM : ∀ p q r, multiplyFirstPair m (x, x') (p, (q, r)) = m x (p, q) * (1 : Matrix X X ℂ) x' r :=
    fun _ _ _ => rfl
  have hK : ∀ p q r, ((1 : Matrix X X ℂ) ⊗ₖ m)ᴴ (p, (q, r)) (a, b) =
      star ((1 : Matrix X X ℂ) a p * m b (q, r)) := fun _ _ _ => rfl
  have e1 : (mᴴ * m) (x, x') (a, b) = ∑ c, star (m c (x, x')) * m c (a, b) := rfl
  have e2 : (multiplyFirstPair m * ((1 : Matrix X X ℂ) ⊗ₖ m)ᴴ) (x, x') (a, b) =
      ∑ p, ∑ q, ∑ r, m x (p, q) * (1 : Matrix X X ℂ) x' r * star ((1 : Matrix X X ℂ) a p * m b (q, r)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by rw [hM, hK]
  rw [← e1, e, e2, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single x' (fun r _ hr => by rw [Matrix.one_apply_ne (Ne.symm hr), mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, one_mul]
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
    rw [Matrix.one_apply_ne (Ne.symm hp), zero_mul, star_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype σ] [DecidableEq σ] in
/-- The unit on the right of the product, on the points. -/
private theorem rightUnit_entry (c i : X) : ∑ b, m c (i, b) * η b () = (1 : Matrix X X ℂ) c i := by
  have e := congrFun (congrFun laws.rightUnit c) i
  have e2 : (m * insertRightUnit η) c i = ∑ a, ∑ b, m c (a, b) * ((1 : Matrix X X ℂ) a i * η b ()) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  rw [← e, e2]
  symm
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun b _ => by rw [Matrix.one_apply_eq, one_mul]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by rw [Matrix.one_apply_ne ha, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype σ] [DecidableEq σ] in
/-- The unit on the left of the product, on the points. -/
private theorem leftUnit_entry (c i : X) : ∑ b, m c (b, i) * η b () = (1 : Matrix X X ℂ) c i := by
  have e := congrFun (congrFun laws.leftUnit c) i
  have e2 : (m * insertLeftUnit η) c i = ∑ a, ∑ b, m c (a, b) * (η a () * (1 : Matrix X X ℂ) b i) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  rw [← e, e2]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [Matrix.one_apply_ne ha, mul_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), Matrix.one_apply_eq, mul_one]

omit laws in
omit [Fintype σ] [DecidableEq σ] in
private theorem leftAction_apply (u : Matrix X Unit ℂ) (x y : X) :
    frobeniusLeftAction m u x y = ∑ p, m x (p, y) * u p () := by
  have e2 : frobeniusLeftAction m u x y = ∑ p, ∑ q, m x (p, q) * (u p () * (1 : Matrix X X ℂ) q y) := by
    rw [frobeniusLeftAction, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  rw [e2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single y (fun q _ hq => by rw [Matrix.one_apply_ne hq, mul_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), Matrix.one_apply_eq, mul_one]

omit [Fintype σ] [DecidableEq σ] in
/-- **A left multiplication on the first leg of the coproduct of the unit is the coproduct of the point.** -/
theorem leftAction_kron_copy (u : Matrix X Unit ℂ) :
    (frobeniusLeftAction m u ⊗ₖ (1 : Matrix X X ℂ)) * (mᴴ * η) = mᴴ * u := by
  ext ⟨x, x'⟩ k
  cases k
  have lhs : ((frobeniusLeftAction m u ⊗ₖ (1 : Matrix X X ℂ)) * (mᴴ * η)) (x, x') () =
      ∑ y, (∑ p, m x (p, y) * u p ()) * ∑ b, star (m b (y, x')) * η b () := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single x']
    · rw [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, leftAction_apply]
      rfl
    · intro r _ hr
      rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have rhs : (mᴴ * u) (x, x') () = ∑ c, star (m c (x, x')) * u c () := rfl
  rw [lhs, rhs]
  calc ∑ y, (∑ p, m x (p, y) * u p ()) * ∑ b, star (m b (y, x')) * η b ()
      = ∑ y, ∑ p, ∑ b, m x (p, y) * u p () * (star (m b (y, x')) * η b ()) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ b, ∑ y, m x (p, y) * u p () * (star (m b (y, x')) * η b ()) := sum_three_rotate _
    _ = ∑ p, ∑ b, u p () * η b () * ∑ y, m x (p, y) * star (m b (y, x')) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ p, ∑ b, ∑ c, u p () * η b () * (star (m c (x, x')) * m c (p, b)) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => ?_
        rw [← frob_entry laws, Finset.mul_sum]
    _ = ∑ c, ∑ p, ∑ b, u p () * η b () * (star (m c (x, x')) * m c (p, b)) := (sum_three_rotate _).symm
    _ = ∑ c, star (m c (x, x')) * ∑ p, u p () * ∑ b, m c (p, b) * η b () := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ c, star (m c (x, x')) * u c () := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [rightUnit_entry laws]
        rw [← one_apply_mul_sum (fun p => u p ()) c]
        exact congrArg _ (Finset.sum_congr rfl fun p _ => mul_comm _ _)

omit [Fintype σ] [DecidableEq σ] in
/-- **A right multiplication on the second leg of the coproduct of the unit is the coproduct of the point.** -/
theorem kron_rightMul_copy (u : Matrix X Unit ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ rightMulM m (fun q => u q ())) * (mᴴ * η) = mᴴ * u := by
  ext ⟨y, x⟩ k
  cases k
  have hF : ∀ b s, ∑ x'', m x (x'', s) * star (m b (y, x'')) = ∑ c, m c (b, s) * star (m c (y, x)) := by
    intro b s
    have e := congrArg (star : ℂ → ℂ) (frob_entry laws b s y x)
    simp only [star_sum, star_mul', star_star] at e
    rw [e]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  have lhs : (((1 : Matrix X X ℂ) ⊗ₖ rightMulM m (fun q => u q ())) * (mᴴ * η)) (y, x) () =
      ∑ x'', (∑ s, m x (x'', s) * u s ()) * ∑ b, star (m b (y, x'')) * η b () := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun x'' _ => ?_
      rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      rfl
    · intro r _ hr
      exact Finset.sum_eq_zero fun x'' _ => by
        rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr), zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have rhs : (mᴴ * u) (y, x) () = ∑ c, star (m c (y, x)) * u c () := rfl
  rw [lhs, rhs]
  calc ∑ x'', (∑ s, m x (x'', s) * u s ()) * ∑ b, star (m b (y, x'')) * η b ()
      = ∑ x'', ∑ s, ∑ b, m x (x'', s) * u s () * (star (m b (y, x'')) * η b ()) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ b, ∑ x'', m x (x'', s) * u s () * (star (m b (y, x'')) * η b ()) := sum_three_rotate _
    _ = ∑ s, ∑ b, u s () * η b () * ∑ x'', m x (x'', s) * star (m b (y, x'')) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x'' _ => by ring
    _ = ∑ s, ∑ b, ∑ c, u s () * η b () * (m c (b, s) * star (m c (y, x))) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hF, Finset.mul_sum]
    _ = ∑ c, ∑ s, ∑ b, u s () * η b () * (m c (b, s) * star (m c (y, x))) := (sum_three_rotate _).symm
    _ = ∑ c, star (m c (y, x)) * ∑ s, u s () * ∑ b, m c (b, s) * η b () := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ c, star (m c (y, x)) * u c () := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [leftUnit_entry laws]
        rw [← one_apply_mul_sum (fun p => u p ()) c]
        exact congrArg _ (Finset.sum_congr rfl fun p _ => mul_comm _ _)

end FrobLaws

variable (F)

/-- The unit of a word, as a column. -/
abbrev wordUnitCol (w : List σ) : Matrix (F.word w) Unit ℂ := Matrix.of fun i _ => mat (F.wordUnit w) i ()

/-- **The coproduct of the unit of a word is central for the word carrier of the word** (Theorem 13.16 and Lemma 13.19),
for codes on
their whole spaces: a left multiplication on its first leg and the right action through the cable both give the
coproduct of the point. -/
theorem wordCopy_central (hP : ∀ s, (F.code s).P = 1) (w : List σ) (u : Matrix (F.word w) Unit ℂ) :
    F.WordCentral (F.codeWordCarrier w) w ((F.wordM w)ᴴ * F.wordUnitCol w) u := by
  have laws : SpecialDaggerFrobeniusMatrix (F.wordM w) (F.wordUnitCol w) 1 := F.wordM_laws w (F.wordProj_eq_one hP w)
  obtain ⟨h1, h2⟩ := F.codeWordCable_mul_wordM_adj hP w
  unfold WordCentral
  have hk : ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ rightMulM (F.wordM w) (fun q => u q ())) *
      ((F.wordM w)ᴴ * F.wordUnitCol w) = (F.wordM w)ᴴ * u := kron_rightMul_copy laws u
  refine (leftAction_kron_copy laws u).trans ?_
  rw [Matrix.mul_assoc _ ((F.codeWordCarrier w).cable w), ← Matrix.mul_assoc ((F.codeWordCarrier w).cable w),
    h1, Matrix.mul_assoc, hk]
  have h2' : ((F.codeWordCarrier w).cable w)ᴴ * ((F.wordM w)ᴴ * u) = (F.wordM w)ᴴ * u := by
    rw [← Matrix.mul_assoc, h2]
  exact h2'.symm

/-! ### The copy of the coproduct of a code at a slot -/

/-- **The slot embedding moves the coproduct of the unit of a code into the coproduct of the unit of the word**
(Section 13): the coproduct of the unit of the word, its second leg read back at the slot, is the coproduct of the
unit of the code, its first leg embedded at the slot. In coordinates both are the column of the points of the word
beside their coordinate at the slot. -/
theorem wordCopy_insertAt (w : List σ) (p : Fin w.length) (z : σ) (hp : w.get p = z) :
    F.wordUnit w ≫ (Diag.monoidalDagger F).adjoint (F.wordMul w) ≫
        F.idLeft w ((Diag.monoidalDagger F).adjoint (F.insertAt w p z hp)) =
      (F.unit z : (⟨[]⟩ : F.Diag) ⟶ ⟨[z]⟩) ≫ (Diag.monoidalDagger F).adjoint (F.mulS z) ≫
        F.idRight (F.insertAt w p z hp) [z] := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  have hmul : C.read [z, z] [z] (F.mulS z) =
      (copyProduct (C.X z)).submatrix (wordOne C.X z) (wordTwo C.X z z) := C.read_mul z
  have hR : C.read [z, z] (w ++ [z]) (F.idRight (F.insertAt w p z hp) [z]) =
      wordKron (C.read [z] w (F.insertAt w p z hp)) 1 :=
    Coords.read_idRight C (F.insertAt w p z hp) [z]
  have hUw : C.read [] w (F.wordUnit w) = Matrix.of fun _ _ => (1 : ℂ) := Coords.read_wordUnit C w
  have hUz : C.read [] [z] (F.unit z) = Matrix.of fun _ _ => (1 : ℂ) := by
    rw [C.read_unit]
    rfl
  rw [C.read_comp, C.read_comp, C.read_comp, C.read_comp, C.read_adjoint, C.read_adjoint, Coords.read_idLeft,
    C.read_adjoint, hR, Coords.read_wordMul, hUw, C.read_insertAt, hUz, hmul]
  set G := (graphMat (C.slotVal p hp)).submatrix id (wordOne C.X z)
  have hcw : ((copyProduct (wordOf C.X w)).submatrix id (wordAppend C.X w w))ᴴ *
      (Matrix.of fun _ _ => (1 : ℂ) : Matrix (wordOf C.X w) (wordOf C.X []) ℂ) =
      Matrix.of fun r _ => if (wordAppend C.X w w r).1 = (wordAppend C.X w w r).2 then 1 else 0 := by
    ext r k
    rw [Matrix.mul_apply, Finset.sum_eq_single (wordAppend C.X w w r).1]
    · simp only [conjTranspose_apply, submatrix_apply, id, copyProduct, Matrix.of_apply, mul_one]
      by_cases h : (wordAppend C.X w w r).2 = (wordAppend C.X w w r).1
      · simp [h]
      · simp [h, Ne.symm h]
    · intro b _ hb
      simp only [conjTranspose_apply, submatrix_apply, id, copyProduct, Matrix.of_apply, mul_one]
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hcz : ((copyProduct (C.X z)).submatrix (wordOne C.X z) (wordTwo C.X z z))ᴴ *
      (Matrix.of fun _ _ => (1 : ℂ) : Matrix (wordOf C.X [z]) (wordOf C.X []) ℂ) =
      Matrix.of fun r _ => if (wordTwo C.X z z r).1 = (wordTwo C.X z z r).2 then 1 else 0 := by
    ext r k
    rw [Matrix.mul_apply, Finset.sum_eq_single ((wordOne C.X z).symm (wordTwo C.X z z r).1)]
    · simp only [conjTranspose_apply, submatrix_apply, id, copyProduct, Matrix.of_apply, mul_one,
        Equiv.apply_symm_apply]
      by_cases h : (wordTwo C.X z z r).2 = (wordTwo C.X z z r).1
      · simp [h]
      · simp [h, Ne.symm h]
    · intro b _ hb
      simp only [conjTranspose_apply, submatrix_apply, id, copyProduct, Matrix.of_apply, mul_one]
      have hb' : ¬ ((wordTwo C.X z z r).1 = (wordOne C.X z) b) := fun e =>
        hb (by rw [e, Equiv.symm_apply_apply])
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hG : ∀ t s, star (G t s) = G t s := by
    intro t s
    simp only [G, submatrix_apply, id, graphMat, Matrix.of_apply]
    split_ifs <;> simp
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hcw, hcz]
  have hw2 : ∀ a b : wordOf C.X [z], wordTwo C.X z z ((wordAppend C.X [z] [z]).symm (a, b)) =
      (wordOne C.X z a, wordOne C.X z b) := by
    intro a b
    obtain ⟨a₁, ⟨⟩⟩ := a
    obtain ⟨b₁, ⟨⟩⟩ := b
    rfl
  ext q k
  obtain ⟨⟨t, s⟩, rfl⟩ := (wordAppend C.X w [z]).symm.surjective q
  have hL : ((wordKron (1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) Gᴴ *
      (Matrix.of fun r _ => if (wordAppend C.X w w r).1 = (wordAppend C.X w w r).2 then (1 : ℂ) else 0 :
        Matrix (wordOf C.X (w ++ w)) (wordOf C.X []) ℂ)) : Matrix (wordOf C.X (w ++ [z])) (wordOf C.X []) ℂ)
        ((wordAppend C.X w [z]).symm (t, s)) k = star (G t s) := by
    rw [Matrix.mul_apply, ← (wordAppend C.X w w).symm.sum_comp, Fintype.sum_prod_type]
    simp only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, Matrix.of_apply,
      conjTranspose_apply]
    refine (Finset.sum_eq_single t ?_ ?_).trans ?_
    · intro b _ hb
      exact Finset.sum_eq_zero fun x _ => by rw [Matrix.one_apply_ne (Ne.symm hb), zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · refine (Finset.sum_eq_single t ?_ ?_).trans ?_
      · intro b _ hb
        simp only [Ne.symm hb, ↓reduceIte, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
      · simp only [Matrix.one_apply_eq, ↓reduceIte, one_mul, mul_one]
  have hRz : ((wordKron G (1 : Matrix (wordOf C.X [z]) (wordOf C.X [z]) ℂ) *
      (Matrix.of fun r _ => if (wordTwo C.X z z r).1 = (wordTwo C.X z z r).2 then (1 : ℂ) else 0 :
        Matrix (wordOf C.X ([z] ++ [z])) (wordOf C.X []) ℂ)) : Matrix (wordOf C.X (w ++ [z])) (wordOf C.X []) ℂ)
        ((wordAppend C.X w [z]).symm (t, s)) k = G t s := by
    rw [Matrix.mul_apply, ← (wordAppend C.X [z] [z]).symm.sum_comp, Fintype.sum_prod_type]
    simp only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, Matrix.of_apply, hw2]
    refine (Finset.sum_eq_single s ?_ ?_).trans ?_
    · intro b _ hb
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x = s
      · subst hx
        have hne : ¬ ((wordOne C.X z) b = (wordOne C.X z) x) := fun e => hb ((wordOne C.X z).injective e)
        simp only [hne, ↓reduceIte, mul_zero]
      · rw [Matrix.one_apply_ne (Ne.symm hx), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · refine (Finset.sum_eq_single s ?_ ?_).trans ?_
      · intro b _ hb
        rw [Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
      · simp only [Matrix.one_apply_eq, ↓reduceIte, mul_one]
  rw [hL, hG]
  exact hRz.symm

/-- The coordinates of a code as those of its one-letter word. -/
def oneReindex (z : σ) : Matrix (F.code z).H (F.word [z]) ℂ :=
  Matrix.of fun a t => if wordOne (fun s => (F.code s).H) z t = a then 1 else 0

/-- **A code as a carrier is its one-letter word carrier**, read on the coordinates of the code. -/
theorem codeLetterCable_oneReindex (w : List σ) (z : σ) :
    (F.codeLetterCarrier z).cable w * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ F.oneReindex z) =
      (F.oneReindex z ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) * (F.codeWordCarrier [z]).cable w := by
  refine Carrier.cable_comm_of_mem w fun s _ a b => ?_
  have hb : ∀ (c y : (F.code z).H) (u u' : F.word []),
      passageBlock ((F.codeWordCarrier [z]).pass s) a b (c, u) (y, u') = passageBlock (F.T s z) a b c y := by
    intro c y u u'
    show passageBlock (successiveCarrierPassage (F.T s z)
      (coordinateCodeExchange (D := (F.code s).H) (X := F.word []))) a b (c, u) (y, u') = _
    rw [passageBlock_successiveCarrierPassage, Matrix.sum_apply, Finset.sum_eq_single a]
    · rw [coordinateCodeExchange_block, kroneckerMap_apply, ite_eq_left_of_eq_true _ _ (eq_self a), one_wordOf_nil,
        mul_one]
    · intro h _ hh
      rw [coordinateCodeExchange_block, kroneckerMap_apply, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hh)),
        Matrix.zero_apply, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [codeLetterCarrier_pass]
  ext x t
  obtain ⟨y, u⟩ := t
  show ∑ c : (F.code z).H, passageBlock (F.T s z) a b x c * F.oneReindex z c (y, u) =
    ∑ t : (F.code z).H × F.word [], F.oneReindex z x t * passageBlock ((F.codeWordCarrier [z]).pass s) a b t (y, u)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y, Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single u, hb]
    · show passageBlock (F.T s z) a b x y * (if y = y then (1 : ℂ) else 0) =
        (if x = x then (1 : ℂ) else 0) * passageBlock (F.T s z) a b x y
      simp
    · intro u'' _ hu
      exact absurd (Subsingleton.elim (α := Unit) u'' u) hu
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun u'' _ => ?_
    show (if c = x then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    show passageBlock (F.T s z) a b x c * (if y = c then (1 : ℂ) else 0) = 0
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hc)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The point of the empty word. -/
private def nilPt : F.word [] := ()

/-- **The column of a vector of an appended word**, on the pairs of points of the two parts. -/
private def colOf {u v : List σ} (X : Matrix (F.word (u ++ v)) (F.word []) ℂ) : Matrix (F.word u × F.word v) Unit ℂ :=
  Matrix.of fun ab _ => X ((wordAppend _ u v).symm ab) F.nilPt

private theorem colOf_wordKron_one_left {u v v' : List σ} (N : Matrix (F.word v') (F.word v) ℂ)
    (X : Matrix (F.word (u ++ v)) (F.word []) ℂ) :
    F.colOf (wordKron (1 : Matrix (F.word u) (F.word u) ℂ) N * X) =
      ((1 : Matrix (F.word u) (F.word u) ℂ) ⊗ₖ N) * F.colOf X := by
  ext ⟨a, b⟩ k
  simp only [colOf, Matrix.of_apply, Matrix.mul_apply]
  rw [sum_word_append F u v, Fintype.sum_prod_type]
  simp only [wordKron, submatrix_apply, Equiv.apply_symm_apply]

private theorem colOf_wordKron_one_right {u u' v : List σ} (N : Matrix (F.word u') (F.word u) ℂ)
    (X : Matrix (F.word (u ++ v)) (F.word []) ℂ) :
    F.colOf (wordKron N (1 : Matrix (F.word v) (F.word v) ℂ) * X) =
      (N ⊗ₖ (1 : Matrix (F.word v) (F.word v) ℂ)) * F.colOf X := by
  ext ⟨a, b⟩ k
  simp only [colOf, Matrix.of_apply, Matrix.mul_apply]
  rw [sum_word_append F u v, Fintype.sum_prod_type]
  simp only [wordKron, submatrix_apply, Equiv.apply_symm_apply]

private theorem colOf_wordCopy (w : List σ) :
    F.colOf ((mat (F.wordMul w))ᴴ * mat (F.wordUnit w)) = (F.wordM w)ᴴ * F.wordUnitCol w := by
  ext ⟨a, b⟩ k
  rfl

private theorem colOf_copy (hP : ∀ s, (F.code s).P = 1) (z : σ) (s₁ s₂ : F.word [z]) :
    F.colOf (u := [z]) (v := [z]) ((F.mulGen z)ᴴ * F.unitGen z) (s₁, s₂) () =
      ((F.code z).mᴴ * (F.code z).η) (wordOne (fun t => (F.code t).H) z s₁,
        wordOne (fun t => (F.code t).H) z s₂) () := by
  obtain ⟨h₁, ⟨⟩⟩ := s₁
  obtain ⟨h₂, ⟨⟩⟩ := s₂
  simp only [colOf, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, mulGen, unitGen, hP z,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one, submatrix_apply, id]
  rw [← (wordOne (fun t => (F.code t).H) z).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- **The copy of the coproduct of the unit of a code at a slot of a word**: `Σ_h (m^* η)(h, a) γ(e_h)` beside the
coordinate `a` of the code, `γ` the slot embedding. -/
def slotCopyVec (w : List σ) (p : Fin w.length) (z : σ) (hp : w.get p = z) :
    Matrix (F.word w × (F.code z).H) Unit ℂ :=
  Matrix.of fun qa _ => ∑ h, ((F.code z).mᴴ * (F.code z).η) (h, qa.2) () *
    mat (F.insertAt w p z hp) qa.1 ((wordOne (fun s => (F.code s).H) z).symm h)

/-- **The copy at a slot is the coproduct of the unit of the word, its second leg read back at the slot**, on the
coordinates of the code. -/
theorem slotCopyVec_eq (hP : ∀ s, (F.code s).P = 1) (w : List σ) (p : Fin w.length) (z : σ) (hp : w.get p = z) :
    F.slotCopyVec w p z hp = ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ F.oneReindex z) *
      (((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ mat ((Diag.monoidalDagger F).adjoint (F.insertAt w p z hp))) *
        ((F.wordM w)ᴴ * F.wordUnitCol w)) := by
  have e := congrArg mat (F.wordCopy_insertAt w p z hp)
  have hR : mat (F.idRight (F.insertAt w p z hp) [z]) = wordKron (mat (F.insertAt w p z hp)) (F.wordProj [z]) :=
    rfl
  rw [mat_comp, mat_comp, mat_comp, mat_comp, mat_adjoint, mat_adjoint, Coords.mat_idLeft, hR,
    F.wordProj_eq_one hP w, F.wordProj_eq_one hP [z], mat_unit, mat_mulS, Matrix.mul_assoc,
    Matrix.mul_assoc] at e
  have e2 := congrArg F.colOf e
  rw [colOf_wordKron_one_left, colOf_wordCopy, colOf_wordKron_one_right] at e2
  rw [e2]
  ext ⟨q, a⟩ k
  cases k
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single ((wordOne (fun t => (F.code t).H) z).symm a)]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [kroneckerMap_apply, oneReindex, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.one_apply_eq,
        ↓reduceIte, one_mul]
      rw [← (wordOne (fun t => (F.code t).H) z).symm.sum_comp]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single ((wordOne (fun t => (F.code t).H) z).symm a)]
      · rw [Matrix.one_apply_eq, mul_one, colOf_copy F hP z, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          mul_comm]
      · intro b _ hb
        rw [Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      have hne : ¬ (wordOne (fun t => (F.code t).H) z b = a) := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
      simp [oneReindex, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by
      rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb), zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The copy of the coproduct of the unit of a code at a slot of a word is central for the code as a carrier**
(Theorem 13.16 and Lemmas 13.19 and 15.17), for codes on their whole spaces. -/
theorem wordCentral_slotCopy (hP : ∀ s, (F.code s).P = 1) (w : List σ) (p : Fin w.length) (z : σ)
    (hp : w.get p = z) (u : Matrix (F.word w) Unit ℂ) :
    F.WordCentral (F.codeLetterCarrier z) w (F.slotCopyVec w p z hp) u := by
  have h0 := F.wordCopy_central hP w u
  have h1 := wordCentral_of_cable_comm w
    (F.codeWordCable_natural hP w ((Diag.monoidalDagger F).adjoint (F.insertAt w p z hp))) h0
  have h2 := wordCentral_of_cable_comm w (F.codeLetterCable_oneReindex w z) h1
  rw [F.slotCopyVec_eq hP w p z hp]
  exact h2

/-- **The copy at a slot, for a code given as the code of a sort**: a double sum over the coordinates of the code
`Kc`, the first through the slot embedding and the second through a function `G`, is the sum of `G` against the copy
at the slot. -/
theorem sum_slotCopy_of_eq (w : List σ) (p : Fin w.length) (z : σ) (hp : w.get p = z) {Kc : FrobCode}
    (hz : F.code z = Kc) (c : ℂ) (q : F.word w) (G : Kc.H → ℂ) :
    ∑ h, ∑ h', c * (Kc.mᴴ * Kc.η) (h, h') () *
        mat (F.insertAt w p z hp) q ((wordOne (fun s => (F.code s).H) z).symm
          (cast (congrArg FrobCode.H hz).symm h)) * G h' =
      ∑ a, G (cast (congrArg FrobCode.H hz) a) * (c * F.slotCopyVec w p z hp (q, a) ()) := by
  subst hz
  simp only [cast_eq, slotCopyVec, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => by ring

omit [Fintype σ] [DecidableEq σ] in
/-- The identity beside a matrix, after a scalar multiple of a column spread along a row, on the points. -/
theorem kron_one_mul_smul_row_apply {A H Yc Q : Type} [Fintype A] [DecidableEq A] [Fintype H] [Fintype Yc]
    (Jm : Matrix Yc H ℂ) (SC : Matrix (A × H) Unit ℂ) (c : ℂ) (pn : A) (y : Yc) (k : Q) :
    (((1 : Matrix A A ℂ) ⊗ₖ Jm) * ((c • SC) * Matrix.of fun (_ : Unit) (_ : Q) => (1 : ℂ))) (pn, y) k =
      ∑ a, Jm y a * (c * SC (pn, a) ()) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single pn]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, Fintype.sum_unique]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one]
  · intro b _ hb
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb), zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end FrobCodeFamily

namespace FrameChain

open SymPlGH.Evaluation.Frames CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {b : List (σ ⊕ τ)}

/-- **The word vector of a copy form on the two parts of the appended word**:
`Σ_j a_j n_j(p) Σ_ξ ι(q, ξ) f_j(u ⊗ 1)(ξ, z)`. -/
theorem copyWordVec_append_apply {Y Z J : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype J] (a : J → ℂ) (n : J → Matrix ((F.toFrob.sum G M).word b) Unit ℂ)
    (f : J → Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ) (p : (F.toFrob.sum G M).word b)
    (q : (F.toFrob.sum G M).word (oldWord τ O.sort)) (z : Z) (k : Unit × Y) :
    copyWordVec F G M O a n f ((wordAppend _ b (oldWord τ O.sort)).symm (p, q), z) k =
      ∑ j, a j * (n j p () * ∑ ξ, O.res.ι (tupWord F G M O.sort q) ξ *
        (f j * (O.res.unitCol ⊗ₖ (1 : Matrix Y Y ℂ))) (ξ, z) k) := by
  unfold copyWordVec
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_eq_single z (fun z' _ hz' => by rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hz'),
    mul_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  simp only [placeMatN, Matrix.of_apply, Equiv.apply_symm_apply]
  ring

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
