module

public import SymPlGH.Evaluation.Odd.Codes.FrobPlaceMulCons
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedFrame

/-!
# The right multiplication by a vector of a code at a place of a word (Section 13)

See Section 13.

For a family of codes `F`, a word `w`, a place `p` of `w` of the sort `c` and a vector `ξ` of the code `c`:

* `FrobCodeFamily.crossBackEnd`: the letter after the word crosses its letters to the front, from the last;
  `FrobCodeFamily.rightAt`: the code after the word crosses the letters after the place and multiplies the letter at
  the place from the right; `Coords.read_rightAt`: it reads as COPY at the place;
* `Coords.insertAt_wordMul_right`: the slotwise product of the word with the slot embedding of the code at the place
  as its second factor is `rightAt` (the units at the other places pass the first factor);
* `FrobCodeFamily.backCol`: the vector after the word; `FrobCodeFamily.placeMulR`: the right multiplication of the word
  by `ξ` at the place; `placeMulR_eq_rightMulM`: it is the right multiplication of the slotwise product of the word by
  the slot embedding of `ξ`, on the identity of the word;
* `FrobCodeFamily.crossBackCol`: the vector after the word crossed to its front; on the points of a word with a first
  letter, `placeMulR_succ_apply` (at a later place: the identity of the first letter beside the right multiplication
  of the later letters), `placeMulR_zero_apply` (at the first place: the vector crosses back to the front of the later
  letters and multiplies the first letter from the right), `crossBackCol_cons_apply` (the vector crosses back over the
  later letters, then over the first letter) and `crossBackCol_nil_apply`;
* on the points of an appended word: `crossBackCol_append_apply` (the vector crosses the second part, then the
  first), `placeMulR_append_left_apply` (at a place of the first part: the vector crosses back over the second
  part and its point there is multiplied at the place) and `placeMulR_append_right_apply` (at a place of the
  second part: the identity of the first part beside the right multiplication of the second).
* `rightAt_permDiag`, `placeMulR_permDiag`: a permutation diagram of the places carries the right multiplication at a
  place to the right multiplication at the image place, by the projected vector (`mat_idRight_mul_backCol`: a diagram
  of the word before the vector passes the vector after it); `placeMulR_append_left`: at a place of the first part of
  an appended word, the sum over the point of the vector crossed back over the second part;
* `crossBackPass`: a code passing back through a word, the crossings of the vector after the word read as a passage;
  `crossBackPass_cons` (it passes back through the later letters, then the first letter), `crossBackPass_nil`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Record.Direct (copyProduct unitColumn)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

section MovesEnd

variable {σ : Type} (X : σ → Type)

/-- The move of the entry at the end of a word to the front of the word. -/
def moveBackEnd (c : σ) : ∀ w : List σ, wordOf X (w ++ [c]) ≃ wordOf X (c :: w)
  | [] => Equiv.refl _
  | b :: w => ((Equiv.refl (X b)).prodCongr (moveBackEnd c w)).trans (swapFirst X b c w)

/-- The move of the entry at the end of a word to its front, on the parts of the point. -/
theorem moveBackEnd_apply (c : σ) : ∀ (w : List σ) (x : wordOf X (w ++ [c])),
    moveBackEnd X c w x = (wordOne X c (wordAppend X w [c] x).2, (wordAppend X w [c] x).1)
  | [], _ => rfl
  | b :: w, x => by
      show ((moveBackEnd X c w x.2).1, (x.1, (moveBackEnd X c w x.2).2)) = _
      rw [moveBackEnd_apply c w x.2]
      rfl

end MovesEnd

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The crossing of the letter at the end of a word to its front**: the crossings of the letter with the letters of
the word, from the last to the first. -/
def crossBackEnd (c : σ) : ∀ w : List σ, (⟨w ++ [c]⟩ : F.Diag) ⟶ ⟨c :: w⟩
  | [] => 𝟙 _
  | b :: w => F.onRest b (crossBackEnd c w) ≫ F.onFirstTwo w (F.sym b c)

/-- The product of the first two letters of a word, the second of the sort of the first. -/
def mulFirstTwo (c s : σ) (w : List σ) (h : c = s) : (⟨c :: s :: w⟩ : F.Diag) ⟶ ⟨c :: w⟩ :=
  h ▸ (F.mul c ⊗ₘ 𝟙 (⟨w⟩ : F.Diag))

/-- **The right multiplication by a code at a place of a word** (Section 13): the code after the word crosses the
letters after the place one by one, from the last, and multiplies the letter at the place from the right. -/
def rightAt : ∀ (w : List σ) (p : Fin w.length) (s : σ), w.get p = s → ((⟨w ++ [s]⟩ : F.Diag) ⟶ ⟨w⟩)
  | [], p, _, _ => p.elim0
  | c :: w, ⟨0, _⟩, s, h => F.onRest c (F.crossBackEnd s w) ≫ F.mulFirstTwo c s w h
  | c :: w, ⟨q + 1, hq⟩, s, h => F.onRest c (rightAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h)

variable {F} (C : F.Coords)

namespace Coords

/-- **The crossing of the letter at the end to the front reads as the move of the entry.** -/
theorem read_crossBackEnd (c : σ) : ∀ w : List σ,
    C.read (w ++ [c]) (c :: w) (F.crossBackEnd c w) = ofEquiv (moveBackEnd C.X c w)
  | [] => (C.read_id [c]).trans SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl.symm
  | b :: w => by
      show C.read (b :: (w ++ [c])) (c :: b :: w)
        (F.onRest b (F.crossBackEnd c w) ≫ F.onFirstTwo w (F.sym b c)) = _
      rw [C.read_comp, read_sym_first, read_onRest, read_crossBackEnd c w, wordKron_one_ofEquiv,
        SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans]
      exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

/-- **The right multiplication by a code at a place reads as COPY at the place.** -/
theorem read_rightAt : ∀ (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s),
    C.read (w ++ [s]) w (F.rightAt w p s h) =
      Matrix.of fun z yv => if (wordAppend C.X w [s] yv).1 = z ∧
        wordOne C.X s (wordAppend C.X w [s] yv).2 = C.slotVal p h z then 1 else 0
  | [], p, _, _ => p.elim0
  | c :: w, ⟨0, hp⟩, s, h => by
      have hc : c = s := h
      subst hc
      show C.read (c :: (w ++ [c])) (c :: w)
        (F.onRest c (F.crossBackEnd c w) ≫ (F.mul c ⊗ₘ 𝟙 (⟨w⟩ : F.Diag))) = _
      rw [C.read_comp, read_onRest, read_crossBackEnd, wordKron_one_ofEquiv, mul_ofEquiv,
        show C.read (c :: c :: w) (c :: w) (F.mul c ⊗ₘ 𝟙 (⟨w⟩ : F.Diag)) =
          wordKron (C.read [c, c] [c] (F.mul c)) (C.read w w (𝟙 _)) from C.read_kron (F.mul c) (𝟙 (⟨w⟩ : F.Diag)),
        C.read_mul, C.read_id]
      ext z yv
      obtain ⟨z₀, z', rfl⟩ : ∃ (a : C.X c) (r : wordOf C.X w), z = (wordHeadEquiv C.X c w).symm (a, r) :=
        ⟨z.1, z.2, rfl⟩
      obtain ⟨y₀, x, rfl⟩ : ∃ (a : C.X c) (r : wordOf C.X (w ++ [c])),
          yv = (wordHeadEquiv C.X c (w ++ [c])).symm (a, r) := ⟨yv.1, yv.2, rfl⟩
      have hm := moveBackEnd_apply C.X c w x
      show copyProduct (C.X c) z₀ (y₀, (moveBackEnd C.X c w x).1) *
          (1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) z' (moveBackEnd C.X c w x).2 = _
      rw [hm, one_wordOf_apply']
      simp only [of_apply, copyProduct, Equiv.apply_symm_apply, slotVal_head_zero, ite_zero_mul_ite_zero, mul_one]
      exact ite_one_zero_congr ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨Prod.ext h1 h3.symm, h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨congrArg Prod.fst h1, h2⟩, (congrArg Prod.snd h1).symm⟩⟩
  | c :: w, ⟨q + 1, hq⟩, s, h => by
      show C.read (c :: (w ++ [s])) (c :: w) (F.onRest c (F.rightAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h)) = _
      rw [read_onRest, read_rightAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h]
      ext z yv
      obtain ⟨z₀, z', rfl⟩ : ∃ (a : C.X c) (r : wordOf C.X w), z = (wordHeadEquiv C.X c w).symm (a, r) :=
        ⟨z.1, z.2, rfl⟩
      obtain ⟨y₀, x, rfl⟩ : ∃ (a : C.X c) (r : wordOf C.X (w ++ [s])),
          yv = (wordHeadEquiv C.X c (w ++ [s])).symm (a, r) := ⟨yv.1, yv.2, rfl⟩
      show (1 : Matrix (wordOf C.X [c]) (wordOf C.X [c]) ℂ) ((wordOne C.X c).symm z₀) ((wordOne C.X c).symm y₀) *
          (if (wordAppend C.X w [s] x).1 = z' ∧ wordOne C.X s (wordAppend C.X w [s] x).2 =
            C.slotVal ⟨q, Nat.lt_of_succ_lt_succ hq⟩ h z' then (1 : ℂ) else 0) = _
      rw [one_wordOne]
      simp only [of_apply, Equiv.apply_symm_apply, slotVal_head_succ, ite_zero_mul_ite_zero, one_mul]
      exact ite_one_zero_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨Prod.ext h1.symm h2, h3⟩,
        fun ⟨h1, h3⟩ => ⟨(congrArg Prod.fst h1).symm, congrArg Prod.snd h1, h3⟩⟩

/-- **The slotwise product with the slot embedding of a code at a place as the second factor reads as COPY at the
place.** -/
theorem read_insertAt_wordMul_right (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) :
    C.read (w ++ [s]) w (F.idLeft w (F.insertAt w p s h) ≫ F.wordMul w) =
      Matrix.of fun z yv => if (wordAppend C.X w [s] yv).1 = z ∧
        wordOne C.X s (wordAppend C.X w [s] yv).2 = C.slotVal p h z then 1 else 0 := by
  rw [C.read_comp, C.read_idLeft, read_insertAt, C.read_wordMul]
  ext z yv
  rw [Matrix.mul_apply, ← (wordAppend C.X w w).symm.sum_comp, Fintype.sum_prod_type]
  simp only [submatrix_apply, id, Equiv.apply_symm_apply, copyProduct, wordKron, kroneckerMap_apply, graphMat,
    of_apply]
  rw [Finset.sum_eq_single z (fun b _ hb => Finset.sum_eq_zero fun b' _ => by simp [hb]) (by simp),
    Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp), one_wordOf_apply']
  simp only [and_self, ite_true, one_mul, ite_zero_mul_ite_zero, mul_one]
  exact ite_one_zero_congr ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

end Coords

include C in
/-- **The slotwise product with the slot embedding of a code at a place as the second factor is the right
multiplication by the code at the place** (Section 13): the units at the other places pass the first factor. -/
theorem Coords.insertAt_wordMul_right (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) :
    F.idLeft w (F.insertAt w p s h) ≫ F.wordMul w = F.rightAt w p s h :=
  C.read_injective _ _ ((C.read_insertAt_wordMul_right w p s h).trans (C.read_rightAt w p s h).symm)

variable (F)

/-! ### The right multiplication by a vector at a place -/

/-- **A vector of a code after a word**: the identity of the word beside the vector at the last letter. -/
def backCol (c : σ) (w : List σ) (ξ : (F.code c).H → ℂ) : Matrix (F.word (w ++ [c])) (F.word w) ℂ :=
  Matrix.of fun m v => if (wordAppend _ w [c] m).1 = v then
    ξ (wordHeadEquiv _ c [] (wordAppend _ w [c] m).2).1 else 0

/-- **The right multiplication of a word by a vector of a code at a place** (Section 13): the vector after the word
crosses the letters after the place and is multiplied into the letter at the place from the right. -/
def placeMulR (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (ξ : (F.code c).H → ℂ) :
    Matrix (F.word w) (F.word w) ℂ :=
  mat (F.rightAt w p c h) * F.backCol c w ξ

/-- A sum over coordinates of a one-letter word. -/
theorem sum_word_one (c : σ) (f : F.word [c] → ℂ) :
    ∑ y, f y = ∑ a, f ((wordHeadEquiv _ c []).symm (a, ())) := by
  rw [sum_word_cons]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_eq_single () (fun u _ hu => absurd rfl hu) (fun h => absurd (Finset.mem_univ _) h)

/-- The entry of the column placing a vector `ξ` at the back of a word is `ξ a` when the front of
    the row index equals the column index, and `0` otherwise. -/
theorem backCol_apply (c : σ) (w : List σ) (ξ : (F.code c).H → ℂ) (z : F.word w) (a : (F.code c).H)
    (v : F.word w) :
    F.backCol c w ξ ((wordAppend _ w [c]).symm (z, (wordHeadEquiv _ c []).symm (a, ()))) v =
      if z = v then ξ a else 0 := by
  simp only [backCol, of_apply, Equiv.apply_symm_apply]

/-- Entries of the right multiplication by a vector at place `p` of a word. -/
theorem placeMulR_apply (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (ξ : (F.code c).H → ℂ)
    (z v : F.word w) :
    F.placeMulR w p c h ξ z v =
      ∑ a, mat (F.rightAt w p c h) z ((wordAppend _ w [c]).symm (v, (wordHeadEquiv _ c []).symm (a, ()))) * ξ a := by
  rw [placeMulR, Matrix.mul_apply, sum_word_append]
  have hx : ∀ x, x ≠ v → ∑ y, mat (F.rightAt w p c h) z ((wordAppend _ w [c]).symm (x, y)) *
      F.backCol c w ξ ((wordAppend _ w [c]).symm (x, y)) v = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun y _ => ?_
    obtain ⟨a, u, rfl⟩ : ∃ (a : (F.code c).H) (u : F.word []), y = (wordHeadEquiv _ c []).symm (a, u) :=
      ⟨y.1, y.2, rfl⟩
    obtain ⟨⟩ := u
    rw [backCol_apply]
    simp [hx]
  rw [Finset.sum_eq_single v (fun x _ h' => hx x h') (fun hv => absurd (Finset.mem_univ v) hv), sum_word_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [backCol_apply]
  simp

/-- **The right multiplication by a code at a place, through the slot embedding**: the slotwise product with the
slot embedding of the code as its second factor. -/
theorem mat_rightAt_insert_apply (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (z : F.word w)
    (a : (F.code c).H) (v : F.word w) :
    mat (F.rightAt w p c h) z ((wordAppend _ w [c]).symm (v, (wordHeadEquiv _ c []).symm (a, ()))) =
      ∑ y, ∑ b, mat (F.wordMul w) z ((wordAppend _ w w).symm (y, b)) *
        (F.wordProj w y v * mat (F.insertAt w p c h) b ((wordHeadEquiv _ c []).symm (a, ()))) := by
  obtain ⟨C⟩ := F.nonempty_coords
  rw [← C.insertAt_wordMul_right w p c h]
  show ∑ m, mat (F.wordMul w) z m * mat (F.idLeft w (F.insertAt w p c h)) m
    ((wordAppend _ w [c]).symm (v, (wordHeadEquiv _ c []).symm (a, ()))) = _
  rw [sum_word_append F w w]
  simp only [FrobCodeFamily.mat_idLeft_apply]

/-- **The right multiplication by a vector at a place is the right multiplication of the slotwise product of the word
by the slot embedding of the vector**, on the identity of the word. -/
theorem placeMulR_eq_rightMulM (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (ξ : (F.code c).H → ℂ) :
    F.placeMulR w p c h ξ = rightMulM (wordPairMul (mat (F.wordMul w)))
      (fun b => ∑ a, mat (F.insertAt w p c h) b ((wordHeadEquiv _ c []).symm (a, ())) * ξ a) * F.wordProj w := by
  ext z v
  rw [placeMulR_apply, Matrix.mul_apply]
  simp only [mat_rightAt_insert_apply, rightMulM, wordPairMul, of_apply, submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_))
  ring

/-- **The right multiplication by a vector at a place is supported on the identity of the word.** -/
theorem wordProj_mul_placeMulR (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (ξ : (F.code c).H → ℂ) :
    F.wordProj w * F.placeMulR w p c h ξ = F.placeMulR w p c h ξ := by
  rw [placeMulR, ← Matrix.mul_assoc, F.wordProj_mul (mat_isDiagram _)]


/-! ### The right multiplication by a vector at a place, letter by letter -/

/-- The matrix of right multiplication at a later place of `c :: w`. -/
theorem mat_rightAt_succ (c : σ) (w : List σ) (q : ℕ) (hq : q + 1 < (c :: w).length) (s : σ)
    (h : (c :: w).get ⟨q + 1, hq⟩ = s) :
    mat (F.rightAt (c :: w) ⟨q + 1, hq⟩ s h) = mat (F.onRest c (F.rightAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h)) :=
  rfl

/-- **The right multiplication by a vector at a later place of a word with a first letter**, on the points: the
identity of the first letter beside the right multiplication of the later letters. -/
theorem placeMulR_succ_apply (c : σ) (w : List σ) (q : ℕ) (hq : q + 1 < (c :: w).length) (s : σ)
    (h : (c :: w).get ⟨q + 1, hq⟩ = s) (ξ : (F.code s).H → ℂ) (h' : (F.code c).H) (v' : F.word w)
    (h₀ : (F.code c).H) (v : F.word w) :
    F.placeMulR (c :: w) ⟨q + 1, hq⟩ s h ξ ((wordHeadEquiv _ c w).symm (h', v'))
        ((wordHeadEquiv _ c w).symm (h₀, v)) =
      (F.code c).P h' h₀ * F.placeMulR w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h ξ v' v := by
  rw [placeMulR_apply, placeMulR_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mat_rightAt_succ, wordAppend_cons_symm', mat_onRest_apply]
  ring

/-- **A vector of a code after a word, crossed to the front of the word.** -/
def crossBackCol (c : σ) (w : List σ) (ξ : (F.code c).H → ℂ) : Matrix (F.word (c :: w)) (F.word w) ℂ :=
  mat (F.crossBackEnd c w) * F.backCol c w ξ

/-- **A diagram absorbs the identity of the later letters of its target.** -/
theorem wordProj_rest_mat {s : σ} {w w' : List σ} (f : (⟨w'⟩ : F.Diag) ⟶ ⟨s :: w⟩) (a : (F.code s).H)
    (v : F.word w) (x : F.word w') :
    ∑ v₁, F.wordProj w v v₁ * mat f ((wordHeadEquiv _ s w).symm (a, v₁)) x =
      mat f ((wordHeadEquiv _ s w).symm (a, v)) x := by
  have h1 : ∀ (a' : (F.code s).H) (v' : F.word w), mat f ((wordHeadEquiv _ s w).symm (a', v')) x =
      ∑ a₂, ∑ v₂, ((F.code s).P a' a₂ * F.wordProj w v' v₂) * mat f ((wordHeadEquiv _ s w).symm (a₂, v₂)) x := by
    intro a' v'
    have e := congrFun (congrFun (F.wordProj_mul (mat_isDiagram f)) ((wordHeadEquiv _ s w).symm (a', v'))) x
    rw [Matrix.mul_apply, sum_wordOf_cons] at e
    exact e.symm
  have hP : ∀ v₂ : F.word w, ∑ v₁, F.wordProj w v v₁ * F.wordProj w v₁ v₂ = F.wordProj w v v₂ := by
    intro v₂
    have e := congrFun (congrFun (F.wordProj_mul (F.isDiagram_wordProj w)) v) v₂
    rw [Matrix.mul_apply] at e
    exact e
  calc ∑ v₁, F.wordProj w v v₁ * mat f ((wordHeadEquiv _ s w).symm (a, v₁)) x
      = ∑ v₁, F.wordProj w v v₁ * ∑ a₂, ∑ v₂, ((F.code s).P a a₂ * F.wordProj w v₁ v₂) *
          mat f ((wordHeadEquiv _ s w).symm (a₂, v₂)) x :=
        Finset.sum_congr rfl fun v₁ _ => congrArg (F.wordProj w v v₁ * ·) (h1 a v₁)
    _ = ∑ a₂, ∑ v₂, ((F.code s).P a a₂ * ∑ v₁, F.wordProj w v v₁ * F.wordProj w v₁ v₂) *
          mat f ((wordHeadEquiv _ s w).symm (a₂, v₂)) x := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine (sum_comm_three _).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun v₁ _ => ?_
        ring
    _ = mat f ((wordHeadEquiv _ s w).symm (a, v)) x := by
        simp only [hP]
        exact (h1 a v).symm

/-- The vector crossed to the front absorbs the identity of the later letters. -/
theorem wordProj_rest_crossBackCol (c : σ) (w : List σ) (ξ : (F.code c).H → ℂ) (a : (F.code c).H) (v' v : F.word w) :
    ∑ v₂, F.wordProj w v' v₂ * F.crossBackCol c w ξ ((wordHeadEquiv _ c w).symm (a, v₂)) v =
      F.crossBackCol c w ξ ((wordHeadEquiv _ c w).symm (a, v')) v := by
  simp only [crossBackCol, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← F.wordProj_rest_mat (F.crossBackEnd c w) a v' x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₂ _ => ?_
  ring

/-- A matrix fixed by a projection on the first factor of its columns absorbs it, on the points. -/
theorem sum_mul_proj_left {R A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (X : Matrix R (A × B) ℂ) (P : Matrix A A ℂ) (hX : X * (P ⊗ₖ (1 : Matrix B B ℂ)) = X) (r : R) (a₀ : A)
    (b : B) : ∑ a, X r (a, b) * P a a₀ = X r (a₀, b) := by
  have e := congrFun (congrFun hX r) (a₀, b)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [← e]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b (fun b' _ hb => by simp [kroneckerMap_apply, Matrix.one_apply_ne hb])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [kroneckerMap_apply]

/-- Nested sums of a product against a projection, an identity and a vector. -/
theorem sum_shape_r0 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (M : B → C → ℂ) (W : D → ℂ) (P : B → ℂ) (K : C → D → A → ℂ) (Z : A → ℂ) :
    ∑ a, (∑ b, ∑ c, ∑ d, (M b c * W d) * (P b * K c d a)) * Z a =
      ∑ c, (∑ b, M b c * P b) * ∑ d, W d * ∑ a, K c d a * Z a :=
  calc ∑ a, (∑ b, ∑ c, ∑ d, (M b c * W d) * (P b * K c d a)) * Z a
      = ∑ a, ∑ b, ∑ c, ∑ d, (M b c * W d) * (P b * K c d a) * Z a := by simp only [Finset.sum_mul]
    _ = ∑ b, ∑ c, ∑ d, ∑ a, (M b c * W d) * (P b * K c d a) * Z a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ c, ∑ b, ∑ d, ∑ a, (M b c * W d) * (P b * K c d a) * Z a := Finset.sum_comm
    _ = ∑ c, (∑ b, M b c * P b) * ∑ d, W d * ∑ a, K c d a * Z a := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring

/-- Entries of the column crossing a vector back through a word. -/
theorem crossBackCol_apply (c : σ) (w : List σ) (ξ : (F.code c).H → ℂ) (m : F.word (c :: w)) (v : F.word w) :
    F.crossBackCol c w ξ m v =
      ∑ a, mat (F.crossBackEnd c w) m ((wordAppend _ w [c]).symm (v, (wordHeadEquiv _ c []).symm (a, ()))) *
        ξ a := by
  rw [crossBackCol, Matrix.mul_apply, sum_word_append]
  have hx : ∀ x, x ≠ v → ∑ y, mat (F.crossBackEnd c w) m ((wordAppend _ w [c]).symm (x, y)) *
      F.backCol c w ξ ((wordAppend _ w [c]).symm (x, y)) v = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun y _ => ?_
    obtain ⟨a, u, rfl⟩ : ∃ (a : (F.code c).H) (u : F.word []), y = (wordHeadEquiv _ c []).symm (a, u) :=
      ⟨y.1, y.2, rfl⟩
    obtain ⟨⟩ := u
    rw [backCol_apply]
    simp [hx]
  rw [Finset.sum_eq_single v (fun x _ h' => hx x h') (fun hv => absurd (Finset.mem_univ v) hv), sum_word_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [backCol_apply]
  simp

/-- The matrix of right multiplication at the first place of `c :: w`. -/
theorem mat_rightAt_zero (c : σ) (w : List σ) (hp : 0 < (c :: w).length) (h : (c :: w).get ⟨0, hp⟩ = c) :
    mat (F.rightAt (c :: w) ⟨0, hp⟩ c h) = mat (F.mulFirstTwo c c w h) * mat (F.onRest c (F.crossBackEnd c w)) :=
  rfl

/-- The entry of the multiplication of the first two letters is the entry of `P * m * (P ⊗ₖ P)` on
    those letters times the entry of the word projection of `w` on the rest. -/
theorem mat_mulFirstTwo_apply (c : σ) (w : List σ) (h : c = c) (h' : (F.code c).H) (v' : F.word w)
    (b₃ a₂ : (F.code c).H) (v₂ : F.word w) :
    mat (F.mulFirstTwo c c w h) ((wordHeadEquiv _ c w).symm (h', v'))
        ((wordHeadEquiv _ c (c :: w)).symm (b₃, (wordHeadEquiv _ c w).symm (a₂, v₂))) =
      ((F.code c).P * (F.code c).m * ((F.code c).P ⊗ₖ (F.code c).P)) h' (b₃, a₂) * F.wordProj w v' v₂ := by
  show (F.mulGen c ⊗ₖ F.wordProj w) ((wordOne _ c).symm h', v') ((wordTwo _ c c).symm (b₃, a₂), v₂) = _
  rw [kroneckerMap_apply, mulGen, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **The right multiplication by a vector at the first place of a word**, on the points: the vector crosses back to
the front of the later letters and multiplies the first letter from the right. -/
theorem placeMulR_zero_apply (c : σ) (w : List σ) (hp : 0 < (c :: w).length) (h : (c :: w).get ⟨0, hp⟩ = c)
    (ξ : (F.code c).H → ℂ) (h' : (F.code c).H) (v' : F.word w) (h₀ : (F.code c).H) (v : F.word w) :
    F.placeMulR (c :: w) ⟨0, hp⟩ c h ξ ((wordHeadEquiv _ c w).symm (h', v')) ((wordHeadEquiv _ c w).symm (h₀, v)) =
      ∑ a₂, ((F.code c).P * (F.code c).m * ((F.code c).P ⊗ₖ (F.code c).P)) h' (h₀, a₂) *
        F.crossBackCol c w ξ ((wordHeadEquiv _ c w).symm (a₂, v')) v := by
  have e1 : ∀ a, mat (F.rightAt (c :: w) ⟨0, hp⟩ c h) ((wordHeadEquiv _ c w).symm (h', v'))
      ((wordAppend _ (c :: w) [c]).symm ((wordHeadEquiv _ c w).symm (h₀, v), (wordHeadEquiv _ c []).symm (a, ()))) =
      ∑ b₃, ∑ a₂, ∑ v₂, (((F.code c).P * (F.code c).m * ((F.code c).P ⊗ₖ (F.code c).P)) h' (b₃, a₂) *
        F.wordProj w v' v₂) * ((F.code c).P b₃ h₀ * mat (F.crossBackEnd c w) ((wordHeadEquiv _ c w).symm (a₂, v₂))
          ((wordAppend _ w [c]).symm (v, (wordHeadEquiv _ c []).symm (a, ())))) := by
    intro a
    rw [mat_rightAt_zero, Matrix.mul_apply, sum_word_cons]
    refine Finset.sum_congr rfl fun b₃ _ => ?_
    rw [sum_word_cons]
    refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun v₂ _ => ?_
    rw [mat_mulFirstTwo_apply, wordAppend_cons_symm', mat_onRest_apply]
  have hX : (F.code c).P * (F.code c).m * ((F.code c).P ⊗ₖ (F.code c).P) *
      ((F.code c).P ⊗ₖ (1 : Matrix (F.code c).H (F.code c).H ℂ)) =
      (F.code c).P * (F.code c).m * ((F.code c).P ⊗ₖ (F.code c).P) := by
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, (F.code c).idem, Matrix.mul_one]
  rw [placeMulR_apply]
  simp only [e1]
  refine (sum_shape_r0 (fun b₃ a₂ => ((F.code c).P * (F.code c).m * ((F.code c).P ⊗ₖ (F.code c).P)) h' (b₃, a₂))
    (fun v₂ => F.wordProj w v' v₂) (fun b₃ => (F.code c).P b₃ h₀)
    (fun a₂ v₂ a => mat (F.crossBackEnd c w) ((wordHeadEquiv _ c w).symm (a₂, v₂))
      ((wordAppend _ w [c]).symm (v, (wordHeadEquiv _ c []).symm (a, ())))) ξ).trans ?_
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [sum_mul_proj_left _ _ hX]
  congr 1
  rw [← F.wordProj_rest_crossBackCol c w ξ a₂ v' v]
  refine Finset.sum_congr rfl fun v₂ _ => ?_
  rw [crossBackCol_apply]

/-- The matrix of crossing back through `b :: w`. -/
theorem mat_crossBackEnd_cons (s b : σ) (w : List σ) :
    mat (F.crossBackEnd s (b :: w)) = mat (F.onFirstTwo w (F.sym b s)) * mat (F.onRest b (F.crossBackEnd s w)) :=
  rfl

/-- **The vector after a word with a first letter, crossed to the front**, on the points: it crosses to the front of
the later letters, then back over the first letter. -/
theorem crossBackCol_cons_apply (s b : σ) (w : List σ) (ξ : (F.code s).H → ℂ) (a₂ : (F.code s).H)
    (b₁ : (F.code b).H) (z : F.word w) (b₀ : (F.code b).H) (z' : F.word w) :
    F.crossBackCol s (b :: w) ξ ((wordHeadEquiv _ s (b :: w)).symm (a₂, (wordHeadEquiv _ b w).symm (b₁, z)))
        ((wordHeadEquiv _ b w).symm (b₀, z')) =
      ∑ a₃, (F.T b s * ((F.code b).P ⊗ₖ (F.code s).P)) (a₂, b₁) (b₀, a₃) *
        F.crossBackCol s w ξ ((wordHeadEquiv _ s w).symm (a₃, z)) z' := by
  have e1 : ∀ a, mat (F.crossBackEnd s (b :: w))
      ((wordHeadEquiv _ s (b :: w)).symm (a₂, (wordHeadEquiv _ b w).symm (b₁, z)))
      ((wordAppend _ (b :: w) [s]).symm ((wordHeadEquiv _ b w).symm (b₀, z'), (wordHeadEquiv _ s []).symm (a, ()))) =
      ∑ b₃, ∑ a₃, ∑ z₃, ((F.T b s * ((F.code b).P ⊗ₖ (F.code s).P)) (a₂, b₁) (b₃, a₃) * F.wordProj w z z₃) *
        ((F.code b).P b₃ b₀ * mat (F.crossBackEnd s w) ((wordHeadEquiv _ s w).symm (a₃, z₃))
          ((wordAppend _ w [s]).symm (z', (wordHeadEquiv _ s []).symm (a, ())))) := by
    intro a
    rw [mat_crossBackEnd_cons, Matrix.mul_apply, sum_word_cons]
    refine Finset.sum_congr rfl fun b₃ _ => ?_
    rw [sum_word_cons]
    refine Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun z₃ _ => ?_
    rw [F.mat_onFirstTwo_sym_apply b s w a₂ b₁ z b₃ a₃ z₃, wordAppend_cons_symm', mat_onRest_apply]
  have hX : F.T b s * ((F.code b).P ⊗ₖ (F.code s).P) * ((F.code b).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) =
      F.T b s * ((F.code b).P ⊗ₖ (F.code s).P) := by
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, (F.code b).idem, Matrix.mul_one]
  rw [crossBackCol_apply]
  simp only [e1]
  refine (sum_shape_r0 (fun b₃ a₃ => (F.T b s * ((F.code b).P ⊗ₖ (F.code s).P)) (a₂, b₁) (b₃, a₃))
    (fun z₃ => F.wordProj w z z₃) (fun b₃ => (F.code b).P b₃ b₀)
    (fun a₃ z₃ a => mat (F.crossBackEnd s w) ((wordHeadEquiv _ s w).symm (a₃, z₃))
      ((wordAppend _ w [s]).symm (z', (wordHeadEquiv _ s []).symm (a, ())))) ξ).trans ?_
  refine Finset.sum_congr rfl fun a₃ _ => ?_
  rw [sum_mul_proj_left _ _ hX]
  congr 1
  rw [← F.wordProj_rest_crossBackCol s w ξ a₃ z z']
  refine Finset.sum_congr rfl fun z₃ _ => ?_
  rw [crossBackCol_apply]

/-! ### The right multiplication at a place of an appended word -/

/-- The identity of a word with a first letter, on the points. -/
theorem wordProj_head_apply (c : σ) (w : List σ) (a a' : (F.code c).H) (x x' : F.word w) :
    F.wordProj (c :: w) ((wordHeadEquiv _ c w).symm (a, x)) ((wordHeadEquiv _ c w).symm (a', x')) =
      (F.code c).P a a' * F.wordProj w x x' := by
  show (F.projGen c ⊗ₖ F.wordProj w) ((wordOne _ c).symm a, x) ((wordOne _ c).symm a', x') = _
  rw [kroneckerMap_apply, projGen, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Nested sums of a product against a projection and an identity. -/
theorem sum_shape_r1 {B C D : Type} [Fintype B] [Fintype C] [Fintype D] (M : B → C → ℂ) (W : D → ℂ) (P : B → ℂ)
    (K : C → D → ℂ) :
    ∑ b, ∑ c, ∑ d, (M b c * W d) * (P b * K c d) = ∑ c, (∑ b, M b c * P b) * ∑ d, W d * K c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- **The crossing of the letter at the end of a word with a first letter**, on the points: it crosses to the front of
the later letters, then over the first letter. -/
theorem mat_crossBackEnd_cons_apply (c b : σ) (w : List σ) (a₂ : (F.code c).H) (b₁ : (F.code b).H)
    (x : F.word w) (b₀ : (F.code b).H) (z : F.word w) (a₃ : (F.code c).H) :
    mat (F.crossBackEnd c (b :: w)) ((wordHeadEquiv _ c (b :: w)).symm (a₂, (wordHeadEquiv _ b w).symm (b₁, x)))
        ((wordAppend _ (b :: w) [c]).symm ((wordHeadEquiv _ b w).symm (b₀, z),
          (wordHeadEquiv _ c []).symm (a₃, ()))) =
      ∑ a₄, (F.T b c * ((F.code b).P ⊗ₖ (F.code c).P)) (a₂, b₁) (b₀, a₄) *
        mat (F.crossBackEnd c w) ((wordHeadEquiv _ c w).symm (a₄, x))
          ((wordAppend _ w [c]).symm (z, (wordHeadEquiv _ c []).symm (a₃, ()))) := by
  have hX : F.T b c * ((F.code b).P ⊗ₖ (F.code c).P) *
      ((F.code b).P ⊗ₖ (1 : Matrix (F.code c).H (F.code c).H ℂ)) = F.T b c * ((F.code b).P ⊗ₖ (F.code c).P) := by
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, (F.code b).idem, Matrix.mul_one]
  rw [mat_crossBackEnd_cons, Matrix.mul_apply, sum_word_cons]
  calc ∑ b₃, ∑ m, mat (F.onFirstTwo w (F.sym b c))
          ((wordHeadEquiv _ c (b :: w)).symm (a₂, (wordHeadEquiv _ b w).symm (b₁, x)))
          ((wordHeadEquiv _ b (c :: w)).symm (b₃, m)) *
        mat (F.onRest b (F.crossBackEnd c w)) ((wordHeadEquiv _ b (c :: w)).symm (b₃, m))
          ((wordAppend _ (b :: w) [c]).symm ((wordHeadEquiv _ b w).symm (b₀, z),
            (wordHeadEquiv _ c []).symm (a₃, ())))
      = ∑ b₃, ∑ a₄, ∑ z₃, ((F.T b c * ((F.code b).P ⊗ₖ (F.code c).P)) (a₂, b₁) (b₃, a₄) * F.wordProj w x z₃) *
          ((F.code b).P b₃ b₀ * mat (F.crossBackEnd c w) ((wordHeadEquiv _ c w).symm (a₄, z₃))
            ((wordAppend _ w [c]).symm (z, (wordHeadEquiv _ c []).symm (a₃, ())))) := by
        refine Finset.sum_congr rfl fun b₃ _ => ?_
        rw [sum_word_cons]
        refine Finset.sum_congr rfl fun a₄ _ => Finset.sum_congr rfl fun z₃ _ => ?_
        rw [F.mat_onFirstTwo_sym_apply b c w a₂ b₁ x b₃ a₄ z₃, wordAppend_cons_symm', mat_onRest_apply]
    _ = ∑ a₄, (∑ b₃, (F.T b c * ((F.code b).P ⊗ₖ (F.code c).P)) (a₂, b₁) (b₃, a₄) * (F.code b).P b₃ b₀) *
          ∑ z₃, F.wordProj w x z₃ * mat (F.crossBackEnd c w) ((wordHeadEquiv _ c w).symm (a₄, z₃))
            ((wordAppend _ w [c]).symm (z, (wordHeadEquiv _ c []).symm (a₃, ()))) :=
        sum_shape_r1 (fun b₃ a₄ => (F.T b c * ((F.code b).P ⊗ₖ (F.code c).P)) (a₂, b₁) (b₃, a₄))
          (fun z₃ => F.wordProj w x z₃) (fun b₃ => (F.code b).P b₃ b₀)
          (fun a₄ z₃ => mat (F.crossBackEnd c w) ((wordHeadEquiv _ c w).symm (a₄, z₃))
            ((wordAppend _ w [c]).symm (z, (wordHeadEquiv _ c []).symm (a₃, ()))))
    _ = _ := by
        refine Finset.sum_congr rfl fun a₄ _ => ?_
        rw [sum_mul_proj_left _ _ hX, F.wordProj_rest_mat (F.crossBackEnd c w) a₄ x]

/-- The vector crossed to the front absorbs the projection of its code. -/
theorem proj_front_crossBackCol (c : σ) (w : List σ) (ξ : (F.code c).H → ℂ) (a₂ : (F.code c).H) (x z : F.word w) :
    ∑ a₃, (F.code c).P a₂ a₃ * F.crossBackCol c w ξ ((wordHeadEquiv _ c w).symm (a₃, x)) z =
      F.crossBackCol c w ξ ((wordHeadEquiv _ c w).symm (a₂, x)) z := by
  have e : (∑ j : F.word (c :: w), F.wordProj (c :: w) ((wordHeadEquiv _ c w).symm (a₂, x)) j *
      F.crossBackCol c w ξ j z : ℂ) = F.crossBackCol c w ξ ((wordHeadEquiv _ c w).symm (a₂, x)) z := by
    rw [← Matrix.mul_apply, crossBackCol, ← Matrix.mul_assoc, F.wordProj_mul (mat_isDiagram _)]
  rw [sum_wordOf_cons] at e
  simp only [wordProj_head_apply] at e
  rw [← e]
  refine Finset.sum_congr rfl fun a₃ _ => ?_
  rw [← F.wordProj_rest_crossBackCol c w ξ a₃ x z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  ring

/-- Entries of the projection of the empty word are one. -/
theorem wordProj_nil_apply (x z : F.word []) : F.wordProj [] x z = 1 := by
  obtain ⟨⟩ := x
  obtain ⟨⟩ := z
  exact Matrix.one_apply_eq _

/-- The entry of crossing back through the empty word is the entry of the code projection on the
    letter. -/
theorem mat_crossBackEnd_nil_apply (c : σ) (a₂ a₃ : (F.code c).H) (u u' : F.word []) :
    mat (F.crossBackEnd c []) ((wordHeadEquiv _ c []).symm (a₂, u))
        ((wordAppend _ [] [c]).symm (u', (wordHeadEquiv _ c []).symm (a₃, ()))) = (F.code c).P a₂ a₃ := by
  show (F.projGen c ⊗ₖ F.wordProj []) ((wordOne _ c).symm a₂, u) ((wordOne _ c).symm a₃, ()) = _
  rw [kroneckerMap_apply, projGen, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (congrArg ((F.code c).P a₂ a₃ * ·) (F.wordProj_nil_apply u ())).trans (mul_one _)

/-- **The vector after an appended word, crossed to the front**, on the points: it crosses to the front of the
second part, then over the first part. -/
theorem crossBackCol_append_apply (c : σ) : ∀ (u r : List σ) (ξ : (F.code c).H → ℂ) (a₂ : (F.code c).H)
    (x₁ : F.word u) (x₂ : F.word r) (z₁ : F.word u) (z₂ : F.word r),
    F.crossBackCol c (u ++ r) ξ ((wordHeadEquiv _ c (u ++ r)).symm (a₂, (wordAppend _ u r).symm (x₁, x₂)))
        ((wordAppend _ u r).symm (z₁, z₂)) =
      ∑ a₃, mat (F.crossBackEnd c u) ((wordHeadEquiv _ c u).symm (a₂, x₁))
          ((wordAppend _ u [c]).symm (z₁, (wordHeadEquiv _ c []).symm (a₃, ()))) *
        F.crossBackCol c r ξ ((wordHeadEquiv _ c r).symm (a₃, x₂)) z₂
  | [], r, ξ, a₂, x₁, x₂, z₁, z₂ => by
      show F.crossBackCol c r ξ ((wordHeadEquiv _ c r).symm (a₂, x₂)) z₂ =
        ∑ a₃, mat (F.crossBackEnd c []) ((wordHeadEquiv _ c []).symm (a₂, x₁))
          ((wordAppend _ [] [c]).symm (z₁, (wordHeadEquiv _ c []).symm (a₃, ()))) *
          F.crossBackCol c r ξ ((wordHeadEquiv _ c r).symm (a₃, x₂)) z₂
      simp only [mat_crossBackEnd_nil_apply]
      exact (F.proj_front_crossBackCol c r ξ a₂ x₂ z₂).symm
  | b :: u, r, ξ, a₂, x₁, x₂, z₁, z₂ => by
      obtain ⟨b₁, x₁', rfl⟩ : ∃ (b₁ : (F.code b).H) (x₁' : F.word u), x₁ = (wordHeadEquiv _ b u).symm (b₁, x₁') :=
        ⟨x₁.1, x₁.2, rfl⟩
      obtain ⟨b₀, z₁', rfl⟩ : ∃ (b₀ : (F.code b).H) (z₁' : F.word u), z₁ = (wordHeadEquiv _ b u).symm (b₀, z₁') :=
        ⟨z₁.1, z₁.2, rfl⟩
      show F.crossBackCol c (b :: (u ++ r)) ξ ((wordHeadEquiv _ c (b :: (u ++ r))).symm
          (a₂, (wordHeadEquiv _ b (u ++ r)).symm (b₁, (wordAppend _ u r).symm (x₁', x₂))))
          ((wordHeadEquiv _ b (u ++ r)).symm (b₀, (wordAppend _ u r).symm (z₁', z₂))) = _
      rw [crossBackCol_cons_apply]
      simp only [crossBackCol_append_apply c u r, mat_crossBackEnd_cons_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun a₄ _ => ?_
      ring

/-- **The right multiplication at a place of the first part of an appended word**, on the points: the vector crosses
back over the second part, and its point there is multiplied at the place of the first part from the right. -/
theorem placeMulR_append_left_apply : ∀ (u r : List σ) (p : ℕ) (hp : p < u.length) (hp' : p < (u ++ r).length)
    (c : σ) (h : u.get ⟨p, hp⟩ = c) (h' : (u ++ r).get ⟨p, hp'⟩ = c) (ξ : (F.code c).H → ℂ) (x₁ : F.word u)
    (x₂ : F.word r) (z₁ : F.word u) (z₂ : F.word r),
    F.placeMulR (u ++ r) ⟨p, hp'⟩ c h' ξ ((wordAppend _ u r).symm (x₁, x₂)) ((wordAppend _ u r).symm (z₁, z₂)) =
      ∑ a₃, F.placeMulR u ⟨p, hp⟩ c h (fun a => if a = a₃ then 1 else 0) x₁ z₁ *
        F.crossBackCol c r ξ ((wordHeadEquiv _ c r).symm (a₃, x₂)) z₂
  | [], _, _, hp, _, _, _, _, _, _, _, _, _ => absurd hp (Nat.not_lt_zero _)
  | b :: u, r, 0, hp, hp', c, h, h', ξ, x₁, x₂, z₁, z₂ => by
      have hc : b = c := h
      subst hc
      obtain ⟨b₁, x₁', rfl⟩ : ∃ (b₁ : (F.code b).H) (x₁' : F.word u), x₁ = (wordHeadEquiv _ b u).symm (b₁, x₁') :=
        ⟨x₁.1, x₁.2, rfl⟩
      obtain ⟨b₀, z₁', rfl⟩ : ∃ (b₀ : (F.code b).H) (z₁' : F.word u), z₁ = (wordHeadEquiv _ b u).symm (b₀, z₁') :=
        ⟨z₁.1, z₁.2, rfl⟩
      show F.placeMulR (b :: (u ++ r)) ⟨0, hp'⟩ b h' ξ
          ((wordHeadEquiv _ b (u ++ r)).symm (b₁, (wordAppend _ u r).symm (x₁', x₂)))
          ((wordHeadEquiv _ b (u ++ r)).symm (b₀, (wordAppend _ u r).symm (z₁', z₂))) = _
      rw [placeMulR_zero_apply]
      simp only [crossBackCol_append_apply]
      simp only [placeMulR_zero_apply]
      have hcb : ∀ a₂ a₃ : (F.code b).H, F.crossBackCol b u (fun a => if a = a₃ then 1 else 0)
          ((wordHeadEquiv _ b u).symm (a₂, x₁')) z₁' = mat (F.crossBackEnd b u) ((wordHeadEquiv _ b u).symm (a₂, x₁'))
            ((wordAppend _ u [b]).symm (z₁', (wordHeadEquiv _ b []).symm (a₃, ()))) := by
        intro a₂ a₃
        rw [crossBackCol_apply]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [hcb, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      ring
  | b :: u, r, q + 1, hp, hp', c, h, h', ξ, x₁, x₂, z₁, z₂ => by
      obtain ⟨b₁, x₁', rfl⟩ : ∃ (b₁ : (F.code b).H) (x₁' : F.word u), x₁ = (wordHeadEquiv _ b u).symm (b₁, x₁') :=
        ⟨x₁.1, x₁.2, rfl⟩
      obtain ⟨b₀, z₁', rfl⟩ : ∃ (b₀ : (F.code b).H) (z₁' : F.word u), z₁ = (wordHeadEquiv _ b u).symm (b₀, z₁') :=
        ⟨z₁.1, z₁.2, rfl⟩
      show F.placeMulR (b :: (u ++ r)) ⟨q + 1, hp'⟩ c h' ξ
          ((wordHeadEquiv _ b (u ++ r)).symm (b₁, (wordAppend _ u r).symm (x₁', x₂)))
          ((wordHeadEquiv _ b (u ++ r)).symm (b₀, (wordAppend _ u r).symm (z₁', z₂))) = _
      rw [placeMulR_succ_apply, placeMulR_append_left_apply u r q (Nat.lt_of_succ_lt_succ hp)
        (Nat.lt_of_succ_lt_succ hp') c h h' ξ x₁' x₂ z₁' z₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₃ _ => ?_
      rw [placeMulR_succ_apply]
      ring

/-- **The right multiplication at a place of the second part of an appended word** is that of the second part
beside the identity of the first, on the points. -/
theorem placeMulR_append_right_apply : ∀ (u r : List σ) (j : ℕ) (hj : j < r.length)
    (hj' : j + u.length < (u ++ r).length) (c : σ) (h : r.get ⟨j, hj⟩ = c)
    (h' : (u ++ r).get ⟨j + u.length, hj'⟩ = c) (ξ : (F.code c).H → ℂ) (x₁ : F.word u) (x₂ : F.word r)
    (z₁ : F.word u) (z₂ : F.word r),
    F.placeMulR (u ++ r) ⟨j + u.length, hj'⟩ c h' ξ ((wordAppend _ u r).symm (x₁, x₂))
        ((wordAppend _ u r).symm (z₁, z₂)) =
      F.wordProj u x₁ z₁ * F.placeMulR r ⟨j, hj⟩ c h ξ x₂ z₂
  | [], r, j, hj, hj', c, h, h', ξ, x₁, x₂, z₁, z₂ => by
      show F.placeMulR r ⟨j, hj⟩ c h ξ x₂ z₂ = F.wordProj [] x₁ z₁ * F.placeMulR r ⟨j, hj⟩ c h ξ x₂ z₂
      rw [wordProj_nil_apply, one_mul]
  | b :: u, r, j, hj, hj', c, h, h', ξ, x₁, x₂, z₁, z₂ => by
      obtain ⟨b₁, x₁', rfl⟩ : ∃ (b₁ : (F.code b).H) (x₁' : F.word u), x₁ = (wordHeadEquiv _ b u).symm (b₁, x₁') :=
        ⟨x₁.1, x₁.2, rfl⟩
      obtain ⟨b₀, z₁', rfl⟩ : ∃ (b₀ : (F.code b).H) (z₁' : F.word u), z₁ = (wordHeadEquiv _ b u).symm (b₀, z₁') :=
        ⟨z₁.1, z₁.2, rfl⟩
      have hj'' : j + u.length < (u ++ r).length := by
        simp only [List.length_append, List.length_cons] at hj' ⊢
        omega
      have hj3 : j + u.length + 1 < (b :: (u ++ r)).length := by
        simp only [List.length_append, List.length_cons] at hj' ⊢
        omega
      show F.placeMulR (b :: (u ++ r)) ⟨(j + u.length) + 1, hj3⟩ c h' ξ
          ((wordHeadEquiv _ b (u ++ r)).symm (b₁, (wordAppend _ u r).symm (x₁', x₂)))
          ((wordHeadEquiv _ b (u ++ r)).symm (b₀, (wordAppend _ u r).symm (z₁', z₂))) = _
      rw [placeMulR_succ_apply, placeMulR_append_right_apply u r j hj hj'' c h _ ξ x₁' x₂ z₁' z₂,
        wordProj_head_apply]
      ring

/-- **The right multiplication by a code at a place, followed by a permutation diagram of the places**, is the
permutation of the letters before the code followed by the right multiplication at the image place. -/
theorem rightAt_permDiag (v u : List σ) (π : Fin v.length ≃ Fin u.length) (hπ : ∀ i, u.get (π i) = v.get i)
    (p : Fin u.length) (s : σ) (h : u.get p = s) (h' : v.get (π.symm p) = s) :
    F.rightAt u p s h ≫ F.permDiag v u π hπ =
      F.idRight (F.permDiag v u π hπ) [s] ≫ F.rightAt v (π.symm p) s h' := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_comp, C.read_idRight, C.read_permDiag, C.read_rightAt, C.read_rightAt,
    wordKron_ofEquiv_one, ofEquiv_mul, mul_ofEquiv]
  ext z yv
  obtain ⟨y₁, y₂, rfl⟩ : ∃ (a : wordOf C.X u) (b : wordOf C.X [s]), yv = (wordAppend C.X u [s]).symm (a, b) :=
    ⟨_, _, ((wordAppend C.X u [s]).symm_apply_apply yv).symm⟩
  simp only [submatrix_apply, id, of_apply, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply]
  by_cases hz : permEquiv C.X u v π hπ y₁ = z
  · subst hz
    simp only [Equiv.symm_apply_apply, C.slotVal_permEquiv u v π hπ p h h']
  · have hz' : ¬ y₁ = (permEquiv C.X u v π hπ).symm z := fun e => hz (by rw [e, Equiv.apply_symm_apply])
    simp only [hz, hz', false_and, ↓reduceIte]

/-- A map of the word before a letter, beside the identity of the letter, on the points. -/
theorem mat_idRight_end_apply (c : σ) {w w' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) (z : F.word w')
    (a : (F.code c).H) (x : F.word w) (a' : (F.code c).H) :
    mat (F.idRight f [c]) ((wordAppend _ w' [c]).symm (z, (wordHeadEquiv _ c []).symm (a, ())))
        ((wordAppend _ w [c]).symm (x, (wordHeadEquiv _ c []).symm (a', ()))) = mat f z x * (F.code c).P a a' := by
  show (mat f ⊗ₖ F.wordProj [c]) (wordAppend _ w' [c] ((wordAppend _ w' [c]).symm
      (z, (wordHeadEquiv _ c []).symm (a, ()))))
    (wordAppend _ w [c] ((wordAppend _ w [c]).symm (x, (wordHeadEquiv _ c []).symm (a', ())))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, kroneckerMap_apply]
  exact congrArg (mat f z x * ·) ((F.wordProj_head_apply c [] a a' () ()).trans
    ((congrArg ((F.code c).P a a' * ·) (F.wordProj_nil_apply () ())).trans (mul_one _)))

/-- **A diagram of the word before the vector passes the vector after it**, which is projected onto its code. -/
theorem mat_idRight_mul_backCol (c : σ) {w w' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) (ξ : (F.code c).H → ℂ) :
    mat (F.idRight f [c]) * F.backCol c w ξ = F.backCol c w' ((F.code c).P *ᵥ ξ) * mat f := by
  ext m x
  obtain ⟨z, b, rfl⟩ : ∃ (z : F.word w') (b : F.word [c]), m = (wordAppend _ w' [c]).symm (z, b) :=
    ⟨_, _, ((wordAppend (fun s => (F.code s).H) w' [c]).symm_apply_apply m).symm⟩
  obtain ⟨a, u, rfl⟩ : ∃ (a : (F.code c).H) (u : F.word []), b = (wordHeadEquiv _ c []).symm (a, u) :=
    ⟨b.1, b.2, rfl⟩
  obtain ⟨⟩ := u
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_word_append]
  have eL : ∑ x', ∑ y, mat (F.idRight f [c]) ((wordAppend _ w' [c]).symm (z, (wordHeadEquiv _ c []).symm (a, ())))
      ((wordAppend _ w [c]).symm (x', y)) * F.backCol c w ξ ((wordAppend _ w [c]).symm (x', y)) x =
      ∑ a', mat f z x * (F.code c).P a a' * ξ a' := by
    rw [Finset.sum_eq_single x]
    · rw [sum_word_one]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [mat_idRight_end_apply, backCol_apply]
      simp
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y _ => ?_
      obtain ⟨a', u', rfl⟩ : ∃ (a' : (F.code c).H) (u' : F.word []), y = (wordHeadEquiv _ c []).symm (a', u') :=
        ⟨y.1, y.2, rfl⟩
      obtain ⟨⟩ := u'
      rw [backCol_apply]
      simp [hx']
    · simp
  have eR : ∑ z', F.backCol c w' ((F.code c).P *ᵥ ξ) ((wordAppend _ w' [c]).symm
      (z, (wordHeadEquiv _ c []).symm (a, ()))) z' * mat f z' x = ∑ a', mat f z x * (F.code c).P a a' * ξ a' := by
    simp only [backCol_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec,
      dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    ring
  rw [eL, eR]

/-- **A permutation diagram of the places carries the right multiplication by a vector at a place to the right
multiplication by the projected vector at the image place.** -/
theorem placeMulR_permDiag (v u : List σ) (π : Fin v.length ≃ Fin u.length) (hπ : ∀ i, u.get (π i) = v.get i)
    (p : Fin u.length) (c : σ) (h : u.get p = c) (h' : v.get (π.symm p) = c) (ξ : (F.code c).H → ℂ) :
    mat (F.permDiag v u π hπ) * F.placeMulR u p c h ξ =
      F.placeMulR v (π.symm p) c h' ((F.code c).P *ᵥ ξ) * mat (F.permDiag v u π hπ) := by
  rw [placeMulR, placeMulR, ← Matrix.mul_assoc, ← mat_comp, F.rightAt_permDiag v u π hπ p c h h', mat_comp,
    Matrix.mul_assoc, mat_idRight_mul_backCol, ← Matrix.mul_assoc]

/-- **At a place of the first part of an appended word, the right multiplication by a vector** is the sum, over the
point of the vector crossed back over the second part, of the right multiplication of the first part by that point
beside the crossing. -/
theorem placeMulR_append_left (u r : List σ) (p : ℕ) (hp : p < u.length) (hp' : p < (u ++ r).length) (c : σ)
    (h : u.get ⟨p, hp⟩ = c) (h' : (u ++ r).get ⟨p, hp'⟩ = c) (ξ : (F.code c).H → ℂ) :
    F.placeMulR (u ++ r) ⟨p, hp'⟩ c h' ξ =
      ∑ a₃, wordKron (F.placeMulR u ⟨p, hp⟩ c h (fun a => if a = a₃ then 1 else 0))
        (Matrix.of fun x₂ z₂ => F.crossBackCol c r ξ ((wordHeadEquiv _ c r).symm (a₃, x₂)) z₂) := by
  ext x z
  obtain ⟨x₁, x₂, rfl⟩ : ∃ (a : F.word u) (b : F.word r), x = (wordAppend _ u r).symm (a, b) :=
    ⟨_, _, ((wordAppend (fun s => (F.code s).H) u r).symm_apply_apply x).symm⟩
  obtain ⟨z₁, z₂, rfl⟩ : ∃ (a : F.word u) (b : F.word r), z = (wordAppend _ u r).symm (a, b) :=
    ⟨_, _, ((wordAppend (fun s => (F.code s).H) u r).symm_apply_apply z).symm⟩
  rw [F.placeMulR_append_left_apply u r p hp hp' c h h' ξ x₁ x₂ z₁ z₂, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a₃ _ => ?_
  simp only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, of_apply]

/-! ### A code passing back through a word -/

/-- **A code passing back through a word**: the vector after the word crossed to its front, read as a passage of the
code through the word. -/
def crossBackPass (c : σ) (w : List σ) : Matrix ((F.code c).H × F.word w) (F.word w × (F.code c).H) ℂ :=
  Matrix.of fun a b => mat (F.crossBackEnd c w) ((wordHeadEquiv _ c w).symm a)
    ((wordAppend _ w [c]).symm (b.1, (wordHeadEquiv _ c []).symm (b.2, ())))

/-- The column crossing a vector back through a word, expressed through the cross-back passage. -/
theorem crossBackCol_eq_pass (c : σ) (w : List σ) (ξ : (F.code c).H → ℂ) (a₂ : (F.code c).H) (x v : F.word w) :
    F.crossBackCol c w ξ ((wordHeadEquiv _ c w).symm (a₂, x)) v =
      ∑ a, F.crossBackPass c w (a₂, x) (v, a) * ξ a :=
  F.crossBackCol_apply c w ξ _ v

/-- **A code passing back through a word with a first letter**: it passes back through the later letters, then through
the first letter. -/
theorem crossBackPass_cons (c b : σ) (w : List σ) :
    F.crossBackPass c (b :: w) =
      successiveCablePassage (F.T b c * ((F.code b).P ⊗ₖ (F.code c).P)) (F.crossBackPass c w) := by
  ext ⟨a₂, b₁, x⟩ ⟨⟨b₀, z⟩, a₃⟩
  exact F.mat_crossBackEnd_cons_apply c b w a₂ b₁ x b₀ z a₃

/-- A code passing back through the empty word is the projection onto the code. -/
theorem crossBackPass_nil (c : σ) (a₂ : (F.code c).H) (u u' : F.word []) (a₃ : (F.code c).H) :
    F.crossBackPass c [] (a₂, u) (u', a₃) = (F.code c).P a₂ a₃ :=
  F.mat_crossBackEnd_nil_apply c a₂ a₃ u u'

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
