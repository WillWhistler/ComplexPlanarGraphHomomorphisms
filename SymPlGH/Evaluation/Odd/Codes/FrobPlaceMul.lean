module

public import SymPlGH.Evaluation.Odd.Codes.FrobLeftAt
public import SymPlGH.Evaluation.Odd.Codes.FrobPermDiagrams
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader

/-!
# The left multiplication by a vector of a code at a place of a word (Section 13)

Section 13.

For a family of codes `F`, a word `w`, a place `p` of `w` of the sort `c` and a vector `ξ` of the code `c`:

* `FrobCodeFamily.frontCol`: the vector in front of the word; `FrobCodeFamily.placeMul`: the left multiplication of
  the word by `ξ` at the place, `leftAt` after the vector in front;
* `placeMul_eq_leftMulM`: it is the left multiplication of the slotwise product of the word by the slot embedding of
  `ξ`, on the identity of the word; `wordProj_mul_placeMul`: it is supported on the identity of the word;
* `leftAt_permDiag`, `placeMul_permDiag`: a permutation diagram of the places carries it to the left multiplication by
  the projected vector at the image place;
* `leftAt_append_left`, `placeMul_append_left`: at a place of the first part of an appended word it is the left
  multiplication of the first part beside the identity of the second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

/-- The point of a word with a first letter followed by an appended word, as a point of the appended word. -/
theorem wordAppend_cons_symm' {σ : Type} (X : σ → Type) (c : σ) (u r : List σ) (a : X c) (b : wordOf X u)
    (d : wordOf X r) :
    (wordAppend X (c :: u) r).symm ((wordHeadEquiv X c u).symm (a, b), d) =
      (wordHeadEquiv X c (u ++ r)).symm (a, (wordAppend X u r).symm (b, d)) :=
  rfl

/-- The point of a word with a first letter followed by an appended word, split at the appended word. -/
theorem wordAppend_cons_symm {σ : Type} (X : σ → Type) (c : σ) (u r : List σ) (a : X c) (b : wordOf X u)
    (d : wordOf X r) :
    wordAppend X (c :: u) r ((wordHeadEquiv X c (u ++ r)).symm (a, (wordAppend X u r).symm (b, d))) =
      ((wordHeadEquiv X c u).symm (a, b), d) := by
  rw [← wordAppend_cons_symm', Equiv.apply_symm_apply]

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-! ### Coordinates at places -/

namespace Coords

variable {F : FrobCodeFamily σ} (C : F.Coords)

/-- The coordinate at a place of a point permuted by places is the coordinate of the point at the image place. -/
theorem slotVal_permEquiv (u v : List σ) (π : Fin v.length ≃ Fin u.length) (hπ : ∀ i, u.get (π i) = v.get i)
    (p : Fin u.length) {s : σ} (h : u.get p = s) (h' : v.get (π.symm p) = s) (x : wordOf C.X u) :
    C.slotVal (π.symm p) h' (permEquiv C.X u v π hπ x) = C.slotVal p h x := by
  have e : entry C.X v (permEquiv C.X u v π hπ x) (π.symm p) = entry C.X u x p := by
    rw [entry_permEquiv, Equiv.apply_symm_apply]
  rw [C.entry_eq_slotVal (π.symm p) h', C.entry_eq_slotVal p h] at e
  exact eq_of_heq (Sigma.mk.inj e).2

/-- The coordinate at a place of the first part of an appended word is the coordinate of the first part. -/
theorem slotVal_append_left : ∀ (u r : List σ) (p : ℕ) (hp : p < u.length) (hp' : p < (u ++ r).length) (s : σ)
    (h : u.get ⟨p, hp⟩ = s) (h' : (u ++ r).get ⟨p, hp'⟩ = s) (a : wordOf C.X u) (b : wordOf C.X r),
    C.slotVal ⟨p, hp'⟩ h' ((wordAppend C.X u r).symm (a, b)) = C.slotVal ⟨p, hp⟩ h a
  | [], _, _, hp, _, _, _, _, _, _ => absurd hp (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _, _, _, _, _, _ => rfl
  | _ :: u, r, q + 1, hp, hp', s, h, h', a, b =>
    slotVal_append_left u r q (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hp') s h h' a.2 b

end Coords

variable (F : FrobCodeFamily σ)

/-! ### Sums over the points of words -/

/-- A sum over the coordinates of `c :: u` splits as a sum over the head and the rest. -/
theorem sum_word_cons (c : σ) (u : List σ) (f : F.word (c :: u) → ℂ) :
    ∑ m, f m = ∑ a, ∑ x, f ((wordHeadEquiv (fun s => (F.code s).H) c u).symm (a, x)) := by
  rw [← (wordHeadEquiv (fun s => (F.code s).H) c u).symm.sum_comp, Fintype.sum_prod_type]

/-- A sum over the coordinates of `u ++ r` splits as a double sum. -/
theorem sum_word_append (u r : List σ) (f : F.word (u ++ r) → ℂ) :
    ∑ m, f m = ∑ x, ∑ y, f ((wordAppend (fun s => (F.code s).H) u r).symm (x, y)) := by
  rw [← (wordAppend (fun s => (F.code s).H) u r).symm.sum_comp, Fintype.sum_prod_type]

/-! ### Diagram identities -/

/-- **The left multiplication by a code at a place, followed by a permutation diagram of the places, is the
permutation of the later letters followed by the left multiplication at the image place.** -/
theorem leftAt_permDiag (v u : List σ) (π : Fin v.length ≃ Fin u.length) (hπ : ∀ i, u.get (π i) = v.get i)
    (p : Fin u.length) (s : σ) (h : u.get p = s) (h' : v.get (π.symm p) = s) :
    F.leftAt u p s h ≫ F.permDiag v u π hπ = F.onRest s (F.permDiag v u π hπ) ≫ F.leftAt v (π.symm p) s h' := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_comp, C.read_onRest, C.read_permDiag, C.read_leftAt, C.read_leftAt, wordKron_one_ofEquiv,
    ofEquiv_mul, mul_ofEquiv]
  ext z yv
  show (if yv.2 = (permEquiv C.X u v π hπ).symm z ∧ yv.1 = C.slotVal p h ((permEquiv C.X u v π hπ).symm z)
      then (1 : ℂ) else 0) =
    if permEquiv C.X u v π hπ yv.2 = z ∧ yv.1 = C.slotVal (π.symm p) h' z then 1 else 0
  by_cases hz : permEquiv C.X u v π hπ yv.2 = z
  · subst hz
    simp only [Equiv.symm_apply_apply, C.slotVal_permEquiv u v π hπ p h h']
  · have hz' : ¬ yv.2 = (permEquiv C.X u v π hπ).symm z := fun e => hz (by rw [e, Equiv.apply_symm_apply])
    simp only [hz, hz', false_and, ↓reduceIte]

/-- **At a place of the first part of an appended word, the left multiplication by a code is the left multiplication
of the first part beside the identity of the second.** -/
theorem leftAt_append_left (u r : List σ) (p : ℕ) (hp : p < u.length) (hp' : p < (u ++ r).length) (s : σ)
    (h : u.get ⟨p, hp⟩ = s) (h' : (u ++ r).get ⟨p, hp'⟩ = s) :
    F.leftAt (u ++ r) ⟨p, hp'⟩ s h' = F.idRight (F.leftAt u ⟨p, hp⟩ s h) r := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_leftAt, show C.read (s :: (u ++ r)) (u ++ r) (F.idRight (F.leftAt u ⟨p, hp⟩ s h) r) =
    wordKron (C.read (s :: u) u (F.leftAt u ⟨p, hp⟩ s h)) 1 from C.read_idRight (F.leftAt u ⟨p, hp⟩ s h) r,
    C.read_leftAt]
  ext z yv
  obtain ⟨z₁, z₂, rfl⟩ : ∃ (a : wordOf C.X u) (b : wordOf C.X r), z = (wordAppend C.X u r).symm (a, b) :=
    ⟨_, _, ((wordAppend C.X u r).symm_apply_apply z).symm⟩
  obtain ⟨y₀, y₁, y₂, rfl⟩ : ∃ (a : C.X s) (b : wordOf C.X u) (d : wordOf C.X r),
      yv = (wordHeadEquiv C.X s (u ++ r)).symm (a, (wordAppend C.X u r).symm (b, d)) :=
    ⟨yv.1, _, _, Prod.ext rfl ((wordAppend C.X u r).symm_apply_apply yv.2).symm⟩
  rw [wordKron, submatrix_apply, Equiv.apply_symm_apply, wordAppend_cons_symm, kroneckerMap_apply]
  simp only [of_apply, Equiv.apply_symm_apply, C.slotVal_append_left u r p hp hp' s h h', Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, Matrix.one_apply, ite_zero_mul_ite_zero, mul_one]
  exact Coords.ite_one_zero_congr ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2.symm⟩,
    fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2.symm⟩, h3⟩⟩

/-! ### The left multiplication by a vector at a place -/

/-- **A vector of a code in front of a word**: the vector at the first letter beside the identity of the word. -/
def frontCol (c : σ) (w : List σ) (ξ : (F.code c).H → ℂ) : Matrix (F.word (c :: w)) (F.word w) ℂ :=
  Matrix.of fun m v => if (wordHeadEquiv _ c w m).2 = v then ξ (wordHeadEquiv _ c w m).1 else 0

/-- **The left multiplication of a word by a vector of a code at a place** (Section 13): the vector in front of the
word crosses the letters before the place and is multiplied into the letter at the place. -/
def placeMul (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (ξ : (F.code c).H → ℂ) :
    Matrix (F.word w) (F.word w) ℂ :=
  mat (F.leftAt w p c h) * F.frontCol c w ξ

/-- The entry of the column placing a vector `ξ` of a code in front of a word is `ξ a` when the
    rest of the row index equals the column index, and `0` otherwise. -/
theorem frontCol_apply (c : σ) (w : List σ) (ξ : (F.code c).H → ℂ) (a : (F.code c).H) (z v : F.word w) :
    F.frontCol c w ξ ((wordHeadEquiv _ c w).symm (a, z)) v = if z = v then ξ a else 0 := by
  simp only [frontCol, of_apply, Equiv.apply_symm_apply]

/-- The entry of a diagram acting on the rest after a letter is the entry of the code projection on
    the letter times the entry of the diagram on the rest. -/
theorem mat_onRest_apply (c : σ) {w w' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) (a a' : (F.code c).H)
    (z : F.word w') (x : F.word w) :
    mat (F.onRest c f) ((wordHeadEquiv _ c w').symm (a, z)) ((wordHeadEquiv _ c w).symm (a', x)) =
      (F.code c).P a a' * mat f z x := by
  show (F.code c).P a a' * 1 * mat f z x = _
  rw [mul_one]

/-- **A diagram of the later letters passes the vector in front**, which is projected onto its code. -/
theorem mat_onRest_mul_frontCol (c : σ) {w w' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) (ξ : (F.code c).H → ℂ) :
    mat (F.onRest c f) * F.frontCol c w ξ = F.frontCol c w' ((F.code c).P *ᵥ ξ) * mat f := by
  ext m v
  obtain ⟨a, z, rfl⟩ : ∃ (a : (F.code c).H) (z : F.word w'), m = (wordHeadEquiv _ c w').symm (a, z) :=
    ⟨m.1, m.2, rfl⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_word_cons]
  simp only [mat_onRest_apply, frontCol_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a' _ => by ring

/-- Entries of the left multiplication by a vector at place `p` of a word. -/
theorem placeMul_apply (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (ξ : (F.code c).H → ℂ)
    (z v : F.word w) :
    F.placeMul w p c h ξ z v = ∑ a, mat (F.leftAt w p c h) z ((wordHeadEquiv _ c w).symm (a, v)) * ξ a := by
  rw [placeMul, Matrix.mul_apply, sum_word_cons]
  simp only [frontCol_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A permutation of three sums. -/
theorem sum_comm_three {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z] (f : A → B → Z → ℂ) :
    ∑ a, ∑ b, ∑ z, f a b z = ∑ z, ∑ b, ∑ a, f a b z :=
  calc ∑ a, ∑ b, ∑ z, f a b z = ∑ b, ∑ a, ∑ z, f a b z := Finset.sum_comm
    _ = ∑ b, ∑ z, ∑ a, f a b z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ b, ∑ a, f a b z := Finset.sum_comm

/-- The entry of a one-letter diagram extended by the identity on the right is the entry of the
    diagram on the letter times the entry of the word projection of `r` on the rest. -/
theorem mat_idRight_one_apply (c : σ) {u' : List σ} (f : (⟨[c]⟩ : F.Diag) ⟶ ⟨u'⟩) (r : List σ) (b : F.word u')
    (y : F.word r) (a : (F.code c).H) (x : F.word r) :
    mat (F.idRight f r) ((wordAppend _ u' r).symm (b, y)) ((wordHeadEquiv _ c r).symm (a, x)) =
      mat f b ((wordHeadEquiv _ c []).symm (a, ())) * F.wordProj r y x := by
  show (mat f ⊗ₖ F.wordProj r) (wordAppend _ u' r ((wordAppend _ u' r).symm (b, y)))
    ((wordHeadEquiv _ c []).symm (a, ()), x) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The left multiplication by a code at a place, through the slot embedding**: the slotwise product with the slot
embedding of the code as its first factor. -/
theorem mat_leftAt_insert_apply (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (z : F.word w)
    (a : (F.code c).H) (v : F.word w) :
    mat (F.leftAt w p c h) z ((wordHeadEquiv _ c w).symm (a, v)) =
      ∑ b, ∑ y, mat (F.wordMul w) z ((wordAppend _ w w).symm (b, y)) *
        (mat (F.insertAt w p c h) b ((wordHeadEquiv _ c []).symm (a, ())) * F.wordProj w y v) := by
  obtain ⟨C⟩ := F.nonempty_coords
  rw [← C.insertAt_wordMul w p c h]
  show ∑ m, mat (F.wordMul w) z m * mat (F.idRight (F.insertAt w p c h) w) m ((wordHeadEquiv _ c w).symm (a, v)) = _
  rw [sum_word_append F w w]
  simp only [F.mat_idRight_one_apply c (F.insertAt w p c h) w]

/-- **At a place of the first part of an appended word, the left multiplication by a code** is that of the first part
beside the identity of the second, on the points. -/
theorem mat_leftAt_append_left_apply (u r : List σ) (p : ℕ) (hp : p < u.length) (hp' : p < (u ++ r).length)
    (c : σ) (h : u.get ⟨p, hp⟩ = c) (h' : (u ++ r).get ⟨p, hp'⟩ = c) (z : F.word (u ++ r)) (a : (F.code c).H)
    (v₁ : F.word u) (v₂ : F.word r) :
    mat (F.leftAt (u ++ r) ⟨p, hp'⟩ c h') z ((wordHeadEquiv _ c (u ++ r)).symm (a, (wordAppend _ u r).symm (v₁, v₂))) =
      mat (F.leftAt u ⟨p, hp⟩ c h) (wordAppend _ u r z).1 ((wordHeadEquiv _ c u).symm (a, v₁)) *
        F.wordProj r (wordAppend _ u r z).2 v₂ := by
  rw [F.leftAt_append_left u r p hp hp' c h h']
  show (mat (F.leftAt u ⟨p, hp⟩ c h) ⊗ₖ F.wordProj r) (wordAppend _ u r z)
    (wordAppend _ (c :: u) r ((wordHeadEquiv _ c (u ++ r)).symm (a, (wordAppend _ u r).symm (v₁, v₂)))) = _
  rw [wordAppend_cons_symm]
  rfl

/-- **The left multiplication by a vector at a place is supported on the identity of the word.** -/
theorem wordProj_mul_placeMul (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (ξ : (F.code c).H → ℂ) :
    F.wordProj w * F.placeMul w p c h ξ = F.placeMul w p c h ξ := by
  rw [placeMul, ← Matrix.mul_assoc, F.wordProj_mul (mat_isDiagram _)]

/-- **The left multiplication by a vector at a place is the left multiplication of the slotwise product of the word by
the slot embedding of the vector**, on the identity of the word. -/
theorem placeMul_eq_leftMulM (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (ξ : (F.code c).H → ℂ) :
    F.placeMul w p c h ξ = leftMulM (wordPairMul (mat (F.wordMul w)))
      (fun b => ∑ a, mat (F.insertAt w p c h) b ((wordHeadEquiv _ c []).symm (a, ())) * ξ a) * F.wordProj w := by
  ext z v
  rw [placeMul_apply, Matrix.mul_apply]
  simp only [mat_leftAt_insert_apply, leftMulM, wordPairMul, of_apply, submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum]
  refine (sum_comm_three _).trans ?_
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **A permutation diagram of the places carries the left multiplication by a vector at a place to the left
multiplication by the projected vector at the image place.** -/
theorem placeMul_permDiag (v u : List σ) (π : Fin v.length ≃ Fin u.length) (hπ : ∀ i, u.get (π i) = v.get i)
    (p : Fin u.length) (c : σ) (h : u.get p = c) (h' : v.get (π.symm p) = c) (ξ : (F.code c).H → ℂ) :
    mat (F.permDiag v u π hπ) * F.placeMul u p c h ξ =
      F.placeMul v (π.symm p) c h' ((F.code c).P *ᵥ ξ) * mat (F.permDiag v u π hπ) := by
  rw [placeMul, placeMul, ← Matrix.mul_assoc, ← mat_comp, F.leftAt_permDiag v u π hπ p c h h', mat_comp,
    Matrix.mul_assoc, mat_onRest_mul_frontCol, Matrix.mul_assoc]

/-- **At a place of the first part of an appended word, the left multiplication by a vector is that of the first part
beside the identity of the second.** -/
theorem placeMul_append_left (u r : List σ) (p : ℕ) (hp : p < u.length) (hp' : p < (u ++ r).length) (c : σ)
    (h : u.get ⟨p, hp⟩ = c) (h' : (u ++ r).get ⟨p, hp'⟩ = c) (ξ : (F.code c).H → ℂ) :
    F.placeMul (u ++ r) ⟨p, hp'⟩ c h' ξ = wordKron (F.placeMul u ⟨p, hp⟩ c h ξ) (F.wordProj r) := by
  ext z v
  obtain ⟨v₁, v₂, rfl⟩ : ∃ (a : F.word u) (b : F.word r), v = (wordAppend _ u r).symm (a, b) :=
    ⟨_, _, ((wordAppend (fun s => (F.code s).H) u r).symm_apply_apply v).symm⟩
  rw [placeMul_apply, wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, placeMul_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [F.mat_leftAt_append_left_apply u r p hp hp' c h h']
  ring

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
