module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelAbsorb

/-!
# Operators by position in the labelled evaluation

The readers are placed at the half-edges, including both sides of a gate; at a fixed fibre label the projectors
are $P_g,L_i,R_j$, and the product is the identity on the indicated corner and zero elsewhere; contraction at fixed
tags (Lemma 17.27).

On the coordinates of a word (one coordinate per letter) a family of matrices by position, one matrix
on the coordinates of each letter at each position, acts as their Kronecker product (`posOp`). On the
coordinates of the labelled evaluation (a label path and coordinates of the word) it acts diagonally in
the path (`liftPos`). These operators split along concatenations (`posOp_append`), multiply by
positions (`posOp_mul`) and pass into the two factors of a tensor product of the labelled evaluation
(`liftPos_mul_tens2`, `tens2_mul_liftPos`). Hence:
* an atom whose block is the block of a second family between two operators by position is, in the
  labelled evaluation, the atom of the second family between their lifts (`lvalB_atom_posOp`);
* in a layer beside identities, operators by position on the middle expression become operators by
  position on the whole word, supported at the positions of the middle expression (`layer_posOp`);
* a reader layer absorbs the projector it absorbs on its letter (`layer_absorb_left`,
  `layer_absorb_right`) and commutes with every operator that is the identity at its position
  (`layer_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ}

/-- **Families of operators by position**: at every position a matrix on the coordinates of every
letter. -/
abbrev PosFam (dim : Fin n → ℕ) : Type := ℕ → ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ

/-- The family read from the position `m` on. -/
def PosFam.shift (m : ℕ) (F : PosFam dim) : PosFam dim := fun k => F (k + m)

/-- **The operator of a family by position on a word**: the Kronecker product of its matrices at the
letters of the word. -/
def posOp : ∀ w : List (Fin n), PosFam dim → Matrix (WordIdx dim w) (WordIdx dim w) ℂ
  | [], _ => 1
  | a :: w, F => F 0 a ⊗ₖ posOp w (PosFam.shift 1 F)

/-- The entries of the position operator on `a :: w`. -/
theorem posOp_cons_apply (a : Fin n) (w : List (Fin n)) (F : PosFam dim) (ja ja' : Fin (dim a))
    (j j' : WordIdx dim w) :
    posOp (a :: w) F ((ja, j) : WordIdx dim (a :: w)) (ja', j') = F 0 a ja ja' * posOp w (PosFam.shift 1 F) j j' :=
  rfl

/-- The position operator on the empty word is `1`. -/
theorem posOp_nil_apply (F : PosFam dim) (j j' : WordIdx dim []) : posOp [] F j j' = 1 := by
  show (1 : Matrix Unit Unit ℂ) j j' = 1
  rfl

/-- **The operator by position of a concatenation** is the product of those of its parts, the second
read from the length of the first. -/
theorem posOp_append (F : PosFam dim) : ∀ (u u' : List (Fin n)) (j j' : WordIdx dim (u ++ u')),
    posOp (u ++ u') F j j' =
      posOp u F (appendEquiv dim u u' j).1 (appendEquiv dim u u' j').1 *
        posOp u' (PosFam.shift u.length F) (appendEquiv dim u u' j).2 (appendEquiv dim u u' j').2
  | [], u', j, j' => by
    rw [appendEquiv_nil_apply, appendEquiv_nil_apply, posOp_nil_apply, one_mul]
    rfl
  | a :: u, u', (ja, j), (ja', j') => by
    rw [appendEquiv_cons_apply, appendEquiv_cons_apply]
    show F 0 a ja ja' * posOp (u ++ u') (PosFam.shift 1 F) j j' =
      (F 0 a ja ja' * posOp u (PosFam.shift 1 F) _ _) * posOp u' (PosFam.shift (u.length + 1) F) _ _
    rw [posOp_append (PosFam.shift 1 F) u u' j j', mul_assoc]
    have : PosFam.shift u.length (PosFam.shift 1 F) = PosFam.shift (u.length + 1) F := by
      funext k
      simp only [PosFam.shift]
      congr 1
    rw [this]

/-- Position operators are multiplicative. -/
theorem posOp_mul : ∀ (w : List (Fin n)) (F G : PosFam dim), posOp w F * posOp w G = posOp w (F * G)
  | [], _, _ => Matrix.one_mul 1
  | a :: w, F, G => by
    show (F 0 a ⊗ₖ posOp w (PosFam.shift 1 F)) * (G 0 a ⊗ₖ posOp w (PosFam.shift 1 G)) =
      (F * G) 0 a ⊗ₖ posOp w (PosFam.shift 1 (F * G))
    rw [← Matrix.mul_kronecker_mul, posOp_mul w]
    rfl

/-- The position operator of the identity family is the identity. -/
theorem posOp_one : ∀ w : List (Fin n), posOp w (1 : PosFam dim) = 1
  | [] => rfl
  | a :: w => by
    show (1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ) ⊗ₖ posOp w (PosFam.shift 1 1) = 1
    have : PosFam.shift 1 (1 : PosFam dim) = 1 := rfl
    rw [this, posOp_one w, Matrix.one_kronecker_one]

/-- The operator by position on a word reads the family only at the positions of the word. -/
theorem posOp_congr : ∀ (w : List (Fin n)) {F G : PosFam dim}, (∀ k < w.length, F k = G k) →
    posOp w F = posOp w G
  | [], _, _, _ => rfl
  | a :: w, F, G, h => by
    show F 0 a ⊗ₖ posOp w (PosFam.shift 1 F) = G 0 a ⊗ₖ posOp w (PosFam.shift 1 G)
    rw [h 0 (by simp), posOp_congr w (F := PosFam.shift 1 F) (G := PosFam.shift 1 G)
      (fun k hk => h (k + 1) (by simp; omega))]

/-! ## Lifts to the labelled evaluation -/

open Classical in
/-- **The lift of a family by position** to the coordinates of the labelled evaluation: diagonal in
the label path. -/
def liftPos (Λ : Type) [Fintype Λ] [DecidableEq Λ] (w : List (Fin n)) (F : PosFam dim) :
    Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ :=
  fun a b => if a.1 = b.1 then posOp w F a.2 b.2 else 0

/-- Left multiplication by a lifted position operator, entrywise. -/
theorem liftPos_mul_apply {X : Type} [Fintype X] (w : List (Fin n)) (F : PosFam dim)
    (M : Matrix (Path Λ w × WordIdx dim w) X ℂ) (q : Path Λ w) (j : WordIdx dim w) (y : X) :
    (liftPos Λ w F * M) (q, j) y = ∑ j', posOp w F j j' * M (q, j') y := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
  · refine Finset.sum_congr rfl fun j' _ => ?_
    simp [liftPos]
  · intro q' _ hq
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [liftPos, Ne.symm hq]
  · intro h; exact absurd (Finset.mem_univ q) h

/-- Right multiplication by a lifted position operator, entrywise. -/
theorem mul_liftPos_apply {X : Type} [Fintype X] (w : List (Fin n)) (F : PosFam dim)
    (M : Matrix X (Path Λ w × WordIdx dim w) ℂ) (x : X) (p : Path Λ w) (i : WordIdx dim w) :
    (M * liftPos Λ w F) x (p, i) = ∑ i', M x (p, i') * posOp w F i' i := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun i' _ => ?_
    simp [liftPos]
  · intro p' _ hp
    refine Finset.sum_eq_zero fun i' _ => ?_
    simp [liftPos, hp]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- Lifted position operators are multiplicative. -/
theorem liftPos_mul (w : List (Fin n)) (F G : PosFam dim) :
    (liftPos Λ w F * liftPos Λ w G : Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ) = liftPos Λ w (F * G) := by
  classical
  ext ⟨q, j⟩ ⟨p, i⟩
  rw [liftPos_mul_apply]
  by_cases h : q = p
  · subst h
    simp [liftPos, ← posOp_mul, Matrix.mul_apply]
  · simp [liftPos, h]

/-- The lift of the identity family is the identity. -/
theorem liftPos_one (w : List (Fin n)) :
    (liftPos Λ w (1 : PosFam dim) : Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ) = 1 := by
  classical
  ext ⟨q, j⟩ ⟨p, i⟩
  simp only [liftPos, posOp_one, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The lifted operator depends only on the positions within the word. -/
theorem liftPos_congr (w : List (Fin n)) {F G : PosFam dim} (h : ∀ k < w.length, F k = G k) :
    (liftPos Λ w F : Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ) = liftPos Λ w G := by
  unfold liftPos
  rw [posOp_congr w h]

/-- A family equal to `1` on the word lifts to the identity. -/
theorem liftPos_eq_one (w : List (Fin n)) {F : PosFam dim} (h : ∀ k < w.length, F k = 1) :
    (liftPos Λ w F : Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ) = 1 :=
  (liftPos_congr w h).trans (liftPos_one w)

/-! ## Tensor products in the labelled evaluation -/

/-- **The tensor product of two matrices of the labelled evaluation** (the tensor product of
`lvalB`). -/
def tens2 {u v u' v' : List (Fin n)} (A : Matrix (Path Λ v × WordIdx dim v) (Path Λ u × WordIdx dim u) ℂ)
    (B : Matrix (Path Λ v' × WordIdx dim v') (Path Λ u' × WordIdx dim u') ℂ) :
    Matrix (Path Λ (v ++ v') × WordIdx dim (v ++ v')) (Path Λ (u ++ u') × WordIdx dim (u ++ u')) ℂ :=
  fun a b =>
    A (pathL v v' a.1, (appendEquiv dim v v' a.2).1) (pathL u u' b.1, (appendEquiv dim u u' b.2).1) *
      B (pathR v v' a.1, (appendEquiv dim v v' a.2).2) (pathR u u' b.1, (appendEquiv dim u u' b.2).2)

variable {A : Type} {inp out : A → List (Fin n)}

/-- **An operator by position enters the two factors of a tensor product** (on the left). -/
theorem liftPos_mul_tens2 {u v u' v' : List (Fin n)} (F : PosFam dim)
    (X : Matrix (Path Λ v × WordIdx dim v) (Path Λ u × WordIdx dim u) ℂ)
    (Y : Matrix (Path Λ v' × WordIdx dim v') (Path Λ u' × WordIdx dim u') ℂ) :
    liftPos Λ (v ++ v') F * tens2 X Y = tens2 (liftPos Λ v F * X) (liftPos Λ v' (PosFam.shift v.length F) * Y) := by
  ext ⟨q, j⟩ ⟨p, i⟩
  rw [liftPos_mul_apply]
  show _ = (liftPos Λ v F * X) (pathL v v' q, (appendEquiv dim v v' j).1) _ *
    (liftPos Λ v' (PosFam.shift v.length F) * Y) (pathR v v' q, (appendEquiv dim v v' j).2) _
  rw [liftPos_mul_apply, liftPos_mul_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (appendEquiv dim v v').sum_comp]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp only [tens2, posOp_append]
  ring

/-- **An operator by position enters the two factors of a tensor product** (on the right). -/
theorem tens2_mul_liftPos {u v u' v' : List (Fin n)} (F : PosFam dim)
    (X : Matrix (Path Λ v × WordIdx dim v) (Path Λ u × WordIdx dim u) ℂ)
    (Y : Matrix (Path Λ v' × WordIdx dim v') (Path Λ u' × WordIdx dim u') ℂ) :
    tens2 X Y * liftPos Λ (u ++ u') F = tens2 (X * liftPos Λ u F) (Y * liftPos Λ u' (PosFam.shift u.length F)) := by
  ext ⟨q, j⟩ ⟨p, i⟩
  rw [mul_liftPos_apply]
  show _ = (X * liftPos Λ u F) _ (pathL u u' p, (appendEquiv dim u u' i).1) *
    (Y * liftPos Λ u' (PosFam.shift u.length F)) _ (pathR u u' p, (appendEquiv dim u u' i).2)
  rw [mul_liftPos_apply, mul_liftPos_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (appendEquiv dim u u').sum_comp]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp only [tens2, posOp_append]
  ring

/-! ## Atoms and layers -/

variable (blk blk' : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) ℂ)

/-- **An atom between operators by position**: when the block of the first family is the block of the
second between two operators by position (at label paths with common end labels), its labelled
evaluation is that of the second between their lifts. -/
theorem lvalB_atom_posOp (a : A) (Fo Fi : PosFam dim)
    (h : ∀ p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      blk' a p q = posOp (out a) Fo * blk a p q * posOp (inp a) Fi) :
    lvalB blk' (PExpr.atom (inp := inp) (out := out) a) =
      liftPos Λ (out a) Fo * lvalB blk (PExpr.atom (inp := inp) (out := out) a) * liftPos Λ (inp a) Fi := by
  classical
  ext ⟨q, j⟩ ⟨p, i⟩
  rw [mul_liftPos_apply]
  simp only [liftPos_mul_apply]
  show (if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then blk' a p q j i else 0) =
    ∑ i', (∑ j', posOp (out a) Fo j j' * (if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then blk a p q j' i' else 0)) *
      posOp (inp a) Fi i' i
  split_ifs with hc
  · rw [h p q hc.1 hc.2, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Matrix.mul_apply]
  · simp

/-- **A one-letter atom absorbing an operator on the left.** -/
theorem lvalB_atom_absorb_left (a : A) (F : PosFam dim) (h : ∀ p q, posOp (out a) F * blk a p q = blk a p q) :
    liftPos Λ (out a) F * lvalB blk (PExpr.atom (inp := inp) (out := out) a) =
      lvalB blk (PExpr.atom (inp := inp) (out := out) a) := by
  classical
  ext ⟨q, j⟩ ⟨p, i⟩
  rw [liftPos_mul_apply]
  show ∑ j', posOp (out a) F j j' * (if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then blk a p q j' i else 0) =
    if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then blk a p q j i else 0
  split_ifs with hc
  · rw [← Matrix.mul_apply, h p q]
  · simp

/-- **A one-letter atom absorbing an operator on the right.** -/
theorem lvalB_atom_absorb_right (a : A) (F : PosFam dim) (h : ∀ p q, blk a p q * posOp (inp a) F = blk a p q) :
    lvalB blk (PExpr.atom (inp := inp) (out := out) a) * liftPos Λ (inp a) F =
      lvalB blk (PExpr.atom (inp := inp) (out := out) a) := by
  classical
  ext ⟨q, j⟩ ⟨p, i⟩
  rw [mul_liftPos_apply]
  show ∑ i', (if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then blk a p q j i' else 0) * posOp (inp a) F i' i =
    if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then blk a p q j i else 0
  split_ifs with hc
  · rw [← Matrix.mul_apply, h p q]
  · simp

/-- The family supported at the positions `[m, m + len)`, read there from position `0`. -/
def PosFam.emb (m len : ℕ) (F : PosFam dim) : PosFam dim := fun k => if m ≤ k ∧ k < m + len then F (k - m) else 1

/-- The family equal to `M` at the position `m` and to the identity elsewhere. -/
def PosFam.single (m : ℕ) (M : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) : PosFam dim :=
  fun k => if k = m then M else 1

/-- The block value of a layer is that of the tensor product with identities. -/
theorem layer_eq_tens2 (l r : List (Fin n)) {u v : List (Fin n)} (e : PExpr A inp out u v) :
    lvalB blk (.tensor (.tensor (.id l) e) (.id r)) = tens2 (tens2 1 (lvalB blk e)) 1 := rfl

/-- **A layer beside identities between operators by position**: operators by position on the middle
expression become operators by position on the whole word, supported at the positions of the middle
expression. -/
theorem layer_posOp (l r : List (Fin n)) {u v : List (Fin n)} (e : PExpr A inp out u v) (Fo Fi : PosFam dim)
    (he : lvalB blk' e = liftPos Λ v Fo * lvalB blk e * liftPos Λ u Fi) :
    lvalB blk' (.tensor (.tensor (.id l) e) (.id r)) =
      liftPos Λ ((l ++ v) ++ r) (PosFam.emb l.length v.length Fo) * lvalB blk (.tensor (.tensor (.id l) e) (.id r)) *
        liftPos Λ ((l ++ u) ++ r) (PosFam.emb l.length u.length Fi) := by
  rw [layer_eq_tens2, layer_eq_tens2, he, liftPos_mul_tens2, liftPos_mul_tens2, tens2_mul_liftPos, tens2_mul_liftPos]
  have hl : ∀ len (F : PosFam dim), (liftPos Λ l (PosFam.emb l.length len F) :
      Matrix (Path Λ l × WordIdx dim l) (Path Λ l × WordIdx dim l) ℂ) = 1 :=
    fun len F => liftPos_eq_one l fun k hk => by simp [PosFam.emb]; omega
  have hm : ∀ (w : List (Fin n)) (F : PosFam dim), (liftPos Λ w (PosFam.shift l.length (PosFam.emb l.length w.length F)) :
      Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ) = liftPos Λ w F :=
    fun w F => liftPos_congr w fun k hk => by
      simp only [PosFam.shift, PosFam.emb]
      split_ifs with hk'
      · congr 1; omega
      · exfalso; omega
  have hr : ∀ (w : List (Fin n)) (F : PosFam dim), (liftPos Λ r (PosFam.shift (l ++ w).length (PosFam.emb l.length w.length F)) :
      Matrix (Path Λ r × WordIdx dim r) (Path Λ r × WordIdx dim r) ℂ) = 1 :=
    fun w F => liftPos_eq_one r fun k hk => by
      simp only [PosFam.shift, PosFam.emb, List.length_append]
      split_ifs with hk'
      · exfalso; omega
      · rfl
  rw [hl, hl, hm, hm, hr, hr]
  simp only [Matrix.mul_one]

/-- **A reader layer absorbs on the left** the operator its middle expression absorbs. -/
theorem layer_absorb_left (l r : List (Fin n)) {v : List (Fin n)} (hv : 0 < v.length) (e : PExpr A inp out v v)
    (M : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ)
    (he : liftPos Λ v (PosFam.single 0 M) * lvalB blk e = lvalB blk e) :
    liftPos Λ ((l ++ v) ++ r) (PosFam.single l.length M) * lvalB blk (.tensor (.tensor (.id l) e) (.id r)) =
      lvalB blk (.tensor (.tensor (.id l) e) (.id r)) := by
  rw [layer_eq_tens2, liftPos_mul_tens2, liftPos_mul_tens2]
  have h1 : (liftPos Λ l (PosFam.single l.length M) : Matrix (Path Λ l × WordIdx dim l) (Path Λ l × WordIdx dim l) ℂ) = 1 :=
    liftPos_eq_one l fun k hk => by simp [PosFam.single]; omega
  have h2 : (liftPos Λ v (PosFam.shift l.length (PosFam.single l.length M)) :
      Matrix (Path Λ v × WordIdx dim v) (Path Λ v × WordIdx dim v) ℂ) = liftPos Λ v (PosFam.single 0 M) :=
    liftPos_congr v fun k _ => by
      simp only [PosFam.shift, PosFam.single]
      by_cases hk : k = 0 <;> simp [hk]
  have h3 : (liftPos Λ r (PosFam.shift (l ++ v).length (PosFam.single l.length M)) :
      Matrix (Path Λ r × WordIdx dim r) (Path Λ r × WordIdx dim r) ℂ) = 1 :=
    liftPos_eq_one r fun k _ => by
      simp only [PosFam.shift, PosFam.single, List.length_append]
      split_ifs with hk'
      · exfalso; omega
      · rfl
  rw [h1, h2, h3, he, Matrix.one_mul, Matrix.one_mul]

/-- **A reader layer absorbs on the right** the operator its middle expression absorbs. -/
theorem layer_absorb_right (l r : List (Fin n)) {v : List (Fin n)} (hv : 0 < v.length) (e : PExpr A inp out v v)
    (M : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ)
    (he : lvalB blk e * liftPos Λ v (PosFam.single 0 M) = lvalB blk e) :
    lvalB blk (.tensor (.tensor (.id l) e) (.id r)) * liftPos Λ ((l ++ v) ++ r) (PosFam.single l.length M) =
      lvalB blk (.tensor (.tensor (.id l) e) (.id r)) := by
  rw [layer_eq_tens2, tens2_mul_liftPos, tens2_mul_liftPos]
  have h1 : (liftPos Λ l (PosFam.single l.length M) : Matrix (Path Λ l × WordIdx dim l) (Path Λ l × WordIdx dim l) ℂ) = 1 :=
    liftPos_eq_one l fun k hk => by simp [PosFam.single]; omega
  have h2 : (liftPos Λ v (PosFam.shift l.length (PosFam.single l.length M)) :
      Matrix (Path Λ v × WordIdx dim v) (Path Λ v × WordIdx dim v) ℂ) = liftPos Λ v (PosFam.single 0 M) :=
    liftPos_congr v fun k _ => by
      simp only [PosFam.shift, PosFam.single]
      by_cases hk : k = 0 <;> simp [hk]
  have h3 : (liftPos Λ r (PosFam.shift (l ++ v).length (PosFam.single l.length M)) :
      Matrix (Path Λ r × WordIdx dim r) (Path Λ r × WordIdx dim r) ℂ) = 1 :=
    liftPos_eq_one r fun k _ => by
      simp only [PosFam.shift, PosFam.single, List.length_append]
      split_ifs with hk'
      · exfalso; omega
      · rfl
  rw [h1, h2, h3, he, Matrix.mul_one, Matrix.mul_one]

/-- **A layer commutes with every operator by position that is the identity at the positions of its
middle expression.** -/
theorem layer_comm (l r : List (Fin n)) {v : List (Fin n)} (e : PExpr A inp out v v) (F : PosFam dim)
    (hF : ∀ k < v.length, F (l.length + k) = 1) :
    liftPos Λ ((l ++ v) ++ r) F * lvalB blk (.tensor (.tensor (.id l) e) (.id r)) =
      lvalB blk (.tensor (.tensor (.id l) e) (.id r)) * liftPos Λ ((l ++ v) ++ r) F := by
  rw [layer_eq_tens2, liftPos_mul_tens2, liftPos_mul_tens2, tens2_mul_liftPos, tens2_mul_liftPos]
  have h2 : (liftPos Λ v (PosFam.shift l.length F) : Matrix (Path Λ v × WordIdx dim v) (Path Λ v × WordIdx dim v) ℂ) = 1 :=
    liftPos_eq_one v fun k hk => by
      simp only [PosFam.shift]
      rw [add_comm]; exact hF k hk
  rw [h2, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
