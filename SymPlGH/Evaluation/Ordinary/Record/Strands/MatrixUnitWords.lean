module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRelations
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LegPositions
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorFamily

/-!
# Index slots at the positions of a word and the fibres of maps commuting with matrix units

See Lemma 17.27.

An index slot of a set `A` gives one of `A × C` on the first factor (`IdxShift.headShift`) and one of `C × A` on the
second (`IdxShift.tailShift`), live where the slot of `A` is live, whose matrix units are those of the slot beside the
identity (`IdxShift.op_headShift`, `IdxShift.op_tailShift`). Given slots of the coordinates of the letters carrying
matrix units (`Acts`), the slot of the letter at a position of a word is a slot of the coordinates of the word
(`wordShift`); the operator by position of the units of the letters at that position is the unit of this slot
(`posOp_single_op`), and slots at distinct positions, or independent slots of one letter, are independent
(`wordShift_indep`).

In Kronecker coordinates, when the units of the slots of the letters, read through the letter columns, are the blocks
`H` of operators on the fibres and keep the labels, a fibre map `Ψ` of a word whose operators at positions (`shapeAt`)
commute with `Ψ`, act alike on it or after it, has its Kronecker block commuting with the units of the slots, acting
alike on it or after it (`opCommute_kron`, `opBalancedOut_kron`, `opPairedIn_kron`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix
open scoped Matrix Kronecker BigOperators

namespace IdxShift

variable {A C Blk : Type} {B : ℕ}

/-- **The slot on the first factor of a product.** -/
def headShift (S : IdxShift A Blk B) : IdxShift (A × C) Blk B where
  live o := S.live o.1
  blk o := S.blk o.1
  idx o := S.idx o.1
  set o r := (S.set o.1 r, o.2)
  live_set o r := S.live_set o.1 r
  set_dead o r h := Prod.ext (S.set_dead o.1 r h) rfl
  idx_set o r h := S.idx_set o.1 r h
  set_idx o := Prod.ext (S.set_idx o.1) rfl
  set_set o r r' := Prod.ext (S.set_set o.1 r r') rfl
  blk_set o r := S.blk_set o.1 r

/-- **The slot on the second factor of a product.** -/
def tailShift (S : IdxShift A Blk B) : IdxShift (C × A) Blk B where
  live o := S.live o.2
  blk o := S.blk o.2
  idx o := S.idx o.2
  set o r := (o.1, S.set o.2 r)
  live_set o r := S.live_set o.2 r
  set_dead o r h := Prod.ext rfl (S.set_dead o.2 r h)
  idx_set o r h := S.idx_set o.2 r h
  set_idx o := Prod.ext rfl (S.set_idx o.2)
  set_set o r r' := Prod.ext rfl (S.set_set o.2 r r')
  blk_set o r := S.blk_set o.2 r

variable [DecidableEq A] [DecidableEq C] [DecidableEq Blk]

/-- The units of the slot on the first factor are the units of the slot beside the identity. -/
theorem op_headShift (S : IdxShift A Blk B) (i : Blk) (r s : Fin B) :
    (headShift (C := C) S).op i r s = S.op i r s ⊗ₖ (1 : Matrix C C ℂ) := by
  ext ⟨a', c'⟩ ⟨a, c⟩
  simp only [op, headShift, of_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c' = c
  · subst hc
    simp
  · simp [hc]

/-- The units of the slot on the second factor are the identity beside the units of the slot. -/
theorem op_tailShift (S : IdxShift A Blk B) (i : Blk) (r s : Fin B) :
    (tailShift (C := C) S).op i r s = (1 : Matrix C C ℂ) ⊗ₖ S.op i r s := by
  ext ⟨c', a'⟩ ⟨c, a⟩
  simp only [op, tailShift, of_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c' = c
  · subst hc
    simp
  · simp [hc]

omit [DecidableEq A] [DecidableEq C] [DecidableEq Blk] in
/-- Slots on the two factors of a product are independent. -/
theorem indep_head_tail (S : IdxShift A Blk B) (T : IdxShift C Blk B) :
    Indep (headShift (C := C) S) (tailShift (C := A) T) where
  live_set _ _ := rfl
  live_set' _ _ := rfl
  blk_set _ _ := rfl
  idx_set _ _ := rfl
  blk_set' _ _ := rfl
  idx_set' _ _ := rfl
  comm _ _ _ := rfl

omit [DecidableEq A] [DecidableEq C] [DecidableEq Blk] in
/-- The slots on the first factor of independent slots are independent. -/
theorem Indep.head {S T : IdxShift A Blk B} (h : Indep S T) : Indep (headShift (C := C) S) (headShift (C := C) T) where
  live_set o r := h.live_set o.1 r
  live_set' o r := h.live_set' o.1 r
  blk_set o r := h.blk_set o.1 r
  idx_set o r := h.idx_set o.1 r
  blk_set' o r := h.blk_set' o.1 r
  idx_set' o r := h.idx_set' o.1 r
  comm o r r' := Prod.ext (h.comm o.1 r r') rfl

omit [DecidableEq A] [DecidableEq C] [DecidableEq Blk] in
/-- The slots on the second factor of independent slots are independent. -/
theorem Indep.tail {S T : IdxShift A Blk B} (h : Indep S T) : Indep (tailShift (C := C) S) (tailShift (C := C) T) where
  live_set o r := h.live_set o.2 r
  live_set' o r := h.live_set' o.2 r
  blk_set o r := h.blk_set o.2 r
  idx_set o r := h.idx_set o.2 r
  blk_set' o r := h.blk_set' o.2 r
  idx_set' o r := h.idx_set' o.2 r
  comm o r r' := Prod.ext rfl (h.comm o.2 r r')

omit [DecidableEq A] [DecidableEq C] [DecidableEq Blk] in
/-- Independence of slots is symmetric. -/
theorem Indep.symm {S T : IdxShift A Blk B} (h : Indep S T) : Indep T S where
  live_set := h.live_set'
  live_set' := h.live_set
  blk_set := h.blk_set'
  idx_set := h.idx_set'
  blk_set' := h.blk_set
  idx_set' := h.idx_set
  comm o r r' := (h.comm o r' r).symm

end IdxShift

section Words

variable {n : ℕ} {dim : Fin n → ℕ} {Blk : Type} {B : ℕ} (Acts : Fin n → Prop)
  (S : ∀ x : Fin n, Acts x → IdxShift (Fin (dim x)) Blk B)

/-- **The slot at a position of a word**: the slot of the letter there, on its coordinate. -/
def wordShift : ∀ (w : List (Fin n)) (m : ℕ) (hm : m < w.length), Acts w[m] → IdxShift (WordIdx dim w) Blk B
  | [], _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | x :: _, 0, _, h => IdxShift.headShift (S x h)
  | _ :: w, m + 1, hm, h => IdxShift.tailShift (wordShift w m (by simp only [List.length_cons] at hm; omega) h)

variable [DecidableEq Blk] [DecidablePred Acts]

/-- **The units of the letters at a position**: the unit of the slot of a letter carrying matrix units, the identity
on the other letters. -/
def letterOps (i : Blk) (r s : Fin B) : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ :=
  fun x => if h : Acts x then (S x h).op i r s else 1

/-- **The operator by position of the units of the letters at a position is the unit of the slot of the word
there.** -/
theorem posOp_single_op (i : Blk) (r s : Fin B) :
    ∀ (w : List (Fin n)) (m : ℕ) (hm : m < w.length) (h : Acts w[m]),
      posOp w (PosFam.single m (letterOps Acts S i r s)) = (wordShift Acts S w m hm h).op i r s
  | [], _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | x :: w, 0, _, h => by
    have hsh : PosFam.shift 1 (PosFam.single 0 (letterOps Acts S i r s)) = (1 : PosFam dim) := by
      funext k
      simp [PosFam.shift, PosFam.single]
    show PosFam.single 0 (letterOps Acts S i r s) 0 x ⊗ₖ
        posOp w (PosFam.shift 1 (PosFam.single 0 (letterOps Acts S i r s))) = _
    rw [hsh, posOp_one]
    have h' : Acts x := h
    simp only [wordShift, IdxShift.op_headShift, PosFam.single, ↓reduceIte, letterOps, h', ↓reduceDIte]
  | x :: w, m + 1, hm, h => by
    have hsh : PosFam.shift 1 (PosFam.single (m + 1) (letterOps Acts S i r s)) =
        PosFam.single m (letterOps Acts S i r s) := by
      funext k
      simp [PosFam.shift, PosFam.single]
    show PosFam.single (m + 1) (letterOps Acts S i r s) 0 x ⊗ₖ
        posOp w (PosFam.shift 1 (PosFam.single (m + 1) (letterOps Acts S i r s))) = _
    rw [hsh, posOp_single_op i r s w m _ h]
    simp only [wordShift, IdxShift.op_tailShift, PosFam.single]
    rfl

omit [DecidableEq Blk] [DecidablePred Acts] in
/-- **Slots at distinct positions of a word are independent.** -/
theorem wordShift_indep_ne (T : ∀ x : Fin n, Acts x → IdxShift (Fin (dim x)) Blk B) :
    ∀ (w : List (Fin n)) (m m' : ℕ) (hm : m < w.length) (hm' : m' < w.length) (h : Acts w[m]) (h' : Acts w[m']),
      m ≠ m' → IdxShift.Indep (wordShift Acts S w m hm h) (wordShift Acts T w m' hm' h')
  | [], _, _, hm, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _, _, _, _, hne => absurd rfl hne
  | x :: _, 0, _ + 1, _, _, h, _, _ => IdxShift.indep_head_tail (S x h) _
  | x :: _, _ + 1, 0, _, _, _, h', _ => (IdxShift.indep_head_tail (T x h') _).symm
  | _ :: w, m + 1, m' + 1, hm, hm', h, h', hne =>
    IdxShift.Indep.tail (wordShift_indep_ne T w m m' _ _ h h' fun e => hne (by rw [e]))

omit [DecidableEq Blk] [DecidablePred Acts] in
/-- **Independent slots of the letter at one position of a word give independent slots of the word.** -/
theorem wordShift_indep_same (T : ∀ x : Fin n, Acts x → IdxShift (Fin (dim x)) Blk B)
    (hST : ∀ x (h h' : Acts x), IdxShift.Indep (S x h) (T x h')) :
    ∀ (w : List (Fin n)) (m : ℕ) (hm : m < w.length) (h h' : Acts w[m]),
      IdxShift.Indep (wordShift Acts S w m hm h) (wordShift Acts T w m hm h')
  | [], _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | x :: _, 0, _, h, h' => IdxShift.Indep.head (hST x h h')
  | _ :: w, m + 1, _, h, h' => IdxShift.Indep.tail (wordShift_indep_same T hST w m _ h h')

end Words

section Kron

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- The blocks of letter operators read through the letter columns. -/
abbrev colBlocks (P : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ) :
    ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ :=
  fun x a b => (letterCol Φ σ x a b)ᴴ * P x * letterCol Φ σ x a b

variable {Φ σ}

/-- **A fibre map commuting with letter operators at positions has its Kronecker block commuting with the operators by
position**, when the letter operators keep the labels. -/
theorem kron_posOp_comm (P Q : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hP : ∀ x s s', P x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    (hQ : ∀ x s s', Q x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    {wo wi : List (Fin n)} (m m' : ℕ) (a c : J₀) (Ψ : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ)
    (hΨ : shapeAt Φ σ (colBlocks Φ σ P) wo m a c * Ψ = Ψ * shapeAt Φ σ (colBlocks Φ σ Q) wi m' a c) :
    posOp wo (PosFam.single m P) * (kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ) =
      kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ * posOp wi (PosFam.single m' Q) := by
  have hLP := labelDiag_single Φ σ m P hP
  have h_lq := labelDiag_single Φ σ m' Q hQ
  calc posOp wo (PosFam.single m P) * (kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ) =
        posOp wo (PosFam.single m P) * kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = kronAt Φ σ wo a c * (kronAt Φ σ wo a c)ᴴ * posOp wo (PosFam.single m P) * kronAt Φ σ wo a c * Ψ *
          (kronAt Φ σ wi a c)ᴴ := by rw [kronAt_posOp Φ σ wo _ hLP a c]
    _ = kronAt Φ σ wo a c * ((kronAt Φ σ wo a c)ᴴ * posOp wo (PosFam.single m P) * kronAt Φ σ wo a c) * Ψ *
          (kronAt Φ σ wi a c)ᴴ := by simp only [Matrix.mul_assoc]
    _ = kronAt Φ σ wo a c * (shapeAt Φ σ (colBlocks Φ σ P) wo m a c * Ψ) * (kronAt Φ σ wi a c)ᴴ := by
        rw [kronAt_conj_posOp_single Φ σ P hP wo m a c, Matrix.mul_assoc (kronAt Φ σ wo a c)]
    _ = kronAt Φ σ wo a c * (Ψ * ((kronAt Φ σ wi a c)ᴴ * posOp wi (PosFam.single m' Q) * kronAt Φ σ wi a c)) *
          (kronAt Φ σ wi a c)ᴴ := by rw [hΨ, kronAt_conj_posOp_single Φ σ Q hQ wi m' a c]
    _ = kronAt Φ σ wo a c * Ψ * ((kronAt Φ σ wi a c)ᴴ * posOp wi (PosFam.single m' Q) *
          (kronAt Φ σ wi a c * (kronAt Φ σ wi a c)ᴴ)) := by simp only [Matrix.mul_assoc]
    _ = kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ * posOp wi (PosFam.single m' Q) := by
        rw [kronAt_conj_posOp Φ σ wi _ h_lq a c]
        simp only [Matrix.mul_assoc]

/-- **Two letter operators at positions of the output acting alike on a fibre map** act alike on its Kronecker block,
when they keep the labels. -/
theorem kron_posOp_out (P Q : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hP : ∀ x s s', P x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    (hQ : ∀ x s s', Q x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    {wo wi : List (Fin n)} (m m' : ℕ) (a c : J₀) (Ψ : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ)
    (hΨ : shapeAt Φ σ (colBlocks Φ σ P) wo m a c * Ψ = shapeAt Φ σ (colBlocks Φ σ Q) wo m' a c * Ψ) :
    posOp wo (PosFam.single m P) * (kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ) =
      posOp wo (PosFam.single m' Q) * (kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ) := by
  have hLP := labelDiag_single Φ σ m P hP
  have h_lq := labelDiag_single Φ σ m' Q hQ
  have key : ∀ (G : PosFam (pdim Φ σ)), LabelDiag Φ σ G →
      posOp wo G * (kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ) =
        kronAt Φ σ wo a c * ((kronAt Φ σ wo a c)ᴴ * posOp wo G * kronAt Φ σ wo a c * Ψ) *
          (kronAt Φ σ wi a c)ᴴ := fun G hG => by
    calc posOp wo G * (kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ) =
          posOp wo G * kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ := by simp only [Matrix.mul_assoc]
      _ = kronAt Φ σ wo a c * (kronAt Φ σ wo a c)ᴴ * posOp wo G * kronAt Φ σ wo a c * Ψ *
            (kronAt Φ σ wi a c)ᴴ := by rw [kronAt_posOp Φ σ wo _ hG a c]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [key _ hLP, key _ h_lq, kronAt_conj_posOp_single Φ σ P hP wo m a c,
    kronAt_conj_posOp_single Φ σ Q hQ wo m' a c, hΨ]

/-- **Two letter operators at positions of the input acting alike after a fibre map** act alike after its Kronecker
block, when they keep the labels. -/
theorem kron_posOp_in (P Q : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hP : ∀ x s s', P x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    (hQ : ∀ x s s', Q x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    {wo wi : List (Fin n)} (m m' : ℕ) (a c : J₀) (Ψ : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ)
    (hΨ : Ψ * shapeAt Φ σ (colBlocks Φ σ P) wi m a c = Ψ * shapeAt Φ σ (colBlocks Φ σ Q) wi m' a c) :
    kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ * posOp wi (PosFam.single m P) =
      kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ * posOp wi (PosFam.single m' Q) := by
  have hLP := labelDiag_single Φ σ m P hP
  have h_lq := labelDiag_single Φ σ m' Q hQ
  have key : ∀ (G : PosFam (pdim Φ σ)), LabelDiag Φ σ G →
      kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ * posOp wi G =
        kronAt Φ σ wo a c * (Ψ * ((kronAt Φ σ wi a c)ᴴ * posOp wi G * kronAt Φ σ wi a c)) *
          (kronAt Φ σ wi a c)ᴴ := fun G hG => by
    calc kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ * posOp wi G =
          kronAt Φ σ wo a c * Ψ * ((kronAt Φ σ wi a c)ᴴ * posOp wi G *
            (kronAt Φ σ wi a c * (kronAt Φ σ wi a c)ᴴ)) := by
          rw [kronAt_conj_posOp Φ σ wi _ hG a c]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [key _ hLP, key _ h_lq, kronAt_conj_posOp_single Φ σ P hP wi m a c,
    kronAt_conj_posOp_single Φ σ Q hQ wi m' a c, hΨ]

end Kron

end SymPlGH.Evaluation.Ordinary.TypedRecord
