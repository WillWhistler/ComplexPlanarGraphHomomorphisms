module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTuplesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The relation (E) of the atoms of type Q through the live coordinates

See Lemma 17.27.

Let a family of the fibre vanish off the tuples of live letters, with a bit split of its restriction to the live
coordinates (`QSplitK`). A strand matrix of an atom, padded from Kronecker products of matrix parts and the bit parts
of the split, whose matrix parts satisfy the relation with the restricted matrix parts through the frames of the matrix
parts and lie in their range, satisfies the relation (E) with the fibre block of the family through the graded frames of
type Q of the whole fibre (`QTuplesF.rel_padded_live`): on the live coordinates through `qAtom_frameK` and the padding,
and at the other coordinates both sides vanish, since the graded frames send them to tuples orthogonal to the frames of
the live coordinates (`QTuplesF.Wl_conj_Wfull_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Helpers

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dS dP : Fin n → ℕ}

/-- **The adjoint of a word frame** is the word frame of the adjoints. -/
theorem wordFrame_conjTranspose (W : ∀ x (_ _ : Λ), Matrix (Fin (dS x)) (Fin (dP x)) ℂ) :
    ∀ (w : List (Fin n)) (p : Path Λ w), (wordFrame W w p)ᴴ = wordFrame (fun x l m => (W x l m)ᴴ) w p
  | [], _ => by simp [wordFrame]
  | x :: w, p => by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    have ih := congrFun (congrFun (wordFrame_conjTranspose W w (fun t => p t.succ)) i') j'
    rw [conjTranspose_apply] at ih
    show star (W x (p 0) (p (Fin.succ 0)) j i * wordFrame W w (fun t => p t.succ) j' i') =
      (W x (p 0) (p (Fin.succ 0)))ᴴ i j * wordFrame (fun x l m => (W x l m)ᴴ) w (fun t => p t.succ) i' j'
    rw [star_mul', ← ih, conjTranspose_apply, mul_comm]

/-- **A word frame of letter matrices supported on embedded columns** is supported on embedded tuples. -/
theorem wordFrame_eq_embW {d' : Fin n → ℕ} (emb : ∀ x, Fin (d' x) → Fin (dP x))
    (E : ∀ x (_ _ : Λ), Matrix (Fin (d' x)) (Fin (dP x)) ℂ)
    (hE : ∀ x l m t' t, E x l m t' t ≠ 0 → t = emb x t') :
    ∀ (w : List (Fin n)) (p : Path Λ w) (j : WordIdx d' w) (i : WordIdx dP w),
      wordFrame E w p j i ≠ 0 → i = embW emb w j
  | [], _, _, _, _ => rfl
  | x :: w, p, (j₁, j), (i₁, i), h => by
    have h' : E x (p 0) (p (Fin.succ 0)) j₁ i₁ * wordFrame E w (fun t => p t.succ) j i ≠ 0 := h
    rw [hE x _ _ j₁ i₁ (left_ne_zero_of_mul h'),
      wordFrame_eq_embW emb E hE w (fun t => p t.succ) j i (right_ne_zero_of_mul h')]
    rfl

variable {A : Type} {inp out : A → List (Fin n)} {dA dB : Fin n → ℕ} (emb : ∀ x, Fin (dA x) → Fin (dB x))

/-- **A padded block is conjugated by the frames of the embedding.** -/
theorem padBlk_eq_conj
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dA (out a)) (WordIdx dA (inp a)) ℂ)
    (a : A) (p : Path Λ (inp a)) (q : Path Λ (out a)) :
    padBlk emb blk a p q =
      wordFrame (embFrame (K := ℂ) emb) (out a) q * blk a p q * (wordFrame (embFrame (K := ℂ) emb) (inp a) p)ᴴ := by
  ext j i
  simp only [padBlk, Matrix.mul_apply, conjTranspose_apply, wordFrame_embFrame emb, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun j₀ _ => ?_
  split_ifs <;> simp

/-- **The frames of an injective embedding are isometries.** -/
theorem embFrame_word_isom (hemb : ∀ x, Function.Injective (emb x)) (w : List (Fin n)) (p : Path Λ w) :
    (wordFrame (embFrame (K := ℂ) emb) w p)ᴴ * wordFrame (embFrame (K := ℂ) emb) w p = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, wordFrame_embFrame emb, Matrix.one_apply]
  rw [Finset.sum_eq_single (padWordEmb emb w j)]
  · by_cases h : i = j
    · subst h
      simp
    · have h' : padWordEmb emb w j ≠ padWordEmb emb w i := fun e => h (padWordEmb_injective emb hemb w e).symm
      simp [h, h']
  · intro c _ hc
    simp [hc]
  · simp

/-- **A Kronecker frame times the adjoint of a Kronecker frame** is the Kronecker product of the product of the frames
of the matrix parts with the identity on the bits. -/
theorem krFrame_mul_conj {dS₀ dP₀ μ : Fin n → ℕ} (spS : ∀ x, Fin (dS x) ≃ Fin (dS₀ x) × Fin (μ x))
    (spP : ∀ x, Fin (dP x) ≃ Fin (dP₀ x) × Fin (μ x)) {w : List (Fin n)}
    (W W' : Matrix (WordIdx dS₀ w) (WordIdx dP₀ w) ℂ) :
    krFrame spS spP W * (krFrame spS spP W')ᴴ = krW spS (W * W'ᴴ) 1 := by
  unfold krFrame krW
  rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.mul_one]

end Helpers

section Atoms

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ' : Fin n → ι}
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]

open scoped Ribbon.Notation.K₀_2

namespace QTuplesF

variable {C : QCoordsK (liveCoords K₀ live)} {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} {s : Fin n → ℕ}
  (Q : QTuplesF C G k s) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) {dQ : Fin n → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (C.μx x))

/-- **The frames of the live coordinates are orthogonal to the graded frames at the other coordinates.** -/
theorem Wl_conj_Wfull_ne (x : Fin n) (l l' : J₀) (t' : Fin ((liveCoords K₀ live).dim x))
    (t : Fin (pdim Φ (someL σ') x)) (h : ((Q.Wl crd spS x l l')ᴴ * Q.Wfull crd x l l') t' t ≠ 0) :
    t = liveEmbL K₀ live x t' := by
  rw [Matrix.mul_apply] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [conjTranspose_apply, ← Q.grFrame_live crd spS, Q.Wfull_apply, Q.Wfull_apply] at hc
  by_cases h1 : coordLabels Φ (someL σ') x (liveEmbL K₀ live x t') = (l, l') ∧
      c = trCoord (qCrd crd) (Q.grF x (liveEmbL K₀ live x t')) (Q.tupF x (liveEmbL K₀ live x t'))
  · by_cases h2 : coordLabels Φ (someL σ') x t = (l, l') ∧ c = trCoord (qCrd crd) (Q.grF x t) (Q.tupF x t)
    · have e := (Ribbon.trCoord_eq_iff (qCrd crd) (Q.pos x)).1 (h1.2.symm.trans h2.2)
      exact (Q.inj x _ _ (h1.1.trans h2.1.symm) e.1 e.2).symm
    · rw [ite_eq_right h2, mul_zero] at hc
      exact absurd rfl hc
  · rw [ite_eq_right h1, star_zero, zero_mul] at hc
    exact absurd rfl hc

/-- The word frames of the live frames are the Kronecker frames of the matrix parts, padded. -/
theorem wordFrame_Wl (w : List (Fin n)) (p : Path J₀ w) :
    wordFrame (Q.Wl crd spS) w p =
      wordFrame (embFrame (K := ℂ) (qBitEmbK Q.hμ spS)) w p * krFrame spS C.sp (wordFrame (Q.W₀ crd) w p) := by
  rw [← wordFrame_qFrame]
  exact wordFrame_mulL (embFrame (K := ℂ) (qBitEmbK Q.hμ spS)) (qFrame spS C.sp (Q.W₀ crd)) w p

variable {A : Type} {inp out : A → List (Fin n)}

end QTuplesF

end Atoms

end SymPlGH.Evaluation.Ordinary.TypedRecord
