module

public import SymPlGH.Evaluation.Frames.CompressedPassage
public import SymPlGH.Evaluation.Odd.Record.Words
public import SymPlGH.Evaluation.Odd.Record.RightAction

/-!
# The passage of the frame through a word, slot by slot and compressed

See Lemma 13.19 (crossings extend to words by cabling: the passage of the frame through a
letter is the cable of the passages of the codes at its slots), Lemma 13.27 (the regular range commutes with
the cables), Section 14 and Section 13.

* `wordC_frame_block`: the block of the passage of the frame through a word at two tuples is the ordered
  product over the slots of the blocks of the passages of their codes through the word: the code
  wires of the slots cross the letters of the word independently.
* `wordC_compPass`: the successive compressed passages through the letters of a word are the
  compression of the passage of the frame through the word, when the coordinates are orthonormal and
  the range projection commutes with every letter cable.
* `WordIntertwines`: a map between two words intertwines their passages, `B_V(l', l) f = f B_U(l', l)` on
  every block; it passes to ordered products of blocks over the slots (`wordIntertwines_frame`) and to the
  compression (`wordIntertwines_compPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker BigOperators

section Products

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- An ordered product of Kronecker products is the Kronecker product of the ordered products. -/
theorem ofFn_prod_kronecker : ∀ {N : ℕ} (A : Fin N → Matrix Y Y ℂ) (B : Fin N → Matrix Z Z ℂ),
    (List.ofFn fun i => A i ⊗ₖ B i).prod = (List.ofFn A).prod ⊗ₖ (List.ofFn B).prod
  | 0, _, _ => by simp
  | N + 1, A, B => by
    rw [List.ofFn_succ, List.prod_cons, ofFn_prod_kronecker (fun i => A i.succ) (fun i => B i.succ),
      List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Matrix.mul_kronecker_mul]

/-- An ordered product of sums is the sum over the tuples of the ordered products. -/
theorem ofFn_prod_sum : ∀ {N : ℕ} {Λ : Fin N → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)]
    (M : ∀ i, Λ i → Matrix Y Y ℂ),
    (List.ofFn fun i => ∑ t, M i t).prod = ∑ T : (∀ i, Λ i), (List.ofFn fun i => M i (T i)).prod
  | 0, Λ, _, _, M => by simp
  | N + 1, Λ, _, _, M => by
    rw [List.ofFn_succ, List.prod_cons, ofFn_prod_sum (fun i => M i.succ), Finset.sum_mul_sum,
      ← Fintype.sum_equiv (Fin.consEquiv Λ) (fun p : Λ 0 × (∀ i, Λ i.succ) =>
        M 0 p.1 * (List.ofFn fun i => M i.succ (p.2 i)).prod) _ (fun p => ?_), Fintype.sum_prod_type]
    · simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]

/-- An ordered product of intertwined matrices is intertwined. -/
theorem ofFn_prod_intertwines : ∀ {N : ℕ} (A : Fin N → Matrix Y Y ℂ) (B : Fin N → Matrix Z Z ℂ)
    (f : Matrix Y Z ℂ), (∀ i, A i * f = f * B i) → (List.ofFn A).prod * f = f * (List.ofFn B).prod
  | 0, _, _, f, _ => by simp
  | N + 1, A, B, f, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Matrix.mul_assoc,
      ofFn_prod_intertwines (fun i => A i.succ) (fun i => B i.succ) f (fun i => h i.succ), ← Matrix.mul_assoc,
      h 0, Matrix.mul_assoc]

end Products

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
variable {n : ℕ} {dim : Fin n → ℕ} (P : ∀ a, F.Carrier (Fin (dim a))) {N : ℕ} (sort : Fin N → σ)

section Blocks

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The blocks of the passage through the empty word are the scalars `1` on the diagonal and `0`
    off it. -/
theorem passageBlock_wordC_nil (c : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) ℂ) (l' l : Λ) :
    passageBlock (wordC c []) l' l = if l' = l then 1 else 0 := by
  ext ⟨⟩ ⟨⟩
  by_cases h : l' = l <;> simp [passageBlock, wordC, h]

/-- The blocks of the passage through a word `x :: w` are sums of Kronecker products of the blocks
    of the letter `x` and of the word `w`. -/
theorem passageBlock_wordC_cons (c : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) ℂ) (x : Fin n)
    (w : List (Fin n)) (l' l : Λ) :
    passageBlock (wordC c (x :: w)) l' l = ∑ t, passageBlock (c x) t l ⊗ₖ passageBlock (wordC c w) l' t := by
  ext ⟨y, yw⟩ ⟨z, zw⟩
  simp only [passageBlock, wordC, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]

end Blocks

/-- **The passage of the frame through a word, slot by slot** (Lemma 13.19): its block at two tuples is the
ordered product over the slots of the blocks of the passages of the codes of the slots through the word. -/
theorem wordC_frame_block : ∀ (w : List (Fin n)) (A C : F.Tup sort),
    passageBlock (wordC (fun a => F.framePassage (P a) sort) w) A C =
      (List.ofFn fun i => passageBlock (wordC (fun a => (P a).pass (sort i)) w) (A i) (C i)).prod
  | [], A, C => by
    have hfac : (fun i => passageBlock (wordC (fun a => (P a).pass (sort i)) []) (A i) (C i)) =
        fun i => if A i = C i then 1 else 0 := funext fun i => passageBlock_wordC_nil _ _ _
    rw [passageBlock_wordC_nil (fun a => F.framePassage (P a) sort) A C, hfac]
    by_cases h : A = C
    · subst h
      simp only [↓reduceIte]
      exact (List.prod_eq_one fun M hM => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
        rfl).symm
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      simp only [h, ↓reduceIte]
      refine (List.prod_eq_zero ?_).symm
      exact List.mem_ofFn.mpr ⟨i, by simp only [hi, ↓reduceIte]⟩
  | x :: w, A, C => by
    have hfac : (fun i => passageBlock (wordC (fun a => (P a).pass (sort i)) (x :: w)) (A i) (C i)) =
        fun i => ∑ t, passageBlock ((P x).pass (sort i)) t (C i) ⊗ₖ
          passageBlock (wordC (fun a => (P a).pass (sort i)) w) (A i) t :=
      funext fun i => passageBlock_wordC_cons _ _ _ _ _
    rw [passageBlock_wordC_cons (fun a => F.framePassage (P a) sort) x w A C, hfac,
      ofFn_prod_sum (fun i t => passageBlock ((P x).pass (sort i)) t (C i) ⊗ₖ
        passageBlock (wordC (fun a => (P a).pass (sort i)) w) (A i) t)]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [ofFn_prod_kronecker, wordC_frame_block w A T]
    rfl

variable {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ)

/-- The compressed passage read back on the frame coordinates at its output: `(1 ⊗ ι) c_comp = c (ι ⊗ 1)`,
when the range projection commutes with the cable. -/
theorem kron_iota_compPass (iso : ιᴴ * ι = 1) {Y : Type} [Fintype Y] [DecidableEq Y] (Q : F.Carrier Y)
    (comm : F.framePassage Q sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage Q sort) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * F.compPass Q sort ι = F.framePassage Q sort * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hP : (ι * ιᴴ) * ι = ι := by rw [Matrix.mul_assoc, iso, Matrix.mul_one]
  rw [CodeFamily.compPass, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← comm,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hP, Matrix.one_mul]

/-- **The compressed passage through a word is the compression of the passage of the frame through the
word** (Lemma 13.19), when the coordinates are orthonormal and the range projection commutes with the
cable of every letter. -/
theorem wordC_compPass (iso : ιᴴ * ι = 1)
    (comm : ∀ a, F.framePassage (P a) sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ)) =
      ((1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage (P a) sort) :
    ∀ (w : List (Fin n)) (yw : WordIdx dim w) (v u : Fin k) (zw : WordIdx dim w),
      wordC (fun a => F.compPass (P a) sort ι) w (yw, v) (u, zw) =
        ∑ A, ∑ C, star (ι A v) * wordC (fun a => F.framePassage (P a) sort) w (yw, A) (C, zw) * ι C u
  | [], _, v, u, _ => by
    have h := congrFun (congrFun iso v) u
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simp only [wordC, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← h]
  | x :: w, (y, yw), v, u, (z, zw) => by
    have hin : ∀ C, ∑ t, ι C t * F.compPass (P x) sort ι (y, t) (u, z) =
        ∑ b, F.framePassage (P x) sort (y, C) (b, z) * ι b u := by
      intro C
      have h := congrFun (congrFun (kron_iota_compPass F sort ι iso (P x) (comm x)) (y, C)) (u, z)
      rw [SymPlGH.Evaluation.Odd.Record.one_kron_mul_apply, SymPlGH.Evaluation.Odd.Record.mul_kron_one_apply'] at h
      exact h
    change ∑ t, F.compPass (P x) sort ι (y, t) (u, z) *
        wordC (fun a => F.compPass (P a) sort ι) w (yw, v) (t, zw) =
      ∑ A, ∑ C, star (ι A v) * (∑ T, F.framePassage (P x) sort (y, T) (C, z) *
        wordC (fun a => F.framePassage (P a) sort) w (yw, A) (T, zw)) * ι C u
    simp only [wordC_compPass iso comm w yw v]
    calc ∑ t, F.compPass (P x) sort ι (y, t) (u, z) *
          ∑ A, ∑ C, star (ι A v) * wordC (fun a => F.framePassage (P a) sort) w (yw, A) (C, zw) * ι C t
        = ∑ A, ∑ C, star (ι A v) * wordC (fun a => F.framePassage (P a) sort) w (yw, A) (C, zw) *
            ∑ t, ι C t * F.compPass (P x) sort ι (y, t) (u, z) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun t _ => ?_
          ring
      _ = ∑ A, ∑ C, star (ι A v) * wordC (fun a => F.framePassage (P a) sort) w (yw, A) (C, zw) *
            ∑ b, F.framePassage (P x) sort (y, C) (b, z) * ι b u := by
          simp only [hin]
      _ = _ := by
          refine Finset.sum_congr rfl fun A _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun T _ => ?_
          ring

/-- **A map between two words intertwines their passages** on every block. -/
def WordIntertwines {Λ : Type} [Fintype Λ] [DecidableEq Λ] {u v : List (Fin n)}
    (cu : Matrix (WordIdx dim u × Λ) (Λ × WordIdx dim u) ℂ) (cv : Matrix (WordIdx dim v × Λ) (Λ × WordIdx dim v) ℂ)
    (f : Matrix (WordIdx dim v) (WordIdx dim u) ℂ) : Prop :=
  ∀ l' l, passageBlock cv l' l * f = f * passageBlock cu l' l

/-- **A map intertwining the passages of the code of every slot intertwines the passage of the frame**
(Lemma 13.19). -/
theorem wordIntertwines_frame {u v : List (Fin n)} (f : Matrix (WordIdx dim v) (WordIdx dim u) ℂ)
    (h : ∀ s, WordIntertwines (wordC (fun a => (P a).pass s) u) (wordC (fun a => (P a).pass s) v) f) :
    WordIntertwines (wordC (fun a => F.framePassage (P a) sort) u) (wordC (fun a => F.framePassage (P a) sort) v) f := by
  intro A C
  rw [wordC_frame_block, wordC_frame_block]
  exact ofFn_prod_intertwines _ _ f fun i => h (sort i) (A i) (C i)

/-- The blocks of the compressed passage through a word are combinations of the blocks of the passage of the
frame. -/
theorem passageBlock_wordC_compPass (iso : ιᴴ * ι = 1)
    (comm : ∀ a, F.framePassage (P a) sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ)) =
      ((1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage (P a) sort)
    (w : List (Fin n)) (l' l : Fin k) :
    passageBlock (wordC (fun a => F.compPass (P a) sort ι) w) l' l =
      ∑ A, ∑ C, (star (ι A l') * ι C l) • passageBlock (wordC (fun a => F.framePassage (P a) sort) w) A C := by
  ext y z
  simp only [passageBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [wordC_compPass F P sort ι iso comm w y l' l z]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => ?_
  ring

/-- **A map intertwining the passages of the frame through two words intertwines the compressed
passages** (Lemma 13.19). -/
theorem wordIntertwines_compPass (iso : ιᴴ * ι = 1)
    (comm : ∀ a, F.framePassage (P a) sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ)) =
      ((1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage (P a) sort)
    {u v : List (Fin n)} (f : Matrix (WordIdx dim v) (WordIdx dim u) ℂ)
    (h : WordIntertwines (wordC (fun a => F.framePassage (P a) sort) u)
      (wordC (fun a => F.framePassage (P a) sort) v) f) :
    WordIntertwines (wordC (fun a => F.compPass (P a) sort ι) u) (wordC (fun a => F.compPass (P a) sort ι) v) f := by
  intro l' l
  rw [passageBlock_wordC_compPass F P sort ι iso comm, passageBlock_wordC_compPass F P sort ι iso comm,
    Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, h A C]

end SymPlGH.Evaluation.Frames
