module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorFamily
public import SymPlGH.Evaluation.Ordinary.Record.Bridge

/-!
# The reader projectors in Kronecker coordinates

See Lemma 17.27.

At distinct pairs of outer labels the Kronecker embeddings of a nonempty list are orthogonal
(`kronAt_conjTranspose_mul_ne`), so a family of label blocks on a word has one operator on the Kronecker
coordinates (`kronTot`), whose block at every pair of outer labels is the family (`kronAt_conj_kronTot`). On a
one-letter word it is an operator on the coordinates of the letter (`readerKron`) that keeps the labels
(`readerKron_labels`).

The projectors of the readers are such operators. When, at every letter and tag, the blocks of the projector absorb
the blocks of the reader on both sides (the projector is the reader on `A` and the range projection of the total grade
reader on `X`), the readers absorb their projectors (`readerAbsorbs_of_fix`), which is the hypothesis `hRabs` of the
record evaluation with projectors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Ordinary
open scoped BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Kron

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- **At distinct pairs of outer labels the Kronecker embeddings of a nonempty list are orthogonal.** -/
theorem kronAt_conjTranspose_mul_ne {w : List (Fin n)} (hw : w ≠ []) {a c a' c' : J₀} (h : (a, c) ≠ (a', c')) :
    (kronAt Φ σ w a c)ᴴ * kronAt Φ σ w a' c' = 0 := by
  ext y y'
  have e := congrFun (congrFun (kron_gram' Φ σ hw) ⟨(a, c), y⟩) ⟨(a', c'), y'⟩
  rw [Matrix.one_apply_ne fun hh => h (congrArg Sigma.fst hh)] at e
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at e ⊢
  exact e

/-- **The Kronecker operator of a family of label blocks on a word**: the blocks at all pairs of outer labels, read
through the Kronecker embeddings. -/
def kronTot (w : List (Fin n)) (M : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ w) a c) (Φ.Idx (ofList σ w) a c) ℂ) :
    Matrix (WordIdx (pdim Φ σ) w) (WordIdx (pdim Φ σ) w) ℂ :=
  ∑ a : J₀, ∑ c : J₀, kronAt Φ σ w a c * M a c * (kronAt Φ σ w a c)ᴴ

/-- **The block of the Kronecker operator at a pair of outer labels is the family there.** -/
theorem kronAt_conj_kronTot {w : List (Fin n)} (hw : w ≠ [])
    (M : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ w) a c) (Φ.Idx (ofList σ w) a c) ℂ) (a c : J₀) :
    (kronAt Φ σ w a c)ᴴ * kronTot Φ σ w M * kronAt Φ σ w a c = M a c := by
  simp only [kronTot, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun c' _ => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        kronAt_conjTranspose_mul_ne Φ σ hw (fun e => ha' (congrArg Prod.fst e).symm), Matrix.zero_mul,
        Matrix.zero_mul, Matrix.zero_mul]) (by simp),
    Finset.sum_eq_single c (fun c' _ hc' => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        kronAt_conjTranspose_mul_ne Φ σ hw (fun e => hc' (congrArg Prod.snd e).symm), Matrix.zero_mul,
        Matrix.zero_mul, Matrix.zero_mul]) (by simp)]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kronAt_gram, Matrix.one_mul, Matrix.mul_assoc, kronAt_gram,
    Matrix.mul_one]

/-- **The Kronecker operator of a family of label blocks on a one-letter word**, read on the coordinates of the
letter. -/
def readerKron (x : Fin n) (M : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [x]) a c) (Φ.Idx (ofList σ [x]) a c) ℂ) :
    Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ :=
  fun s s' => kronTot Φ σ [x] M (s, ()) (s', ())

/-- The reader Kronecker product of a letter, tensored with the identity on `Unit`, is the total
    Kronecker product of the one-letter word. -/
theorem readerKron_kronecker (x : Fin n)
    (M : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [x]) a c) (Φ.Idx (ofList σ [x]) a c) ℂ) :
    readerKron Φ σ x M ⊗ₖ (1 : Matrix Unit Unit ℂ) = kronTot Φ σ [x] M := by
  ext ⟨s, u⟩ ⟨s', u'⟩
  simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  rfl

/-- The Kronecker embedding of a one-letter word at outer labels sits at coordinates with those labels. -/
theorem coordLabels_of_kronAt_one_ne {x : Fin n} {a c : J₀} {s : WordIdx (pdim Φ σ) [x]}
    {ξ : Φ.Idx (ofList σ [x]) a c} (h : kronAt Φ σ [x] a c s ξ ≠ 0) : coordLabels Φ σ x s.1 = (a, c) := by
  obtain ⟨p, hp0, hpc, hfit, -⟩ := exists_fit_of_kronAt_ne Φ σ [x] a c s ξ h
  rw [hfit, hp0]
  exact congrArg _ hpc

/-- **The Kronecker operator of a family on a one-letter word keeps the labels.** -/
theorem readerKron_labels (x : Fin n)
    (M : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [x]) a c) (Φ.Idx (ofList σ [x]) a c) ℂ)
    (s s' : Fin (pdim Φ σ x)) (h : readerKron Φ σ x M s s' ≠ 0) : coordLabels Φ σ x s = coordLabels Φ σ x s' := by
  simp only [readerKron, kronTot, Matrix.sum_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hc
  obtain ⟨y', -, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hy')
  have h1 := coordLabels_of_kronAt_one_ne Φ σ (s := (s, ())) (left_ne_zero_of_mul hy)
  have h2 := coordLabels_of_kronAt_one_ne Φ σ (s := (s', ())) (star_ne_zero.mp (right_ne_zero_of_mul hy'))
  exact h1.trans h2.symm

/-- A family of label blocks on a one-letter word is block-diagonal in the labels at one position. -/
theorem labelDiag_single_readerKron (m : ℕ)
    (M : ∀ x : Fin n, ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [x]) a c) (Φ.Idx (ofList σ [x]) a c) ℂ) :
    LabelDiag Φ σ (PosFam.single m fun x => readerKron Φ σ x (M x)) :=
  labelDiag_single Φ σ m _ fun x s s' h => readerKron_labels Φ σ x (M x) s s' h

end Kron

/-! ## The absorption of the projectors by the readers -/

namespace Ribbon

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)

/-- A family of label blocks between two words equal to a one-letter word, read on the one-letter word. -/
def castFam {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x])
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList σL v) b c) (Φ.Idx (ofList σL u) b c) ℂ) (b c : J₀) :
    Matrix (Φ.Idx (ofList σL [x]) b c) (Φ.Idx (ofList σL [x]) b c) ℂ :=
  (M b c).submatrix (Equiv.cast (congrArg (fun w => Φ.Idx (ofList σL w) b c) hv)).symm
    (Equiv.cast (congrArg (fun w => Φ.Idx (ofList σL w) b c) hu)).symm

/-- **The family of a reader atom on the one-letter word of its letter.** -/
def readerFam (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)
    (x : Fin T.letters) (t : ℕ) (b c : J₀) :
    Matrix (Φ.Idx (ofList σL [x]) b c) (Φ.Idx (ofList σL [x]) b c) ℂ :=
  castFam Φ σL (withReaders_input_reader T.signature x) (withReaders_output_reader T.signature x)
    (Ψ (Fin.natAdd T.signature.coupons x, readerRefs t)) b c

/-- **A projector absorbed by the blocks of an atom on a one-letter word is absorbed by its fibre blocks**, on the
side of the output and on the side of the input. -/
theorem fibreBlk_absorb_one {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x])
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList σL v) b c) (Φ.Idx (ofList σL u) b c) ℂ)
    (P : ∀ y : Fin T.letters, Matrix (Fin (pdim Φ σL y)) (Fin (pdim Φ σL y)) ℂ)
    (Q : ∀ b c : J₀, Matrix (Φ.Idx (ofList σL [x]) b c) (Φ.Idx (ofList σL [x]) b c) ℂ)
    (hP : P x = readerKron Φ σL x Q) (hPl : ∀ y s s', P y s s' ≠ 0 → coordLabels Φ σL y s = coordLabels Φ σL y s')
    (hl : ∀ b c, Q b c * castFam Φ σL hu hv M b c = castFam Φ σL hu hv M b c)
    (hr : ∀ b c, castFam Φ σL hu hv M b c * Q b c = castFam Φ σL hu hv M b c) (p : Path J₀ u) (q : Path J₀ v) :
    posOp v (PosFam.single 0 P) *
        fibreBlkΨ Φ σL (A := Unit) (inp := fun _ => u) (out := fun _ => v) (fun _ => M) () p q =
      fibreBlkΨ Φ σL (A := Unit) (inp := fun _ => u) (out := fun _ => v) (fun _ => M) () p q ∧
    fibreBlkΨ Φ σL (A := Unit) (inp := fun _ => u) (out := fun _ => v) (fun _ => M) () p q *
        posOp u (PosFam.single 0 P) =
      fibreBlkΨ Φ σL (A := Unit) (inp := fun _ => u) (out := fun _ => v) (fun _ => M) () p q := by
  subst hu hv
  have hdiag : LabelDiag Φ σL (PosFam.single 0 P) := labelDiag_single Φ σL 0 P hPl
  have hpos : posOp [x] (PosFam.single 0 P) = kronTot Φ σL [x] Q := by
    rw [← readerKron_kronecker, ← hP]
    show PosFam.single 0 P 0 x ⊗ₖ posOp [] (PosFam.shift 1 (PosFam.single 0 P)) = P x ⊗ₖ 1
    simp only [PosFam.single, ↓reduceIte]
    rfl
  have hK : ∀ a c : J₀, (kronAt Φ σL [x] a c)ᴴ * posOp [x] (PosFam.single 0 P) * kronAt Φ σL [x] a c = Q a c := by
    intro a c
    rw [hpos]
    exact kronAt_conj_kronTot Φ σL (List.cons_ne_nil x []) Q a c
  have hprojL : projFamily Φ σL (A := Unit) (inp := fun _ => [x]) (out := fun _ => [x])
      (fun _ => PosFam.single 0 P) (fun _ => 1) (fun _ => M) () = M := by
    funext a c
    simp only [projFamily, posOp_one, Matrix.mul_one]
    rw [Matrix.mul_assoc _ (kronAt Φ σL [x] a c)ᴴ, kronAt_gram, Matrix.mul_one, hK]
    exact hl a c
  have hprojR : projFamily Φ σL (A := Unit) (inp := fun _ => [x]) (out := fun _ => [x])
      (fun _ => 1) (fun _ => PosFam.single 0 P) (fun _ => M) () = M := by
    funext a c
    simp only [projFamily, posOp_one, Matrix.mul_one]
    rw [kronAt_gram, Matrix.one_mul, Matrix.mul_assoc (M a c), Matrix.mul_assoc (M a c), hK]
    exact hr a c
  refine ⟨?_, ?_⟩
  · have e := fibreBlkΨ_projFamily Φ σL (A := Unit) (inp := fun _ => [x]) (out := fun _ => [x])
      (fun _ => PosFam.single 0 P) (fun _ => 1) (fun _ => M) () hdiag (labelDiag_one Φ σL) p q
    rw [posOp_one, Matrix.mul_one] at e
    exact e.symm.trans (congrFun (congrFun (fibreBlkΨ_atom_congr Φ σL (fun _ => M) _ () hprojL) p) q)
  · have e := fibreBlkΨ_projFamily Φ σL (A := Unit) (inp := fun _ => [x]) (out := fun _ => [x])
      (fun _ => 1) (fun _ => PosFam.single 0 P) (fun _ => M) () (labelDiag_one Φ σL) hdiag p q
    rw [posOp_one, Matrix.one_mul] at e
    exact e.symm.trans (congrFun (congrFun (fibreBlkΨ_atom_congr Φ σL (fun _ => M) _ () hprojR) p) q)

/-- **A projector equal to the identity at the letter of a reader is absorbed by its fibre blocks.** -/
theorem fibreBlk_absorb_one_id {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x])
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList σL v) b c) (Φ.Idx (ofList σL u) b c) ℂ)
    (P : ∀ y : Fin T.letters, Matrix (Fin (pdim Φ σL y)) (Fin (pdim Φ σL y)) ℂ) (hP : P x = 1)
    (p : Path J₀ u) (q : Path J₀ v) :
    posOp v (PosFam.single 0 P) *
        fibreBlkΨ Φ σL (A := Unit) (inp := fun _ => u) (out := fun _ => v) (fun _ => M) () p q =
      fibreBlkΨ Φ σL (A := Unit) (inp := fun _ => u) (out := fun _ => v) (fun _ => M) () p q ∧
    fibreBlkΨ Φ σL (A := Unit) (inp := fun _ => u) (out := fun _ => v) (fun _ => M) () p q *
        posOp u (PosFam.single 0 P) =
      fibreBlkΨ Φ σL (A := Unit) (inp := fun _ => u) (out := fun _ => v) (fun _ => M) () p q := by
  subst hu hv
  have hpos : posOp [x] (PosFam.single 0 P) = 1 := by
    show PosFam.single 0 P 0 x ⊗ₖ posOp [] (PosFam.shift 1 (PosFam.single 0 P)) = 1
    simp only [PosFam.single, ↓reduceIte, hP]
    exact Matrix.one_kronecker_one
  rw [hpos, Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl, rfl⟩

/-- **The readers absorb their projectors** (Lemma 17.27) when the projectors are the Kronecker operators of families
of blocks at the letters of a set and the identity at the others, and at the letters of the set the blocks of the
projector absorb the blocks of the reader on both sides. -/
theorem readerAbsorbs_of_fix_on (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)
    (sortP : Fin T.letters → Prop) [DecidablePred sortP]
    (Q : ∀ x : Fin T.letters, ℕ → ∀ b c : J₀, Matrix (Φ.Idx (ofList σL [x]) b c) (Φ.Idx (ofList σL [x]) b c) ℂ)
    (hl : ∀ x t b c, sortP x → Q x t b c * readerFam Φ σL Ψ x t b c = readerFam Φ σL Ψ x t b c)
    (hr : ∀ x t b c, sortP x → readerFam Φ σL Ψ x t b c * Q x t b c = readerFam Φ σL Ψ x t b c) :
    ReaderAbsorbs (fun x t => if sortP x then readerKron Φ σL x (Q x t) else 1) (fibreBlkΨ Φ σL Ψ) := by
  intro x t p q
  by_cases hx : sortP x
  · exact fibreBlk_absorb_one Φ σL (withReaders_input_reader T.signature x) (withReaders_output_reader T.signature x)
      (Ψ (Fin.natAdd T.signature.coupons x, readerRefs t)) (fun y => if sortP y then readerKron Φ σL y (Q y t) else 1)
      (Q x t) (by simp only [hx, ↓reduceIte])
      (fun y s s' h => by
        by_cases hy : sortP y
        · simp only [hy, ↓reduceIte] at h
          exact readerKron_labels Φ σL y (Q y t) s s' h
        · simp only [hy, ↓reduceIte] at h
          by_contra hne
          exact h (Matrix.one_apply_ne fun e => hne (e ▸ rfl)))
      (fun b c => hl x t b c hx) (fun b c => hr x t b c hx) p q
  · exact fibreBlk_absorb_one_id Φ σL (withReaders_input_reader T.signature x)
      (withReaders_output_reader T.signature x) (Ψ (Fin.natAdd T.signature.coupons x, readerRefs t))
      (fun y => if sortP y then readerKron Φ σL y (Q y t) else 1) (by simp only [hx, ↓reduceIte]) p q

/-- The projectors equal to the Kronecker operators of families of blocks at the letters of a set and to the identity
at the others keep the labels. -/
theorem labels_of_fix_on (sortP : Fin T.letters → Prop) [DecidablePred sortP]
    (Q : ∀ x : Fin T.letters, ℕ → ∀ b c : J₀, Matrix (Φ.Idx (ofList σL [x]) b c) (Φ.Idx (ofList σL [x]) b c) ℂ)
    (x : Fin T.letters) (t : ℕ) (s s' : Fin (pdim Φ σL x))
    (h : (if sortP x then readerKron Φ σL x (Q x t) else 1) s s' ≠ 0) :
    coordLabels Φ σL x s = coordLabels Φ σL x s' := by
  by_cases hx : sortP x
  · simp only [hx, ↓reduceIte] at h
    exact readerKron_labels Φ σL x (Q x t) s s' h
  · simp only [hx, ↓reduceIte] at h
    by_contra hne
    exact h (Matrix.one_apply_ne fun e => hne (e ▸ rfl))

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
