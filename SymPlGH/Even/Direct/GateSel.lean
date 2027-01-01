module

public import SymPlGH.Evaluation.Odd.Record.SelectedTransport
public import SymPlGH.Evaluation.Odd.Record.TermRight

/-!
# Transported readers at some letters of a word

Lemma 14.37 (the physical rails are summed and never selected), Lemma 14.34
(Lemma 14.34: a letter keeps its position through a gate), Lemma 14.37 (the far and dual letters of a gate are read
at their positions), with Lemma 13.19.

The transported readers of a word (`RecordDatum.selAt`) read every letter. A gate of a word subdivision passes the
rails, which are summed: only the far and dual letters are read. The transported readers at optional positions
(`RecordDatum.selAtO`) read a letter at a position `some n` and leave it unread at `none` (the identity). They keep
the laws of the transported readers:

* on a concatenation they are the readers of the first word followed by those of the second word passed through the
  first (`RecordDatum.selAtO_append`);
* they are right-linear for the passage of the word and commute with left multiplication (`RecordDatum.selAtO_rightLin`,
  `RecordDatum.selAtO_leftLinear`);
* reading every letter they are the transported readers (`RecordDatum.selAtO_some`), reading none they are the
  identity (`RecordDatum.selAtO_none`);
* the transported readers of a word absorb the readers at some of their own positions
  (`RecordDatum.selAt_mul_selAtO`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The reader of a letter at an optional position**: the identity at `none`. -/
def readerAtO (a : Fin R.letters) : Option ℕ → Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K
  | none => 1
  | some n => R.readerAt a n

variable (R) in
/-- **The transported readers of a word at optional positions**: the reader of the first letter at its optional
position, then the passed readers of the rest. -/
def selAtO (laws : R.Laws) : (u : List (Fin R.letters)) → (ℕ → Option ℕ) →
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K
  | [], _ => 1
  | a :: u, p => firstOn (R.readerAtO a (p 0)) (WordIdx R.letterDim u) *
      passOn (R.refPassage laws a) (selAtO laws u fun k => p (k + 1))

/-- The optional positions of a concatenation. -/
def appendPosO (u : List (Fin R.letters)) (p p' : ℕ → Option ℕ) (k : ℕ) : Option ℕ :=
  if k < u.length then p k else p' (k - u.length)

/-- The reader at an optional position is right linear. -/
theorem readerAtO_rightLin (laws : R.Laws) (a : Fin R.letters) (o : Option ℕ) :
    RightLin (R.regAlgebra laws) (R.refPassage laws a) (R.refPassage laws a) (R.readerAtO a o) := by
  cases o with
  | none => intro z; simp [readerAtO]
  | some n => exact R.readerAt_rightLin laws a n

/-- The reader at an optional position commutes with left multiplication on the first factor. -/
theorem readerAtO_leftComm (laws : R.Laws) (a : Fin R.letters) (o : Option ℕ) (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) *
      R.readerAtO a o = R.readerAtO a o *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) := by
  cases o with
  | none => simp [readerAtO]
  | some n => exact R.readerAt_leftComm laws a n x

/-- **The transported readers at optional positions commute with left multiplication.** -/
theorem selAtO_leftLinear (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p : ℕ → Option ℕ) (x : R.Reg → L.K),
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
      R.selAtO laws u p = R.selAtO laws u p *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))
  | [], p, x => by simp [selAtO]
  | a :: u, p, x => by
      have hc := R.firstOn_passOn_comm (W := WordIdx R.letterDim u) (R.refPassage laws a)
        (T := leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K))
        (fun z => leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) _ (R.passLeft_letter laws a) x z)
        (fun x' => selAtO_leftLinear laws u (fun k => p (k + 1)) x')
      have e : (leftMulR (R.regAlgebra laws) x ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim (a :: u)) (WordIdx R.letterDim (a :: u)) L.K)) =
          firstOn (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K))
            (WordIdx R.letterDim u) := R.kron_one_eq_firstOn _
      simp only [selAtO]
      rw [e, ← Matrix.mul_assoc, firstOn_mul, R.readerAtO_leftComm laws a, ← firstOn_mul,
        Matrix.mul_assoc, hc, ← Matrix.mul_assoc]

/-- **The transported readers at optional positions are right-linear.** -/
theorem selAtO_rightLin (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p : ℕ → Option ℕ),
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) u) (R.selAtO laws u p)
  | [], p, z => by simp [selAtO]
  | a :: u, p, z => by
      have hr : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (a :: u)) z =
          passOn (R.refPassage laws a)
            (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z) :=
        rightAct_cable_eq _ _ _ z
      have hl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z =
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z *
            (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) :=
        fun x => leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) _ (R.passLeft_wordPassage laws _) x z
      simp only [selAtO]
      rw [hr, Matrix.mul_assoc, passOn_mul, selAtO_rightLin laws u _ z, ← passOn_mul,
        ← Matrix.mul_assoc, R.firstOn_passOn_comm _ (R.readerAtO_rightLin laws a _) hl, Matrix.mul_assoc]

/-- **Reading no letter, the transported readers at optional positions are the identity.** -/
theorem selAtO_none (laws : R.Laws) : ∀ u : List (Fin R.letters), R.selAtO laws u (fun _ => none) = 1
  | [] => rfl
  | a :: u => by
      simp only [selAtO, readerAtO]
      rw [selAtO_none laws u, RecordDatum.firstOn_one, passOn_one, Matrix.one_mul]

/-- **The transported readers at optional positions of a concatenation** are the readers of the first word followed by
the readers of the second word passed through the first. -/
theorem selAtO_append (laws : R.Laws) : ∀ (u u' : List (Fin R.letters)) (p p' : ℕ → Option ℕ),
    R.selAtO laws (u ++ u') (R.appendPosO u p p') =
      (firstOn (R.selAtO laws u p) (WordIdx R.letterDim u') *
        passOn (wordPassage (R.refPassage laws) u) (R.selAtO laws u' p')).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))
  | [], u', p, p' => by
      have hp : R.appendPosO [] p p' = p' := by funext k; simp [RecordDatum.appendPosO]
      rw [hp]
      ext ⟨i, y⟩ ⟨b, z⟩
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
      show R.selAtO laws u' p' (i, y) (b, z) =
        (firstOn (R.selAtO laws [] p) (WordIdx R.letterDim u') *
          passOn (RefPassage.trivial R.Reg L.K) (R.selAtO laws u' p') : Matrix _ _ L.K) (i, ((), y)) (b, ((), z))
      rw [show R.selAtO laws [] p = 1 from rfl, RecordDatum.firstOn_one, Matrix.one_mul]
      exact (R.passOn_trivial _ i y b z).symm
  | a :: u, u', p, p' => by
      have hp0 : R.appendPosO (a :: u) p p' 0 = p 0 := by
        simp [RecordDatum.appendPosO]
      have hps : (fun k => R.appendPosO (a :: u) p p' (k + 1)) =
          R.appendPosO u (fun k => p (k + 1)) p' := by
        funext k
        simp only [RecordDatum.appendPosO, List.length_cons]
        by_cases hk : k < u.length
        · simp [hk]
        · simp only [hk, ↓reduceIte, show ¬ (k + 1 < u.length + 1) by omega]
          congr 1
          omega
      have ih := selAtO_append laws u u' (fun k => p (k + 1)) p'
      change R.selAtO laws (a :: (u ++ u')) (R.appendPosO (a :: u) p p') = _
      rw [show R.selAtO laws (a :: (u ++ u')) (R.appendPosO (a :: u) p p') =
          firstOn (R.readerAtO a (R.appendPosO (a :: u) p p' 0)) (WordIdx R.letterDim (u ++ u')) *
            passOn (R.refPassage laws a) (R.selAtO laws (u ++ u') fun k => R.appendPosO (a :: u) p p' (k + 1))
          from rfl, hp0, hps, ih,
        show R.selAtO laws (a :: u) p = firstOn (R.readerAtO a (p 0)) (WordIdx R.letterDim u) *
            passOn (R.refPassage laws a) (R.selAtO laws u fun k => p (k + 1)) from rfl]
      set B : R.Reg × (Fin (R.letterDim a) × WordIdx R.letterDim (u ++ u')) ≃
          R.Reg × (Fin (R.letterDim a) × (WordIdx R.letterDim u × WordIdx R.letterDim u')) :=
        Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))
      set A : R.Reg × (Fin (R.letterDim a) × (WordIdx R.letterDim u × WordIdx R.letterDim u')) ≃
          R.Reg × ((Fin (R.letterDim a) × WordIdx R.letterDim u) × WordIdx R.letterDim u') :=
        Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm
      have hE : ∀ X : Matrix (R.Reg × ((Fin (R.letterDim a) × WordIdx R.letterDim u) × WordIdx R.letterDim u'))
            (R.Reg × ((Fin (R.letterDim a) × WordIdx R.letterDim u) × WordIdx R.letterDim u')) L.K,
          X.submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u')) =
          (X.submatrix A A).submatrix B B := by
        intro X
        rw [Matrix.submatrix_submatrix]
        rfl
      set E₀ : R.Reg × WordIdx R.letterDim (u ++ u') ≃ R.Reg × (WordIdx R.letterDim u × WordIdx R.letterDim u') :=
        Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')
      have h1 : (firstOn (firstOn (R.readerAtO a (p 0)) (WordIdx R.letterDim u)) (WordIdx R.letterDim u')).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u')) =
          firstOn (R.readerAtO a (p 0)) (WordIdx R.letterDim (u ++ u')) := by
        rw [hE, RecordDatum.firstOn_firstOn (R := R), RecordDatum.firstOn_reindex (R := R)]
      have h2 : (firstOn (passOn (R.refPassage laws a) (R.selAtO laws u fun k => p (k + 1)))
            (WordIdx R.letterDim u')).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u')) =
          passOn (R.refPassage laws a)
            ((firstOn (R.selAtO laws u fun k => p (k + 1)) (WordIdx R.letterDim u')).submatrix E₀ E₀) := by
        rw [hE, RecordDatum.firstOn_passOn (R := R), RecordDatum.passOn_reindex (R := R)]
      have h3 : (passOn (wordPassage (R.refPassage laws) (a :: u)) (R.selAtO laws u' p')).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u')) =
          passOn (R.refPassage laws a)
            ((passOn (wordPassage (R.refPassage laws) u) (R.selAtO laws u' p')).submatrix E₀ E₀) := by
        rw [hE]
        change ((passOn ((R.refPassage laws a).cable (wordPassage (R.refPassage laws) u))
          (R.selAtO laws u' p')).submatrix A A).submatrix B B = _
        rw [RecordDatum.passOn_cable (R := R), RecordDatum.passOn_reindex (R := R)]
      have hsm : ∀ X Y : Matrix (R.Reg × ((Fin (R.letterDim a) × WordIdx R.letterDim u) × WordIdx R.letterDim u'))
            (R.Reg × ((Fin (R.letterDim a) × WordIdx R.letterDim u) × WordIdx R.letterDim u')) L.K,
          (X * Y).submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u')) =
          X.submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u')) *
          Y.submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (a :: u) u')) :=
        fun X Y => (Matrix.submatrix_mul_equiv X Y _ _ _).symm
      have hsm₀ : ∀ X Y : Matrix (R.Reg × (WordIdx R.letterDim u × WordIdx R.letterDim u'))
            (R.Reg × (WordIdx R.letterDim u × WordIdx R.letterDim u')) L.K,
          X.submatrix E₀ E₀ * Y.submatrix E₀ E₀ = (X * Y).submatrix E₀ E₀ :=
        fun X Y => Matrix.submatrix_mul_equiv X Y _ _ _
      rw [← firstOn_mul, hsm, hsm, h1, h2, h3, Matrix.mul_assoc, passOn_mul, hsm₀]

/-- The positions read by an optional reading among the positions of a reading. -/
def SubPos (u : List (Fin R.letters)) (p : ℕ → ℕ) (o : ℕ → Option ℕ) : Prop :=
  ∀ k < u.length, o k = none ∨ o k = some (p k)

/-- **The transported readers of a word absorb the readers at some of their own positions.** -/
theorem selAt_mul_selAtO (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ) (o : ℕ → Option ℕ),
    SubPos u p o → R.selAt laws u p * R.selAtO laws u o = R.selAt laws u p
  | [], _, _, _ => by simp [selAt, selAtO]
  | a :: u, p, o, h => by
      have h0 : R.readerAt a (p 0) * R.readerAtO a (o 0) = R.readerAt a (p 0) := by
        rcases h 0 (by simp) with h0 | h0
        · rw [h0]; exact Matrix.mul_one _
        · rw [h0]
          change R.readerAt a (p 0) * R.readerAt a (p 0) = R.readerAt a (p 0)
          rw [R.readerAt_mul laws, ite_eq_left rfl]
      have hs : SubPos u (fun k => p (k + 1)) (fun k => o (k + 1)) := fun k hk => h (k + 1) (by simp; omega)
      have hl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          R.selAt laws u (fun k => p (k + 1)) = R.selAt laws u (fun k => p (k + 1)) *
            (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) :=
        fun x => R.selAt_leftLinear laws u _ x
      have hcomm := R.firstOn_passOn_comm (W := WordIdx R.letterDim u) (R.refPassage laws a)
        (R.readerAtO_rightLin laws a (o 0)) hl
      simp only [selAt, selAtO]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (passOn _ _), ← hcomm]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (firstOn (R.readerAt a (p 0)) _), firstOn_mul, h0, passOn_mul,
        selAt_mul_selAtO laws u _ _ hs]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
