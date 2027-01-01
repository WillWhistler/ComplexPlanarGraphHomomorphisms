module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.SupportFrames

@[expose] public section

attribute [local simp] Function.swap

/-!
# Labelled frames from the reading of the strand matrices at every pair of label paths

See Lemma 17.27. The line permutation specifies the other incident label from either one. Section 17.

When the frames of the letters are partial isometries onto supports of strand coordinates (`LetterProj`), the
relation (E) of an atom at a pair of label paths and of its reflected copy follow from two facts at that pair
(`AtomFramesL.ofReading`):
* **the reading**: the strand matrix at the pair, read between the frames of the two paths, is the fibre block of
  the map with code legs at the tags of the atom;
* **the transitions on the supports**: a nonzero entry of the strand matrix at the pair from a coordinate tuple
  supported along the input path reaches a tuple supported along the output path, and an entry to a tuple supported
  along the output path comes from a tuple supported along the input path.

**Graded frames on supports** (`GradedFramesOn`): the grades and matrix-unit coordinates of the fibre coordinates,
supports of index tuples spanned exactly by the coordinates of each grade, a grade at a left label determining the
right label, and the coordinates of one grade orthonormal. Labelled frames with reflections in the graded frames
follow from the reading and the transitions on the supports (`gradedAtomFramesOnL`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Proj

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {dS : Fin n → ℕ} {W : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (pdim Φ σ x)) ℂ}
  {supp : ∀ x (_ _ : J₀), Fin (dS x) → Prop}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The frame of a label path fixes every matrix whose nonzero rows are supported along the path.** -/
theorem wordFrame_proj_mul (hP : LetterProj W supp) {w : List (Fin n)} (q : Path J₀ w) {ι₀ : Type} [Fintype ι₀]
    (V : Matrix (WordIdx dS w) ι₀ ℂ) (hV : ∀ y i, V y i ≠ 0 → suppW supp w q y) :
    wordFrame W w q * ((wordFrame W w q)ᴴ * V) = V := by
  classical
  rw [← Matrix.mul_assoc, wordFrame_proj hP]
  ext y i
  rw [Matrix.diagonal_mul]
  by_cases hs : suppW supp w q y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), zero_mul]
    by_contra h
    exact hs (hV y i (Ne.symm h))

end Proj

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Labelled frames with reflections from the reading of the strand matrices at every pair of label paths**
(Lemma 17.19): frames that are partial isometries onto supports, the strand matrix at a pair of label paths with common
end labels read between the frames of the paths the fibre block of the map with code legs at the tags, and the
transitions of the strand matrix at the pair on the supports in both directions. -/
def AtomFramesL.ofReading {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    {supp : ∀ x (_ _ : J₀), Fin (strandDim (d := sd) s x) → Prop}
    (hP : LetterProj W supp) (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : A → ℕ) (idx : ∀ a, Fin (legs a) → ℕ) (hidx : ∀ a ∈ S, ∀ i, idx a i < k)
    (Ψ : ∀ a, PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)
    (G : ∀ a, Mat F.dim (ofList (someL σ') (inp a)) (.tensor (ofList (someL σ') (out a)) (kWord (legs a))))
    (hG : ∀ a, RReal (G a)) (hdec : ∀ a, LegDecomp C (G a) (hG a).mem (Ψ a))
    (hread : ∀ t, ∀ a ∈ S, ∀ (p : Path J₀ (inp a)) (q : Path J₀ (out a)), EndsAgree p q →
      (wordFrame W (out a) q)ᴴ * (M t a p q).map κ * wordFrame W (inp a) p =
        fibreBlkΨ Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a p q)
    (htrOut : ∀ t, ∀ a ∈ S, ∀ (p : Path J₀ (inp a)) (q : Path J₀ (out a)), EndsAgree p q →
      ∀ y c, (M t a p q).map κ y c ≠ 0 → suppW supp (inp a) p c → suppW supp (out a) q y)
    (htrIn : ∀ t, ∀ a ∈ S, ∀ (p : Path J₀ (inp a)) (q : Path J₀ (out a)), EndsAgree p q →
      ∀ y c, (M t a p q).map κ y c ≠ 0 → suppW supp (out a) q y → suppW supp (inp a) p c) :
    AtomFramesL Φ C σ' P κ e s σ S k M W where
  legs := legs
  idx := idx
  idx_lt := hidx
  Ψ := Ψ
  G := G
  G_real := hG
  dec := hdec
  rel t a ha p q h := by
    rw [← hread t a ha p q h, Matrix.mul_assoc, wordFrame_proj_mul hP q]
    intro y i hyi
    rw [Matrix.mul_apply] at hyi
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyi
    exact htrOut t a ha p q h y c (left_ne_zero_of_mul hc) (suppW_of_wordFrame_ne hP (right_ne_zero_of_mul hc))
  relR t a ha q p h := by
    have hpq : EndsAgree p q := ⟨h.1.symm, h.2.symm⟩
    have hM : ((M t a p q)ᵀ.map σ).map κ = ((M t a p q).map κ)ᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply, hσ]
    rw [hM, ← fibreBlkΨ_conjTranspose Φ (someL σ') _ a p q hpq.1 hpq.2, ← hread t a ha p q hpq]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [wordFrame_proj_mul hP p]
    intro c i hci
    rw [Matrix.mul_apply] at hci
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hci
    have h1 : (M t a p q).map κ y c ≠ 0 := by
      intro h0
      apply left_ne_zero_of_mul hy
      rw [Matrix.conjTranspose_apply, h0, star_zero]
    exact htrIn t a ha p q hpq y c h1 (suppW_of_wordFrame_ne hP (right_ne_zero_of_mul hy))

end Fibre

namespace Ribbon

section Graded

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  (G : Type) [DecidableEq G] (k : ℕ) (s : Fin n → ℕ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Graded frames on supports of index tuples** (Section 17): the grade of every fibre coordinate of a letter at a
pair of labels, its matrix-unit coordinates on the index tuples of the strands of the letter, and a support of index
tuples at every pair of labels and grade, such that the coordinates of one grade are orthonormal and span exactly the
tuples of the support, and a grade at a left label determines the right label. -/
structure GradedFramesOn where
  /-- The grade of a fibre coordinate. -/
  gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G
  /-- The matrix-unit coordinates of the fibre coordinates on the index tuples. -/
  B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ
  /-- The support of index tuples of a letter at a pair of labels and a grade. -/
  sp : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin k) → Prop
  pos : ∀ x, 0 < s x
  det : ∀ x (l l₁ l₂ : J₀) (i : Φ.Idx (.letter (σ x)) l l₁) (j : Φ.Idx (.letter (σ x)) l l₂),
    gr x l l₁ i = gr x l l₂ j → l₁ = l₂
  orth : ∀ x (l l' : J₀) (i j : Φ.Idx (.letter (σ x)) l l'), gr x l l' i = gr x l l' j →
    ∑ ι, star (B x l l' ι i) * B x l l' ι j = if i = j then 1 else 0
  span : SpanOn Φ σ s gr B sp

variable {Φ σ G k s}

end Graded

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}
  {Gr : Type} [DecidableEq Gr] {kk : ℕ} {crd : Gr × Fin kk ↪ Fin sd}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Labelled frames with reflections of a set of atoms in graded frames on supports** (for Lemma 17.26):
the reading of the strand matrix of every atom at every pair of label paths with common end labels, and its
transitions at that pair on the supports in both directions. -/
def gradedAtomFramesOnL {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    (Fr : GradedFramesOn Φ (someL σ') Gr kk s) (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : A → ℕ) (idx : ∀ a, Fin (legs a) → ℕ) (hidx : ∀ a ∈ S, ∀ i, idx a i < k)
    (Ψ : ∀ a, PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)
    (G : ∀ a, Mat F.dim (ofList (someL σ') (inp a)) (.tensor (ofList (someL σ') (out a)) (kWord (legs a))))
    (hG : ∀ a, RReal (G a)) (hdec : ∀ a, LegDecomp C (G a) (hG a).mem (Ψ a))
    (hform : ∀ t, ∀ a ∈ S, ∀ (p : Path J₀ (inp a)) (q : Path J₀ (out a)), EndsAgree p q →
      (wordFrame (grFrame Φ (someL σ') crd s Fr.gr Fr.B) (out a) q)ᴴ * (M t a p q).map κ *
        wordFrame (grFrame Φ (someL σ') crd s Fr.gr Fr.B) (inp a) p =
        fibreBlkΨ Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a p q)
    (htrOut : ∀ t, ∀ a ∈ S, ∀ (p : Path J₀ (inp a)) (q : Path J₀ (out a)), EndsAgree p q →
      ∀ y c, (M t a p q).map κ y c ≠ 0 → suppW (grSuppOn crd s Fr.sp) (inp a) p c →
        suppW (grSuppOn crd s Fr.sp) (out a) q y)
    (htrIn : ∀ t, ∀ a ∈ S, ∀ (p : Path J₀ (inp a)) (q : Path J₀ (out a)), EndsAgree p q →
      ∀ y c, (M t a p q).map κ y c ≠ 0 → suppW (grSuppOn crd s Fr.sp) (out a) q y →
        suppW (grSuppOn crd s Fr.sp) (inp a) p c) :
    AtomFramesL Φ C σ' P κ e s σ S k M (grFrame Φ (someL σ') crd s Fr.gr Fr.B) :=
  AtomFramesL.ofReading (grFrame_letterProjOn Φ (someL σ') crd s Fr.gr Fr.B Fr.sp Fr.pos Fr.span) hσ legs idx
    hidx Ψ G hG hdec hform htrOut htrIn

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
