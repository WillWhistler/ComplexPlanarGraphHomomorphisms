module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradedAtomFrames

/-!
# Frames of atoms in the graded frames on supports of index tuples

See Theorem 17.23 and Lemma 17.19: a field line is left untagged, its permutation determines the other
incident label from either one, and its homogeneous coordinate is unique at that pair of labels. With homogeneous
matrix units the arguments allow rectangular and zero multiplicity maps: one homogeneous simple bimodule corner on
an even strand, and the ordinary matrix bimodule decomposition with multiplicities on `X`.

The fibre coordinates of one grade of a letter at a pair of labels need not fill all tuples of matrix indices of its
strands: a field line has one coordinate over every right label, an `A` corner fills the block pairs of its grade, an
`X` piece the tuples of its multiplicities. A **support** `sp x l l' g` of the letter `x` at the labels `(l, l')` and
the grade `g` is a set of index tuples; the support of the graded frame is the set of strand coordinates of
transition form at a grade with an index tuple in the support (`grSuppOn`). When the matrix-unit coordinates of each
grade at a pair of labels span exactly the tuples of the support (`SpanOn`), the graded frame of a letter is a partial
isometry onto its support (`grFrame_letterProjOn`). Completeness on all tuples is the support of the grades present
(`spanOn_present`, `grSuppOn_present`). With the Gram condition of the graded frames, frames with reflections of a set
of atoms follow from the form of every atom and its transitions on the supports (`gradedAtomFramesOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Supports

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ)
  (sp : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin k) → Prop)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The support of the graded frames on supports of index tuples**: the strand coordinates with all strands at a
grade `g` and an index tuple in the support of the letter at the labels and `g`. -/
def grSuppOn (x : Fin n) (l l' : J₀) (c : Fin (strandDim (d := sd) s x)) : Prop :=
  ∃ g ι, sp x l l' g ι ∧ trCoord crd g ι = c

open Classical in
/-- **The matrix-unit coordinates of every grade span exactly the tuples of the support**: on the coordinates of one
grade at a pair of labels, `B Bᴴ` is the diagonal projection onto the support of that grade. -/
def SpanOn : Prop :=
  ∀ x (l l' : J₀) (g : G) (ι ι' : Fin (s x) → Fin k),
    ∑ i, (if gr x l l' i = g then B x l l' ι i * star (B x l l' ι' i) else 0) = if ι = ι' ∧ sp x l l' g ι then 1 else 0

variable {Φ σ crd s gr B sp}

/-- The graded support at a translated coordinate. -/
theorem grSuppOn_trCoord (hs : ∀ x, 0 < s x) (x : Fin n) (l l' : J₀) (g : G) (ι : Fin (s x) → Fin k) :
    grSuppOn crd s sp x l l' (trCoord crd g ι) ↔ sp x l l' g ι := by
  constructor
  · rintro ⟨g', ι', h, e⟩
    obtain ⟨rfl, rfl⟩ := (trCoord_eq_iff crd (hs x)).1 e
    exact h
  · intro h
    exact ⟨g, ι, h, rfl⟩

/-- The graded frame index vanishes off the support. -/
theorem grFrameIdx_eq_zero_of_not {x : Fin n} {l l' : J₀} {c : Fin (strandDim (d := sd) s x)}
    (hc : ¬ ∃ g ι, trCoord crd g ι = c) (i : Φ.Idx (.letter (σ x)) l l') : grFrameIdx Φ σ crd s gr B x l l' c i = 0 := by
  by_contra h
  obtain ⟨ι, hι, -⟩ := grFrameIdx_ne Φ σ crd s gr B h
  exact hc ⟨gr x l l' i, ι, hι⟩

variable (Φ σ crd s gr B sp) in
/-- **The graded frames are partial isometries onto their supports** when the matrix-unit coordinates of every grade
span exactly the tuples of the support. -/
theorem grFrame_letterProjOn (hs : ∀ x, 0 < s x) (hspan : SpanOn Φ σ s gr B sp) :
    LetterProj (grFrame Φ σ crd s gr B) (grSuppOn crd s sp) := by
  classical
  intro x l l'
  have hL := letterCol_isometry Φ σ x l l'
  rw [grFrame, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show grFrameIdx Φ σ crd s gr B x l l' * (letterCol Φ σ x l l')ᴴ *
        (letterCol Φ σ x l l' * (grFrameIdx Φ σ crd s gr B x l l')ᴴ) =
      grFrameIdx Φ σ crd s gr B x l l' * ((letterCol Φ σ x l l')ᴴ * letterCol Φ σ x l l') *
        (grFrameIdx Φ σ crd s gr B x l l')ᴴ by simp only [Matrix.mul_assoc], hL, Matrix.mul_one]
  ext c c'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hc : ∃ g ι, trCoord crd g ι = c
  · obtain ⟨g, ι, rfl⟩ := hc
    by_cases hc' : ∃ g' ι', trCoord crd g' ι' = c'
    · obtain ⟨g', ι', rfl⟩ := hc'
      simp only [grFrameIdx_trCoord_eq Φ σ crd s gr B x (hs x)]
      have hl : ∀ i, (if gr x l l' i = g then B x l l' ι i else 0) *
          star (if gr x l l' i = g' then B x l l' ι' i else 0) =
          if g = g' then (if gr x l l' i = g then B x l l' ι i * star (B x l l' ι' i) else 0) else 0 := by
        intro i
        by_cases h1 : gr x l l' i = g <;> by_cases h2 : gr x l l' i = g' <;> by_cases h3 : g = g' <;>
          simp_all
      simp only [hl]
      rw [grSuppOn_trCoord hs]
      by_cases hgg : g = g'
      · subst hgg
        simp only [ite_true]
        rw [hspan x l l' g ι ι']
        by_cases hιι : ι = ι'
        · subst hιι; simp
        · have hne : trCoord crd g ι ≠ trCoord crd g ι' := fun h => hιι ((trCoord_eq_iff crd (hs x)).1 h).2
          simp [hιι, hne]
      · have hne : trCoord crd g ι ≠ trCoord crd g' ι' := fun h => hgg ((trCoord_eq_iff crd (hs x)).1 h).1
        simp [hgg, hne]
    · have hne : trCoord crd g ι ≠ c' := fun h => hc' ⟨g, ι, h⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [grFrameIdx_eq_zero_of_not hc' i, star_zero, mul_zero]
  · have hnot : ¬ grSuppOn crd s sp x l l' c := fun ⟨g, ι, _, h⟩ => hc ⟨g, ι, h⟩
    simp only [hnot, ↓reduceIte, ite_self]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [grFrameIdx_eq_zero_of_not hc i, zero_mul]

end Supports

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}
  {Gr : Type} [DecidableEq Gr] {kk : ℕ} {crd : Gr × Fin kk ↪ Fin sd}
  {gr : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Gr}
  {B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin kk) (Φ.Idx (.letter (someL σ' x)) l l') ℂ}
  {sp : ∀ x (_ _ : J₀), Gr → (Fin (s x) → Fin kk) → Prop}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
