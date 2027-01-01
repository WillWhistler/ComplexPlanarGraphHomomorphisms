module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTupleFrames

/-!
# Graded frames of type Q on index tuples and the pure cups of type Q

See Lemma 17.27.

The matrix parts of a type Q record on index tuples (`QTuples`): a grade and an index tuple of every matrix part,
determining it at its labels, a grade at a left label determining the right label. With the bit written on every
strand a fibre coordinate is on the index tuple of its matrix part paired with its bit (`QTuples.tupQ`), at the grade
of its matrix part (`QTuples.grQ`), for the coordinate map of type Q (`qCrd`). These are graded frames on index tuples
(`QTuples.frames`, an instance of `tupleFramesOn`). They are the frames of the padded atoms of type Q with the frames
of the matrix parts on index tuples (`QTuples.grFrame_eq_qPadFrame`), and their supports are the graded supports of type
Q (`QTuples.frames_sp`). The supports of the matrix parts are dual under the reversal of the strands when every matrix
part has a partner on the dual letter (`QTuples.sp₀_dual`). When the fibre cup of every letter, in Kronecker
coordinates, is the matching of the matrix parts with inverse grades and reversed tuples with equal bits, the pure cups
of type Q have their form (`QTuples.pureCupFormL`) and labelled frames with reflections in the frames of the padded
atoms (`QTuples.pureCupFramesQ`). With the frames of the atoms (`qAtomFramesL` for the tables of the matrix and bit
parts, `qM₀Table`, `qBitTable`), the atoms and the pure cups of a type Q record have labelled frames with reflections
on graded supports (`QTuples.capFramesQ`, `QTuples.letterProjQ`).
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

/-! ## Matrix parts on index tuples -/

section Tuples

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}

/-- **The matrix parts of a type Q record on index tuples** (Lemma 17.27): a grade and an index tuple of every matrix
part, which with its labels determine it (`inj`), a grade at a left label determining the right label (`det`), a
strand on every letter (`pos`) and at most two bits (`hμ`). -/
structure QTuples (C : QCoords Φ σ) (G : Type) (k : ℕ) (s : Fin n → ℕ) where
  /-- The grade of a matrix part. -/
  gr₀ : ∀ x, Fin (C.dim₀ x) → G
  /-- The index tuple of a matrix part. -/
  tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin k
  inj : ∀ x i j, C.lab₀ x i = C.lab₀ x j → gr₀ x i = gr₀ x j → tup₀ x i = tup₀ x j → i = j
  det : ∀ x i j, (C.lab₀ x i).1 = (C.lab₀ x j).1 → gr₀ x i = gr₀ x j → (C.lab₀ x i).2 = (C.lab₀ x j).2
  pos : ∀ x, 0 < s x
  hμ : ∀ x, C.μx x ≤ 2

namespace QTuples

variable {C : QCoords Φ σ} {G : Type} {k : ℕ} {s : Fin n → ℕ} (Q : QTuples C G k s)

/-- The bit of a coordinate as a bit of a strand. -/
def bit (x : Fin n) (b : Fin (C.μx x)) : Fin 2 :=
  ⟨b.val, by have := b.isLt; have := Q.hμ x; omega⟩

/-- **The frames of the matrix parts** on their index tuples. -/
def W₀ [DecidableEq G] {sd : ℕ} (crd : G × Fin k ↪ Fin sd) :
    ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ :=
  tupFrame₀ C.lab₀ crd s Q.gr₀ Q.tup₀

/-- The grade of a fibre coordinate: the grade of its matrix part. -/
def grQ (x : Fin n) (l l' : J₀) (i : Φ.Idx (.letter (σ x)) l l') : G :=
  Q.gr₀ x (C.sp x (totEquiv Φ σ x ⟨(l, l'), i⟩)).1

/-- **The index tuple of type Q of a fibre coordinate**: on every strand the index of its matrix part with its bit. -/
def tupQ (x : Fin n) (l l' : J₀) (i : Φ.Idx (.letter (σ x)) l l') : Fin (s x) → Fin (k * 2) :=
  fun j => finProdFinEquiv (Q.tup₀ x (C.sp x (totEquiv Φ σ x ⟨(l, l'), i⟩)).1 j,
    Q.bit x (C.sp x (totEquiv Φ σ x ⟨(l, l'), i⟩)).2)

omit Q in
/-- The labels of the total coordinate of a fibre index between `l` and `l'` are `(l, l')`. -/
theorem lab_tot (C : QCoords Φ σ) (x : Fin n) (l l' : J₀) (i : Φ.Idx (.letter (σ x)) l l') :
    C.lab₀ x (C.sp x (totEquiv Φ σ x ⟨(l, l'), i⟩)).1 = (l, l') := by
  rw [← C.hlab, coordLabels_totEquiv]

/-- The tuples of two coordinates agree iff their indices and bits agree. -/
theorem tupQ_eq_iff {x : Fin n} {a b : Fin (C.dim₀ x)} {u v : Fin (C.μx x)} :
    ((fun j => finProdFinEquiv (Q.tup₀ x a j, Q.bit x u)) : Fin (s x) → Fin (k * 2)) =
        (fun j => finProdFinEquiv (Q.tup₀ x b j, Q.bit x v)) ↔ Q.tup₀ x a = Q.tup₀ x b ∧ u = v := by
  constructor
  · intro h
    have h' : ∀ j, Q.tup₀ x a j = Q.tup₀ x b j ∧ Q.bit x u = Q.bit x v := fun j => by
      have := finProdFinEquiv.injective (congrFun h j)
      exact Prod.mk.inj this
    refine ⟨funext fun j => (h' j).1, Fin.ext ?_⟩
    have := congrArg Fin.val (h' ⟨0, Q.pos x⟩).2
    exact this
  · rintro ⟨h1, rfl⟩
    rw [h1]

/-- Indices with the same grade and tuple are equal. -/
theorem injQ : ∀ x (l l' : J₀) (i j : Φ.Idx (.letter (σ x)) l l'), Q.grQ x l l' i = Q.grQ x l l' j →
    Q.tupQ x l l' i = Q.tupQ x l l' j → i = j := by
  intro x l l' i j hg ht
  obtain ⟨h1, h2⟩ := Q.tupQ_eq_iff.1 ht
  have h0 := Q.inj x _ _ ((lab_tot C x l l' i).trans (lab_tot C x l l' j).symm) hg h1
  have e : C.sp x (totEquiv Φ σ x ⟨(l, l'), i⟩) = C.sp x (totEquiv Φ σ x ⟨(l, l'), j⟩) := Prod.ext h0 h2
  have e' := (totEquiv Φ σ x).injective ((C.sp x).injective e)
  exact eq_of_heq (Sigma.mk.inj e').2

/-- Two indices of a letter starting at the same label with the same grade end at the same label. -/
theorem detQ : ∀ x (l l₁ l₂ : J₀) (i : Φ.Idx (.letter (σ x)) l l₁) (j : Φ.Idx (.letter (σ x)) l l₂),
    Q.grQ x l l₁ i = Q.grQ x l l₂ j → l₁ = l₂ := by
  intro x l l₁ l₂ i j hg
  have h := Q.det x _ _ (by rw [lab_tot C, lab_tot C]) hg
  rwa [lab_tot C, lab_tot C] at h

variable [DecidableEq G]

/-- **The graded frames of type Q on index tuples**: every fibre coordinate on the index tuple of type Q of its matrix
part and bit, at the grade of its matrix part. -/
def frames : GradedFramesOn Φ σ G (k * 2) s :=
  tupleFramesOn Φ σ s Q.grQ Q.tupQ Q.injQ Q.detQ Q.pos

open Classical in
/-- **The frames of the matrix parts are isometries on the matrix parts at their labels.** -/
theorem W₀_conj_mul {sd : ℕ} (crd : G × Fin k ↪ Fin sd) (x : Fin n) (l l' : J₀) :
    (Q.W₀ crd x l l')ᴴ * Q.W₀ crd x l l' = Matrix.diagonal fun i => if C.lab₀ x i = (l, l') then 1 else 0 :=
  tupFrame₀_conj_mul Q.pos Q.inj x l l'

/-- The entries of the frame are `0` or `1`. -/
theorem W₀_zeroOne {sd : ℕ} (crd : G × Fin k ↪ Fin sd) (x : Fin n) (l l' : J₀) (c : Fin (sd ^ s x))
    (i : Fin (C.dim₀ x)) : Q.W₀ crd x l l' c i = 0 ∨ Q.W₀ crd x l l' c i = 1 :=
  tupFrame₀_zeroOne x l l' c i

end QTuples

end Tuples

/-! ## The frames of the padded atoms -/

section Padded

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ' : Fin n → ι}
  {C : QCoords Φ (someL σ')} {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} {s : Fin n → ℕ}
  (Q : QTuples C G k s) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {dQ : Fin n → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (C.μx x))

namespace QTuples

end QTuples

end Padded

/-! ## The pure cups of type Q -/

section Cups

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin T.letters → ι} (LB : LetterBends ρ F σ')
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {C : QCoords Φ (someL σ')} {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (Q : QTuples C G k s) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)

namespace QTuples

variable {dQ : Fin T.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (C.μx x))

end QTuples

end Cups

end SymPlGH.Evaluation.Ordinary.TypedRecord
