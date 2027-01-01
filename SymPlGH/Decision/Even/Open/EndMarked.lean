module

public import SymPlGH.Decision.Even.Open.EndStrips

/-!
# The marked end trees as marked trees of layout pieces

Theorem 42.1: at the end only one or two marked trees remain, joined to old content; continued
from the unmarked trees. A good tree of the strand `A_L` with one mark is the state of a marked tree of layout pieces
(`exists_mtreeReads`), read on the interval before the mark and the interval after it (`MTreeReads`): the mark is the
mark slot of a binary COPY piece whose other slot carries the nullary COPY (`mtreeReads_mark`), a COPY vertex carries
its marked child in a marked slot (`mtreeReads_copyM`, `mtreeReads_copyU`), and a strip around a marked child is a
chain of strip pieces with the marked child in the middle slot (`mtreeReads_strip1`, `mtreeReads_strip`). The contour
word of a strand tree is its word before the mark followed by its word after the mark (`StrandTree.word_eq_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-! ### The words and values of strand trees around the mark -/

section Words

variable (K : StrandKit)

mutual
/-- **The contour word of a tree is its word before the mark followed by its word after the mark.** -/
theorem StrandTree.word_eq_append : ∀ t : StrandTree, t.word K = t.wordB K ++ t.wordA K
  | .copy cs => StrandForest.word_eq_append cs
  | .strip W c => by
    by_cases hc : c.marks = 0
    · simp only [StrandTree.word, StrandTree.wordB, StrandTree.wordA, hc, ↓reduceIte, List.append_nil]
    · simp only [StrandTree.word, StrandTree.wordB, StrandTree.wordA, hc, ↓reduceIte, List.append_assoc,
        StrandTree.word_eq_append c]
  | .decoder _ => (List.append_nil _).symm
  | .mark => rfl

/-- The contour word of a forest is its word before the mark followed by its word after the mark. -/
theorem StrandForest.word_eq_append : ∀ f : StrandForest, f.word K = f.wordB K ++ f.wordA K
  | .nil => rfl
  | .cons t f => by
    by_cases ht : t.marks = 0
    · simp only [StrandForest.word, StrandForest.wordB, StrandForest.wordA, ht, ↓reduceIte, List.append_assoc,
        StrandForest.word_eq_append f]
    · simp only [StrandForest.word, StrandForest.wordB, StrandForest.wordA, ht, ↓reduceIte, List.append_assoc,
        StrandTree.word_eq_append t]
end

mutual
/-- A tree without marks has no word after the mark. -/
theorem StrandTree.wordA_of_free : ∀ t : StrandTree, t.marks = 0 → t.wordA K = []
  | .copy cs, hm => StrandForest.wordA_of_free cs hm
  | .strip _ c, hm => by
    have hc : c.marks = 0 := hm
    simp only [StrandTree.wordA, hc, ↓reduceIte]
  | .decoder _, _ => rfl
  | .mark, hm => absurd hm Nat.one_ne_zero

/-- A forest without marks has no word after the mark. -/
theorem StrandForest.wordA_of_free : ∀ f : StrandForest, f.marks = 0 → f.wordA K = []
  | .nil, _ => rfl
  | .cons t f, hm => by
    have hm' : t.marks + f.marks = 0 := hm
    have ht : t.marks = 0 := by omega
    simp only [StrandForest.wordA, ht, ↓reduceIte]
    exact StrandForest.wordA_of_free f (by omega)
end

mutual
/-- **The tensor of a tree without marks does not depend on the colour of the marks.** -/
theorem StrandTree.val_mark_free : ∀ t : StrandTree, t.marks = 0 → ∀ p m o, t.val K p m o = t.val K p 0 o
  | .copy cs, hm, p, m, o => StrandForest.val_mark_free cs hm p m o
  | .strip _ c, hm, _, m, _ => by
    have hc : c.marks = 0 := hm
    exact Finset.sum_congr rfl fun i _ => by rw [StrandTree.val_mark_free c hc i.val m]
  | .decoder _, _, _, _, _ => rfl
  | .mark, hm, _, _, _ => absurd hm Nat.one_ne_zero

/-- The tensor of a forest without marks does not depend on the colour of the marks. -/
theorem StrandForest.val_mark_free : ∀ f : StrandForest, f.marks = 0 → ∀ p m o, f.val K p m o = f.val K p 0 o
  | .nil, _, _, _, _ => rfl
  | .cons t f, hm, p, m, o => by
    have hm' : t.marks + f.marks = 0 := hm
    show t.val K p m _ * f.val K p m _ = t.val K p 0 _ * f.val K p 0 _
    rw [StrandTree.val_mark_free t (by omega) p m, StrandForest.val_mark_free f (by omega) p m]
end

/-- A forest whose first tree is marked has the second word of that tree. -/
theorem forest_wordB_marked {t : StrandTree} {f : StrandForest} (h : t.marks ≠ 0) :
    (StrandForest.cons t f).wordB K = t.wordB K := by
  simp only [StrandForest.wordB, h, ↓reduceIte]

/-- A forest whose first tree is marked has the first word of that tree followed by the word of the
    rest. -/
theorem forest_wordA_marked {t : StrandTree} {f : StrandForest} (h : t.marks ≠ 0) :
    (StrandForest.cons t f).wordA K = t.wordA K ++ f.word K := by
  simp only [StrandForest.wordA, h, ↓reduceIte]

/-- A forest whose first tree is unmarked has the word of that tree followed by the second word of
    the rest. -/
theorem forest_wordB_free {t : StrandTree} {f : StrandForest} (h : t.marks = 0) :
    (StrandForest.cons t f).wordB K = t.word K ++ f.wordB K := by
  simp only [StrandForest.wordB, h, ↓reduceIte]

/-- A forest whose first tree is unmarked has the first word of the rest. -/
theorem forest_wordA_free {t : StrandTree} {f : StrandForest} (h : t.marks = 0) :
    (StrandForest.cons t f).wordA K = f.wordA K := by
  simp only [StrandForest.wordA, h, ↓reduceIte]

/-- The second word of a strip on a marked tree is the dual word followed by the second word of the
    tree. -/
theorem strip_wordB_marked {W : Word} {c : StrandTree} (h : c.marks ≠ 0) :
    (StrandTree.strip W c).wordB K = WordNode.dualWord W ++ c.wordB K := by
  simp only [StrandTree.wordB, h, ↓reduceIte]

/-- The first word of a strip on a marked tree is the first word of the tree followed by the word. -/
theorem strip_wordA_marked {W : Word} {c : StrandTree} (h : c.marks ≠ 0) :
    (StrandTree.strip W c).wordA K = c.wordA K ++ W := by
  simp only [StrandTree.wordA, h, ↓reduceIte]

end Words

/-- A valid index of an appended word splits into valid indices of the two words. -/
theorem valid_append_split {dim : ℕ → ℕ} {u v : Word} {l : List ℕ} (h : Valid dim (u ++ v) l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ Valid dim u l₁ ∧ Valid dim v l₂ :=
  ⟨_, _, (List.take_append_drop _ _).symm, Valid.take_append h, Valid.drop_append h⟩

/-- A valid assignment of `x :: w` is an entry below the dimension of `x` followed by a valid
    assignment of `w`. -/
theorem valid_cons_split {dim : ℕ → ℕ} {x : Letter} {w : Word} {l : List ℕ} (h : Valid dim (x :: w) l) :
    ∃ a l', l = a :: l' ∧ a < dim x.1 ∧ Valid dim w l' := by
  cases h with
  | cons ha h' => exact ⟨_, _, rfl, ha, h'⟩

/-- A valid assignment of a one-letter word is a single entry below its dimension. -/
theorem valid_single {dim : ℕ → ℕ} {x : Letter} {l : List ℕ} (h : Valid dim [x] l) :
    ∃ a, l = [a] ∧ a < dim x.1 := by
  obtain ⟨a, l', rfl, ha, h'⟩ := valid_cons_split h
  cases h'
  exact ⟨a, rfl, ha⟩

/-! ### The slot matrices of marked fills at colours -/

section MFillMat

variable {K : Type} [Field K] {ιc : Type} {Hc : ιc → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]
  {A : PieceAlphabet K Hc} {mk : A.Kind} (T : ∀ π, Matrix (A.PO (A.parent π)) (A.SigCol (A.sig π)) K)

/-- The matrix of a marked fill at the mark is the mark indicator times the matrix of the rest. -/
theorem mfillMat_mark {S : List (A.Kind ⊕ A.Old)} (rest : PieceFill A S) (c₁ : A.P mk) (c₂ : A.SigCol S)
    (yb : (MFill.mark (mk := mk) rest).Yb) (m : A.P mk) (ya : rest.Y) :
    (MFill.mark (mk := mk) rest).mat T ((c₁, c₂) : A.SigCol (.inl mk :: S))
        (yb, (m, (ya : (MFill.mark (mk := mk) rest).Ya))) =
      (if c₁ = m then 1 else 0) * rest.mat T c₂ ya := by
  show @ite _ (c₁ = m) (A.decP mk c₁ m) (rest.mat T c₂ ya) 0 = _
  by_cases hc : c₁ = m <;> simp [hc]

/-- The matrix of a marked fill at an old letter is the letter indicator times the matrix of the
    rest. -/
theorem mfillMat_old (o : A.Old) {S : List (A.Kind ⊕ A.Old)} (rest : MFill A mk S) (c₁ : A.OA o)
    (c₂ : A.SigCol S) (y₁ : A.OA o) (yb : rest.Yb) (m : A.P mk) (ya : rest.Ya) :
    (MFill.old o rest).mat T ((c₁, c₂) : A.SigCol (.inr o :: S))
        (((y₁, yb) : (MFill.old o rest).Yb), (m, (ya : (MFill.old o rest).Ya))) =
      (if c₁ = y₁ then 1 else 0) * rest.mat T c₂ (yb, (m, ya)) := by
  show @ite _ (c₁ = y₁) (A.decOA o c₁ y₁) (rest.mat T c₂ (yb, (m, ya))) 0 = _
  by_cases hc : c₁ = y₁ <;> simp [hc]

/-- The matrix of a marked fill at an unmarked child is the state of the child times the matrix of
    the rest. -/
theorem mfillMat_childU {k : A.Kind} (t : PieceTree A (some k)) {S : List (A.Kind ⊕ A.Old)}
    (rest : MFill A mk S) (c₁ : A.P k) (c₂ : A.SigCol S) (y₁ : t.Y) (yb : rest.Yb) (m : A.P mk) (ya : rest.Ya) :
    (MFill.childU t rest).mat T ((c₁, c₂) : A.SigCol (.inl k :: S))
        (((y₁, yb) : (MFill.childU t rest).Yb), (m, (ya : (MFill.childU t rest).Ya))) =
      t.state T c₁ y₁ * rest.mat T c₂ (yb, (m, ya)) := rfl

/-- The matrix of a marked fill at a marked child is the state of the child times the matrix of the
    rest. -/
theorem mfillMat_childM {k : A.Kind} (t : MTree A mk (some k)) {S : List (A.Kind ⊕ A.Old)}
    (rest : PieceFill A S) (c₁ : A.P k) (c₂ : A.SigCol S) (yb : t.Yb) (m : A.P mk) (y₁ : t.Ya) (y₂ : rest.Y) :
    (MFill.childM t rest).mat T ((c₁, c₂) : A.SigCol (.inl k :: S))
        ((yb : (MFill.childM t rest).Yb), (m, ((y₁, y₂) : (MFill.childM t rest).Ya))) =
      t.state T c₁ (yb, (m, y₁)) * rest.mat T c₂ y₂ := rfl

end MFillMat

/-! ### Marked trees of pieces reading marked strand trees -/

section Marked

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} (M : Model (evenAug s lay) A) (Dt : M.WData)
  (h : EvenFlat M.r M.R M.D) (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d)
  (R : Cert.EvenRoles) (hok : Cert.LayOK s lay) (ow : Letter → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem))

/-- **A marked tree of layout pieces reads a tree of the strand `A_L` with one mark for the kit `K`** (parent leg and
mark both `A_L`): through maps `flb`, `fla` of its assignments before and after the mark to assignments of the words
before and after the mark, its state is the tensor of the strand tree at the parent colour and the mark colour, its two
enumerations are the row-major numbers, its two interval words and the objects of the two words have the sizes of the
words, and each interval word is joined to the object of its word by a generated map read as the identity. -/
def MTreeReads (K : StrandKit) (st : StrandTree)
    (mt : MTree (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) (some (Cert.mkOf M Dt h hP hE hok))) :
    Prop :=
  ∃ (flb : mt.Yb → List ℕ) (fla : mt.Ya → List ℕ),
    (∀ y, Valid R.dim (st.wordB K) (flb y)) ∧ (∀ y, Valid R.dim (st.wordA K) (fla y)) ∧
    (∀ p yb m ya, mt.state (Cert.tensorOf M Dt h hP hE lay) p (yb, (m, ya)) =
      st.val K (((Cert.numOf M Dt h hP hE lay).po (some (Cert.mkOf M Dt h hP hE hok))).idx p)
        (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx m) (flb yb ++ fla ya)) ∧
    (∀ y, ((mt.encB h (wordRem s lay) (fun _ => Equiv.refl _) y : Fin _) : ℕ) =
      wordNum R.dim (st.wordB K) (flb y)) ∧
    (∀ y, ((mt.encA h (wordRem s lay) (fun _ => Equiv.refl _) y : Fin _) : ℕ) =
      wordNum R.dim (st.wordA K) (fla y)) ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (mt.bwB (wordRem s lay))) = wordSize R.dim (st.wordB K) ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (st.wordB K))) = wordSize R.dim (st.wordB K) ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (mt.bwA (wordRem s lay))) = wordSize R.dim (st.wordA K) ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (st.wordA K))) = wordSize R.dim (st.wordA K) ∧
    (∃ ι : Spaces.Words.real (Spaces.Words.gl M.R M.D) (mt.bwB (wordRem s lay)) ⟶
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (st.wordB K)),
      Spaces.Words.Generated M.d Dt.G ι ∧
        M.r.read ι = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (mt.bwB (wordRem s lay))))) ∧
    ∃ ι : Spaces.Words.real (Spaces.Words.gl M.R M.D) (mt.bwA (wordRem s lay)) ⟶
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (st.wordA K)),
      Spaces.Words.Generated M.d Dt.G ι ∧
        M.r.read ι = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (mt.bwA (wordRem s lay))))

/-- **A marked fill reads two words and a value** on the colours of its slots, the mark colour and the assignments
before and after the mark. -/
def MFillReads {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (f : MFill (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) S) (wB wA : Word)
    (V : List ℕ → ℕ → List ℕ → List ℕ → ℂ) : Prop :=
  ∃ (flb : f.Yb → List ℕ) (fla : f.Ya → List ℕ),
    (∀ y, Valid R.dim wB (flb y)) ∧ (∀ y, Valid R.dim wA (fla y)) ∧
    (∀ c yb m ya, f.mat (Cert.tensorOf M Dt h hP hE lay) c (yb, (m, ya)) =
      V (slotCols M Dt h hP hE S c) (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx m)
        (flb yb) (fla ya)) ∧
    (∀ y, ((f.encB h (wordRem s lay) (fun _ => Equiv.refl _) y : Fin _) : ℕ) = wordNum R.dim wB (flb y)) ∧
    (∀ y, ((f.encA h (wordRem s lay) (fun _ => Equiv.refl _) y : Fin _) : ℕ) = wordNum R.dim wA (fla y)) ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (f.bwB (wordRem s lay))) = wordSize R.dim wB ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow wB)) = wordSize R.dim wB ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (f.bwA (wordRem s lay))) = wordSize R.dim wA ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow wA)) = wordSize R.dim wA ∧
    (∃ ι : Spaces.Words.real (Spaces.Words.gl M.R M.D) (f.bwB (wordRem s lay)) ⟶
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow wB),
      Spaces.Words.Generated M.d Dt.G ι ∧
        M.r.read ι = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (f.bwB (wordRem s lay))))) ∧
    ∃ ι : Spaces.Words.real (Spaces.Words.gl M.R M.D) (f.bwA (wordRem s lay)) ⟶
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow wA),
      Spaces.Words.Generated M.d Dt.G ι ∧
        M.r.read ι = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (f.bwA (wordRem s lay))))

variable {M Dt h hP hE R hok ow}

/-- The second encoding of a marked fill at an old letter adds the old index times the size of the
    rest. -/
theorem enc_b_old (o : (evenAug s lay).Rem)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (rest : MFill (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) S)
    (y₁ : (Cert.alphaOf M Dt h hP hE lay).OA o) (y₂ : rest.Yb) :
    (((MFill.old o rest).encB h (wordRem s lay) (fun _ => Equiv.refl _)
        ((y₁, y₂) : (MFill.old o rest).Yb) : Fin _) : ℕ) =
      ((rest.encB h (wordRem s lay) (fun _ => Equiv.refl _) y₂ : Fin _) : ℕ) +
        M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (rest.bwB (wordRem s lay))) *
          ((Cert.numOf M Dt h hP hE lay).on o).idx y₁ :=
  prodEnc_val _ _ y₁ y₂

/-- The second encoding of a marked fill at an unmarked child adds the child encoding times the
    size of the rest. -/
theorem enc_b_child_u {k : (Cert.alphaOf M Dt h hP hE lay).Kind}
    (pt : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some k))
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (rest : MFill (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) S) (y₁ : pt.Y) (y₂ : rest.Yb) :
    (((MFill.childU pt rest).encB h (wordRem s lay) (fun _ => Equiv.refl _)
        ((y₁, y₂) : (MFill.childU pt rest).Yb) : Fin _) : ℕ) =
      ((rest.encB h (wordRem s lay) (fun _ => Equiv.refl _) y₂ : Fin _) : ℕ) +
        M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (rest.bwB (wordRem s lay))) *
          ((pt.benc h (wordRem s lay) (fun _ => Equiv.refl _) y₁ : Fin _) : ℕ) :=
  prodEnc_val _ _ y₁ y₂

/-- The first encoding of a marked fill at a marked child adds the child encoding times the size of
    the rest. -/
theorem enc_a_child_m {k : (Cert.alphaOf M Dt h hP hE lay).Kind}
    (mt : MTree (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) (some k))
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (rest : PieceFill (Cert.alphaOf M Dt h hP hE lay) S) (y₁ : mt.Ya) (y₂ : rest.Y) :
    (((MFill.childM mt rest).encA h (wordRem s lay) (fun _ => Equiv.refl _)
        ((y₁, y₂) : (MFill.childM mt rest).Ya) : Fin _) : ℕ) =
      ((rest.benc h (wordRem s lay) (fun _ => Equiv.refl _) y₂ : Fin _) : ℕ) +
        M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (rest.bw (wordRem s lay))) *
          ((mt.encA h (wordRem s lay) (fun _ => Equiv.refl _) y₁ : Fin _) : ℕ) :=
  prodEnc_val _ _ y₁ y₂

variable (ht : Cert.TrivFlat M.r)

include ht in
/-- **The mark slot before a fill** reads the empty word before the mark and the word of the fill after it. -/
theorem mfillReads_mark
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    {rest : PieceFill (Cert.alphaOf M Dt h hP hE lay) S} {w : Word} {V : List ℕ → List ℕ → ℂ}
    (hr : FillReads M Dt h hP hE R ow rest w V) :
    MFillReads M Dt h hP hE R hok ow (MFill.mark (mk := Cert.mkOf M Dt h hP hE hok) rest) [] w
      (fun cs m _ la => (if cs.headD 0 = m then 1 else 0) * V cs.tail la) := by
  obtain ⟨fl, hv, hm, hb, hs, hs', ι, hι, hιr⟩ := hr
  refine ⟨fun _ => [], fl, fun _ => List.Forall₂.nil, hv, fun c yb m ya => ?_, fun y => by rfl, hb,
    Cert.osz_unit' ht, Cert.osz_unit' ht, hs, hs', ⟨𝟙 _, Spaces.Words.Generated.id _, Cert.read_id' ht _⟩,
    ι, hι, hιr⟩
  obtain ⟨c₁, c₂⟩ := c
  refine (mfillMat_mark (Cert.tensorOf M Dt h hP hE lay) rest c₁ c₂ yb m ya).trans ?_
  rw [hm c₂ ya]
  show _ = (if ((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx c₁ =
      ((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx m then 1 else 0) *
    V (slotCols M Dt h hP hE S c₂) (fl ya)
  congr 1
  exact ite_cond_congr (propext ⟨fun e => congrArg _ e, fun e => Cert.Num.idx_injective _ e⟩)

include ht in
/-- **An old letter before a marked fill** reads the letter before the word before the mark. -/
theorem mfillReads_old (hok : Cert.LayOK s lay) (o : (evenAug s lay).Rem) (a : Letter) (hoa : ow a = wordRem s lay o)
    (hd : s.dim o.val = R.dim a.1)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    {rest : MFill (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) S} {wB wA : Word}
    {V : List ℕ → ℕ → List ℕ → List ℕ → ℂ} (hr : MFillReads M Dt h hP hE R hok ow rest wB wA V) :
    MFillReads M Dt h hP hE R hok ow (MFill.old o rest) (a :: wB) wA
      (fun cs m lb la => (if cs.headD 0 = lb.headD 0 then 1 else 0) * V cs.tail m lb.tail la) := by
  obtain ⟨flb, fla, hvb, hva, hm, hbB, hbA, hsB, hsB', hsA, hsA', ⟨ιB, hιB, hιBr⟩, ιA, hιA, hιAr⟩ := hr
  have hon : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (wordRem s lay o)) = R.dim a.1 :=
    (Cert.on_n M Dt h hP hE hok o).trans hd
  obtain ⟨ιa, hιa, hιar⟩ := exists_letterIso ht o a hoa
  have hsa : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow [a])) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (wordRem s lay o)) := by
    show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (ow a) ⊗ 𝟙_ M.C) = _
    rw [Cert.osz_ru ht, hoa]
  obtain ⟨ιj, hιj, hιjr⟩ := exists_joinIso ht ιa hιa hιar hsa ιB hιB hιBr (hsB'.trans hsB.symm)
  refine ⟨fun y => ((Cert.numOf M Dt h hP hE lay).on o).idx y.1 :: flb y.2, fla,
    fun y => List.Forall₂.cons (hon ▸ Cert.Num.idx_lt _ y.1) (hvb y.2), hva, fun c yb m ya => ?_,
    fun y => ?_, hbA, ?_, ?_, hsA, hsA', ⟨ιj, hιj, hιjr⟩, ιA, hιA, hιAr⟩
  · obtain ⟨c₁, c₂⟩ := c
    obtain ⟨y₁, y₂⟩ := yb
    refine (mfillMat_old (Cert.tensorOf M Dt h hP hE lay) o rest c₁ c₂ y₁ y₂ m ya).trans ?_
    rw [hm c₂ y₂ m ya]
    show _ = (if ((Cert.numOf M Dt h hP hE lay).on o).idx c₁ = ((Cert.numOf M Dt h hP hE lay).on o).idx y₁
      then 1 else 0) * V (slotCols M Dt h hP hE S c₂)
        (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx m) (flb y₂) (fla ya)
    congr 1
    exact ite_cond_congr (propext ⟨fun e => congrArg _ e, fun e => Cert.Num.idx_injective _ e⟩)
  · obtain ⟨y₁, y₂⟩ := y
    refine (enc_b_old o rest y₁ y₂).trans ?_
    rw [hbB y₂, hsB]
    show _ = ((Cert.numOf M Dt h hP hE lay).on o).idx y₁ * wordSize R.dim wB + wordNum R.dim wB (flb y₂)
    ring
  · show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D)
      (.tensor (wordRem s lay o) (rest.bwB (wordRem s lay)))) = _
    rw [Spaces.Words.real_tensor, Cert.osz_tensor' ht, hon, hsB, wordSize_cons]
  · show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (ow a) ⊗
      Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow wB)) = _
    rw [Cert.osz_tensor' ht, hsB', wordSize_cons, hoa, hon]

include ht in
/-- **A child tree without marks before a marked fill** reads its contour word before the word before the mark. -/
theorem mfillReads_childU {K : StrandKit} {st : StrandTree}
    {pt : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some (Cert.mkOf M Dt h hP hE hok))}
    (hpt : TreeReads M Dt h hP hE R ow (Cert.mkOf M Dt h hP hE hok) K st pt)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    {rest : MFill (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) S} {wB wA : Word}
    {V : List ℕ → ℕ → List ℕ → List ℕ → ℂ} (hr : MFillReads M Dt h hP hE R hok ow rest wB wA V) :
    MFillReads M Dt h hP hE R hok ow (MFill.childU pt rest) (st.word K ++ wB) wA
      (fun cs m lb la => st.val K (cs.headD 0) 0 (lb.take (st.word K).length) *
        V cs.tail m (lb.drop (st.word K).length) la) := by
  obtain ⟨fl₁, hv₁, hm₁, hb₁, hs₁, hs₁', ι₁, hι₁, hι₁r⟩ := hpt
  obtain ⟨flb, fla, hvb, hva, hm, hbB, hbA, hsB, hsB', hsA, hsA', ⟨ιB, hιB, hιBr⟩, ιA, hιA, hιAr⟩ := hr
  obtain ⟨ιj, hιj, hιjr⟩ := exists_joinIso ht ι₁ hι₁ hι₁r (hs₁'.trans hs₁.symm) ιB hιB hιBr (hsB'.trans hsB.symm)
  refine ⟨fun y => fl₁ y.1 ++ flb y.2, fla, fun y => List.rel_append (hv₁ y.1) (hvb y.2), hva,
    fun c yb m ya => ?_, fun y => ?_, hbA, ?_, ?_, hsA, hsA', ⟨ιj, hιj, hιjr⟩, ιA, hιA, hιAr⟩
  · obtain ⟨c₁, c₂⟩ := c
    obtain ⟨y₁, y₂⟩ := yb
    refine (mfillMat_childU (Cert.tensorOf M Dt h hP hE lay) pt rest c₁ c₂ y₁ y₂ m ya).trans ?_
    rw [hm₁ c₁ y₁, hm c₂ y₂ m ya]
    have hl : (fl₁ y₁).length = (st.word K).length := (hv₁ y₁).length_eq.symm
    show _ = st.val K (((Cert.numOf M Dt h hP hE lay).po (some (Cert.mkOf M Dt h hP hE hok))).idx c₁) 0
        ((fl₁ y₁ ++ flb y₂).take (st.word K).length) *
      V (slotCols M Dt h hP hE S c₂) (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx m)
        ((fl₁ y₁ ++ flb y₂).drop (st.word K).length) (fla ya)
    rw [List.take_left' hl, List.drop_left' hl]
  · obtain ⟨y₁, y₂⟩ := y
    refine (enc_b_child_u pt rest y₁ y₂).trans ?_
    rw [hb₁ y₁, hbB y₂, hsB]
    show _ = wordNum R.dim (st.word K ++ wB) (fl₁ y₁ ++ flb y₂)
    rw [wordNum_append (hv₁ y₁)]
    ring
  · show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D)
      (.tensor (pt.bw (wordRem s lay)) (rest.bwB (wordRem s lay)))) = _
    rw [Spaces.Words.real_tensor, Cert.osz_tensor' ht, hs₁, hsB, wordSize_append]
  · rw [osz_lword_append ht, hs₁', hsB', wordSize_append]

include ht in
/-- **A marked child tree before a fill** reads its word before the mark, and its word after the mark before the word
of the fill. -/
theorem mfillReads_childM {K : StrandKit} {st : StrandTree}
    {mt : MTree (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) (some (Cert.mkOf M Dt h hP hE hok))}
    (hmt : MTreeReads M Dt h hP hE R hok ow K st mt)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    {rest : PieceFill (Cert.alphaOf M Dt h hP hE lay) S} {w : Word} {V : List ℕ → List ℕ → ℂ}
    (hr : FillReads M Dt h hP hE R ow rest w V) :
    MFillReads M Dt h hP hE R hok ow (MFill.childM mt rest) (st.wordB K) (st.wordA K ++ w)
      (fun cs m lb la => st.val K (cs.headD 0) m (lb ++ la.take (st.wordA K).length) *
        V cs.tail (la.drop (st.wordA K).length)) := by
  obtain ⟨flb, fla, hvb, hva, hm, hbB, hbA, hsB, hsB', hsA, hsA', ⟨ιB, hιB, hιBr⟩, ιA, hιA, hιAr⟩ := hmt
  obtain ⟨fl, hv, hm₂, hb, hs, hs', ι, hι, hιr⟩ := hr
  obtain ⟨ιj, hιj, hιjr⟩ := exists_joinIso ht ιA hιA hιAr (hsA'.trans hsA.symm) ι hι hιr (hs'.trans hs.symm)
  refine ⟨flb, fun y => fla y.1 ++ fl y.2, hvb, fun y => List.rel_append (hva y.1) (hv y.2),
    fun c yb m ya => ?_, hbB, fun y => ?_, hsB, hsB', ?_, ?_, ⟨ιB, hιB, hιBr⟩, ιj, hιj, hιjr⟩
  · obtain ⟨c₁, c₂⟩ := c
    obtain ⟨y₁, y₂⟩ := ya
    refine (mfillMat_childM (Cert.tensorOf M Dt h hP hE lay) mt rest c₁ c₂ yb m y₁ y₂).trans ?_
    rw [hm c₁ yb m y₁, hm₂ c₂ y₂]
    have hl : (fla y₁).length = (st.wordA K).length := (hva y₁).length_eq.symm
    show _ = st.val K (((Cert.numOf M Dt h hP hE lay).po (some (Cert.mkOf M Dt h hP hE hok))).idx c₁)
        (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx m)
        (flb yb ++ (fla y₁ ++ fl y₂).take (st.wordA K).length) *
      V (slotCols M Dt h hP hE S c₂) ((fla y₁ ++ fl y₂).drop (st.wordA K).length)
    rw [List.take_left' hl, List.drop_left' hl]
  · obtain ⟨y₁, y₂⟩ := y
    refine (enc_a_child_m mt rest y₁ y₂).trans ?_
    rw [hbA y₁, hb y₂, hs]
    show _ = wordNum R.dim (st.wordA K ++ w) (fla y₁ ++ fl y₂)
    rw [wordNum_append (hva y₁)]
    ring
  · show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D)
      (.tensor (mt.bwA (wordRem s lay)) (rest.bw (wordRem s lay)))) = _
    rw [Spaces.Words.real_tensor, Cert.osz_tensor' ht, hsA, hs, wordSize_append]
  · rw [osz_lword_append ht, hsA', hs', wordSize_append]

/-- A marked tree of pieces reading a strand tree reads every strand tree with the same words before and after the mark
and the same tensor on their assignments. -/
theorem MTreeReads.congr {K : StrandKit} {st st' : StrandTree}
    {mt : MTree (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) (some (Cert.mkOf M Dt h hP hE hok))}
    (hr : MTreeReads M Dt h hP hE R hok ow K st mt) (hwB : st.wordB K = st'.wordB K)
    (hwA : st.wordA K = st'.wordA K)
    (hv : ∀ p m lb la, p < lay.P → Valid R.dim (st.wordB K) lb → Valid R.dim (st.wordA K) la →
      st.val K p m (lb ++ la) = st'.val K p m (lb ++ la)) :
    MTreeReads M Dt h hP hE R hok ow K st' mt := by
  unfold MTreeReads at hr ⊢
  rw [← hwB, ← hwA]
  obtain ⟨flb, fla, hvb, hva, hm, rest⟩ := hr
  exact ⟨flb, fla, hvb, hva, fun p yb m ya => (hm p yb m ya).trans
    (hv _ _ _ _ (Cert.Num.idx_lt _ p) (hvb yb) (hva ya)), rest⟩

include ht in
/-- **A node of a piece with a marked fill reads a marked strand tree** when its fill reads the two words and the flat
tensor of the piece contracts the value of the fill to the tensor of the strand tree. -/
theorem mtreeReads_of_node {K : StrandKit} {st : StrandTree} (π : Fin lay.pieces.length)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (hS : (Cert.alphaOf M Dt h hP hE lay).sig π = S)
    (hl : (Cert.alphaOf M Dt h hP hE lay).parent π = some (Cert.mkOf M Dt h hP hE hok))
    {f : MFill (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) S} {wB wA : Word}
    {V : List ℕ → ℕ → List ℕ → List ℕ → ℂ} (hf : MFillReads M Dt h hP hE R hok ow f wB wA V)
    (hwB : st.wordB K = wB) (hwA : st.wordA K = wA)
    (hv : ∀ (p : (Cert.alphaOf M Dt h hP hE lay).PO (some (Cert.mkOf M Dt h hP hE hok)))
      (m : (Cert.alphaOf M Dt h hP hE lay).P (Cert.mkOf M Dt h hP hE hok)) lb la,
      Valid R.dim wB lb → Valid R.dim wA la →
      ∑ c : (Cert.alphaOf M Dt h hP hE lay).SigCol S,
        (evenAug s lay).mat A (Cert.pslot (lay.pieces.get π)) (((Cert.numOf M Dt h hP hE lay).sig S).idx c)
          (((Cert.numOf M Dt h hP hE lay).po (some (Cert.mkOf M Dt h hP hE hok))).idx p) *
          V (slotCols M Dt h hP hE S c) (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx m) lb la =
        st.val K (((Cert.numOf M Dt h hP hE lay).po (some (Cert.mkOf M Dt h hP hE hok))).idx p)
          (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx m) (lb ++ la)) :
    ∃ mt, MTreeReads M Dt h hP hE R hok ow K st mt := by
  subst hwB hwA
  obtain ⟨mt, eb, ea, hst, hbwB, hbwA, hebB, hebA⟩ := exists_mnode M Dt h hP hE π hS hl f
  obtain ⟨flb, fla, hvb, hva, hm, hbB, hbA, hsB, hsB', hsA, hsA', ⟨ιB, hιB, hιBr⟩, ιA, hιA, hιAr⟩ := hf
  obtain ⟨ιB', hιB', hιB'r⟩ := bc_gen_cast_src (M := M) (Dt := Dt) hbwB.symm ιB hιB
  obtain ⟨ιA', hιA', hιA'r⟩ := bc_gen_cast_src (M := M) (Dt := Dt) hbwA.symm ιA hιA
  refine ⟨mt, fun y => flb (eb y), fun y => fla (ea y), fun y => hvb (eb y), fun y => hva (ea y),
    fun p yb m ya => ?_, fun y => ?_, fun y => ?_, ?_, hsB', ?_, hsA', ⟨ιB', hιB', ?_⟩, ιA', hιA', ?_⟩
  · rw [hst]
    simp_rw [hm]
    exact hv p m _ _ (hvb _) (hva _)
  · rw [hebB, hbB]
  · rw [hebA, hbA]
  · rw [hbwB]; exact hsB
  · rw [hbwA]; exact hsA
  · rw [hιB'r, hιBr, hbwB]
  · rw [hιA'r, hιAr, hbwA]

/-! ### The marked pieces -/

variable {Q : Cert.PRoles} (hpc : Cert.PcLaws s lay R Q A)

include ht hpc in
/-- **A mark alone** is the binary COPY piece with the mark in its first slot and the nullary COPY in its second. -/
theorem mtreeReads_mark {K : StrandKit} : ∃ mt, MTreeReads M Dt h hP hE R hok ow K .mark mt := by
  obtain ⟨pt₀, h₀⟩ : ∃ pt, TreeReads M Dt h hP hE R ow (Cert.mkOf M Dt h hP hE hok) K (.copy .nil) pt :=
    treeReads_copy0 ht Q hpc false
  obtain ⟨tg, htQ, ht0, ht2⟩ := hpc.coverCopy false 0 (by simp)
  obtain ⟨π, hπ⟩ := exists_piece hpc htQ
  have h0 : (Q.tag π.val).1 = 0 := by rw [hπ]; exact ht0
  obtain ⟨hpar, hsig⟩ := copy2_shape M Dt h hP hE hok hpc false π h0 (by rw [hπ]; exact ht2)
  refine mtreeReads_of_node ht π hsig hpar (mfillReads_mark ht (fillReads_child ht h₀ (fillReads_nil ht))) rfl rfl
    fun p m lb la _ _ => ?_
  simp only [sum_sigCol_cons, sum_sigCol_nil, copy2_entry Q hpc false π h0 p, slotCols, List.headD_cons, List.tail_cons,
    mul_one]
  rw [sum_sum_ite_idx _ (poIdx_ltN p)]
  simp only [num_idx_symm]
  exact mul_one _

include ht hpc in
/-- **A COPY vertex whose first child carries the mark** is the binary COPY piece with the marked child in its first
slot and the COPY vertex of the other children in its second. -/
theorem mtreeReads_copyM {K : StrandKit} {t : StrandTree} {cs : StrandForest}
    {mt₁ : MTree (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) (some (Cert.mkOf M Dt h hP hE hok))}
    {pt₂ : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some (Cert.mkOf M Dt h hP hE hok))}
    (h₁ : MTreeReads M Dt h hP hE R hok ow K t mt₁)
    (h₂ : TreeReads M Dt h hP hE R ow (Cert.mkOf M Dt h hP hE hok) K (.copy cs) pt₂)
    (ht1 : t.marks ≠ 0) (hcs : cs.marks = 0) : ∃ mt, MTreeReads M Dt h hP hE R hok ow K (.copy (.cons t cs)) mt := by
  obtain ⟨tg, htQ, ht0, ht2⟩ := hpc.coverCopy false 0 (by simp)
  obtain ⟨π, hπ⟩ := exists_piece hpc htQ
  have h0 : (Q.tag π.val).1 = 0 := by rw [hπ]; exact ht0
  obtain ⟨hpar, hsig⟩ := copy2_shape M Dt h hP hE hok hpc false π h0 (by rw [hπ]; exact ht2)
  refine mtreeReads_of_node ht π hsig hpar (mfillReads_childM ht h₁ (fillReads_child ht h₂ (fillReads_nil ht)))
    (forest_wordB_marked K ht1)
    ((forest_wordA_marked K ht1).trans (congrArg (t.wordA K ++ ·) (List.append_nil (cs.word K)).symm))
    fun p m lb la hlb hla => ?_
  have hlen_t : (t.word K).length = lb.length + (t.wordA K).length := by
    rw [StrandTree.word_eq_append K t, List.length_append, hlb.length_eq]
  have hla_len : la.length = (t.wordA K).length + ((StrandTree.copy cs).word K).length := by
    have := hla.length_eq
    simp only [List.length_append, List.length_nil, add_zero] at this
    omega
  have htk : (la.drop (t.wordA K).length).take ((StrandTree.copy cs).word K).length =
      la.drop (t.wordA K).length :=
    List.take_of_length_le (by rw [List.length_drop]; omega)
  simp only [sum_sigCol_cons, sum_sigCol_nil, copy2_entry Q hpc false π h0 p, slotCols, List.headD_cons, List.tail_cons,
    mul_one, htk]
  rw [sum_sum_ite_idx _ (poIdx_ltN p), num_idx_symm]
  show _ = t.val K _ _ ((lb ++ la).take (t.word K).length) * cs.val K _ _ ((lb ++ la).drop (t.word K).length)
  rw [hlen_t, List.take_length_add_append, List.drop_length_add_append,
    StrandForest.val_mark_free K cs hcs _ (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx m)]
  rfl

include ht hpc in
/-- **A COPY vertex whose first child has no mark** is the binary COPY piece with that child in its first slot and the
marked COPY vertex of the other children in its second. -/
theorem mtreeReads_copyU {K : StrandKit} {t : StrandTree} {cs : StrandForest}
    {pt₁ : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some (Cert.mkOf M Dt h hP hE hok))}
    {mt₂ : MTree (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) (some (Cert.mkOf M Dt h hP hE hok))}
    (h₁ : TreeReads M Dt h hP hE R ow (Cert.mkOf M Dt h hP hE hok) K t pt₁)
    (h₂ : MTreeReads M Dt h hP hE R hok ow K (.copy cs) mt₂)
    (ht0 : t.marks = 0) : ∃ mt, MTreeReads M Dt h hP hE R hok ow K (.copy (.cons t cs)) mt := by
  obtain ⟨tg, htQ, htg0, htg2⟩ := hpc.coverCopy false 0 (by simp)
  obtain ⟨π, hπ⟩ := exists_piece hpc htQ
  have h0 : (Q.tag π.val).1 = 0 := by rw [hπ]; exact htg0
  obtain ⟨hpar, hsig⟩ := copy2_shape M Dt h hP hE hok hpc false π h0 (by rw [hπ]; exact htg2)
  refine mtreeReads_of_node ht π hsig hpar (mfillReads_childU ht h₁ (mfillReads_childM ht h₂ (fillReads_nil ht)))
    (forest_wordB_free K ht0) ((forest_wordA_free K ht0).trans (List.append_nil _).symm)
    fun p m lb la hlb hla => ?_
  have hnt : (t.word K).length ≤ lb.length := by
    have := hlb.length_eq
    simp only [List.length_append] at this
    omega
  have hla' : la.take ((StrandTree.copy cs).wordA K).length = la := List.take_of_length_le (by
    have := hla.length_eq
    simp only [List.length_append, List.length_nil, add_zero] at this
    omega)
  simp only [sum_sigCol_cons, sum_sigCol_nil, copy2_entry Q hpc false π h0 p, slotCols, List.headD_cons, List.tail_cons,
    mul_one, hla']
  rw [sum_sum_ite_idx _ (poIdx_ltN p), num_idx_symm]
  show _ = t.val K _ _ ((lb ++ la).take (t.word K).length) * cs.val K _ _ ((lb ++ la).drop (t.word K).length)
  rw [List.take_append_of_le_length hnt, List.drop_append_of_le_length hnt,
    StrandTree.val_mark_free K t ht0 _ (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx m)]
  rfl

variable (hrem : ∀ a : Letter, a.1 < R.letters.length → ∀ o : (evenAug s lay).Rem, o.val = Q.rem a →
  ow a = wordRem s lay o)
  {pass : Blocks ℂ} {dec : ℕ → ℕ → List ℕ → ℂ} (hstrip : StripLaw s lay A R Q false pass)

include ht hpc hrem hstrip in
/-- **A strip through one table letter around a marked child** is the strip piece of the letter with the marked child
in its middle slot. -/
theorem mtreeReads_strip1 {x₀ : ℕ} (b : Bool) (hx : x₀ < R.letters.length) {c : StrandTree} (hc0 : c.marks ≠ 0)
    {mt : MTree (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) (some (Cert.mkOf M Dt h hP hE hok))}
    (hc : MTreeReads M Dt h hP hE R hok ow (pieceKit lay R pass dec) c mt) :
    ∃ mt', MTreeReads M Dt h hP hE R hok ow (pieceKit lay R pass dec) (.strip [(x₀, b)] c) mt' := by
  obtain ⟨π, hπ⟩ := exists_piece hpc (hpc.coverStrip false x₀ hx b)
  have h2 : (Q.tag π.val).1 = 2 := by rw [hπ]
  obtain ⟨hpar, o₁, o₂, ho₁, ho₂, hsig⟩ := strip_shape M Dt h hP hE hok hpc false π h2 (by rw [hπ])
  simp only [hπ] at ho₁ ho₂
  have hr₁ : ow (x₀, !b) = wordRem s lay o₁ := hrem _ hx o₁ ho₁
  have hr₂ : ow (x₀, b) = wordRem s lay o₂ := hrem _ hx o₂ ho₂
  have hd₁ : s.dim o₁.val = R.dim x₀ := by rw [ho₁]; exact (hpc.rem x₀ hx (!b)).2
  have hd₂ : s.dim o₂.val = R.dim x₀ := by rw [ho₂]; exact (hpc.rem x₀ hx b).2
  refine mtreeReads_of_node ht π hsig hpar (mfillReads_old ht hok o₁ (x₀, !b) hr₁ hd₁
    (mfillReads_childM ht hc (fillReads_old ht hok o₂ (x₀, b) hr₂ hd₂ (fillReads_nil ht))))
    (strip_wordB_marked _ hc0) (strip_wordA_marked _ hc0) fun p m lb la hlb hla => ?_
  obtain ⟨a', lb', rfl, ha', hlb'⟩ := valid_cons_split hlb
  obtain ⟨la', la₂, rfl, hla', hla₂⟩ := valid_append_split hla
  obtain ⟨a, rfl, ha⟩ := valid_single hla₂
  have hvl : (lb' ++ la').length = (c.word (pieceKit lay R pass dec)).length := by
    rw [StrandTree.word_eq_append _ c, List.length_append, List.length_append, hlb'.length_eq, hla'.length_eq]
  have hv1 : (la' ++ [a]).take (c.wordA (pieceKit lay R pass dec)).length = la' :=
    List.take_left' hla'.length_eq.symm
  have hv2 : (la' ++ [a]).drop (c.wordA (pieceKit lay R pass dec)).length = [a] :=
    List.drop_left' hla'.length_eq.symm
  have hN₁ : a' < ((Cert.numOf M Dt h hP hE lay).slot (.inr o₁)).n := by
    rw [slotN_rem hok, hd₁]; exact ha'
  have hN₃ : a < ((Cert.numOf M Dt h hP hE lay).slot (.inr o₂)).n := by
    rw [slotN_rem hok, hd₂]; exact ha
  rw [show (a' :: lb') ++ (la' ++ [a]) = a' :: ((lb' ++ la') ++ [a]) by simp,
    val_strip_one (pieceKit lay R pass dec) (x₀, b) c (poIdx_lt p) _ a' a (lb' ++ la') hvl]
  simp only [sum_sigCol_cons, sum_sigCol_nil, strip_entry hpc hstrip π hπ hd₁ hd₂ p, slotCols, List.headD_cons,
    List.tail_cons, hv1, hv2, mul_one]
  rw [sum_single_idx _ hN₁]
  · simp only [num_idx_symm, ↓reduceIte, one_mul]
    refine Fintype.sum_equiv (Equiv.refl _) _ _ fun c₂ => ?_
    rw [sum_single_idx _ hN₃]
    · simp only [num_idx_symm, ↓reduceIte, mul_one]
      rfl
    · intro x hx
      simp [hx]
  · intro x hx
    simp [hx]

include ht hpc hrem hstrip in
/-- **A strip through a word of table letters around a marked child** is the chain of the strip pieces of its letters
around the marked child. -/
theorem mtreeReads_strip : ∀ (W : Word) (c : StrandTree), c.marks ≠ 0 → (∀ x ∈ W, x.1 < R.letters.length) →
    ∀ {mt : MTree (Cert.alphaOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) (some (Cert.mkOf M Dt h hP hE hok))},
    MTreeReads M Dt h hP hE R hok ow (pieceKit lay R pass dec) c mt →
    ∃ mt', MTreeReads M Dt h hP hE R hok ow (pieceKit lay R pass dec) (.strip W c) mt'
  | [], c, hc0, _, mt, hc => ⟨mt, hc.congr (strip_wordB_marked (W := []) _ hc0).symm
      ((List.append_nil _).symm.trans (strip_wordA_marked (W := []) _ hc0).symm) fun p m lb la hp hlb hla =>
        (val_strip_nil (pieceKit lay R pass dec) c hp m (lb ++ la) (by
          rw [StrandTree.word_eq_append _ c, List.length_append, List.length_append, hlb.length_eq,
            hla.length_eq])).symm⟩
  | (x₀, b) :: W, c, hc0, hW, mt, hc => by
    obtain ⟨mt₁, h₁⟩ := mtreeReads_strip1 ht hpc hrem hstrip b (hW _ List.mem_cons_self) hc0 hc
    have hc1 : (StrandTree.strip [(x₀, b)] c).marks ≠ 0 := hc0
    obtain ⟨mt₂, h₂⟩ := mtreeReads_strip W (.strip [(x₀, b)] c) hc1 (fun y hy => hW y (List.mem_cons_of_mem _ hy)) h₁
    refine ⟨mt₂, h₂.congr ?_ ?_ fun p m lb la hp hlb hla => ?_⟩
    · rw [strip_wordB_marked _ hc1, strip_wordB_marked _ hc0, strip_wordB_marked _ hc0,
        show (x₀, b) :: W = [(x₀, b)] ++ W from rfl, WordNode.dualWord_append, List.append_assoc]
    · rw [strip_wordA_marked _ hc1, strip_wordA_marked _ hc0, strip_wordA_marked _ hc0, List.append_assoc]
      rfl
    · have hlb' : Valid R.dim (WordNode.dualWord W ++ ((x₀, !b) :: c.wordB (pieceKit lay R pass dec))) lb := by
        rw [strip_wordB_marked _ hc1, strip_wordB_marked _ hc0] at hlb
        exact hlb
      have hla' : Valid R.dim ((c.wordA (pieceKit lay R pass dec) ++ [(x₀, b)]) ++ W) la := by
        rw [strip_wordA_marked _ hc1, strip_wordA_marked _ hc0] at hla
        exact hla
      obtain ⟨u, lb₂, rfl, hu, hlb₂⟩ := valid_append_split hlb'
      obtain ⟨a', lb', rfl, -, hlb'⟩ := valid_cons_split hlb₂
      obtain ⟨la₁, z, rfl, hla₁, -⟩ := valid_append_split hla'
      obtain ⟨la', la₂, rfl, hla'', hla₂⟩ := valid_append_split hla₁
      obtain ⟨a, rfl, -⟩ := valid_single hla₂
      have hul : u.length = W.length := by
        have := hu.length_eq
        simp only [WordNode.dualWord, List.length_map, List.length_reverse] at this
        exact this.symm
      have hvl : (lb' ++ la').length = (c.word (pieceKit lay R pass dec)).length := by
        rw [StrandTree.word_eq_append _ c, List.length_append, List.length_append, hlb'.length_eq,
          hla''.length_eq]
      rw [show (u ++ a' :: lb') ++ ((la' ++ [a]) ++ z) = u ++ ((a' :: ((lb' ++ la') ++ [a])) ++ z) by simp]
      exact val_strip_cons (pieceKit lay R pass dec) (x₀, b) W c p m a' a u (lb' ++ la') z hul hvl

variable (hdec : DecLaw s lay A R Q false dec)

include ht hpc hrem hstrip hdec

mutual
/-- **Every good tree of the strand `A_L` with one mark is read by a marked tree of layout pieces.** -/
theorem exists_mtreeReads (hRok : ∀ D ∈ R.decoders, ∀ a ∈ D.2.2.1, a.1 < R.letters.length) :
    ∀ st : StrandTree, st.Good R false → st.marks = 1 →
      ∃ mt, MTreeReads M Dt h hP hE R hok ow (pieceKit lay R pass dec) st mt
  | .copy cs, hg, hm => exists_mforestReads hRok cs hg hm
  | .strip W c, hg, hm => by
    have hc : c.marks = 1 := hm
    obtain ⟨mt, hmt⟩ := exists_mtreeReads hRok c hg.2 hc
    exact mtreeReads_strip ht hpc hrem hstrip W c (by omega) hg.1 hmt
  | .decoder _, _, hm => absurd hm Nat.zero_ne_one
  | .mark, _, _ => mtreeReads_mark ht hpc

/-- The COPY vertex of a good forest with one mark is read by a marked tree of layout pieces. -/
theorem exists_mforestReads (hRok : ∀ D ∈ R.decoders, ∀ a ∈ D.2.2.1, a.1 < R.letters.length) :
    ∀ cs : StrandForest, cs.Good R false → cs.marks = 1 →
      ∃ mt, MTreeReads M Dt h hP hE R hok ow (pieceKit lay R pass dec) (.copy cs) mt
  | .nil, _, hm => absurd hm Nat.zero_ne_one
  | .cons t rest, hg, hm => by
    have hm' : t.marks + rest.marks = 1 := hm
    by_cases ht0 : t.marks = 0
    · obtain ⟨pt₁, h₁⟩ := exists_treeReads ht hpc hrem hstrip hdec hRok t hg.1 ht0
      obtain ⟨mt₂, h₂⟩ := exists_mforestReads hRok rest hg.2 (by omega)
      exact mtreeReads_copyU ht hpc h₁ h₂ ht0
    · obtain ⟨mt₁, h₁⟩ := exists_mtreeReads hRok t hg.1 (by omega)
      obtain ⟨pt₂, h₂⟩ := exists_forestReads ht hpc hrem hstrip hdec hRok rest hg.2 (by omega)
      exact mtreeReads_copyM ht hpc h₁ h₂ ht0 (by omega)
end

end Marked

end SymPlGH.Decision.Even.Open
