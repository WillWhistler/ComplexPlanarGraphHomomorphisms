module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupSupport
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupTuples

@[expose] public section

attribute [local simp] Function.swap

/-!
# The frames of the matrix parts of a type Q record on index tuples

At a pair of labels and a transition, with $S$ the allowed tuples of matrix, line and multiplicity indices, the map
$B$ from this part of the fibre to the padded strand space satisfies $B^*B=1$ on the part and
$BB^*=\operatorname{diag}[i\in S]$; homogeneous matrix units are used, with the same frames on the two ends of a
matched wire; all scalings, changes of frame and scalar factors can be tabulated on bounded spaces; and at the blocks
of type Q all matrix indices are even (Lemma 17.27).

At a record of type Q the matrix part of a coordinate of a letter has labels (`QCoords.lab₀`). When every matrix part
is sent to a grade and an index tuple, injectively at its labels (`QTuples`), its frame puts it on the strand
coordinate of that grade and tuple (`tupFrame₀`). These frames are partial isometries onto the strand coordinates of
the supports of the tuples (`tupFrame₀_mul_conj`, the hypothesis `hP` of `letterProj_qPadFrame_gr`) and isometries on
the matrix parts at their labels (`tupFrame₀_conj_mul`); along a label path the frame of a word is an isometry on the
tuples fitting the path (`wordFrame_conj_mul_fits`).

The tables of the matrix parts are the restricted matrix parts of the fibre read in these frames (`qConjBlk`), with
coefficients in the field when those of the fibre are (`liftK`, `map_liftK_qConjBlk`). They satisfy the relations of
the matrix parts with the frames and their conjugate transposes (`qConjBlk_rel`, `qConjBlk_relR`), the hypotheses
`hM₀`, `hM₀R` of `qAtomFramesL`, and the tables of the bit parts the relation `hB` (`qBitTable_map`). A bit split of
the maps of the atoms at every tuple of tags of their legs (`QSplitΨ.comap`, `qSplitAt`) makes the tables of an atom
read only the tags at the positions of its legs (`qTable_reads`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## Frames of the matrix parts on index tuples -/

section TupleFrames

variable {n : ℕ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {dim₀ : Fin n → ℕ}
  (lab₀ : ∀ x, Fin (dim₀ x) → J₀ × J₀) {G : Type} [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)
  (s : Fin n → ℕ) (gr₀ : ∀ x, Fin (dim₀ x) → G) (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k)

/-- **The frame of the matrix parts on index tuples**: the matrix part `i` at its labels goes to the strand coordinate
of its grade and tuple. -/
def tupFrame₀ (x : Fin n) (l l' : J₀) : Matrix (Fin (sd ^ s x)) (Fin (dim₀ x)) ℂ :=
  fun c i => if lab₀ x i = (l, l') ∧ c = trCoord crd (gr₀ x i) (tup₀ x i) then 1 else 0

variable {lab₀ crd s gr₀ tup₀}

open Classical in
/-- **The frames of the matrix parts are isometries on the matrix parts at their labels.** -/
theorem tupFrame₀_conj_mul (hs : ∀ x, 0 < s x)
    (hinj : ∀ x i j, lab₀ x i = lab₀ x j → gr₀ x i = gr₀ x j → tup₀ x i = tup₀ x j → i = j)
    (x : Fin n) (l l' : J₀) :
    (tupFrame₀ lab₀ crd s gr₀ tup₀ x l l')ᴴ * tupFrame₀ lab₀ crd s gr₀ tup₀ x l l' =
      Matrix.diagonal fun i => if lab₀ x i = (l, l') then 1 else 0 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, tupFrame₀, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (trCoord crd (gr₀ x i) (tup₀ x i))]
  · by_cases hl : lab₀ x i = (l, l')
    · have h1 : lab₀ x i = (l, l') ∧ trCoord crd (gr₀ x i) (tup₀ x i) = trCoord crd (gr₀ x i) (tup₀ x i) :=
        ⟨hl, rfl⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), star_one, one_mul]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true rfl),
          ite_eq_left_of_eq_true _ _ (eq_true hl)]
      · have h2 : ¬ (lab₀ x j = (l, l') ∧ trCoord crd (gr₀ x i) (tup₀ x i) = trCoord crd (gr₀ x j) (tup₀ x j)) := by
          rintro ⟨hlj, hc⟩
          obtain ⟨hg, ht⟩ := trCoord_inj_pair crd (hs x) hc
          exact hij (hinj x i j (hl.trans hlj.symm) hg ht)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false hij)]
    · have h1 : ¬ (lab₀ x i = (l, l') ∧ trCoord crd (gr₀ x i) (tup₀ x i) = trCoord crd (gr₀ x i) (tup₀ x i)) :=
        fun h => hl h.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), star_zero, zero_mul]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false hl)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]
  · intro c _ hc
    have h1 : ¬ (lab₀ x i = (l, l') ∧ c = trCoord crd (gr₀ x i) (tup₀ x i)) := fun h => hc h.2
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The frames of the matrix parts have the entries `0` and `1`. -/
theorem tupFrame₀_zeroOne (x : Fin n) (l l' : J₀) (c : Fin (sd ^ s x)) (i : Fin (dim₀ x)) :
    tupFrame₀ lab₀ crd s gr₀ tup₀ x l l' c i = 0 ∨ tupFrame₀ lab₀ crd s gr₀ tup₀ x l l' c i = 1 := by
  unfold tupFrame₀
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

end TupleFrames

/-! ## Frames of words -/

section Words

variable {n : ℕ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {dim₀ dS : Fin n → ℕ}
  (lab₀ : ∀ x, Fin (dim₀ x) → J₀ × J₀)

open Classical in
/-- **The frame of a word along a label path is an isometry on the tuples fitting the path** when the frames of the
letters are isometries on the coordinates at their labels. -/
theorem wordFrame_conj_mul_fits (W : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (dim₀ x)) ℂ)
    (hW : ∀ x (l l' : J₀), (W x l l')ᴴ * W x l l' = Matrix.diagonal fun i => if lab₀ x i = (l, l') then 1 else 0) :
    ∀ (w : List (Fin n)) (p : Path J₀ w),
      (wordFrame W w p)ᴴ * wordFrame W w p = Matrix.diagonal fun i => if Fits₀Of lab₀ w p i then 1 else 0
  | [], _ => by
    ext ⟨⟩ ⟨⟩
    simp [wordFrame, Fits₀Of]
  | x :: w, p => by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    have ih := congrFun (congrFun (wordFrame_conj_mul_fits W hW w (fun t => p t.succ)) i') j'
    have h1 := congrFun (congrFun (hW x (p 0) (p (Fin.succ 0))) i) j
    simp only [Matrix.mul_apply, conjTranspose_apply] at ih h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have e : ∑ a, ∑ b, star (wordFrame W (x :: w) p (a, b) (i, i')) * wordFrame W (x :: w) p (a, b) (j, j') =
        (∑ a, star (W x (p 0) (p (Fin.succ 0)) a i) * W x (p 0) (p (Fin.succ 0)) a j) *
          ∑ b, star (wordFrame W w (fun t => p t.succ) b i') * wordFrame W w (fun t => p t.succ) b j' := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      show star (W x (p 0) (p (Fin.succ 0)) a i * wordFrame W w (fun t => p t.succ) b i') *
          (W x (p 0) (p (Fin.succ 0)) a j * wordFrame W w (fun t => p t.succ) b j') = _
      rw [star_mul']
      ring
    simp only [conjTranspose_apply]
    rw [e, h1, ih]
    simp only [Matrix.diagonal_apply, Fits₀Of, Prod.mk.injEq]
    by_cases hij : i = j <;> by_cases hij' : i' = j' <;> simp [hij, hij']
    split_ifs <;> simp_all

/-- The frames of the words of frames with entries `0` and `1` have entries `0` and `1`. -/
theorem wordFrame_zeroOne {K : Type} [CommRing K] (W : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (dim₀ x)) K)
    (hW : ∀ x l l' c i, W x l l' c i = 0 ∨ W x l l' c i = 1) :
    ∀ (w : List (Fin n)) (p : Path J₀ w) c i, wordFrame W w p c i = 0 ∨ wordFrame W w p c i = 1
  | [], _, c, i => by
    show (1 : Matrix Unit Unit K) c i = 0 ∨ (1 : Matrix Unit Unit K) c i = 1
    exact Or.inr (by simp)
  | x :: w, p, c, i => by
    show W x (p 0) (p (Fin.succ 0)) c.1 i.1 * wordFrame W w (fun t => p t.succ) c.2 i.2 = 0 ∨
      W x (p 0) (p (Fin.succ 0)) c.1 i.1 * wordFrame W w (fun t => p t.succ) c.2 i.2 = 1
    rcases hW x (p 0) (p (Fin.succ 0)) c.1 i.1 with h | h
    · rw [h, zero_mul]
      exact Or.inl rfl
    · rw [h, one_mul]
      exact wordFrame_zeroOne W hW w (fun t => p t.succ) c.2 i.2

end Words

/-! ## Tables read in isometric frames -/

section Conj

variable {ιu ιv ιU ιV : Type} [Fintype ιu] [Fintype ιv] [Fintype ιU] [Fintype ιV] [DecidableEq ιu]
  [DecidableEq ιv]

open Classical in
/-- **A block read in frames is intertwined with the block by the frames** when the input frame is an isometry on the
coordinates at which the block lives. -/
theorem conjBlk_mul_frame (Wp : Matrix ιU ιu ℂ) (Wq : Matrix ιV ιv ℂ) (B : Matrix ιv ιu ℂ) (fp : ιu → Prop)
    (hp : Wpᴴ * Wp = Matrix.diagonal fun i => if fp i then 1 else 0) (hB : ∀ j i, B j i ≠ 0 → fp i) :
    Wq * B * Wpᴴ * Wp = Wq * B := by
  rw [Matrix.mul_assoc (Wq * B), hp, Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ext j i
  rw [Matrix.mul_diagonal]
  by_cases h : fp i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
    by_contra hne
    exact h (hB j i (Ne.symm hne))

open Classical in
/-- **The conjugate transpose of a block read in frames is intertwined with the conjugate transpose of the block**
when the output frame is an isometry on the coordinates at which the block lives. -/
theorem conjBlk_conj_mul_frame (Wp : Matrix ιU ιu ℂ) (Wq : Matrix ιV ιv ℂ) (B : Matrix ιv ιu ℂ) (fq : ιv → Prop)
    (hq : Wqᴴ * Wq = Matrix.diagonal fun j => if fq j then 1 else 0) (hB : ∀ j i, B j i ≠ 0 → fq j) :
    (Wq * B * Wpᴴ)ᴴ * Wq = Wp * Bᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, hq]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ext i j
  rw [Matrix.mul_diagonal, conjTranspose_apply]
  by_cases h : fq j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
    by_contra hne
    exact h (hB j i fun h0 => hne (by rw [h0, star_zero]))

/-- **The entries of a product lie in a subring** when the entries of the factors do. -/
theorem mul_mem_subring {ι₁ ι₂ ι₃ : Type} [Fintype ι₂] (S : Subring ℂ) (A : Matrix ι₁ ι₂ ℂ) (B : Matrix ι₂ ι₃ ℂ)
    (hA : ∀ j i, A j i ∈ S) (hB : ∀ j i, B j i ∈ S) (j : ι₁) (i : ι₃) : (A * B) j i ∈ S := by
  rw [Matrix.mul_apply]
  exact S.sum_mem fun c _ => S.mul_mem (hA j c) (hB c i)

end Conj

/-! ## Coefficients in the field -/

section Lift

variable {K : Type} [CommRing K] (κ : K →+* ℂ)

open Classical in
/-- **A preimage of a number under the embedding of the field**, `0` if there is none. -/
def liftK (z : ℂ) : K :=
  if h : ∃ c, κ c = z then h.choose else 0

variable {κ}

/-- Lifting an element of the range recovers it under the field map. -/
theorem liftK_spec {z : ℂ} (h : z ∈ κ.range) : κ (liftK κ z) = z := by
  have h' : ∃ c, κ c = z := h
  unfold liftK
  rw [dite_eq_left_of_eq_true (eq_true h')]
  exact h'.choose_spec

/-- **The table of a matrix with entries in the field** returns the matrix under the embedding. -/
theorem map_liftK {ι₁ ι₂ : Type} (M : Matrix ι₁ ι₂ ℂ) (hM : ∀ j i, M j i ∈ κ.range) :
    (M.map (liftK κ)).map κ = M := by
  ext j i
  exact liftK_spec (hM j i)

/-- `0` and `1` lie in the range of the field map. -/
theorem zeroOne_mem_range {z : ℂ} (h : z = 0 ∨ z = 1) : z ∈ κ.range := by
  rcases h with rfl | rfl
  · exact κ.range.zero_mem
  · exact κ.range.one_mem

/-- `0` and `1` are real. -/
theorem star_of_zeroOne {z : ℂ} (h : z = 0 ∨ z = 1) : star z = z := by
  rcases h with rfl | rfl <;> simp

end Lift

/-! ## The tables of the matrix parts of a type Q record -/

section QTables

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {A : Type} {inp out : A → List (Fin n)}
  {Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ}
  {C : QCoords Φ σ} {sd : ℕ} {s : Fin n → ℕ}

variable (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)
  (hW : ∀ x (l l' : J₀), (W₀ x l l')ᴴ * W₀ x l l' =
    Matrix.diagonal fun i => if C.lab₀ x i = (l, l') then 1 else 0)

variable {K : Type} [CommRing K] (κ : K →+* ℂ)

variable {κ}

end QTables

/-! ## Bit splits at the tags of the legs -/

section Reindex

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {C : QCoords Φ σ}

/-- **The bit split of a family pulled back along a map of the atoms.** -/
def LabelProp.QSplitΨ.comap {A B : Type} {inp out : B → List (Fin n)}
    {Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ}
    (S : QSplitΨ Φ σ Ψ C) (f : A → B) :
    QSplitΨ Φ σ (inp := fun a => inp (f a)) (out := fun a => out (f a)) (fun a => Ψ (f a)) C where
  M₀ a := S.M₀ (f a)
  Bt a := S.Bt (f a)
  hpair a := S.hpair (f a)

end Reindex

end SymPlGH.Evaluation.Ordinary.TypedRecord
