module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TwoLetter
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderStrands

/-!
# The copy in the graded frames

In counterclockwise order at $Z=XY$ the ports are $Z,X,Y$, and the slots $Z.r$ and $X.r$, $X.c$ and $Y.r$, $Y.c$
and $Z.c$ are paired as in matrix multiplication; on ordinary M corners $XY$ is used times the coefficient read from
$E_{11},E_{11}$ (Lemma 17.27).

The copy program at transitions `(g; g₁, g₂)` puts the row letter `Mr` from the row strand of the
input to the row strand of the first output, the column letter `Mc` from the column strand of the input
to the column strand of the second output, and the cup `U` on the inner strands (`copyKernel`). On a
matrix placed at the transition `h` (`grIdx`) it acts by the matrix-unit map `copyIdx` when `h = g`, the
outputs placed at `g₁` and `g₂`, and by zero otherwise (`copyKernel_mul_grIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

section Strands

variable {G : Type} [_root_.Group G] [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)

/-- The strand of a two-strand coordinate. -/
abbrev strand2 (c : Fin (sd ^ 2)) (t : Fin 2) : Fin sd := finFunctionFinEquiv.symm c t

/-- **The kernel of the copy** at the transitions `(g; g₁, g₂)` on the strands of one input and two
output letters of two strands. -/
def copyKernel (g g₁ g₂ : G) (Mr Mc U : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin (sd ^ 2) × Fin (sd ^ 2)) (Fin (sd ^ 2)) ℂ :=
  fun Y X => if g = g₂ * g₁ then
    gradedL crd (moveL g₁ g Mr) (strand2 Y.1 0) (strand2 X 0) * gradedL crd (moveL g₂ g Mc) (strand2 Y.2 1) (strand2 X 1) *
      gradedL crd (moveL g₂ g₁ U) (strand2 Y.2 0) (strand2 Y.1 1)
  else 0

/-- **The copy in matrix units**: the row index of the first output from the input row by `Mr`, the
column index of the second output from the input column by `Mc`, and the cup `U` joining the column
of the first output with the row of the second. -/
def copyIdx (g g₁ g₂ : G) (Mr Mc U : Matrix (Fin k) (Fin k) ℂ) :
    Matrix ((Fin 2 → Fin k) × (Fin 2 → Fin k)) (Fin 2 → Fin k) ℂ :=
  fun ι ι₀ => if g = g₂ * g₁ then Mr (ι.1 0) (ι₀ 0) * Mc (ι.2 1) (ι₀ 1) * U (ι.2 0) (ι.1 1) else 0

/-- The entry of a graded move letter at two coordinates is `M i' i` when their grades are `g'` and
    `g`, and `0` otherwise. -/
theorem gradedL_moveL_crd_crd (g' g h' h : G) (M : Matrix (Fin k) (Fin k) ℂ) (i' i : Fin k) :
    gradedL crd (moveL g' g M) (crd (h', i')) (crd (h, i)) = if h' = g' ∧ h = g then M i' i else 0 := by
  rw [gradedL_crd]; unfold moveL; split_ifs <;> rfl

/-- A graded letter vanishes on a strand not real at its output transition. -/
theorem gradedL_moveL_eq_zero_left (g' g : G) (M : Matrix (Fin k) (Fin k) ℂ) (y x : Fin sd)
    (hy : ¬ ∃ j, crd (g', j) = y) : gradedL crd (moveL g' g M) y x = 0 := by
  by_contra hne
  obtain ⟨a', i', a, i, hy', -, hF⟩ := gradedL_ne_zero crd hne
  obtain ⟨rfl, -⟩ := moveL_ne_zero hF
  exact hy ⟨i', hy'.symm⟩

/-- A graded letter vanishes on a strand not real at its input transition. -/
theorem gradedL_moveL_eq_zero_right (g' g : G) (M : Matrix (Fin k) (Fin k) ℂ) (y x : Fin sd)
    (hx : ¬ ∃ j, crd (g, j) = x) : gradedL crd (moveL g' g M) y x = 0 := by
  by_contra hne
  obtain ⟨a', i', a, i, -, hx', hF⟩ := gradedL_ne_zero crd hne
  obtain ⟨-, rfl⟩ := moveL_ne_zero hF
  exact hx ⟨i, hx'.symm⟩

/-- **The copy at transition coordinates** (Section 17): at an input of transition `h` it is the
matrix-unit copy between the transition coordinates of `g₁` and `g₂` when `h = g`, and zero otherwise. -/
theorem copyKernel_trCoord (g g₁ g₂ h : G) (Mr Mc U : Matrix (Fin k) (Fin k) ℂ) (Y : Fin (sd ^ 2) × Fin (sd ^ 2))
    (ι₀ : Fin 2 → Fin k) :
    copyKernel crd g g₁ g₂ Mr Mc U Y (trCoord crd h ι₀) =
      if h = g then ∑ ι : (Fin 2 → Fin k) × (Fin 2 → Fin k),
        (if Y.1 = trCoord crd g₁ ι.1 ∧ Y.2 = trCoord crd g₂ ι.2 then copyIdx g g₁ g₂ Mr Mc U ι ι₀ else 0)
      else 0 := by
  classical
  unfold copyKernel
  simp only [strand2, trCoord_symm]
  by_cases hY : ∃ ι : (Fin 2 → Fin k) × (Fin 2 → Fin k), Y.1 = trCoord crd g₁ ι.1 ∧ Y.2 = trCoord crd g₂ ι.2
  · obtain ⟨⟨ι₁, ι₂⟩, h1, h2⟩ := hY
    obtain ⟨Y₁, Y₂⟩ := Y
    simp only at h1 h2
    subst h1 h2
    simp only [trCoord_symm, gradedL_moveL_crd_crd]
    have hsum : (∑ ι : (Fin 2 → Fin k) × (Fin 2 → Fin k),
        (if trCoord crd g₁ ι₁ = trCoord crd g₁ ι.1 ∧ trCoord crd g₂ ι₂ = trCoord crd g₂ ι.2 then
          copyIdx g g₁ g₂ Mr Mc U ι ι₀ else 0)) = copyIdx g g₁ g₂ Mr Mc U (ι₁, ι₂) ι₀ := by
      rw [Finset.sum_eq_single (ι₁, ι₂)]
      · simp
      · rintro ⟨ι₁', ι₂'⟩ _ hne
        refine ite_eq_right_of_eq_false _ _ (eq_false fun ⟨e1, e2⟩ => hne ?_)
        rw [trCoord_injective crd g₁ e1, trCoord_injective crd g₂ e2]
      · intro h; exact absurd (Finset.mem_univ _) h
    by_cases hh : h = g
    · subst hh
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hsum]
      unfold copyIdx
      split_ifs <;> simp_all
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hh)]
      split_ifs <;> simp_all
  · rw [show (∑ ι : (Fin 2 → Fin k) × (Fin 2 → Fin k),
        (if Y.1 = trCoord crd g₁ ι.1 ∧ Y.2 = trCoord crd g₂ ι.2 then copyIdx g g₁ g₂ Mr Mc U ι ι₀ else 0)) = 0 from
      Finset.sum_eq_zero fun ι _ => ite_eq_right_of_eq_false _ _ (eq_false fun e => hY ⟨ι, e⟩)]
    rw [ite_self]
    split_ifs with hg
    · -- some strand of an output is not a transition coordinate of its transition
      have hs : (¬ ∃ j, crd (g₁, j) = strand2 Y.1 0) ∨ (¬ ∃ j, crd (g₁, j) = strand2 Y.1 1) ∨
          (¬ ∃ j, crd (g₂, j) = strand2 Y.2 0) ∨ (¬ ∃ j, crd (g₂, j) = strand2 Y.2 1) := by
        by_contra hall
        simp only [not_or, not_not] at hall
        obtain ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ := hall
        obtain ⟨ι₁, e1⟩ := exists_trCoord_of_forall crd g₁ Y.1 (fun t => by
          fin_cases t
          · exact ⟨a0, ha0⟩
          · exact ⟨a1, ha1⟩)
        obtain ⟨ι₂, e2⟩ := exists_trCoord_of_forall crd g₂ Y.2 (fun t => by
          fin_cases t
          · exact ⟨b0, hb0⟩
          · exact ⟨b1, hb1⟩)
        exact hY ⟨(ι₁, ι₂), e1.symm, e2.symm⟩
      rcases hs with hs | hs | hs | hs
      · rw [gradedL_moveL_eq_zero_left crd _ _ _ _ _ hs]; simp
      · rw [gradedL_moveL_eq_zero_right crd _ _ _ _ _ hs]; simp
      · rw [gradedL_moveL_eq_zero_left crd _ _ _ _ _ hs]; simp
      · rw [gradedL_moveL_eq_zero_left crd _ _ _ _ _ hs]; simp
    · rfl

/-- **The copy on a matrix placed at a transition** (Section 17): the matrix-unit copy of it, placed at
`g₁` and `g₂`, when the transition is `g`, and zero otherwise. -/
theorem copyKernel_mul_grIdx {I : Type} (g g₁ g₂ h : G) (Mr Mc U : Matrix (Fin k) (Fin k) ℂ)
    (Bm : Matrix (Fin 2 → Fin k) I ℂ) (Y : Fin (sd ^ 2) × Fin (sd ^ 2)) (i : I) :
    ∑ X, copyKernel crd g g₁ g₂ Mr Mc U Y X * grIdx crd h Bm X i =
      if h = g then ∑ ι : (Fin 2 → Fin k) × (Fin 2 → Fin k),
        (if Y.1 = trCoord crd g₁ ι.1 ∧ Y.2 = trCoord crd g₂ ι.2 then
          (copyIdx g g₁ g₂ Mr Mc U * Bm) ι i else 0)
      else 0 := by
  classical
  have e : ∑ X, copyKernel crd g g₁ g₂ Mr Mc U Y X * grIdx crd h Bm X i =
      ∑ ι₀, copyKernel crd g g₁ g₂ Mr Mc U Y (trCoord crd h ι₀) * Bm ι₀ i := by
    simp only [grIdx, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι₀ _ => ?_
    rw [Finset.sum_eq_single (trCoord crd h ι₀)]
    · simp
    · intro c _ hc; simp [hc]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [e]
  simp only [copyKernel_trCoord crd]
  by_cases hh : h = g
  · simp only [hh, ite_true, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι _ => ?_
    by_cases hc : Y.1 = trCoord crd g₁ ι.1 ∧ Y.2 = trCoord crd g₂ ι.2
    · simp [hc]
    · simp [hc]
  · simp [hh]

/-- The copy kernel on letters whose numbers of strands are two. -/
def copyKernelG {m₀ m₁ m₂ : ℕ} (h₀ : m₀ = 2) (h₁ : m₁ = 2) (h₂ : m₂ = 2) (g g₁ g₂ : G)
    (Mr Mc U : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin (sd ^ m₁) × Fin (sd ^ m₂)) (Fin (sd ^ m₀)) ℂ := by
  subst h₀ h₁ h₂; exact copyKernel crd g g₁ g₂ Mr Mc U

/-- The matrix-unit copy on letters whose numbers of strands are two. -/
def copyIdxG {m₀ m₁ m₂ : ℕ} (h₀ : m₀ = 2) (h₁ : m₁ = 2) (h₂ : m₂ = 2) (g g₁ g₂ : G)
    (Mr Mc U : Matrix (Fin k) (Fin k) ℂ) : Matrix ((Fin m₁ → Fin k) × (Fin m₂ → Fin k)) (Fin m₀ → Fin k) ℂ := by
  subst h₀ h₁ h₂; exact copyIdx g g₁ g₂ Mr Mc U

/-- The copy kernel against the graded frame indices. -/
theorem copyKernelG_mul_grIdx {m₀ m₁ m₂ : ℕ} (h₀ : m₀ = 2) (h₁ : m₁ = 2) (h₂ : m₂ = 2) {I : Type}
    (g g₁ g₂ h : G) (Mr Mc U : Matrix (Fin k) (Fin k) ℂ)
    (Bm : Matrix (Fin m₀ → Fin k) I ℂ) (Y : Fin (sd ^ m₁) × Fin (sd ^ m₂)) (i : I) :
    ∑ X, copyKernelG crd h₀ h₁ h₂ g g₁ g₂ Mr Mc U Y X * grIdx crd h Bm X i =
      if h = g then ∑ ι : (Fin m₁ → Fin k) × (Fin m₂ → Fin k),
        (if Y.1 = trCoord crd g₁ ι.1 ∧ Y.2 = trCoord crd g₂ ι.2 then
          (copyIdxG h₀ h₁ h₂ g g₁ g₂ Mr Mc U * Bm) ι i else 0)
      else 0 := by
  subst h₀ h₁ h₂
  exact copyKernel_mul_grIdx crd g g₁ g₂ h Mr Mc U Bm Y i

variable [NeZero sd] {K : Type} [CommRing K] (par : Fin sd → ZMod 2) (κ : K →+* ℂ)

/-- **The kernel of the copy program on two-strand letters** is the copy kernel. -/
theorem kern_copy_eq {m₀ m₁ m₂ : ℕ} (h₀ : m₀ = 2) (h₁ : m₁ = 2) (h₂ : m₂ = 2) (g g₁ g₂ : G)
    (Mr Mc U : Matrix (Fin k) (Fin k) K) (Y₁ : Fin (sd ^ m₁)) (Y₂ : Fin (sd ^ m₂)) (X : Fin (sd ^ m₀)) :
    κ (kern par (if g = g₂ * g₁ then [.mat 0 (gradedL crd (moveL g₁ g Mr)), .mat 1 (gradedL crd (moveL g₂ g Mc)),
        .cup 1 (gradedL crd (moveL g₂ g₁ U))] else [.mat 0 0, .mat 1 0, .cup 1 0])
      (List.ofFn (finFunctionFinEquiv.symm Y₁) ++ List.ofFn (finFunctionFinEquiv.symm Y₂))
      (List.ofFn (finFunctionFinEquiv.symm X))) =
      copyKernelG crd h₀ h₁ h₂ g g₁ g₂ (Mr.map κ) (Mc.map κ) (U.map κ) (Y₁, Y₂) X := by
  subst h₀ h₁ h₂
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, copyKernelG, copyKernel, strand2]
  split_ifs with hg
  · rw [kern_copy_apply, map_mul, map_mul, gradedL_moveL_map, gradedL_moveL_map, gradedL_moveL_map]
    simp
  · rw [kern_copy_apply]; simp

end Strands

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- The block of an atom on words equal to `[x]` and `[y₁, y₂]`, read on those words. -/
def twoWordBlock (x y₁ y₂ : Fin n) : ∀ {wi wo : List (Fin n)}, wi = [x] → wo = [y₁, y₂] →
    (∀ b c, Matrix (Φ.Idx (ofList σ wo) b c) (Φ.Idx (ofList σ wi) b c) ℂ) →
      ∀ b c, Matrix (Φ.Idx (ofList σ [y₁, y₂]) b c) (Φ.Idx (ofList σ [x]) b c) ℂ
  | _, _, rfl, rfl, Ψk => Ψk

/-- **The block of a copy-shaped atom on the letters**: from the fibre of the input letter to the
relative tensor product of the output letters at the middle label `b` (`J*` on the output, `oneIso`
on the input and on the second output letter). -/
def copyLetterBlock (x y₁ y₂ : Fin n) {wi wo : List (Fin n)} (hwi : wi = [x]) (hwo : wo = [y₁, y₂])
    (Ψk : ∀ b c, Matrix (Φ.Idx (ofList σ wo) b c) (Φ.Idx (ofList σ wi) b c) ℂ) (a c b : J₀) :
    Matrix (Φ.Idx (.letter (σ y₁)) a b × Φ.Idx (.letter (σ y₂)) b c) (Φ.Idx (.letter (σ x)) a c) ℂ :=
  fun ij k => ∑ j', star (oneIso Φ σ y₂ b c j' ij.2) *
    ((Φ.J (.letter (σ y₁)) (ofList σ [y₂]) a c)ᴴ * twoWordBlock Φ σ x y₁ y₂ hwi hwo Ψk a c *
      oneIso Φ σ x a c) ⟨b, ij.1, j'⟩ k

variable {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ)

/-- **A graded frame on the Kronecker columns of other labels vanishes.** -/
theorem grFrame_mul_letterCol_labels (x : Fin n) (l l' a b : J₀) :
    grFrame Φ σ crd s gr B x l l' * letterCol Φ σ x a b =
      if l = a ∧ l' = b then grFrame Φ σ crd s gr B x a b * letterCol Φ σ x a b else 0 := by
  classical
  by_cases h : l = a ∧ l' = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    ext j i
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : grFrame Φ σ crd s gr B x l l' j t = 0
    · rw [h1, zero_mul]
    · by_cases h2 : letterCol Φ σ x a b t i = 0
      · rw [h2, mul_zero]
      · exfalso
        have e1 := grFrame_labels Φ σ crd s gr B h1
        have e2 := letterCol_ne_zero Φ σ h2
        have := e1.symm.trans e2
        exact h ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

/-- **The pair frame of a copy-shaped atom applied to its block** is the pair of letter frames applied
to the block on the letters at the middle label of the path. -/
theorem pairFrame_mul_apply (x y₁ y₂ : Fin n) {wi wo : List (Fin n)} (hwi : wi = [x]) (hwo : wo = [y₁, y₂])
    (Ψk : ∀ b c, Matrix (Φ.Idx (ofList σ wo) b c) (Φ.Idx (ofList σ wi) b c) ℂ) (q : Path J₀ [y₁, y₂])
    (a c : J₀) (hq0 : q 0 = a) (hq2 : q (Fin.last 2) = c)
    (Y : Fin (strandDim (d := sd) s y₁) × (Fin (strandDim (d := sd) s y₂) × Unit)) (kk : Φ.Idx (.letter (σ x)) a c) :
    (pairFrame Φ σ (grFrame Φ σ crd s gr B) y₁ y₂ q a c *
      ((Φ.J (.letter (σ y₁)) (ofList σ [y₂]) a c)ᴴ * twoWordBlock Φ σ x y₁ y₂ hwi hwo Ψk a c * oneIso Φ σ x a c)) Y kk =
      ∑ i, ∑ jj, grFrameIdx Φ σ crd s gr B y₁ a (q 1) Y.1 i * grFrameIdx Φ σ crd s gr B y₂ (q 1) c Y.2.1 jj *
        copyLetterBlock Φ σ x y₁ y₂ hwi hwo Ψk a c (q 1) (i, jj) kk := by
  classical
  set P := (Φ.J (.letter (σ y₁)) (ofList σ [y₂]) a c)ᴴ * twoWordBlock Φ σ x y₁ y₂ hwi hwo Ψk a c * oneIso Φ σ x a c
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single (q 1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pairFrame, Matrix.of_apply, copyLetterBlock, Finset.mul_sum]
    rw [hq0, hq2]
    simp only [← Matrix.mul_assoc, grFrame_mul_letterCol]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jj _ => ?_
    simp only [Matrix.mul_apply (M := grFrameIdx Φ σ crd s gr B y₂ (q 1) c) (N := (oneIso Φ σ y₂ (q 1) c)ᴴ),
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun ij _ => ?_
    simp only [pairFrame, Matrix.of_apply]
    rw [hq0, grFrame_mul_letterCol_labels, ite_eq_right_of_eq_false _ _ (eq_false fun h => hb h.2.symm)]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A sum of two placed letter frames against a block cut to the grades `g₁, g₂` is the sum over the
transition coordinates of `g₁, g₂` of the matrix-unit sum. -/
theorem sum_grIdx_pair (y₁ y₂ : Fin n) (a b c : J₀) (g₁ g₂ : G)
    (Δ : Matrix (Φ.Idx (.letter (σ y₁)) a b × Φ.Idx (.letter (σ y₂)) b c) (Fin 1) ℂ)
    (hΔ : ∀ i jj, Δ (i, jj) 0 ≠ 0 → gr y₁ a b i = g₁ ∧ gr y₂ b c jj = g₂)
    (Y₁ : Fin (strandDim (d := sd) s y₁)) (Y₂ : Fin (strandDim (d := sd) s y₂)) :
    ∑ i, ∑ jj, grFrameIdx Φ σ crd s gr B y₁ a b Y₁ i * grFrameIdx Φ σ crd s gr B y₂ b c Y₂ jj * Δ (i, jj) 0 =
      ∑ ι : (Fin (s y₁) → Fin k) × (Fin (s y₂) → Fin k),
        if Y₁ = trCoord crd g₁ ι.1 ∧ Y₂ = trCoord crd g₂ ι.2 then
          ∑ i, ∑ jj, B y₁ a b ι.1 i * B y₂ b c ι.2 jj * Δ (i, jj) 0 else 0 := by
  classical
  have e : ∀ i jj, grFrameIdx Φ σ crd s gr B y₁ a b Y₁ i * grFrameIdx Φ σ crd s gr B y₂ b c Y₂ jj * Δ (i, jj) 0 =
      grIdx crd (m := s y₁) g₁ (B y₁ a b) Y₁ i * grIdx crd (m := s y₂) g₂ (B y₂ b c) Y₂ jj * Δ (i, jj) 0 := by
    intro i jj
    by_cases h : Δ (i, jj) 0 = 0
    · rw [h, mul_zero, mul_zero]
    · obtain ⟨h1, h2⟩ := hΔ i jj h
      rw [grFrameIdx_eq_grIdx, grFrameIdx_eq_grIdx, h1, h2]
  simp only [e]
  by_cases h1 : ∃ ι₁, trCoord crd g₁ ι₁ = Y₁
  · by_cases h2 : ∃ ι₂, trCoord crd g₂ ι₂ = Y₂
    · obtain ⟨ι₁, rfl⟩ := h1
      obtain ⟨ι₂, rfl⟩ := h2
      rw [Finset.sum_eq_single (ι₁, ι₂)]
      · simp only [and_self, ite_true]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun jj _ => ?_
        simp only [grIdx]
        rw [Finset.sum_eq_single ι₁ (fun ι _ hne => by
            rw [ite_eq_right_of_eq_false _ _ (eq_false fun e => hne (trCoord_injective crd g₁ e).symm)])
          (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single ι₂ (fun ι _ hne => by
            rw [ite_eq_right_of_eq_false _ _ (eq_false fun e => hne (trCoord_injective crd g₂ e).symm)])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      · rintro ⟨ι₁', ι₂'⟩ _ hne
        refine ite_eq_right_of_eq_false _ _ (eq_false fun ⟨e1, e2⟩ => hne ?_)
        rw [trCoord_injective crd g₁ e1, trCoord_injective crd g₂ e2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hz : ∀ jj, grIdx crd (m := s y₂) g₂ (B y₂ b c) Y₂ jj = 0 := by
        intro jj
        refine Finset.sum_eq_zero fun ι _ => ite_eq_right_of_eq_false _ _ (eq_false fun e => h2 ⟨ι, e.symm⟩)
      simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero fun ι _ => ite_eq_right_of_eq_false _ _ (eq_false fun e => h2 ⟨ι.2, e.2.symm⟩)).symm
  · have hz : ∀ i, grIdx crd (m := s y₁) g₁ (B y₁ a b) Y₁ i = 0 := by
      intro i
      refine Finset.sum_eq_zero fun ι _ => ite_eq_right_of_eq_false _ _ (eq_false fun e => h1 ⟨ι, e.symm⟩)
    simp only [hz, zero_mul, Finset.sum_const_zero]
    exact (Finset.sum_eq_zero fun ι _ => ite_eq_right_of_eq_false _ _ (eq_false fun e => h1 ⟨ι.1, e.1.symm⟩)).symm

/-- **The frame relation of a copy-shaped atom in the graded frames** (Lemma 17.27), on any
atom whose input word is `[x]` and output word `[y₁, y₂]`, letters of two strands: the kernel is the
copy at `(g; g₁, g₂)`; the law keeps the end labels; the block on the letters is cut to the grades
`g₁, g₂` of the outputs, and in matrix-unit coordinates, summed over the output paths related by the law,
it is the matrix-unit copy `copyIdxG` on the input coordinates of grade `g`, and zero on the others.
Then the frame relation (E) holds along every input path. -/
theorem copyE_one (x y₁ y₂ : Fin n) (hx : s x = 2) (hy₁ : s y₁ = 2) (hy₂ : s y₂ = 2)
    {wi wo : List (Fin n)} (hwi : wi = [x]) (hwo : wo = [y₁, y₂]) [_root_.Group G] (g g₁ g₂ : G)
    (Mr Mc U : Matrix (Fin k) (Fin k) ℂ) (f : List (Fin sd) → List (Fin sd) → ℂ)
    (hf : ∀ (Y₁ : Fin (strandDim (d := sd) s y₁)) (Y₂ : Fin (strandDim (d := sd) s y₂)) (X : Fin (strandDim (d := sd) s x)),
      f (digits s y₁ Y₁ ++ digits s y₂ Y₂) (digits s x X) = copyKernelG crd hx hy₁ hy₂ g g₁ g₂ Mr Mc U (Y₁, Y₂) X)
    (Ψk : ∀ b c, Matrix (Φ.Idx (ofList σ wo) b c) (Φ.Idx (ofList σ wi) b c) ℂ)
    (lawk : Path J₀ wi → Option (Path J₀ wo))
    (hends : ∀ p q, lawk p = some q → q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _))
    (hΔ : ∀ a c b i jj kk, copyLetterBlock Φ σ x y₁ y₂ hwi hwo Ψk a c b (i, jj) kk ≠ 0 →
      gr y₁ a b i = g₁ ∧ gr y₂ b c jj = g₂)
    (hB2 : ∀ (p : Path J₀ wi) (kk : Φ.Idx (.letter (σ x)) (p 0) (p (Fin.last _))) ι₁ ι₂,
      (∑ q, if lawk p = some q then ∑ i, ∑ jj, B y₁ (p 0) (q 1) ι₁ i * B y₂ (q 1) (p (Fin.last _)) ι₂ jj *
        copyLetterBlock Φ σ x y₁ y₂ hwi hwo Ψk (p 0) (p (Fin.last _)) (q 1) (i, jj) kk else 0) =
      if gr x (p 0) (p (Fin.last _)) kk = g then
        (copyIdxG hx hy₁ hy₂ g g₁ g₂ Mr Mc U * B x (p 0) (p (Fin.last _))) (ι₁, ι₂) kk else 0)
    (p : Path J₀ wi) :
    (Matrix.of fun y x' => f (toListS s wo y) (toListS s wi x')) * wordFrame (grFrame Φ σ crd s gr B) wi p =
      ∑ q, wordFrame (grFrame Φ σ crd s gr B) wo q *
        configuredBlkΨ Φ σ (A := Unit) (inp := fun _ => wi) (out := fun _ => wo) (fun _ => lawk) (fun _ => Ψk) () p q := by
  classical
  subst hwi hwo
  refine frame_kernel_of_fibre (A := Unit) (inp := fun _ => [x]) (out := fun _ => [y₁, y₂]) (fun _ => Ψk)
    (grFrame_columnsAtLabels Φ σ crd s gr B) (fun _ => lawk) () _ p ?_
  refine frame_two_of_letters Φ σ (grFrame Φ σ crd s gr B) x y₁ y₂ _
    (fun Y X => copyKernelG crd hx hy₁ hy₂ g g₁ g₂ Mr Mc U (Y.1, Y.2.1) X) ?_ Ψk lawk ?_ p
  · intro j i
    simp only [Matrix.of_apply, toListS, List.append_nil]
    exact hf _ _ _
  · intro p
    rw [grFrame_mul_letterCol]
    ext Y kk
    have hL : ∑ X, copyKernelG crd hx hy₁ hy₂ g g₁ g₂ Mr Mc U (Y.1, Y.2.1) X *
        grFrameIdx Φ σ crd s gr B x (p 0) (p (Fin.last 1)) X kk =
        if gr x (p 0) (p (Fin.last 1)) kk = g then ∑ ι : (Fin (s y₁) → Fin k) × (Fin (s y₂) → Fin k),
          (if Y.1 = trCoord crd g₁ ι.1 ∧ Y.2.1 = trCoord crd g₂ ι.2 then
            (copyIdxG hx hy₁ hy₂ g g₁ g₂ Mr Mc U * B x (p 0) (p (Fin.last 1))) ι kk else 0) else 0 := by
      refine (Finset.sum_congr rfl fun X _ => ?_).trans (copyKernelG_mul_grIdx crd hx hy₁ hy₂ g g₁ g₂
        (gr x (p 0) (p (Fin.last 1)) kk) Mr Mc U (B x (p 0) (p (Fin.last 1))) (Y.1, Y.2.1) kk)
      rw [grFrameIdx_eq_grIdx]
    refine (Matrix.mul_apply.trans hL).trans ?_
    rw [Matrix.sum_apply]
    have hR : ∀ q, (if lawk p = some q then pairFrame Φ σ (grFrame Φ σ crd s gr B) y₁ y₂ q (p 0) (p (Fin.last 1)) *
        ((Φ.J (.letter (σ y₁)) (ofList σ [y₂]) (p 0) (p (Fin.last 1)))ᴴ * Ψk (p 0) (p (Fin.last 1)) *
          oneIso Φ σ x (p 0) (p (Fin.last 1))) else 0) Y kk =
        ∑ ι : (Fin (s y₁) → Fin k) × (Fin (s y₂) → Fin k),
          if Y.1 = trCoord crd g₁ ι.1 ∧ Y.2.1 = trCoord crd g₂ ι.2 then
            (if lawk p = some q then ∑ i, ∑ jj, B y₁ (p 0) (q 1) ι.1 i * B y₂ (q 1) (p (Fin.last 1)) ι.2 jj *
              copyLetterBlock Φ σ x y₁ y₂ rfl rfl Ψk (p 0) (p (Fin.last 1)) (q 1) (i, jj) kk else 0) else 0 := by
      intro q
      by_cases hq : lawk p = some q
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
        obtain ⟨h0, h2⟩ := hends p q hq
        have := pairFrame_mul_apply Φ σ crd s gr B x y₁ y₂ rfl rfl Ψk q (p 0) (p (Fin.last 1)) h0 h2 Y kk
        refine this.trans ?_
        refine (sum_grIdx_pair Φ σ crd s gr B y₁ y₂ (p 0) (q 1) (p (Fin.last 1)) g₁ g₂
          (fun ij _ => copyLetterBlock Φ σ x y₁ y₂ rfl rfl Ψk (p 0) (p (Fin.last 1)) (q 1) ij kk)
          (fun i jj h => hΔ _ _ _ i jj kk h) Y.1 Y.2.1).trans ?_
        refine Finset.sum_congr rfl fun ι _ => ?_
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
        simp only [Matrix.zero_apply]
        exact (Finset.sum_eq_zero fun ι _ => by rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]; simp).symm
    refine Eq.trans ?_ (Finset.sum_congr rfl fun q _ => hR q).symm
    rw [Finset.sum_comm]
    have hι : ∀ ι : (Fin (s y₁) → Fin k) × (Fin (s y₂) → Fin k),
        (∑ q, if Y.1 = trCoord crd g₁ ι.1 ∧ Y.2.1 = trCoord crd g₂ ι.2 then
          (if lawk p = some q then ∑ i, ∑ jj, B y₁ (p 0) (q 1) ι.1 i * B y₂ (q 1) (p (Fin.last 1)) ι.2 jj *
            copyLetterBlock Φ σ x y₁ y₂ rfl rfl Ψk (p 0) (p (Fin.last 1)) (q 1) (i, jj) kk else 0) else 0) =
        if Y.1 = trCoord crd g₁ ι.1 ∧ Y.2.1 = trCoord crd g₂ ι.2 then
          (if gr x (p 0) (p (Fin.last 1)) kk = g then
            (copyIdxG hx hy₁ hy₂ g g₁ g₂ Mr Mc U * B x (p 0) (p (Fin.last 1))) (ι.1, ι.2) kk else 0) else 0 := by
      intro ι
      by_cases hc : Y.1 = trCoord crd g₁ ι.1 ∧ Y.2.1 = trCoord crd g₂ ι.2
      · simp only [hc, and_self, ite_true]
        exact hB2 p kk ι.1 ι.2
      · simp only [hc, ite_false, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun ι _ => hι ι]
    by_cases hg : gr x (p 0) (p (Fin.last 1)) kk = g
    · simp only [hg, ite_true]
    · simp only [hg, ite_false]
      exact (Finset.sum_eq_zero fun ι _ => by split_ifs <;> rfl).symm

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
