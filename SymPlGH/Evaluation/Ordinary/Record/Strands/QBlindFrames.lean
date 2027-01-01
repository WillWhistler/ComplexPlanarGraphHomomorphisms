module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindTwist
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindKeysLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTablesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Matrix parts read in the frames on index tuples as values of letters

At a pair of labels and a transition, with $S$ the allowed tuples of matrix, line and multiplicity indices, the map
$B$ from this part of the fibre to the padded strand space satisfies $B^*B=1$ on the part; homogeneous matrix units
are used, with the same frames on the two ends of a matched wire, at the blocks of type Q (Lemma 17.27).

The frame of a word of matrix parts on index tuples along a label path (`tupFrame₀`) has the entry `1` exactly at a
fitting tuple of matrix parts and its strand coordinates (`wordFrame_tupFrame₀_apply`). So a matrix of matrix parts
read in these frames has at a pair of strand coordinates the entry of the unique fitting pair of tuples with these
strand coordinates (`conj_tupFrame₀_apply`). When letters are read off from the matrix (`ReadOff`), its nonzero entries
fit the label paths and fitting tuples are determined by their strand coordinates, the matrix read in the frames is
the value of the letters at the strand lists (`conj_tupFrame₀_eq_posVal`); the strand coordinates are `tupCoordsQ`.
For the matrix parts of a bit split at a twist, with letters read off from the sector-blind matrix part and the twist
read off the carrier, the table of the matrix part is the value of the letters at the twist (`qM₀TableK_eq_posVal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Ribbon Strand
open Matrix
open scoped Matrix Kronecker BigOperators

section Frames

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {dim₀ : Fin n → ℕ} (lab₀ : ∀ x, Fin (dim₀ x) → J₀ × J₀)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr₀ : ∀ x, Fin (dim₀ x) → G) (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k)

open Classical in
/-- **The frame of a word of matrix parts on index tuples** has the entry `1` exactly at a tuple of matrix parts fitting
the path and its strand coordinates. -/
theorem wordFrame_tupFrame₀_apply : ∀ (w : List (Fin n)) (p : Path J₀ w) (y : WordIdx (strandDim (d := sd) s) w)
    (o : WordIdx dim₀ w),
    wordFrame (tupFrame₀ lab₀ crd s gr₀ tup₀) w p y o =
      if Fits₀Of lab₀ w p o ∧ y = tupCoordsQ s gr₀ tup₀ crd w o then 1 else 0
  | [], _, _, _ => by simp [wordFrame, Fits₀Of]
  | x :: w, p, (c, y), (t, o) => by
    have ih := wordFrame_tupFrame₀_apply w (fun r => p r.succ) y o
    show tupFrame₀ lab₀ crd s gr₀ tup₀ x (p 0) (p (Fin.succ 0)) c t * _ = _
    rw [ih]
    simp only [tupFrame₀, Fits₀Of, tupCoordsQ, Prod.mk.injEq, Fin.succ_zero_eq_one]
    by_cases h1 : lab₀ x t = (p 0, p 1) <;> by_cases h2 : c = trCoord crd (gr₀ x t) (tup₀ x t) <;>
      simp [h1, h2]

open Classical in
/-- **A matrix of matrix parts read in the frames on index tuples** has at a pair of strand coordinates the sum of its
entries at the fitting tuples with these strand coordinates. -/
theorem conj_tupFrame₀_apply {u v : List (Fin n)} (p : Path J₀ u) (q : Path J₀ v)
    (X : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ) (y : WordIdx (strandDim (d := sd) s) v)
    (x : WordIdx (strandDim (d := sd) s) u) :
    (wordFrame (tupFrame₀ lab₀ crd s gr₀ tup₀) v q * X * (wordFrame (tupFrame₀ lab₀ crd s gr₀ tup₀) u p)ᴴ) y x =
      ∑ o, ∑ i, if (Fits₀Of lab₀ v q o ∧ y = tupCoordsQ s gr₀ tup₀ crd v o) ∧
        (Fits₀Of lab₀ u p i ∧ x = tupCoordsQ s gr₀ tup₀ crd u i) then X o i else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, wordFrame_tupFrame₀_apply lab₀ crd s gr₀ tup₀, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun o _ => ?_
  split_ifs <;> simp_all

variable {K : Type} [Field K] (κ : K →+* ℂ) {m nk : ℕ} {cond : List (Fin sd) → List (Fin sd) → Prop}
  {pos : Fin m → List (Fin sd) → List (Fin sd) → Fin nk × Fin nk}

/-- **A matrix of matrix parts read in the frames on index tuples is the value of letters read off
from it** (Lemma 17.27), when its nonzero entries fit the label paths (`hfit`) and fitting tuples of
matrix parts with one strand
coordinate are equal (`hinjO`, `hinjI`). -/
theorem conj_tupFrame₀_eq_posVal {u v : List (Fin n)} (p : Path J₀ u) (q : Path J₀ v)
    (X : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ) (M : Fin m → Matrix (Fin nk) (Fin nk) K)
    (hread : ReadOff κ cond pos M (fun o i => X o i) (fun o => toListS s v (tupCoordsQ s gr₀ tup₀ crd v o))
      (fun i => toListS s u (tupCoordsQ s gr₀ tup₀ crd u i)))
    (hfit : ∀ o i, X o i ≠ 0 → Fits₀Of lab₀ v q o ∧ Fits₀Of lab₀ u p i)
    (hinjO : ∀ o o', Fits₀Of lab₀ v q o → Fits₀Of lab₀ v q o' →
      tupCoordsQ s gr₀ tup₀ crd v o = tupCoordsQ s gr₀ tup₀ crd v o' → o = o')
    (hinjI : ∀ i i', Fits₀Of lab₀ u p i → Fits₀Of lab₀ u p i' →
      tupCoordsQ s gr₀ tup₀ crd u i = tupCoordsQ s gr₀ tup₀ crd u i' → i = i')
    (y : WordIdx (strandDim (d := sd) s) v) (x : WordIdx (strandDim (d := sd) s) u) :
    (wordFrame (tupFrame₀ lab₀ crd s gr₀ tup₀) v q * X * (wordFrame (tupFrame₀ lab₀ crd s gr₀ tup₀) u p)ᴴ) y x =
      κ (posVal cond pos M (toListS s v y) (toListS s u x)) := by
  classical
  rw [conj_tupFrame₀_apply lab₀ crd s gr₀ tup₀]
  by_cases hex : ∃ o i, X o i ≠ 0 ∧ tupCoordsQ s gr₀ tup₀ crd v o = y ∧
      tupCoordsQ s gr₀ tup₀ crd u i = x
  · obtain ⟨o, i, hne, rfl, rfl⟩ := hex
    obtain ⟨ho, hi⟩ := hfit o i hne
    rw [Finset.sum_eq_single o, Finset.sum_eq_single i]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨ho, rfl⟩, hi, rfl⟩)]
      refine (hread.val o i hne fun o' i' hne' hy hx => ?_).symm
      obtain ⟨ho', hi'⟩ := hfit o' i' hne'
      exact ⟨hinjO o' o ho' ho (toListS_injective s v hy), hinjI i' i hi' hi (toListS_injective s u hx)⟩
    · intro i' _ hi'
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hi' (hinjI i' i h.2.1 hi h.2.2.symm))]
    · intro h
      exact absurd (Finset.mem_univ i) h
    · intro o' _ ho'
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => ho' (hinjO o' o h.1.1 ho h.1.2.symm))]
    · intro h
      exact absurd (Finset.mem_univ o) h
  · have hzero : ∀ o i, (if (Fits₀Of lab₀ v q o ∧ y = tupCoordsQ s gr₀ tup₀ crd v o) ∧
        (Fits₀Of lab₀ u p i ∧ x = tupCoordsQ s gr₀ tup₀ crd u i) then X o i else 0) = 0 := by
      intro o i
      split_ifs with h
      · by_contra hne
        exact hex ⟨o, i, hne, h.1.2.symm, h.2.2.symm⟩
      · rfl
    rw [Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun i _ => hzero o i]
    by_contra hv
    have hv' : posVal cond pos M (toListS s v y) (toListS s u x) ≠ 0 := fun h0 => hv (by rw [h0, map_zero])
    obtain ⟨o, i, hne, hy, hx⟩ := hread.ex _ _ hv'
    exact hex ⟨o, i, hne, toListS_injective s v hy, toListS_injective s u hx⟩

/-- **Fitting tuples of matrix parts with one strand coordinate are equal** when a matrix part is determined by its
labels, grade and tuple and every letter has a strand. -/
theorem tupCoordsQ_inj_fits (hpos : ∀ x, 0 < s x)
    (hinj : ∀ x i j, lab₀ x i = lab₀ x j → gr₀ x i = gr₀ x j → tup₀ x i = tup₀ x j → i = j) :
    ∀ (w : List (Fin n)) (p : Path J₀ w) (o o' : WordIdx dim₀ w), Fits₀Of lab₀ w p o → Fits₀Of lab₀ w p o' →
      tupCoordsQ s gr₀ tup₀ crd w o = tupCoordsQ s gr₀ tup₀ crd w o' → o = o'
  | [], _, _, _, _, _, _ => rfl
  | x :: w, p, (t, o), (t', o'), ⟨h1, h2⟩, ⟨h1', h2'⟩, he => by
    simp only [tupCoordsQ, Prod.mk.injEq] at he
    obtain ⟨hg, ht⟩ := trCoord_inj_pair crd (hpos x) he.1
    have e1 : t = t' := hinj x t t' (h1.trans h1'.symm) hg ht
    rw [e1, tupCoordsQ_inj_fits hpos hinj w (fun r => p r.succ) o o' h2 h2' he.2]

end Frames

/-! ## The tables of the matrix parts at a twist -/

section Tables

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {Kc : KronCoords n J₀} {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ}
  {C : QCoordsK Kc} {Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ}
  {τOf : ∀ k (_ _ : J₀), WordIdx C.dim₀ (out k) → WordIdx C.dim₀ (inp k) → Fin 2}
  (h : BitBlocks Kc Ψk C Bt τOf) {G : Type} [DecidableEq G] {kq sd : ℕ} [NeZero sd] {s : Fin n → ℕ}
  (crd : G × Fin kq ↪ Fin sd) (gr₀ : ∀ x, Fin (C.dim₀ x) → G) (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin kq)
  (hpos : ∀ x, 0 < s x)
  (hinj : ∀ x i j, C.lab₀ x i = C.lab₀ x j → gr₀ x i = gr₀ x j → tup₀ x i = tup₀ x j → i = j)
  {K : Type} [Field K] (κ : K →+* ℂ)

/-- Lifting the image of `z` recovers `z`. -/
theorem liftK_map (z : K) : liftK κ (κ z) = z :=
  κ.injective (liftK_spec ⟨z, rfl⟩)

open scoped Ribbon.Notation.SO_2

include hpos hinj in
/-- **The table of the matrix part of an atom at a twist is the value of the letters at the twist** (Lemma 17.27, type
Q): when letters are read off from the sector-blind matrix part of the atom at the outer labels (`hread`), the twist
of its nonzero entries is read off the positions of the carrier letter (`hsec`) and its nonzero entries fit the label
paths (`hfit`), the table at every pair of strand coordinates is the value of the letters with the carrier restricted
to the twist. -/
theorem qM₀TableK_eq_posVal {m nk : ℕ} (cond : List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin nk × Fin nk) (c : Fin m) (f : Fin nk × Fin nk → Fin 2)
    (M : Fin m → Matrix (Fin nk) (Fin nk) K) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k))
    (hread : ReadOff κ cond pos M (fun o i => blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i)
      (fun o => SO (out k) o) (fun i => SO (inp k) i))
    (hsec : ∀ o i, blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i ≠ 0 →
      τOf k (p 0) (p (Fin.last _)) o i = f (pos c (SO (out k) o) (SO (inp k) i)))
    (hfit : ∀ o i, blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i ≠ 0 →
      Fits₀Of C.lab₀ (out k) q o ∧ Fits₀Of C.lab₀ (inp k) p i)
    (τ : Fin 2) (y : WordIdx (strandDim (d := sd) s) (out k)) (x : WordIdx (strandDim (d := sd) s) (inp k)) :
    qM₀TableK (tupFrame₀ C.lab₀ crd s gr₀ tup₀) κ (QSplitK.ofBlocks h) k p q τ y x =
      posVal cond pos (twistLetters c f τ M) (toListS s (out k) y) (toListS s (inp k) x) := by
  classical
  set X : Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (inp k)) ℂ :=
    fun o i => if τOf k (p 0) (p (Fin.last _)) o i = τ then blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i else 0
    with hX
  have hX0 : ∀ o i, X o i ≠ 0 → blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i ≠ 0 := by
    intro o i hne h0
    apply hne
    simp only [hX, h0, ite_self]
  have hblk : (QSplitK.ofBlocks h).blk₀ k p q τ = X := by
    ext o i
    simp only [QSplitK.blk₀, hX]
    have e0 := ofBlocks_M₀_eq_blind Bt τOf h k (p 0) (p (Fin.last _)) τ o i
    rw [e0]
    split_ifs with hf hτ hτ
    · rfl
    · rfl
    · by_contra hne
      exact hf (hfit o i (Ne.symm hne))
    · rfl
  have e := conj_tupFrame₀_eq_posVal C.lab₀ crd s gr₀ tup₀ κ p q X (twistLetters c f τ M)
    (readOff_twist κ hread c f _ hsec τ) (fun o i hne => hfit o i (hX0 o i hne))
    (tupCoordsQ_inj_fits C.lab₀ crd s gr₀ tup₀ hpos hinj _ q)
    (tupCoordsQ_inj_fits C.lab₀ crd s gr₀ tup₀ hpos hinj _ p) y x
  unfold qM₀TableK qConjBlkK
  rw [Matrix.map_apply, hblk, e, liftK_map]

end Tables

end SymPlGH.Evaluation.Ordinary.TypedRecord
