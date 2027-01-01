module

public import SymPlGH.Evaluation.Frames.CodeFamily
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry
public import Mathlib.Data.Matrix.Block

/-!
# The codes of a family fused into one code (Lemma 13.19)

See Lemma 13.19: the frame of a family takes `n_s` slots of each sort and multiplies
slotwise, using the symmetries to interleave the factors. The family can be read as one code on
the disjoint union `Σ s, X s` of the physical bases (`CodeFamily.Pt`). Its self-passage is the
block crossing (`CodeFamily.fusedCross`): a point of the code `s` passes a point of the code `t`
by the crossing `cross s t`. The laws of the family give the laws of a single code
(`CodeFamily.fused : CodeFamily Unit`). The blocks of the fused crossing are block diagonal
over the passed sort, so the magic array, the unit flips and the half-braids follow sort by sort.
A carrier of the family is a carrier of the fused code (`CodeFamily.fusedCarrier`).

The frame of the family on slots `sort` is the sector of tuples of sorts `sort` in the frame of the
fused code on as many slots (Frames/FusedFrame).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix

/-- A finite sum over pairs of points of a fused code whose terms vanish outside one pair of
sorts. -/
theorem sum_sigma_pair_eq {σ : Type} [Fintype σ] [DecidableEq σ] {X : σ → Type}
    [∀ s, Fintype (X s)] {M : Type} [AddCommMonoid M] (f : (Σ s, X s) × (Σ s, X s) → M)
    (s t : σ) (hf : ∀ i, (i.1.1 ≠ s ∨ i.2.1 ≠ t) → f i = 0) :
    ∑ i, f i = ∑ i : X s × X t, f (⟨s, i.1⟩, ⟨t, i.2⟩) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single t]
    · intro t' _ ht
      exact Finset.sum_eq_zero fun b _ => hf _ (Or.inr ht)
    · simp
  · intro s' _ hs
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => hf _ (Or.inl hs)
  · simp

/-- A finite sum over the points of a fused code whose terms vanish outside one sort. -/
theorem sum_sigma_eq {σ : Type} [Fintype σ] [DecidableEq σ] {X : σ → Type}
    [∀ s, Fintype (X s)] {M : Type} [AddCommMonoid M] (f : (Σ s, X s) → M)
    (s : σ) (hf : ∀ i, i.1 ≠ s → f i = 0) :
    ∑ i, f i = ∑ a : X s, f ⟨s, a⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · intro s' _ hs
    exact Finset.sum_eq_zero fun b _ => hf _ hs
  · simp

/-- A linear combination of products of block diagonal matrices is block diagonal. -/
theorem sum_smul_blockDiagonal'_mul {σ : Type} [Fintype σ] [DecidableEq σ] {X : σ → Type}
    [∀ s, Fintype (X s)] {I : Type} [Fintype I] (c : I → ℂ)
    (A B : I → ∀ t, Matrix (X t) (X t) ℂ) :
    ∑ i, c i • (blockDiagonal' (A i) * blockDiagonal' (B i)) =
      blockDiagonal' fun t => ∑ i, c i • (A i t * B i t) := by
  have lin : ∀ i, c i • (blockDiagonal' (A i) * blockDiagonal' (B i)) =
      blockDiagonal' (fun t => c i • (A i t * B i t)) := by
    intro i
    rw [← blockDiagonal'_mul, ← blockDiagonal'_smul]
    rfl
  simp only [lin]
  have := map_sum (blockDiagonal'AddMonoidHom X X ℂ)
    (fun i => fun t => c i • (A i t * B i t)) Finset.univ
  simp only [blockDiagonal'AddMonoidHom_apply] at this
  rw [← this]
  congr 1
  funext t
  simp [Finset.sum_apply]

/-- A finite sum of block-diagonal matrices is the block-diagonal matrix of the blockwise sums. -/
theorem sum_blockDiagonal' {σ : Type} [Fintype σ] [DecidableEq σ] {X : σ → Type}
    [∀ s, Fintype (X s)] {I : Type} [Fintype I] (A : I → ∀ t, Matrix (X t) (X t) ℂ) :
    ∑ i, blockDiagonal' (A i) = blockDiagonal' fun t => ∑ i, A i t := by
  have := map_sum (blockDiagonal'AddMonoidHom X X ℂ) A Finset.univ
  simp only [blockDiagonal'AddMonoidHom_apply] at this
  rw [← this]
  congr 1
  funext t
  simp [Finset.sum_apply]

/-- A block-diagonal matrix applied to the all-ones vector acts blockwise. -/
theorem blockDiagonal'_mulVec_one {σ : Type} [Fintype σ] [DecidableEq σ] {X : σ → Type}
    [∀ s, Fintype (X s)] (A : ∀ t, Matrix (X t) (X t) ℂ) (t : σ) (y : X t) :
    (blockDiagonal' A *ᵥ fun _ => (1 : ℂ)) ⟨t, y⟩ = (A t *ᵥ fun _ => (1 : ℂ)) y := by
  simp only [mulVec, dotProduct, mul_one]
  rw [sum_sigma_eq _ t]
  · simp [blockDiagonal'_apply_eq]
  · intro i hi
    obtain ⟨t', z⟩ := i
    exact blockDiagonal'_apply_ne A y z (Ne.symm hi)

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The points of all the codes of the family. -/
abbrev Pt : Type := Σ s, F.X s

/-- The blocks of the fused crossing: a point `b` of the sort of `a` passes every code by the
block of its crossing, block diagonally over the sort of the carrier. -/
def fusedBlock (a b : F.Pt) : Matrix F.Pt F.Pt ℂ :=
  if h : b.1 = a.1 then
    blockDiagonal' fun t => passageBlock (F.cross a.1 t) a.2 (cast (congrArg F.X h) b.2)
  else 0

/-- **The fused crossing** of the family: on points of sorts `s` and `t` it is `cross s t`. -/
def fusedCross : Matrix (F.Pt × F.Pt) (F.Pt × F.Pt) ℂ := fun p q => F.fusedBlock p.2 q.1 p.1 q.2

/-- The blocks of the fused crossing are the fused blocks. -/
theorem passageBlock_fusedCross (a b : F.Pt) : passageBlock F.fusedCross a b = F.fusedBlock a b :=
  rfl

/-- The fused block between two points of the same sort `s` is block-diagonal, with the blocks of
    the crossings `cross s t` along the diagonal. -/
theorem fusedBlock_mk (s : σ) (a b : F.X s) :
    F.fusedBlock ⟨s, a⟩ ⟨s, b⟩ = blockDiagonal' fun t => passageBlock (F.cross s t) a b := by
  simp [fusedBlock]

/-- The fused block between points of different sorts vanishes. -/
theorem fusedBlock_ne {a b : F.Pt} (h : b.1 ≠ a.1) : F.fusedBlock a b = 0 := dite_eq_right h

/-- The entries of the fused crossing at points of sorts `s` and `t` are those of the crossing
    `cross s t`. -/
theorem fusedCross_mk (s t : σ) (a b : F.X s) (y z : F.X t) :
    F.fusedCross (⟨t, y⟩, ⟨s, a⟩) (⟨s, b⟩, ⟨t, z⟩) = F.cross s t (y, a) (b, z) := by
  change F.fusedBlock ⟨s, a⟩ ⟨s, b⟩ ⟨t, y⟩ ⟨t, z⟩ = _
  rw [fusedBlock_mk, blockDiagonal'_apply_eq]
  rfl

/-- The fused crossing vanishes on entries whose sorts do not match up. -/
theorem fusedCross_eq_zero (p q : F.Pt × F.Pt) (h : q.1.1 ≠ p.2.1 ∨ q.2.1 ≠ p.1.1) :
    F.fusedCross p q = 0 := by
  rcases p with ⟨⟨t', y⟩, ⟨s, a⟩⟩
  rcases q with ⟨⟨s', b⟩, ⟨t, z⟩⟩
  change F.fusedBlock ⟨s, a⟩ ⟨s', b⟩ ⟨t', y⟩ ⟨t, z⟩ = 0
  rcases h with h | h
  · rw [fusedBlock_ne F h]; rfl
  · by_cases hs : s' = s
    · subst hs
      rw [fusedBlock_mk]
      exact blockDiagonal'_apply_ne _ y z (Ne.symm h)
    · rw [fusedBlock_ne F hs]; rfl

/-- The fused crossing has checkerboard block projections. -/
theorem fusedCross_magic : CheckerboardBlockProjections F.fusedCross where
  hermitian := by
    rintro ⟨s, a⟩ ⟨s', x⟩
    rw [passageBlock_fusedCross]
    by_cases h : s' = s
    · subst h
      rw [fusedBlock_mk]
      unfold IsHermitian
      rw [blockDiagonal'_conjTranspose]
      congr 1
      funext t
      exact (F.magic s' t).hermitian a x
    · rw [fusedBlock_ne F h]; exact isHermitian_zero
  rowProduct := by
    rintro ⟨s, a⟩ ⟨s', x⟩ ⟨s'', z⟩
    simp only [passageBlock_fusedCross]
    by_cases h1 : s' = s
    · subst h1
      by_cases h2 : s'' = s'
      · subst h2
        rw [fusedBlock_mk, fusedBlock_mk, ← blockDiagonal'_mul]
        by_cases hxz : x = z
        · subst hxz
          simp only [(F.magic _ _).rowProduct, ↓reduceIte]
        · have : (⟨s'', x⟩ : F.Pt) ≠ ⟨s'', z⟩ := fun e => hxz (eq_of_heq (Sigma.mk.inj e).2)
          simp only [(F.magic _ _).rowProduct, hxz, this, ↓reduceIte]
          exact blockDiagonal'_zero
      · have : (⟨s', x⟩ : F.Pt) ≠ ⟨s'', z⟩ := fun e => h2 (congrArg Sigma.fst e).symm
        rw [F.fusedBlock_ne (b := ⟨s'', z⟩) h2, Matrix.mul_zero]; simp [this]
    · rw [fusedBlock_ne F h1, Matrix.zero_mul]
      split_ifs <;> rfl
  columnProduct := by
    rintro ⟨s', x⟩ ⟨s, a⟩ ⟨s'', c⟩
    simp only [passageBlock_fusedCross]
    by_cases h1 : s' = s
    · subst h1
      by_cases h2 : s' = s''
      · subst h2
        rw [fusedBlock_mk, fusedBlock_mk, ← blockDiagonal'_mul]
        by_cases hac : a = c
        · subst hac
          simp only [(F.magic _ _).columnProduct, ↓reduceIte]
        · have : (⟨s', a⟩ : F.Pt) ≠ ⟨s', c⟩ := fun e => hac (eq_of_heq (Sigma.mk.inj e).2)
          simp only [(F.magic _ _).columnProduct, hac, this, ↓reduceIte]
          exact blockDiagonal'_zero
      · have : (⟨s', a⟩ : F.Pt) ≠ ⟨s'', c⟩ := fun e => h2 (congrArg Sigma.fst e)
        rw [F.fusedBlock_ne (a := ⟨s'', c⟩) h2, Matrix.mul_zero]; simp [this]
    · rw [fusedBlock_ne F (a := ⟨s, a⟩) h1, Matrix.zero_mul]
      split_ifs <;> rfl
  rowSum := by
    rintro ⟨s, a⟩
    simp only [passageBlock_fusedCross]
    rw [sum_sigma_eq _ s (fun i hi => F.fusedBlock_ne hi)]
    simp only [fusedBlock_mk]
    rw [sum_blockDiagonal']
    simp only [(F.magic _ _).rowSum]
    exact blockDiagonal'_one
  columnSum := by
    rintro ⟨s, x⟩
    simp only [passageBlock_fusedCross]
    rw [sum_sigma_eq _ s (fun i hi => F.fusedBlock_ne (Ne.symm hi))]
    simp only [fusedBlock_mk]
    rw [sum_blockDiagonal']
    simp only [(F.magic _ _).columnSum]
    exact blockDiagonal'_one

/-- The blocks of the fused crossing send the all-ones vector to itself on the diagonal and to zero
    off it. -/
theorem fusedCross_unitFlip (a b : F.Pt) :
    passageBlock F.fusedCross a b *ᵥ (fun _ : F.Pt => (1 : ℂ)) =
      if a = b then (fun _ : F.Pt => (1 : ℂ)) else 0 := by
  obtain ⟨s, a⟩ := a
  obtain ⟨s', b⟩ := b
  rw [passageBlock_fusedCross]
  by_cases h : s' = s
  · subst h
    rw [fusedBlock_mk]
    funext ⟨t, y⟩
    rw [blockDiagonal'_mulVec_one, F.unitFlip]
    by_cases hab : a = b
    · subst hab; simp
    · have : (⟨s', a⟩ : F.Pt) ≠ ⟨s', b⟩ := fun e => hab (eq_of_heq (Sigma.mk.inj e).2)
      simp [hab, this]
  · have : (⟨s, a⟩ : F.Pt) ≠ ⟨s', b⟩ := fun e => h (congrArg Sigma.fst e).symm
    rw [fusedBlock_ne F h, Matrix.zero_mulVec]; simp [this]

/-- The fused crossing is self-adjoint. -/
theorem fusedCross_opposite : F.fusedCross = (F.fusedCross)ᴴ := by
  ext ⟨⟨t', y⟩, ⟨s, a⟩⟩ ⟨⟨s', b⟩, ⟨t, z⟩⟩
  rw [conjTranspose_apply]
  by_cases hs : s' = s
  · subst hs
    by_cases ht : t' = t
    · subst ht
      rw [fusedCross_mk, fusedCross_mk, F.opposite s' t', conjTranspose_apply, star_star]
    · rw [F.fusedCross_eq_zero _ _ (Or.inr (Ne.symm ht)),
        F.fusedCross_eq_zero _ _ (Or.inl ht), star_zero]
  · rw [F.fusedCross_eq_zero _ _ (Or.inl hs), F.fusedCross_eq_zero _ _ (Or.inr (Ne.symm hs)),
      star_zero]

/-- The fused crossing satisfies the probe half-braid relation with itself. -/
theorem fusedCross_braid : ProbeHalfBraid F.fusedCross F.fusedCross F.fusedCross := by
  rintro ⟨s, p⟩ ⟨s₂, u⟩ ⟨t, q⟩ ⟨t₂, v⟩
  simp only [passageBlock_fusedCross]
  by_cases hs : s₂ = s
  · subst hs
    by_cases ht : t₂ = t
    · subst ht
      rw [sum_sigma_pair_eq _ s₂ t₂, sum_sigma_pair_eq _ t₂ s₂]
      · simp only [fusedCross_mk, fusedBlock_mk, sum_smul_blockDiagonal'_mul]
        congr 1
        funext w
        exact F.braid s₂ t₂ w p u q v
      · intro j hj
        rcases hj with hj | hj
        · rw [F.fusedCross_eq_zero _ _ (Or.inr (Ne.symm hj)), zero_smul]
        · rw [F.fusedCross_eq_zero _ _ (Or.inl (Ne.symm hj)), zero_smul]
      · intro i hi
        rcases hi with hi | hi
        · rw [F.fusedCross_eq_zero _ _ (Or.inl hi), zero_smul]
        · rw [F.fusedCross_eq_zero _ _ (Or.inr hi), zero_smul]
    · have l : ∀ i : F.Pt × F.Pt, F.fusedCross (⟨t₂, v⟩, ⟨s₂, u⟩) i •
          (F.fusedBlock i.1 ⟨s₂, p⟩ * F.fusedBlock i.2 ⟨t, q⟩) = 0 := by
        intro i
        by_cases hi : i.2.1 = t₂
        · rw [F.fusedBlock_ne (a := i.2) (b := ⟨t, q⟩) (by rw [hi]; exact ht ∘ Eq.symm),
            Matrix.mul_zero, smul_zero]
        · rw [F.fusedCross_eq_zero _ _ (Or.inr hi), zero_smul]
      have r : ∀ j : F.Pt × F.Pt, F.fusedCross j (⟨s₂, p⟩, ⟨t, q⟩) •
          (F.fusedBlock ⟨t₂, v⟩ j.1 * F.fusedBlock ⟨s₂, u⟩ j.2) = 0 := by
        intro j
        by_cases hj : j.1.1 = t
        · rw [F.fusedBlock_ne (a := ⟨t₂, v⟩) (b := j.1) (by rw [hj]; exact ht ∘ Eq.symm),
            Matrix.zero_mul, smul_zero]
        · rw [F.fusedCross_eq_zero _ _ (Or.inr (Ne.symm hj)), zero_smul]
      simp only [l, r, Finset.sum_const_zero]
  · have l : ∀ i : F.Pt × F.Pt, F.fusedCross (⟨t₂, v⟩, ⟨s₂, u⟩) i •
        (F.fusedBlock i.1 ⟨s, p⟩ * F.fusedBlock i.2 ⟨t, q⟩) = 0 := by
      intro i
      by_cases hi : i.1.1 = s₂
      · rw [F.fusedBlock_ne (a := i.1) (b := ⟨s, p⟩) (by rw [hi]; exact hs ∘ Eq.symm),
          Matrix.zero_mul, smul_zero]
      · rw [F.fusedCross_eq_zero _ _ (Or.inl hi), zero_smul]
    have r : ∀ j : F.Pt × F.Pt, F.fusedCross j (⟨s, p⟩, ⟨t, q⟩) •
        (F.fusedBlock ⟨t₂, v⟩ j.1 * F.fusedBlock ⟨s₂, u⟩ j.2) = 0 := by
      intro j
      by_cases hj : j.2.1 = s
      · rw [F.fusedBlock_ne (a := ⟨s₂, u⟩) (b := j.2) (by rw [hj]; exact hs ∘ Eq.symm),
          Matrix.mul_zero, smul_zero]
      · rw [F.fusedCross_eq_zero _ _ (Or.inl (Ne.symm hj)), zero_smul]
    simp only [l, r, Finset.sum_const_zero]

/-- The fused crossing fixes the copy matrix. -/
theorem fusedCross_fixesCopy :
    F.fusedCross * copyMatrix F.Pt = copyMatrix F.Pt := by
  ext ⟨⟨t, y⟩, ⟨s, a⟩⟩ ⟨u, c⟩
  rw [Matrix.mul_apply]
  simp only [copyMatrix]
  rw [Finset.sum_eq_single (⟨u, c⟩, ⟨u, c⟩)]
  · simp only [and_self, ↓reduceIte, mul_one]
    by_cases hs : u = s
    · subst hs
      by_cases ht : t = u
      · subst ht
        rw [fusedCross_mk]
        have := congrFun (congrFun (F.fixesCopy t) (y, a)) c
        simp only [Matrix.mul_apply, copyMatrix] at this
        rw [Finset.sum_eq_single (c, c)] at this
        · simpa [Sigma.mk.inj_iff] using this
        · intro b _ hb
          have : ¬ (b.1 = c ∧ b.2 = c) := fun e => hb (Prod.ext e.1 e.2)
          simp [this]
        · simp
      · rw [F.fusedCross_eq_zero _ _ (Or.inr (Ne.symm ht))]
        have : ¬ ((⟨t, y⟩ : F.Pt) = ⟨u, c⟩ ∧ (⟨u, a⟩ : F.Pt) = ⟨u, c⟩) :=
          fun e => ht (congrArg Sigma.fst e.1)
        simp only [this, ↓reduceIte]
    · rw [F.fusedCross_eq_zero _ _ (Or.inl hs)]
      have : ¬ ((⟨t, y⟩ : F.Pt) = ⟨u, c⟩ ∧ (⟨s, a⟩ : F.Pt) = ⟨u, c⟩) :=
        fun e => hs (congrArg Sigma.fst e.2).symm
      simp only [this, ↓reduceIte]
  · intro b _ hb
    have : ¬ (b.1 = ⟨u, c⟩ ∧ b.2 = ⟨u, c⟩) := fun e => hb (Prod.ext e.1 e.2)
    simp [this]
  · simp

/-- **The fused code** of the family (Lemma 13.19): one code on the points of all the codes, with
the block crossing as self-passage. -/
def fused : CodeFamily Unit where
  X := fun _ => F.Pt
  cross := fun _ _ => F.fusedCross
  unitary := fun _ _ => F.fusedCross_magic.unitary
  magic := fun _ _ => F.fusedCross_magic
  unitFlip := fun _ _ => F.fusedCross_unitFlip
  opposite := fun _ _ => F.fusedCross_opposite
  braid := fun _ _ _ => F.fusedCross_braid
  fixesCopy := fun _ => F.fusedCross_fixesCopy

/-! ## Carriers of the fused code -/

section Carrier

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- The blocks of the fused passage through a carrier. -/
def carrierBlock (a b : F.Pt) : Matrix Y Y ℂ :=
  if h : b.1 = a.1 then passageBlock (P.pass a.1) a.2 (cast (congrArg F.X h) b.2) else 0

/-- The passage of the fused code through a carrier of the family. -/
def fusedPass : Matrix (Y × F.Pt) (F.Pt × Y) ℂ := fun p q => F.carrierBlock P p.2 q.1 p.1 q.2

/-- The blocks of the fused passage of a carrier are its carrier blocks. -/
theorem passageBlock_fusedPass (a b : F.Pt) :
    passageBlock (F.fusedPass P) a b = F.carrierBlock P a b := rfl

/-- The carrier block between two points of the same sort is the passage block of that sort. -/
theorem carrierBlock_mk (s : σ) (a b : F.X s) :
    F.carrierBlock P ⟨s, a⟩ ⟨s, b⟩ = passageBlock (P.pass s) a b := by
  simp [carrierBlock]

/-- The carrier block between points of different sorts vanishes. -/
theorem carrierBlock_ne {a b : F.Pt} (h : b.1 ≠ a.1) : F.carrierBlock P a b = 0 := dite_eq_right h

/-- The fused passage of a carrier has checkerboard block projections. -/
theorem fusedPass_magic : CheckerboardBlockProjections (F.fusedPass P) where
  hermitian := by
    rintro ⟨s, a⟩ ⟨s', x⟩
    rw [passageBlock_fusedPass]
    by_cases h : s' = s
    · subst h
      rw [carrierBlock_mk]
      exact (P.magic s').hermitian a x
    · rw [carrierBlock_ne F P h]; exact isHermitian_zero
  rowProduct := by
    rintro ⟨s, a⟩ ⟨s', x⟩ ⟨s'', z⟩
    simp only [passageBlock_fusedPass]
    by_cases h1 : s' = s
    · subst h1
      by_cases h2 : s'' = s'
      · subst h2
        rw [carrierBlock_mk, carrierBlock_mk, (P.magic _).rowProduct]
        by_cases hxz : x = z
        · subst hxz; simp
        · have : (⟨s'', x⟩ : F.Pt) ≠ ⟨s'', z⟩ := fun e => hxz (eq_of_heq (Sigma.mk.inj e).2)
          simp [hxz, this]
      · have : (⟨s', x⟩ : F.Pt) ≠ ⟨s'', z⟩ := fun e => h2 (congrArg Sigma.fst e).symm
        rw [F.carrierBlock_ne P (b := ⟨s'', z⟩) h2, Matrix.mul_zero]; simp [this]
    · rw [carrierBlock_ne F P h1, Matrix.zero_mul]
      split_ifs <;> rfl
  columnProduct := by
    rintro ⟨s', x⟩ ⟨s, a⟩ ⟨s'', c⟩
    simp only [passageBlock_fusedPass]
    by_cases h1 : s' = s
    · subst h1
      by_cases h2 : s' = s''
      · subst h2
        rw [carrierBlock_mk, carrierBlock_mk, (P.magic _).columnProduct]
        by_cases hac : a = c
        · subst hac; simp
        · have : (⟨s', a⟩ : F.Pt) ≠ ⟨s', c⟩ := fun e => hac (eq_of_heq (Sigma.mk.inj e).2)
          simp [hac, this]
      · have : (⟨s', a⟩ : F.Pt) ≠ ⟨s'', c⟩ := fun e => h2 (congrArg Sigma.fst e)
        rw [F.carrierBlock_ne P (a := ⟨s'', c⟩) h2, Matrix.mul_zero]; simp [this]
    · rw [carrierBlock_ne F P (a := ⟨s, a⟩) h1, Matrix.zero_mul]
      split_ifs <;> rfl
  rowSum := by
    rintro ⟨s, a⟩
    simp only [passageBlock_fusedPass]
    rw [sum_sigma_eq _ s (fun i hi => F.carrierBlock_ne P hi)]
    simp only [carrierBlock_mk]
    exact (P.magic s).rowSum a
  columnSum := by
    rintro ⟨s, x⟩
    simp only [passageBlock_fusedPass]
    rw [sum_sigma_eq _ s (fun i hi => F.carrierBlock_ne P (Ne.symm hi))]
    simp only [carrierBlock_mk]
    exact (P.magic s).columnSum x

/-- The fused crossing and the fused passage of a carrier satisfy the probe half-braid relation. -/
theorem fusedPass_braid : ProbeHalfBraid F.fusedCross (F.fusedPass P) (F.fusedPass P) := by
  rintro ⟨s, p⟩ ⟨s₂, u⟩ ⟨t, q⟩ ⟨t₂, v⟩
  simp only [passageBlock_fusedPass]
  by_cases hs : s₂ = s
  · subst hs
    by_cases ht : t₂ = t
    · subst ht
      rw [sum_sigma_pair_eq _ s₂ t₂, sum_sigma_pair_eq _ t₂ s₂]
      · simp only [fusedCross_mk, carrierBlock_mk]
        exact P.braid s₂ t₂ p u q v
      · intro j hj
        rcases hj with hj | hj
        · rw [F.fusedCross_eq_zero _ _ (Or.inr (Ne.symm hj)), zero_smul]
        · rw [F.fusedCross_eq_zero _ _ (Or.inl (Ne.symm hj)), zero_smul]
      · intro i hi
        rcases hi with hi | hi
        · rw [F.fusedCross_eq_zero _ _ (Or.inl hi), zero_smul]
        · rw [F.fusedCross_eq_zero _ _ (Or.inr hi), zero_smul]
    · have l : ∀ i : F.Pt × F.Pt, F.fusedCross (⟨t₂, v⟩, ⟨s₂, u⟩) i •
          (F.carrierBlock P i.1 ⟨s₂, p⟩ * F.carrierBlock P i.2 ⟨t, q⟩) = 0 := by
        intro i
        by_cases hi : i.2.1 = t₂
        · rw [F.carrierBlock_ne P (a := i.2) (b := ⟨t, q⟩) (by rw [hi]; exact ht ∘ Eq.symm),
            Matrix.mul_zero, smul_zero]
        · rw [F.fusedCross_eq_zero _ _ (Or.inr hi), zero_smul]
      have r : ∀ j : F.Pt × F.Pt, F.fusedCross j (⟨s₂, p⟩, ⟨t, q⟩) •
          (F.carrierBlock P ⟨t₂, v⟩ j.1 * F.carrierBlock P ⟨s₂, u⟩ j.2) = 0 := by
        intro j
        by_cases hj : j.1.1 = t
        · rw [F.carrierBlock_ne P (a := ⟨t₂, v⟩) (b := j.1) (by rw [hj]; exact ht ∘ Eq.symm),
            Matrix.zero_mul, smul_zero]
        · rw [F.fusedCross_eq_zero _ _ (Or.inr (Ne.symm hj)), zero_smul]
      simp only [l, r, Finset.sum_const_zero]
  · have l : ∀ i : F.Pt × F.Pt, F.fusedCross (⟨t₂, v⟩, ⟨s₂, u⟩) i •
        (F.carrierBlock P i.1 ⟨s, p⟩ * F.carrierBlock P i.2 ⟨t, q⟩) = 0 := by
      intro i
      by_cases hi : i.1.1 = s₂
      · rw [F.carrierBlock_ne P (a := i.1) (b := ⟨s, p⟩) (by rw [hi]; exact hs ∘ Eq.symm),
          Matrix.zero_mul, smul_zero]
      · rw [F.fusedCross_eq_zero _ _ (Or.inl hi), zero_smul]
    have r : ∀ j : F.Pt × F.Pt, F.fusedCross j (⟨s, p⟩, ⟨t, q⟩) •
        (F.carrierBlock P ⟨t₂, v⟩ j.1 * F.carrierBlock P ⟨s₂, u⟩ j.2) = 0 := by
      intro j
      by_cases hj : j.2.1 = s
      · rw [F.carrierBlock_ne P (a := ⟨s₂, u⟩) (b := j.2) (by rw [hj]; exact hs ∘ Eq.symm),
          Matrix.mul_zero, smul_zero]
      · rw [F.fusedCross_eq_zero _ _ (Or.inl (Ne.symm hj)), zero_smul]
    simp only [l, r, Finset.sum_const_zero]

/-- **A carrier of the family is a carrier of the fused code.** -/
def fusedCarrier : F.fused.Carrier Y where
  pass := fun _ => F.fusedPass P
  unitary := fun _ => (F.fusedPass_magic P).unitary
  magic := fun _ => F.fusedPass_magic P
  braid := fun _ _ => F.fusedPass_braid P

end Carrier

end CodeFamily

end SymPlGH.Evaluation.Frames
