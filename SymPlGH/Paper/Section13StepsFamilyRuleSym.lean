module

public import SymPlGH.Paper.Section13CoordinatesRule

@[expose] public section

attribute [local simp] Function.swap

/-!
# Several label wires: the shared properties and the moves (Lemma 13.17, steps (SP1), (SP2))

The label wires `L_k` of a family are placed in one label set `I` with a kind map `κ : I → σ`, the
labels of the kind `k` being those of `L_k`: a string of the wires is a string of `I` whose labels
have the given kinds. The vector `1_k = ∑_{κ a = k} e_a` of the kind `k` is `onesK κ k`.

`IsSymmetryK κ S s` collects the properties of a map `s` of two places that the proof of Lemma 13.17
uses and that the exchange and the passages of a family share: those of `IsSymmetry S s`, with the
vector `1` replaced by the vectors `1_k` of all kinds. They give `IsSymmetry S s`
(`IsSymmetryK.toSym`), hence the maps `s_ϖ` of permutations (SP1). The generators of the diagrams of
the family are those of one wire with `1` replaced by the `1_k` (`GenK`); each moves past a wire
(`genK_wire`) and through `s_ϖ` (`genK_natural`) (SP2).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyRule

open Equiv SymPlGH.Paper.Coordinates
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {σ : Type} [DecidableEq σ] (κ : I → σ)

/-- The vector `1_k = ∑_{κ a = k} e_a` of the kind `k`. -/
def onesK (k : σ) : Mat I 1 0 := Matrix.of fun y _ => if κ (y 0) = k then 1 else 0

theorem sum_onesK [Fintype σ] : ∑ k, onesK κ k = onesM I := by
  ext y u
  simp [onesK, onesM, Matrix.sum_apply]

/-- The properties of a map `s` of two places shared by the exchange and by the passages of a family:
`s² = 1`, `s^* = s`, the Yang–Baxter relation, `s (1_k ⊗ v) = v ⊗ 1_k` for every kind, the passage law
of `cp^*`, `s cp = cp`, and transparency of the basis vectors of the labels in `S`. -/
structure IsSymmetryK (S : Set I) (s : Mat I 2 2) : Prop where
  square : s * s = 1
  selfAdjoint : sᴴ = s
  braid : juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s * juxt s (1 : Mat I 1 1) =
    juxt (1 : Mat I 1 1) s * juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s
  onesK : ∀ k, s * juxt (onesK κ k) (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) (onesK κ k)
  copyAdj : s * juxt ((cpM I)ᴴ : Mat I 1 2) (1 : Mat I 1 1) =
    juxt (1 : Mat I 1 1) ((cpM I)ᴴ : Mat I 1 2) * juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s
  copy : s * (cpM I) = (cpM I)
  basis : ∀ a ∈ S, s * juxt ((basisM I) a) (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) ((basisM I) a)

variable {κ}

/-- The shared properties of a family give those of one wire, the vector `1` being the sum of the
vectors `1_k`. -/
theorem IsSymmetryK.toSym [Fintype σ] {S : Set I} {s : Mat I 2 2} (hs : IsSymmetryK κ S s) :
    IsSymmetry S s where
  square := hs.square
  selfAdjoint := hs.selfAdjoint
  braid := hs.braid
  ones := by
    rw [← sum_onesK κ, juxt_sum_left, juxt_sum_right, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hs.onesK k
  copyAdj := hs.copyAdj
  copy := hs.copy
  basis := hs.basis

/-- **The generators of the diagrams of a family**: the copying tensor, its adjoint, the vectors `1_k`
of all kinds, their adjoints, the exchange, and the basis vectors of the labels in `S` with their
adjoints. -/
inductive GenK (κ : I → σ) (S : Set I) : ℕ → ℕ → Type
  | cp : GenK κ S 1 2
  | cpAdj : GenK κ S 2 1
  | ones (k : σ) : GenK κ S 0 1
  | onesAdj (k : σ) : GenK κ S 1 0
  | swap : GenK κ S 2 2
  | basis (a : I) (ha : a ∈ S) : GenK κ S 0 1
  | basisAdj (a : I) (ha : a ∈ S) : GenK κ S 1 0

/-- The value of a generator, with `s` for the exchange. -/
def genValK {S : Set I} (s : Mat I 2 2) : {j k : ℕ} → GenK κ S j k → Mat I k j
  | _, _, .cp => (cpM I)
  | _, _, .cpAdj => (cpM I)ᴴ
  | _, _, .ones k => onesK κ k
  | _, _, .onesAdj k => (onesK κ k)ᴴ
  | _, _, .swap => s
  | _, _, .basis a _ => (basisM I) a
  | _, _, .basisAdj a _ => ((basisM I) a)ᴴ

/-- The adjoint generator. -/
def GenK.adj {S : Set I} : {j k : ℕ} → GenK κ S j k → GenK κ S k j
  | _, _, .cp => .cpAdj
  | _, _, .cpAdj => .cp
  | _, _, .ones k => .onesAdj k
  | _, _, .onesAdj k => .ones k
  | _, _, .swap => .swap
  | _, _, .basis a ha => .basisAdj a ha
  | _, _, .basisAdj a ha => .basis a ha

theorem genValK_adj {S : Set I} {s : Mat I 2 2} (hs : sᴴ = s) {j k : ℕ} (g : GenK κ S j k) :
    genValK s g.adj = (genValK s g)ᴴ := by
  cases g <;> simp [genValK, GenK.adj, hs]

variable [Fintype σ] {S : Set I} {s : Mat I 2 2}

theorem IsSymmetryK.onesK' (hs : IsSymmetryK κ S s) (k : σ) :
    s * juxt (1 : Mat I 1 1) (StepsFamilyRule.onesK κ k) =
      juxt (StepsFamilyRule.onesK κ k) (1 : Mat I 1 1) := by
  rw [← hs.onesK k, ← Matrix.mul_assoc, hs.square, Matrix.one_mul]

/-- Every generator moves past a wire (SP2). -/
theorem genK_wire (hs : IsSymmetryK κ S s) {j k : ℕ} (g : GenK κ S j k) :
    symR hs.toSym (bm k 1) * juxt (genValK s g) (1 : Mat I 1 1) =
      juxt (1 : Mat I 1 1) (genValK s g) * symR hs.toSym (bm j 1) := by
  cases g with
  | cp => exact gen_wire hs.toSym Gen.cp
  | cpAdj => exact gen_wire hs.toSym Gen.cpAdj
  | ones k =>
    rw [symR_bm_one_one, symR_bm_zero_one, Matrix.mul_one]
    exact hs.onesK k
  | onesAdj k =>
    rw [symR_bm_one_one, symR_bm_zero_one, Matrix.one_mul]
    have h := congrArg Matrix.conjTranspose (hs.onesK' k)
    rw [Matrix.conjTranspose_mul, juxt_conjTranspose, juxt_conjTranspose, Matrix.conjTranspose_one,
      hs.selfAdjoint] at h
    exact h.symm
  | swap => exact gen_wire hs.toSym Gen.swap
  | basis a ha => exact gen_wire hs.toSym (Gen.basis a ha)
  | basisAdj a ha => exact gen_wire hs.toSym (Gen.basisAdj a ha)

/-- **A generator passes through `s_κ`** (SP2): if `ϰ` carries the places of the generator to adjacent
places in the same order, `g s_ϰ = s_{ϰ'} g` with `ϰ' = natural m' ϰ hϰ`. -/
theorem genK_natural (hs : IsSymmetryK κ S s) {m m' : ℕ} (g : GenK κ S m m') {a b a' b' : ℕ}
    (ϰ : Fin (a + m + b) ≃ Fin (a' + m + b')) (hϰ : ∀ i, ϰ (blk a m b i) = blk a' m b' i) :
    lay a' b' (genValK s g) * symR hs.toSym ϰ =
      symR hs.toSym (natural m' ϰ hϰ) * lay a b (genValK s g) := by
  set χ := (mu m a b).symm.trans (ϰ.trans (mu m a' b')) with hχ
  have hfix : ∀ i : Fin m, χ (Fin.natAdd (a + b) i) = Fin.natAdd (a' + b') i := fun i => by
    simp only [hχ, Equiv.trans_apply]
    rw [← mu_blk m a b i, Equiv.symm_apply_apply, hϰ, mu_blk]
  have W := genK_wire hs g
  have mv := move hs.toSym (genValK s g) W a' b'
  have mv' := move hs.toSym (genValK s g) W a b
  have hlay : lay a' b' (genValK s g) = symR hs.toSym (mu m' a' b').symm *
      (juxt (1 : Mat I (a' + b') (a' + b')) (genValK s g) * symR hs.toSym (mu m a' b')) := by
    rw [← mv, ← Matrix.mul_assoc, symR_symm_mul, Matrix.one_mul]
  have hk : ϰ.trans (mu m a' b') = (mu m a b).trans χ := by
    ext x; simp [hχ]
  have hψ : symR hs.toSym χ = juxt (symR hs.toSym (extract χ hfix)) (1 : Mat I m m) := by
    rw [← symR_sumR, sumR_extract]
  rw [hlay, Matrix.mul_assoc, Matrix.mul_assoc, ← symR_trans, hk, symR_trans, hψ,
    ← Matrix.mul_assoc (juxt 1 (genValK s g)), juxt_mul, Matrix.one_mul, Matrix.mul_one,
    show juxt (symR hs.toSym (extract χ hfix)) (genValK s g) =
      juxt (symR hs.toSym (extract χ hfix)) (1 : Mat I m' m') *
        juxt (1 : Mat I (a + b) (a + b)) (genValK s g)
      by rw [juxt_mul, Matrix.one_mul, Matrix.mul_one],
    ← symR_sumR, Matrix.mul_assoc (symR hs.toSym (sumR _ m')), ← mv', natural]
  simp only [symR_trans, Matrix.mul_assoc]
  rfl

theorem moveK_inv (hs : IsSymmetryK κ S s) {m m' : ℕ} (g : GenK κ S m m') (a b : ℕ) :
    symR hs.toSym (mu m' a b).symm * juxt (1 : Mat I (a + b) (a + b)) (genValK s g) =
      lay a b (genValK s g) * symR hs.toSym (mu m a b).symm := by
  have mv := move hs.toSym (genValK s g) (genK_wire hs g) a b
  calc symR hs.toSym (mu m' a b).symm * juxt (1 : Mat I (a + b) (a + b)) (genValK s g)
      = symR hs.toSym (mu m' a b).symm * (juxt (1 : Mat I (a + b) (a + b)) (genValK s g) *
          symR hs.toSym (mu m a b)) * symR hs.toSym (mu m a b).symm := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, symR_mul_symm, Matrix.mul_one]
    _ = lay a b (genValK s g) * symR hs.toSym (mu m a b).symm := by
        rw [← mv, ← Matrix.mul_assoc, symR_symm_mul, Matrix.one_mul]

end SymPlGH.Paper.StepsFamilyRule
