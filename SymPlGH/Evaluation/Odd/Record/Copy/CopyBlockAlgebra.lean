module

public import SymPlGH.Evaluation.Odd.Fine.OpenedRightMirror
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage

/-!
# (C2) at the copies from the laws at the bundle copies: the block algebra (Section 15)

Lemmas 13.19 and 15.16.

A bundle copy `i^B` splits into the copies `i_c = M_cᴴ i^B` along isometries `M_c` with orthogonal ranges summing to
the identity (the merges of the other pairs). The facts about one copy that are linear in the copy hold copy by copy;
those that are quadratic in the copy (the isometry of the passage on the range of the copy, the right
multiplications carried to left-linear maps) hold at the bundle copy. The block algebra passes the quadratic facts to
the copies:

* `block_fix`: **a passage that is, on the columns of `V`, the block sum of the frame passage after the maps `K_c` and
  isometric there** has `K_cᴴ K_c` fixing the blocks `N_cᴴ V`, when every `K_cᴴ K_c` is idempotent;
* `block_mirror`: **`mirror_of_openedRight` for a family of maps `Ψ_c`** whose right multiplications are carried to
  blocks commuting with `T`;
* `c2_copy_of_block`: **(C2) at a copy from the passage of the bundle copy** compressed to the copy.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

namespace RNatCell

section BlockAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- An orthonormal family absorbs its sum: `N_cᴴ Σ_c' N_c' A_c' = A_c`. -/
theorem orth_mul_sum {A B C : Type} [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq ι] (Ns : ι → Matrix A B ℂ)
    (hNs : ∀ c c', (Ns c)ᴴ * Ns c' = if c = c' then 1 else 0) (Af : ι → Matrix B C ℂ) (c : ι) :
    (Ns c)ᴴ * ∑ c', Ns c' * Af c' = Af c := by
  rw [Matrix.mul_sum, Fintype.sum_eq_single c (fun b hb => by rw [← Matrix.mul_assoc, hNs]; simp [Ne.symm hb]),
    ← Matrix.mul_assoc, hNs]
  simp

/-- **The block fix** (Section 15): if, on the columns of `V`, the passage `G` is the block sum
`Σ_c M_c Bc K_c N_cᴴ` of the isometry `Bc` after the maps `K_c` along orthonormal families `M`, `N`, and `G` is
isometric on the columns of `V`, then every idempotent `K_cᴴ K_c` fixes the block `N_cᴴ V`. -/
theorem block_fix {Rb R T Sb S Nn : Type} [Fintype Rb] [DecidableEq Rb] [Fintype R] [DecidableEq R] [Fintype T]
    [DecidableEq T] [Fintype Sb] [DecidableEq Sb] [Fintype S] [DecidableEq S] [Fintype Nn]
    (Ms : ι → Matrix Rb R ℂ) (hMs : ∀ c c', (Ms c)ᴴ * Ms c' = if c = c' then 1 else 0)
    (Ns : ι → Matrix Sb S ℂ) (hNs : ∀ c c', (Ns c)ᴴ * Ns c' = if c = c' then 1 else 0)
    (Bc : Matrix R T ℂ) (hB : Bcᴴ * Bc = 1) (Km : ι → Matrix T S ℂ)
    (hQ : ∀ c, (Km c)ᴴ * Km c * ((Km c)ᴴ * Km c) = (Km c)ᴴ * Km c)
    (Gb : Matrix Rb Sb ℂ) (V : Matrix Sb Nn ℂ)
    (hG : Gb * V = (∑ c, Ms c * Bc * Km c * (Ns c)ᴴ) * V)
    (hiso : (Gb * V)ᴴ * (Gb * V) = Vᴴ * V) (Vc : ι → Matrix S Nn ℂ) (hV : ∀ c, (Ns c)ᴴ * V = Vc c) (c : ι) :
    (Km c)ᴴ * Km c * Vc c = Vc c := by
  rw [← hV c]
  let Bcb : Matrix Rb (ι × T) ℂ := Matrix.of fun r p => (Ms p.1 * Bc) r p.2
  let Kb : Matrix (ι × T) Sb ℂ := Matrix.of fun p s => (Km p.1 * (Ns p.1)ᴴ) p.2 s
  have hBK : Bcb * Kb = ∑ c, Ms c * Bc * Km c * (Ns c)ᴴ := by
    ext r s
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show Ms c * Bc * Km c * (Ns c)ᴴ = (Ms c * Bc) * (Km c * (Ns c)ᴴ) by simp only [Matrix.mul_assoc],
      Matrix.mul_apply]
    rfl
  have key : ∀ c c', (Ms c * Bc)ᴴ * (Ms c' * Bc) = if c = c' then 1 else 0 := by
    intro c c'
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Ms c)ᴴ, hMs]
    by_cases h : c = c'
    · simp [h, hB]
    · simp [h]
  have hBb : Bcbᴴ * Bcb = 1 := by
    ext ⟨c, t⟩ ⟨c', t'⟩
    have e' : (Bcbᴴ * Bcb) (c, t) (c', t') = ((Ms c * Bc)ᴴ * (Ms c' * Bc)) t t' := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rfl
    rw [e', key]
    by_cases h : c = c'
    · subst h; simp [Matrix.one_apply]
    · simp [h]
  have hKK : Kbᴴ * Kb = ∑ c, Ns c * ((Km c)ᴴ * Km c) * (Ns c)ᴴ := by
    ext s s'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : Ns c * ((Km c)ᴴ * Km c) * (Ns c)ᴴ = (Km c * (Ns c)ᴴ)ᴴ * (Km c * (Ns c)ᴴ) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_apply]
    rfl
  have hA2 : ∀ c' c, Ns c' * ((Km c')ᴴ * Km c') * (Ns c')ᴴ * (Ns c * ((Km c)ᴴ * Km c) * (Ns c)ᴴ) =
      if c' = c then Ns c' * ((Km c')ᴴ * Km c') * (Ns c')ᴴ else 0 := by
    intro c' c
    have e : Ns c' * ((Km c')ᴴ * Km c') * (Ns c')ᴴ * (Ns c * ((Km c)ᴴ * Km c) * (Ns c)ᴴ) =
        Ns c' * ((Km c')ᴴ * Km c') * ((Ns c')ᴴ * Ns c) * ((Km c)ᴴ * Km c) * (Ns c)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [e, hNs]
    by_cases h : c' = c
    · subst h
      simp only [ite_true, Matrix.mul_one]
      rw [Matrix.mul_assoc (Ns c'), hQ c']
    · simp [h]
  have hQb : Kbᴴ * Kb * (Kbᴴ * Kb) = Kbᴴ * Kb := by
    rw [hKK, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Matrix.mul_sum]
    simp only [hA2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hfix := fix_of_cable_iso Gb Bcb Kb V (by rw [hG, hBK]) hiso hBb hQb
  have hN : (Ns c)ᴴ * (Kbᴴ * Kb) = (Km c)ᴴ * Km c * (Ns c)ᴴ := by
    rw [hKK]
    simp only [Matrix.mul_assoc]
    exact orth_mul_sum Ns hNs (fun c' => (Km c')ᴴ * (Km c' * (Ns c')ᴴ)) c
  calc (Km c)ᴴ * Km c * ((Ns c)ᴴ * V) = (Ns c)ᴴ * (Kbᴴ * Kb) * V := by rw [hN]; simp only [Matrix.mul_assoc]
    _ = (Ns c)ᴴ * V := by rw [Matrix.mul_assoc, hfix]

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

include laws in
/-- **The mirror for a family of maps** (Lemma 15.16): `Fine.mirror_of_openedRight` at the map with
the rows of every `Ψ_c`, for `Ê` natural for the opened right actions, right multiplications of a generating set
carried to blocks `ρ_(c c')` commuting with `T`, and the unit column at every `c`. -/
theorem block_mirror (c : Matrix (Y × X) (X × Y) ℂ) (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (Ψ : ι → Matrix Z (Y × X) ℂ) (T : Matrix Z Z ℂ) (Eh : Matrix (X × Y) (X × Y) ℂ)
    (hN : ∀ t : regularAlg m laws, Eh * openedRight m η c (t : Matrix X X ℂ) = openedRight m η c t * Eh)
    (S : Set (regularAlg m laws)) (hgen : Algebra.adjoin ℂ S = ⊤)
    (hS : ∀ t ∈ S, ∃ ρ : ι → ι → Matrix Z Z ℂ,
      (∀ c₁, Ψ c₁ * Fine.besideRight (Y := Y) m η (t : Matrix X X ℂ) = ∑ c₂, ρ c₁ c₂ * Ψ c₂) ∧
        ∀ c₁ c₂, T * ρ c₁ c₂ = ρ c₁ c₂ * T)
    (h0 : ∀ c₁, T * Ψ c₁ * ((1 : Matrix Y Y ℂ) ⊗ₖ η) = Ψ c₁ * c * Eh * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ η))
    (c₁ : ι) :
    T * (Ψ c₁ * c) = Ψ c₁ * c * Eh := by
  let Ψb : Matrix (ι × Z) (Y × X) ℂ := Matrix.of fun p y => Ψ p.1 p.2 y
  let Tb : Matrix (ι × Z) (ι × Z) ℂ := Matrix.of fun p q => if p.1 = q.1 then T p.2 q.2 else 0
  have hrow : ∀ {W' : Type} [Fintype W'] (A : Matrix (Y × X) W' ℂ) (c₀ : ι) (z : Z) (w : W'),
      (Ψb * A) (c₀, z) w = (Ψ c₀ * A) z w := by
    intro W' _ A c₀ z w
    simp only [Ψb, Matrix.mul_apply, Matrix.of_apply]
  have hT : ∀ {W' : Type} [Fintype W'] (B : Matrix (ι × Z) W' ℂ) (c₀ : ι) (z : Z) (w : W'),
      (Tb * B) (c₀, z) w = ∑ z', T z z' * B (c₀, z') w := by
    intro W' _ B c₀ z w
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single c₀ (fun b hb => by
      simp [Tb, Ne.symm hb])]
    simp [Tb]
  have hTr : ∀ {W' : Type} [Fintype W'] (B : Matrix W' (ι × Z) ℂ) (w : W') (c₀ : ι) (z : Z),
      (B * Tb) w (c₀, z) = ∑ z', B w (c₀, z') * T z' z := by
    intro W' _ B w c₀ z
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single c₀ (fun b hb => by
      simp [Tb, hb])]
    simp [Tb]
  have hSb : ∀ t ∈ S, Fine.MirrorCarried m η Ψb Tb (t : Matrix X X ℂ) := by
    intro t ht
    obtain ⟨ρ, h1, h2⟩ := hS t ht
    let ρb : Matrix (ι × Z) (ι × Z) ℂ := Matrix.of fun p q => ρ p.1 q.1 p.2 q.2
    refine ⟨ρb, ?_, ?_⟩
    · ext ⟨c₀, z⟩ y
      rw [hrow, h1, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Matrix.mul_apply]
      rfl
    · ext ⟨c₀, z⟩ ⟨c₂, z₂⟩
      rw [hT, hTr]
      have e := congrFun (congrFun (h2 c₀ c₂) z) z₂
      rw [Matrix.mul_apply, Matrix.mul_apply] at e
      exact e
  have h0b : Tb * Ψb * ((1 : Matrix Y Y ℂ) ⊗ₖ η) = Ψb * c * Eh * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ η) := by
    ext ⟨c₀, z⟩ u
    have e := congrFun (congrFun (h0 c₀) z) u
    have l : (Tb * Ψb * ((1 : Matrix Y Y ℂ) ⊗ₖ η)) (c₀, z) u =
        (T * Ψ c₀ * ((1 : Matrix Y Y ℂ) ⊗ₖ η)) z u := by
      rw [Matrix.mul_assoc, hT, Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [hrow]
    have r : (Ψb * c * Eh * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ η)) (c₀, z) u =
        (Ψ c₀ * c * Eh * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ η)) z u := by
      simp only [Matrix.mul_assoc]
      exact hrow _ c₀ z u
    rw [l, r, e]
  have h := Fine.mirror_of_openedRight laws c cu cu' Ψb Tb Eh hN S hgen hSb h0b
  ext z y
  have e := congrFun (congrFun h (c₁, z)) y
  rw [hT] at e
  have l : (T * (Ψ c₁ * c)) z y = ∑ z', T z z' * (Ψb * c) (c₁, z') y := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [hrow]
  have r : (Ψb * c * Eh) (c₁, z) y = (Ψ c₁ * c * Eh) z y := by
    simp only [Matrix.mul_assoc]
    exact hrow _ c₁ z y
  rw [l, e, r]

end BlockAlgebra

section CopyBlock

variable {P Pb K Xc T W : Type} [Fintype P] [DecidableEq P] [Fintype Pb] [DecidableEq Pb] [Fintype K]
  [DecidableEq K] [Fintype Xc] [DecidableEq Xc] [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]

/-- **(C2) at a copy from the passage of the bundle copy compressed to the copy** (Section 15): if the
compressed passage `Gc` carries the bundle copy `i^B` to the copy `i_c` along the passage `c`, on the columns of
`(i^B ⊗ 1) Ê` it is the frame passage `Bc` after `K` on `(i_c ⊗ 1) Ê`, the cable `L Bcᴴ` kills `Gc (i^B ⊗ 1)(1 - Ê)`,
`L K` is `E` on the columns of `(i_c ⊗ 1) Ê` and `E` is carried to the projection `Ê`, then the cable `L Bcᴴ`
satisfies (C2) at the copy `i_c`. -/
theorem c2_copy_of_block (L : Matrix (P × Xc) (T × (Xc × W)) ℂ) (Bc : Matrix (Xc × P) (T × (Xc × W)) ℂ)
    (Gc : Matrix (Xc × P) (Pb × Xc) ℂ) (Km : Matrix (T × (Xc × W)) (P × Xc) ℂ) (iB : Matrix Pb K ℂ)
    (ic : Matrix P K ℂ) (c : Matrix (Xc × K) (K × Xc) ℂ) (E : Matrix (P × Xc) (P × Xc) ℂ)
    (Eh : Matrix (K × Xc) (K × Xc) ℂ) (hu : c * cᴴ = 1)
    (hA : Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) = ((1 : Matrix Xc Xc ℂ) ⊗ₖ ic) * c) (hB : Bcᴴ * Bc = 1)
    (hG : Gc * ((iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh) = Bc * Km * ((ic ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh))
    (hOff : L * Bcᴴ * Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (1 - Eh) = 0)
    (hK : L * Km * ((ic ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh) = E * ((ic ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh))
    (hE : E * (ic ⊗ₖ (1 : Matrix Xc Xc ℂ)) = (ic ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh) (hEE : Eh * Eh = Eh) :
    L * Bcᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ ic) = (ic ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh * cᴴ := by
  have h1 : L * Bcᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ ic) = L * Bcᴴ * Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) * cᴴ := by
    rw [← Matrix.mul_one (L * Bcᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ ic)), ← hu, ← Matrix.mul_assoc,
      Matrix.mul_assoc (L * Bcᴴ) _ c, ← hA]
    simp only [Matrix.mul_assoc]
  have h2 : L * Bcᴴ * Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      L * Bcᴴ * Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh := by
    have e := hOff
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at e
    exact e
  have h3 : L * Bcᴴ * Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh = (ic ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh := by
    calc L * Bcᴴ * Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh
        = L * Bcᴴ * (Gc * ((iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh)) := by simp only [Matrix.mul_assoc]
      _ = L * (Bcᴴ * Bc) * Km * ((ic ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh) := by
        rw [hG]; simp only [Matrix.mul_assoc]
      _ = E * ((ic ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh) := by rw [hB, Matrix.mul_one, hK]
      _ = (ic ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh := by rw [← Matrix.mul_assoc, hE, Matrix.mul_assoc, hEE]
  rw [h1, h2, h3]

/-- **The old cable kills the complement of the lift at a copy of the bundle copy**: from a projection `Rl` absorbed
by `L` and the mirror `Rl Bcᴴ (1 ⊗ i_c) c = Bcᴴ (1 ⊗ i_c) c Ê`, when `Gc (i^B ⊗ 1) = (1 ⊗ i_c) c`. -/
theorem off_of_block (L : Matrix (P × Xc) (T × (Xc × W)) ℂ) (Bc : Matrix (Xc × P) (T × (Xc × W)) ℂ)
    (Gc : Matrix (Xc × P) (Pb × Xc) ℂ) (iB : Matrix Pb K ℂ) (ic : Matrix P K ℂ) (c : Matrix (Xc × K) (K × Xc) ℂ)
    (Eh : Matrix (K × Xc) (K × Xc) ℂ) (Rl : Matrix (T × (Xc × W)) (T × (Xc × W)) ℂ)
    (hA : Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) = ((1 : Matrix Xc Xc ℂ) ⊗ₖ ic) * c) (hL : L * Rl = L)
    (hM : Rl * (Bcᴴ * (((1 : Matrix Xc Xc ℂ) ⊗ₖ ic) * c)) = Bcᴴ * (((1 : Matrix Xc Xc ℂ) ⊗ₖ ic) * c) * Eh)
    (hEE : Eh * Eh = Eh) :
    L * Bcᴴ * Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (1 - Eh) = 0 := by
  have h1 : L * Bcᴴ * Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      L * Bcᴴ * (((1 : Matrix Xc Xc ℂ) ⊗ₖ ic) * c) * Eh := by
    calc L * Bcᴴ * Gc * (iB ⊗ₖ (1 : Matrix Xc Xc ℂ))
        = L * Rl * (Bcᴴ * (((1 : Matrix Xc Xc ℂ) ⊗ₖ ic) * c)) := by
          rw [hL, Matrix.mul_assoc (L * Bcᴴ), hA]; simp only [Matrix.mul_assoc]
      _ = L * Bcᴴ * (((1 : Matrix Xc Xc ℂ) ⊗ₖ ic) * c) * Eh := by
          rw [Matrix.mul_assoc L Rl, hM]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc _ Eh Eh, hEE, sub_self]

end CopyBlock

section CarriedBlock

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Xc P Pb K Z : Type} [Fintype Xc] [DecidableEq Xc] [Fintype P]
  [DecidableEq P] [Fintype Pb] [DecidableEq Pb] [Fintype K] [DecidableEq K] [Fintype Z]

omit [DecidableEq ι] in
/-- **A right multiplication carried by the bundle copy to `σ` is carried by its copies to the blocks of `σ`**:
`M_cᴴ i^B R = Σ_c' (M_cᴴ σ M_c') (M_c'ᴴ i^B)` when `i^B R = σ i^B` and the ranges of the `M_c'` sum to the
identity. -/
theorem copy_mul_block (Ms : ι → Matrix Pb P ℂ) (hsum : ∑ c, Ms c * (Ms c)ᴴ = 1) (iB : Matrix Pb K ℂ)
    (σ : Matrix Pb Pb ℂ) (R : Matrix K K ℂ) (hc : iB * R = σ * iB) (c₁ : ι) :
    (Ms c₁)ᴴ * iB * R = ∑ c₂, ((Ms c₁)ᴴ * σ * Ms c₂) * ((Ms c₂)ᴴ * iB) := by
  have e : σ * iB = ∑ c₂, σ * Ms c₂ * ((Ms c₂)ᴴ * iB) := by
    calc σ * iB = σ * ((∑ c, Ms c * (Ms c)ᴴ) * iB) := by rw [hsum, Matrix.one_mul]
      _ = _ := by
        rw [Matrix.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, hc, e, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  simp only [Matrix.mul_assoc]

/-- **The blocks carried through the passage beside the word**: `Bᴴ (1 ⊗ i_c) (1 ⊗ R) = Σ_c' (Bᴴ (1 ⊗ σ_(c c')) B)
(Bᴴ (1 ⊗ i_c'))` when `i_c R = Σ_c' σ_(c c') i_c'` and `B Bᴴ = 1`. -/
theorem carried_block (B : Matrix (Xc × P) Z ℂ) (hB : B * Bᴴ = 1) (ic : ι → Matrix P K ℂ) (R : Matrix K K ℂ)
    (σ' : ι → ι → Matrix P P ℂ) (h : ∀ c₁, ic c₁ * R = ∑ c₂, σ' c₁ c₂ * ic c₂) (c₁ : ι) :
    Bᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ ic c₁) * ((1 : Matrix Xc Xc ℂ) ⊗ₖ R) =
      ∑ c₂, Bᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ σ' c₁ c₂) * B * (Bᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ ic c₂)) := by
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, h c₁]
  have e : (1 : Matrix Xc Xc ℂ) ⊗ₖ ∑ c₂, σ' c₁ c₂ * ic c₂ = ∑ c₂, (1 : Matrix Xc Xc ℂ) ⊗ₖ (σ' c₁ c₂ * ic c₂) := by
    ext ⟨a, p⟩ ⟨b, k⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [e, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [show Bᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ σ' c₁ c₂) * B * (Bᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ ic c₂)) =
      Bᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ σ' c₁ c₂) * (B * Bᴴ) * ((1 : Matrix Xc Xc ℂ) ⊗ₖ ic c₂) by
    simp only [Matrix.mul_assoc], hB, Matrix.mul_one, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype Xc] [DecidableEq Xc] [DecidableEq P] [DecidableEq Pb] [DecidableEq K] in
/-- Reassociation of a product of five matrices. -/
theorem mul_assoc_five {A₁ A₂ A₃ A₄ A₅ A₆ : Type} [Fintype A₂] [Fintype A₃] [Fintype A₄] [Fintype A₅]
    (A : Matrix A₁ A₂ ℂ) (B : Matrix A₂ A₃ ℂ) (K : Matrix A₃ A₄ ℂ) (N : Matrix A₄ A₅ ℂ) (V : Matrix A₅ A₆ ℂ) :
    A * (B * K * (N * V)) = A * B * K * N * V := by
  simp only [Matrix.mul_assoc]

end CarriedBlock

end RNatCell

end SymPlGH.Evaluation.Odd.Record
