module

public import SymPlGH.Evaluation.Frames.BlockOpening

/-!
# The laws of the merges of the lines of Frobenius codes

See Lemma 13.19 (a nonzero special dagger Frobenius algebra may serve as a code, provided the commutativity
condition holds with its given symmetry; the full frame multiplies slotwise using the symmetries, and its regular
part is `K = OA`; the merges `β_i = m(I ⊗ γ_i)` together identify `F(D_s)` unitarily with `n_s` copies of `K`) and
Section 13 (a code has an orthonormal basis with `μ(e_i ⊗ e_j) = [i = j] e_i` and `η = Σ e_i`).

On the regular algebra `K` in orthonormal coordinates, the merge `z c j` of the line `c` of a code into the slot
`j` is the right multiplication of `K` by the slot image `γ_j(e_c)` of the basis vector `e_c` of the code. With
`m` the product of the codes in the line coordinates, `η` their unit and `κ` their involution
(`e_c^† = Σ_{c'} κ c c' e_{c'}`), the merges satisfy (`LineMerges.FrobLaws`):

* `mul`: two lines merged into one slot, the later one on the left, merge their product,
  `z b j z a j = Σ_c m_{c,(a,b)} z c j` (`γ_j` is multiplicative; right multiplications compose in the reverse
  order);
* `unit`: the unit merges to the identity (`γ_j` is unital);
* `adj`: the adjoint of a merge is the merge of the conjugate line (`γ_j` is compatible with the dagger);
* `counit`: a line merged into every slot gives its counit `ε(e_c) = η_c^*` (on the regular frame
  `Σ_j γ_j = ε(·) 1_K`, checked in the coordinates of the frame algebra, where `Σ_j γ_j(δ_x)` counts the slots of a
  bijective list carrying `x`).

None of these uses commutativity of `K`. The slot readers of a COPY family satisfy them at the COPY product,
the unit `Σ e_c` and the trivial involution (`SlotReaders.frobLaws`).

On a block of lines: the last two lines merged into one slot are their product merged into it
(`FrobLaws.lineProd_mul_last`), the unit merged last is the identity (`FrobLaws.lineProd_unit_last`), the last
line merged into every slot gives its counit (`FrobLaws.lineProd_counit_last`), and a line merged into the slots
of its sort through a numbering of their legs gives its counit (`FrobLaws.sum_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped BigOperators

/-- **The COPY product of the points of a code family** in the point coordinates (Section 13):
`μ(e_a ⊗ e_b) = [a = b] e_a`. -/
def copyLineMul (P : Type) [DecidableEq P] : Matrix P (P × P) ℂ :=
  Matrix.of fun c ab => if ab.1 = c ∧ ab.2 = c then 1 else 0

namespace LineMerges

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (M : LineMerges k P Q)

/-- **The laws of the merges of the lines of special dagger Frobenius codes** (Lemma 13.19): for the product
`m` of the codes in the line coordinates, their unit `η` and their involution `κ`, two lines merged into one
slot (the later one on the left) merge their product, the unit merges to the identity, the adjoint of a merge
is the merge of the conjugate line, and a line merged into every slot gives its counit `η_c^*`. -/
structure FrobLaws (m : Matrix P (P × P) ℂ) (η : P → ℂ) (κ : Matrix P P ℂ) : Prop where
  mul : ∀ a b j, M.z b j * M.z a j = ∑ c, m c (a, b) • M.z c j
  unit : ∀ j, ∑ c, η c • M.z c j = 1
  adj : ∀ c j, (M.z c j)ᴴ = ∑ c', κ c c' • M.z c' j
  counit : ∀ c, ∑ j, M.z c j = star (η c) • (1 : Matrix (Fin k) (Fin k) ℂ)

variable {M} {m : Matrix P (P × P) ℂ} {η : P → ℂ} {κ : Matrix P P ℂ}

/-- **The last two lines merged into one slot are their product merged into it** (Lemma 13.19). -/
theorem FrobLaws.lineProd_mul_last (L : M.FrobLaws m η κ) {p : ℕ} (x : Fin p → P) (js : Fin p → Q)
    (a b : P) (j : Q) :
    M.lineProd (Fin.snoc (Fin.snoc x a) b : Fin (p + 2) → P) (Fin.snoc (Fin.snoc js j) j : Fin (p + 2) → Q) =
      ∑ c, m c (a, b) • M.lineProd (Fin.snoc x c : Fin (p + 1) → P) (Fin.snoc js j : Fin (p + 1) → Q) := by
  rw [M.lineProd_snoc (Fin.snoc (Fin.snoc x a) b : Fin (p + 2) → P)
    (Fin.snoc (Fin.snoc js j) j : Fin (p + 2) → Q)]
  simp only [Fin.snoc_last, Fin.init_snoc]
  rw [M.lineProd_snoc (Fin.snoc x a : Fin (p + 1) → P) (Fin.snoc js j : Fin (p + 1) → Q)]
  simp only [Fin.snoc_last, Fin.init_snoc]
  rw [← Matrix.mul_assoc, L.mul a b j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [M.lineProd_snoc (Fin.snoc x c : Fin (p + 1) → P) (Fin.snoc js j : Fin (p + 1) → Q)]
  simp only [Fin.snoc_last, Fin.init_snoc, Matrix.smul_mul]

/-- **A line merged into the slots of its sort, read through a numbering of their legs, gives its counit**
(Lemma 13.19; the counit of the last line of a block opened at the slots of its legs): when the merge at a slot of
another sort vanishes and the legs of each sort go injectively onto the slots of that sort. -/
theorem FrobLaws.sum_legs (L : M.FrobLaws m η κ) {σ V : Type} [DecidableEq σ] (sortP : P → σ)
    (sortQ : Q → σ) (legs : σ → Finset V) (slotOf : V → Q)
    (zero : ∀ c j, sortP c ≠ sortQ j → M.z c j = 0) (hslot : Function.Injective slotOf)
    (typed : ∀ s v, v ∈ legs s → sortQ (slotOf v) = s) (onto : ∀ j, ∃ u, u ∈ legs (sortQ j) ∧ slotOf u = j)
    (s : σ) (c : P) (hc : sortP c = s) :
    ∑ u ∈ legs s, M.z c (slotOf u) = star (η c) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  classical
  rw [← Finset.sum_image (fun u _ v _ e => hslot e)]
  have himage : (legs s).image slotOf = Finset.univ.filter (fun j => sortQ j = s) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact typed s u hu
    · intro hj
      obtain ⟨u, hu, e⟩ := onto j
      exact ⟨u, hj ▸ hu, e⟩
  rw [himage, Finset.sum_filter, ← L.counit c]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rfl
  · exact (zero c j (by rw [hc]; exact fun e => hj e.symm)).symm

end LineMerges

namespace SlotReaders

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- **The slot readers of a COPY family satisfy the laws of Frobenius merges** at the COPY product, the unit
`Σ e_c` and the trivial involution (Section 13: the points are an orthonormal basis of copied idempotents). -/
theorem frobLaws (S : SlotReaders k P Q) : S.toLineMerges.FrobLaws (copyLineMul P) (fun _ => 1) 1 where
  mul a b j := by
    change S.z b j * S.z a j = ∑ c, copyLineMul P c (a, b) • S.z c j
    rw [S.mul_slot b a j, Finset.sum_eq_single a (fun c _ hc => by simp [copyLineMul, Ne.symm hc]) (by simp)]
    by_cases h : a = b
    · subst h
      simp [copyLineMul]
    · simp [copyLineMul, Ne.symm h]
  unit j := by
    change ∑ c, (1 : ℂ) • S.z c j = 1
    simp only [one_smul]
    exact S.sum j
  adj c j := by
    change (S.z c j)ᴴ = ∑ c', (1 : Matrix P P ℂ) c c' • S.z c' j
    rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [Matrix.one_apply_ne (Ne.symm hc'), zero_smul])
      (by simp)]
    rw [Matrix.one_apply_eq, one_smul, S.herm]
  counit c := by
    change ∑ j, S.z c j = star (1 : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
    rw [star_one, one_smul]
    exact S.sum_slot c

end SlotReaders

end SymPlGH.Evaluation.Frames
