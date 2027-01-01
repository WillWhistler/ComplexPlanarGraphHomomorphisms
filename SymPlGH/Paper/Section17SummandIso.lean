module

public import SymPlGH.Paper.Section17CoordInner

/-!
# Lemma 17.20, the summands: `x ↦ η_k φ(x)` is an isomorphism from exactly one summand

Let `A` be a finite `*`-superalgebra whose graded blocks (the summands of Lemma 17.19, with units `η_k = z k`) all
have one dimension, and let `φ` be a linear map of `A` that preserves the parities, carries the unit to the unit and
reverses products with the sign `(-1)^(|x||y|)` on homogeneous elements, as the maps `φ` and `φ'` of Lemma 17.20 do.
Then for every summand `k` the map `x ↦ η_k φ(x)` is an isomorphism from exactly one summand onto the summand `k`
that reverses products with the sign, carries the unit to the unit, and is zero on the other summands
(`summands_receive`).

The proof: the kernel of `ψ = η_k φ` is a two-sided ideal stable under the parity (`psi_mul_left_eq_zero`,
`psi_mul_right_eq_zero`); in a block it is zero or everything, because a block is one algebra of all matrices or two
exchanged by the parity (`exists_block_summands_typed`), and a nonzero ideal of an algebra of all matrices contains
its unit (`psi_eq_zero_of_block`). It is not zero on all blocks, since `ψ(1) = η_k`; it is injective on at most one,
since the images of two blocks would both be the summand `k` (the blocks have one dimension), and the product of
elements of two different blocks is zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped BigOperators

variable {A : FinSuperStarAlgebra} (Z : A.EvenBlocks)

/-- **The map `x ↦ η_k φ(x)` is an isomorphism from the summand `j` onto the summand `k`** that carries the unit to
the unit and reverses products of homogeneous elements with the sign `(-1)^(|x||y|)`. -/
def SummandIso (φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ)) (k j : Fin Z.r) : Prop :=
  (∀ y, A.mul (Z.z k) y = y → ∃! x, A.mul (Z.z j) x = x ∧ A.mul (Z.z k) (φ x) = y) ∧
  A.mul (Z.z k) (φ (Z.z j)) = Z.z k ∧
  ∀ x y (bx by' : Bool), A.mul (Z.z j) x = x → A.mul (Z.z j) y = y →
    A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
    A.mul (Z.z k) (φ (A.mul x y)) =
      (if bx && by' then -1 else 1 : ℂ) • A.mul (A.mul (Z.z k) (φ y)) (A.mul (Z.z k) (φ x))

/-- **Every summand receives exactly one summand**: for every summand `k` there is exactly one summand `j` such that
`x ↦ η_k φ(x)` is an isomorphism from `j` onto `k` reversing products with the sign, and it is zero on the other
summands. -/
def SummandsReceive (φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ)) : Prop :=
  ∀ k, ∃! j, SummandIso Z φ k j ∧ ∀ j', j' ≠ j → ∀ x, A.mul (Z.z j') x = x → A.mul (Z.z k) (φ x) = 0

section Lemmas

variable {Z}

theorem z_γ (l : Fin Z.r) : A.γ *ᵥ Z.z l = Z.z l := (Z.central l).1

theorem z_comm (l : Fin Z.r) (y : Fin A.N → ℂ) : A.mul y (Z.z l) = A.mul (Z.z l) y := (Z.central l).2 y

/-- Multiplication by a central idempotent is multiplicative. -/
theorem z_mul_mul (l : Fin Z.r) (a b : Fin A.N → ℂ) :
    A.mul (A.mul (Z.z l) a) (A.mul (Z.z l) b) = A.mul (Z.z l) (A.mul a b) := by
  rw [mul_assoc', ← mul_assoc' a, z_comm l a, mul_assoc', ← mul_assoc' (Z.z l), Z.idem l]

theorem z_mul_γ (l : Fin Z.r) (x : Fin A.N → ℂ) : A.mul (Z.z l) (A.γ *ᵥ x) = A.γ *ᵥ A.mul (Z.z l) x := by
  rw [γ_mul, z_γ]

/-- The even part. -/
def evPart (x : Fin A.N → ℂ) : Fin A.N → ℂ := (2 : ℂ)⁻¹ • (x + A.γ *ᵥ x)

/-- The odd part. -/
def odPart (x : Fin A.N → ℂ) : Fin A.N → ℂ := (2 : ℂ)⁻¹ • (x - A.γ *ᵥ x)

theorem ev_add_od (x : Fin A.N → ℂ) : evPart (A := A) x + odPart x = x := by
  funext i
  simp only [evPart, odPart, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem γ_evPart (x : Fin A.N → ℂ) : A.γ *ᵥ evPart x = (if false then -evPart x else evPart x) := by
  simp only [evPart, Bool.false_eq_true, ite_false, mulVec_smul, mulVec_add, γ_γ, add_comm]

theorem γ_odPart (x : Fin A.N → ℂ) : A.γ *ᵥ odPart x = (if true then -odPart x else odPart x) := by
  simp only [odPart, ite_true, mulVec_smul, mulVec_sub, γ_γ, ← smul_neg, neg_sub]

theorem matCoords_sum {s : ℕ} {ι : Type} (t : Finset ι) (X : ι → Matrix (Fin s) (Fin s) ℂ) :
    matCoords (∑ i ∈ t, X i) = ∑ i ∈ t, matCoords (X i) := by
  funext ab
  simp [matCoords, Finset.sum_apply, Matrix.sum_apply]

/-- A linear map commuting with the parity kills the two parts of an element it kills. -/
theorem parts_eq_zero {f : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ)} (hfγ : ∀ x, f (A.γ *ᵥ x) = A.γ *ᵥ f x)
    {x : Fin A.N → ℂ} (hx : f x = 0) : f (evPart x) = 0 ∧ f (odPart x) = 0 := by
  constructor
  · simp only [evPart, map_smul, map_add, hfγ, hx, mulVec_zero, add_zero, smul_zero]
  · simp only [odPart, map_smul, map_sub, hfγ, hx, mulVec_zero, sub_zero, smul_zero]

variable {f : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ)} (hfγ : ∀ x, f (A.γ *ᵥ x) = A.γ *ᵥ f x)
  (hf : ∀ x y (bx by' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
    f (A.mul x y) = (if bx && by' then -1 else 1 : ℂ) • A.mul (f y) (f x))

include hfγ hf

/-- **The kernel is a left ideal.** -/
theorem psi_mul_left_eq_zero {x : Fin A.N → ℂ} (hx : f x = 0) (a : Fin A.N → ℂ) : f (A.mul a x) = 0 := by
  obtain ⟨h0, h1⟩ := parts_eq_zero hfγ hx
  rw [← ev_add_od a, ← ev_add_od x, A.add_mul, A.mul_add, A.mul_add, map_add, map_add, map_add,
    hf _ _ _ _ (γ_evPart a) (γ_evPart x), hf _ _ _ _ (γ_evPart a) (γ_odPart x),
    hf _ _ _ _ (γ_odPart a) (γ_evPart x), hf _ _ _ _ (γ_odPart a) (γ_odPart x), h0, h1]
  simp [A.zero_mul]

/-- **The kernel is a right ideal.** -/
theorem psi_mul_right_eq_zero {x : Fin A.N → ℂ} (hx : f x = 0) (a : Fin A.N → ℂ) : f (A.mul x a) = 0 := by
  obtain ⟨h0, h1⟩ := parts_eq_zero hfγ hx
  rw [← ev_add_od a, ← ev_add_od x, A.add_mul, A.mul_add, A.mul_add, map_add, map_add, map_add,
    hf _ _ _ _ (γ_evPart x) (γ_evPart a), hf _ _ _ _ (γ_evPart x) (γ_odPart a),
    hf _ _ _ _ (γ_odPart x) (γ_evPart a), hf _ _ _ _ (γ_odPart x) (γ_odPart a), h0, h1]
  simp [A.mul_zero]

/-- **A nonzero element of an algebra of all matrices in the kernel puts the whole algebra in the kernel.** -/
theorem psi_summand_eq_zero {s : ℕ} (S : MatrixSummand A s) {X : Matrix (Fin s) (Fin s) ℂ} (hX : X ≠ 0)
    (h0 : f (S.c *ᵥ matCoords X) = 0) (Y : Matrix (Fin s) (Fin s) ℂ) : f (S.c *ᵥ matCoords Y) = 0 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, X a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (Matrix.ext h)
  have hsingle : ∀ p q, f (S.c *ᵥ matCoords (Matrix.single p q (Y p q))) = 0 := by
    intro p q
    have e : Matrix.single p q (Y p q) =
        Matrix.single p a (1 : ℂ) * X * Matrix.single b q ((X a b)⁻¹ * Y p q) := by
      rw [Matrix.single_mul_mul_single, one_mul, ← mul_assoc, mul_inv_cancel₀ hab, one_mul]
    rw [e, ← S.mul, ← S.mul]
    exact psi_mul_right_eq_zero hfγ hf (psi_mul_left_eq_zero hfγ hf h0 _) _
  rw [Matrix.matrix_eq_sum_single Y, matCoords_sum, Matrix.mulVec_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [matCoords_sum, Matrix.mulVec_sum, map_sum]
  exact Finset.sum_eq_zero fun q _ => hsingle p q

/-- **The kernel meets a block in zero or in the whole block.** -/
theorem psi_eq_zero_of_block (l : Fin Z.r) {x : Fin A.N → ℂ} (hxl : A.mul (Z.z l) x = x) (hx0 : x ≠ 0)
    (hx : f x = 0) {y : Fin A.N → ℂ} (hyl : A.mul (Z.z l) y = y) : f y = 0 := by
  obtain ⟨t, s, S, htype, hsum, -⟩ := exists_block_summands_typed Z l
  -- a summand of the block meets the kernel
  have hx' : x = ∑ i, A.mul (S i).unit x := by rw [← sum_mul, hsum, hxl]
  obtain ⟨i, hi⟩ : ∃ i, A.mul (S i).unit x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (by rw [hx', Finset.sum_eq_zero fun i _ => h i])
  obtain ⟨w, hw⟩ := (S i).range x
  have hw' : A.mul (S i).unit x = (S i).c *ᵥ matCoords (Matrix.of fun a b => w (a, b)) := hw
  have hX : (Matrix.of fun a b => w (a, b)) ≠ 0 := by
    intro h
    rw [h] at hw'
    apply hi
    rw [hw', show matCoords (0 : Matrix (Fin s) (Fin s) ℂ) = 0 from funext fun _ => rfl, Matrix.mulVec_zero]
  have hunit : f (S i).unit = 0 :=
    psi_summand_eq_zero hfγ hf (S i) hX (by rw [← hw']; exact psi_mul_left_eq_zero hfγ hf hx _) 1
  have hz : f (Z.z l) = 0 := by
    rcases htype with ⟨rfl, -, -⟩ | ⟨rfl, -, ε, hε, -, -, -, hu⟩
    · rw [← hsum, Fin.sum_univ_one, show (0 : Fin 1) = i from Subsingleton.elim _ _]
      exact hunit
    · have hγu : f (A.γ *ᵥ (S i).unit) = 0 := by rw [hfγ, hunit, mulVec_zero]
      have hsplit : Z.z l = (S i).unit + A.γ *ᵥ (S i).unit := by
        rcases hu i with e | e <;>
        · rw [e]
          simp only [mulVec_smul, mulVec_add, mulVec_sub, z_γ, hε]
          funext j
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
          ring
      rw [hsplit, map_add, hunit, hγu, add_zero]
  rw [← hyl]
  exact psi_mul_right_eq_zero hfγ hf hz y

end Lemmas

section Dimension

variable {Z}

/-- The coordinate space of a block, the range of its isometry. -/
abbrev blockSpace (l : Fin Z.r) : Submodule ℂ (Fin A.N → ℂ) := LinearMap.range (Matrix.toLin' (Z.V l))

theorem mem_blockSpace (l : Fin Z.r) (x : Fin A.N → ℂ) : x ∈ blockSpace l ↔ A.mul (Z.z l) x = x := by
  have hP : ∀ y, Z.V l *ᵥ ((Z.V l)ᴴ *ᵥ y) = A.mul (Z.z l) y := fun y => by
    rw [Matrix.mulVec_mulVec, Z.range l, leftMat_mulVec]
  constructor
  · rintro ⟨w, rfl⟩
    rw [Matrix.toLin'_apply, ← hP]
    congr 1
    rw [Matrix.mulVec_mulVec, Z.iso l, Matrix.one_mulVec]
  · intro h
    exact ⟨(Z.V l)ᴴ *ᵥ x, by rw [Matrix.toLin'_apply, hP, h]⟩

theorem finrank_blockSpace (l : Fin Z.r) : Module.finrank ℂ (blockSpace l) = Z.k l := by
  have hinj : Function.Injective (Matrix.toLin' (Z.V l)) := by
    intro v w h
    have := congrArg (fun y => (Z.V l)ᴴ *ᵥ y) h
    simpa only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Z.iso l, Matrix.one_mulVec] using this
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

end Dimension

/-- **Lemma 17.20, the summands.** Let the graded blocks of `A` (the summands, with units `η_k = z k`) all have
one dimension `K`, and let `φ` be a linear map of `A` that preserves the parities, reverses products of
homogeneous elements with the sign `(-1)^(|x||y|)` and carries the unit to the unit. Then for every summand `k`
the map `x ↦ η_k φ(x)` is an isomorphism from exactly one summand onto the summand `k` that reverses products with
the sign, and it is zero on the other summands. -/
theorem summands_receive {K : ℕ} (hK : ∀ l, Z.k l = K) (φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ))
    (hγ : ∀ x, φ (A.γ *ᵥ x) = A.γ *ᵥ φ x)
    (hanti : ∀ x y (bx by' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
      φ (A.mul x y) = (if bx && by' then -1 else 1 : ℂ) • A.mul (φ y) (φ x))
    (hu : φ A.u = A.u) : SummandsReceive Z φ := by
  intro k
  set ψ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ) := (A.mulLeft (Z.z k)).comp φ with hψdef
  have hψ : ∀ x, ψ x = A.mul (Z.z k) (φ x) := fun x => rfl
  have hψγ : ∀ x, ψ (A.γ *ᵥ x) = A.γ *ᵥ ψ x := fun x => by rw [hψ, hψ, hγ, z_mul_γ]
  have hψanti : ∀ x y (bx by' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
      ψ (A.mul x y) = (if bx && by' then -1 else 1 : ℂ) • A.mul (ψ y) (ψ x) := by
    intro x y bx by' hx hy
    rw [hψ, hψ, hψ, hanti x y bx by' hx hy, A.mul_smul, z_mul_mul]
  have hψk : ∀ x, A.mul (Z.z k) (ψ x) = ψ x := fun x => by rw [hψ, ← mul_assoc', Z.idem]
  have hψu : ψ A.u = Z.z k := by rw [hψ, hu, mul_one']
  -- on each block: zero or injective
  have hzero_or : ∀ j, (∀ x, A.mul (Z.z j) x = x → ψ x = 0) ∨
      (∀ x, A.mul (Z.z j) x = x → ψ x = 0 → x = 0) := by
    intro j
    by_cases h : ∃ x, A.mul (Z.z j) x = x ∧ x ≠ 0 ∧ ψ x = 0
    · obtain ⟨x, hxj, hx0, hx⟩ := h
      exact Or.inl fun y hy => psi_eq_zero_of_block hψγ hψanti j hxj hx0 hx hy
    · push Not at h
      exact Or.inr fun x hx h0 => by_contra fun hne => h x hx hne h0
  -- an injective block maps onto the summand `k`
  have honto : ∀ j, (∀ x, A.mul (Z.z j) x = x → ψ x = 0 → x = 0) →
      ∀ y, A.mul (Z.z k) y = y → ∃! x, A.mul (Z.z j) x = x ∧ ψ x = y := by
    intro j hinj y hy
    let g : blockSpace (Z := Z) j →ₗ[ℂ] blockSpace (Z := Z) k :=
      (ψ.domRestrict (blockSpace j)).codRestrict (blockSpace k)
        (fun x => (mem_blockSpace k _).mpr (hψk x))
    have hg : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h1 : ψ x = 0 := congrArg Subtype.val hx
      exact Subtype.ext (hinj x ((mem_blockSpace j x).mp x.2) h1)
    have hgs : Function.Surjective g :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_blockSpace, finrank_blockSpace, hK, hK])).mp hg
    obtain ⟨x, hx⟩ := hgs ⟨y, (mem_blockSpace k y).mpr hy⟩
    refine ⟨x, ⟨(mem_blockSpace j x).mp x.2, congrArg Subtype.val hx⟩, fun x' ⟨hx'j, hx'y⟩ => ?_⟩
    have := hinj (x' - x) (by rw [A.mul_sub, hx'j, (mem_blockSpace j x).mp x.2])
      (by rw [map_sub, hx'y]; exact sub_eq_zero.mpr (congrArg Subtype.val hx).symm)
    exact (sub_eq_zero.mp this)
  -- the unit: some block is not killed
  have hsumψ : ∑ j, ψ (Z.z j) = Z.z k := by rw [← map_sum, Z.sum, hψu]
  obtain ⟨j, hj⟩ : ∃ j, ψ (Z.z j) ≠ 0 := by
    by_contra h
    push Not at h
    exact Z.ne k (by rw [← hsumψ]; exact Finset.sum_eq_zero fun j _ => h j)
  have hjinj : ∀ x, A.mul (Z.z j) x = x → ψ x = 0 → x = 0 :=
    (hzero_or j).resolve_left fun h => hj (h _ (Z.idem j))
  -- every other block is killed
  have hothers : ∀ j', j' ≠ j → ∀ x, A.mul (Z.z j') x = x → ψ x = 0 := by
    intro j' hj'
    refine (hzero_or j').resolve_right fun hinj' => ?_
    obtain ⟨x₁, ⟨hx₁, hψ₁⟩, -⟩ := honto j hjinj (Z.z k) (Z.idem k)
    obtain ⟨x₂, ⟨hx₂, hψ₂⟩, -⟩ := honto j' hinj' (Z.z k) (Z.idem k)
    have hev : ∀ l x, A.mul (Z.z l) x = x → ψ x = Z.z k →
        A.mul (Z.z l) (evPart x) = evPart x ∧ ψ (evPart x) = Z.z k := by
      intro l x hx hψx
      refine ⟨?_, ?_⟩
      · simp only [evPart, A.mul_smul, A.mul_add, z_mul_γ, hx]
      · simp only [evPart, map_smul, map_add, hψγ, hψx, z_γ]
        funext i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
    obtain ⟨he₁, hψe₁⟩ := hev j x₁ hx₁ hψ₁
    obtain ⟨he₂, hψe₂⟩ := hev j' x₂ hx₂ hψ₂
    have hprod : A.mul (evPart x₁) (evPart x₂) = 0 := by
      rw [← he₁, ← he₂, mul_assoc', ← mul_assoc' (evPart x₁), z_comm j', mul_assoc', ← mul_assoc' (Z.z j),
        Z.orth, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hj')), A.zero_mul]
    have h := hψanti _ _ false false (γ_evPart x₁) (γ_evPart x₂)
    rw [hprod, map_zero, hψe₁, hψe₂, Z.idem k] at h
    exact Z.ne k (by simpa using h.symm)
  refine ⟨j, ⟨⟨fun y hy => honto j hjinj y hy, ?_, fun x y bx by' _ _ hx hy => hψanti x y bx by' hx hy⟩,
    hothers⟩, fun j₂ hj₂ => ?_⟩
  · change ψ (Z.z j) = Z.z k
    rw [← hsumψ, Finset.sum_eq_single j (fun j' _ hj' => hothers j' hj' _ (Z.idem j')) (by simp)]
  · by_contra hne
    have h1 : ψ (Z.z j₂) = Z.z k := hj₂.1.2.1
    rw [hothers j₂ hne _ (Z.idem j₂)] at h1
    exact Z.ne k h1.symm

/-- **The clause on the summands, added to maps with the properties of Lemma 17.20**: given maps `φ` and `φ'` with
properties `D`, `D'`, even, reversing products with the sign and carrying the unit to the unit, and a further fact
`C`, the same maps satisfy, when the blocks have the one dimension `Dk`, the clause on the summands. -/
theorem summandsReceive_extend (Dk : ℕ) {D D' : ((Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ)) → Prop} {C : Prop}
    (h : (∃ φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ), D φ ∧ (∀ x, φ (A.γ *ᵥ x) = A.γ *ᵥ φ x) ∧
        (∀ x x' (bx bx' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ x' = (if bx' then -x' else x') →
          φ (A.mul x x') = (if bx && bx' then -1 else 1 : ℂ) • A.mul (φ x') (φ x)) ∧ φ A.u = A.u) ∧
      (∃ φ' : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ), D' φ' ∧ (∀ x, φ' (A.γ *ᵥ x) = A.γ *ᵥ φ' x) ∧
        (∀ x x' (bx bx' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ x' = (if bx' then -x' else x') →
          φ' (A.mul x x') = (if bx && bx' then -1 else 1 : ℂ) • A.mul (φ' x') (φ' x)) ∧ φ' A.u = A.u) ∧ C) :
    (∃ φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ), D φ ∧ (∀ x, φ (A.γ *ᵥ x) = A.γ *ᵥ φ x) ∧
        (∀ x x' (bx bx' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ x' = (if bx' then -x' else x') →
          φ (A.mul x x') = (if bx && bx' then -1 else 1 : ℂ) • A.mul (φ x') (φ x)) ∧ φ A.u = A.u ∧
        ((∀ l, Z.k l = Dk) → SummandsReceive Z φ)) ∧
      (∃ φ' : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ), D' φ' ∧ (∀ x, φ' (A.γ *ᵥ x) = A.γ *ᵥ φ' x) ∧
        (∀ x x' (bx bx' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ x' = (if bx' then -x' else x') →
          φ' (A.mul x x') = (if bx && bx' then -1 else 1 : ℂ) • A.mul (φ' x') (φ' x)) ∧ φ' A.u = A.u ∧
        ((∀ l, Z.k l = Dk) → SummandsReceive Z φ')) ∧ C := by
  obtain ⟨⟨φ, h1, h2, h3, h4⟩, ⟨φ', g1, g2, g3, g4⟩, hc⟩ := h
  exact ⟨⟨φ, h1, h2, h3, h4, fun hk => summands_receive Z hk φ h2 h3 h4⟩,
    ⟨φ', g1, g2, g3, g4, fun hk => summands_receive Z hk φ' g2 g3 g4⟩, hc⟩

end SymPlGH.Paper.Section17
