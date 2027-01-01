module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Statement
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.Reduction

/-!
# Coordinates for a graded product of factors with group bases (Lemma 15.21(c))

Let `S = (r, par)` be a nonzero graded space, and let `X_1, …, X_m` be graded-simple graded unital
`*`-subalgebras of `End S`, pairwise supercommuting, whose graded tensor product is `End S`: their
ordered products span `End S` and the product of their dimensions is `(dim S)²`. The factors may be
of either graded-simple type, and nothing ties them to one point. Let each `X_i` carry a basis of
homogeneous unitaries `u^{(i)}_g` indexed by a finite abelian group, multiplying by the group law up to
scalars (`LabelledProd.FactorBasis`, spanning `X_i`).

`factorCoordinates`: there are coordinates of `S` in a finite abelian group `H ⊆ (ZMod M)^rank`,
reached by a unitary change of basis with algebraic entries to homogeneous vectors whose parity is an
affine function of the coordinates, such that every nonzero vector `v` for which every graded product
`∏_i u^{(i)}_{g_i}` has expectation of modulus `0` or `‖v‖²` is, in the new basis, a nonzero scalar
times the indicator of a coset `o + J` of a subgroup `J ≤ H` times a quadratic phase `q` on `J`:
`q(a + a') = q(a) q(a') β(a, a')` with a symmetric bicharacter `β`, the values of `q` being roots of
unity of order dividing `M`.

The proof uses of the factors the products of their bases alone: these are a projective group basis of
`End S` (`LabelledProd.isProjectiveBasis_prod`), which gets coordinates of shifts and clocks
(`ShiftClock.exists_siteCoords`); every pair (shift, character of `H`) is the monomial of exactly one
product, by counting; and a vector with the modulus property at every monomial has coset support and
quadratic phase (`StabCoset.exists_cosetQuadratic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix
open Structure

variable {r : Type} [Fintype r] [DecidableEq r] {par : r → ZMod 2}
  {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  {u : D → Matrix r r ℂ} {deg : D → ZMod 2} {M : ℕ} [NeZero M]
  (C : SiteCoords u par deg M)

/-- The coordinates identify the basis of the space with the coordinate group. -/
def coordEquiv : r ≃ C.H :=
  Equiv.ofBijective (fun a => ⟨C.coord a, (C.mem_h _).mpr ⟨a, rfl⟩⟩)
    ⟨fun a b h => C.inj (congrArg Subtype.val h), fun z => by
      obtain ⟨a, ha⟩ := (C.mem_h z).mp z.2
      exact ⟨a, Subtype.ext ha⟩⟩

instance coordH_fintype : Fintype C.H := Fintype.ofEquiv _ (coordEquiv C)

instance coordH_decEq : DecidableEq C.H := Classical.decEq _

theorem coordEquiv_val (a : r) : ((coordEquiv C a : C.H) : Fin C.rank → ZMod M) = C.coord a := rfl

/-- The character `z ↦ ζ^{⟨ℓ, z⟩}` of the coordinate group. -/
def coordChar (ℓ : Fin C.rank → ZMod M) : AddChar C.H ℂ where
  toFun z := ex M (dotM ℓ z)
  map_zero_eq_one' := by simp [dotM_zero_right, ex_zero]
  map_add_eq_mul' a b := by simp [dotM_add_right, ex_add]

/-- **The expectation of a monomial is the monomial expectation on the coordinate group.** -/
theorem dot_smon {X : Matrix r r ℂ} {s : Fin C.rank → ZMod M} {κ : ℂ} {ℓ : Fin C.rank → ZMod M}
    (hX : SMon C X s κ ℓ) (hs : s ∈ C.H) (v : r → ℂ) :
    star v ⬝ᵥ (X *ᵥ v) =
      κ * StabCoset.amp (fun z => v ((coordEquiv C).symm z)) ⟨s, hs⟩ (coordChar C ℓ) := by
  classical
  set e := coordEquiv C
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold StabCoset.amp
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ (fun b => ?_)
  set a₀ := e.symm (e b + ⟨s, hs⟩)
  have ha₀ : C.coord a₀ = C.coord b + s := by
    rw [← coordEquiv_val, Equiv.apply_symm_apply]; rfl
  rw [Finset.sum_eq_single a₀]
  · rw [hX, if_true_of ha₀]
    simp only [Equiv.symm_apply_apply, coordChar, AddChar.coe_mk, a₀, ← coordEquiv_val,
      Pi.star_apply, e]
    ring
  · intro a _ ha
    rw [hX, if_false_of (fun h => ha (C.inj (h.trans ha₀.symm))), zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem nrm_coord (v : r → ℂ) :
    star v ⬝ᵥ v = StabCoset.nrm (fun z => v ((coordEquiv C).symm z)) := by
  unfold StabCoset.nrm
  exact Fintype.sum_equiv (coordEquiv C) _ _ (fun b => by simp)

/-- **Every pair (shift, character) of the coordinate group is the monomial of one basis element**:
the map is injective (`SiteCoords.determined`) between sets of `(dim S)²` elements. -/
theorem monomial_surjective (card : Fintype.card D = Fintype.card r ^ 2) (s : C.H)
    (χ : AddChar C.H ℂ) :
    ∃ g, (⟨C.shift g, C.shift_mem g⟩ : C.H) = s ∧ coordChar C (C.form g) = χ := by
  classical
  let F : D → C.H × AddChar C.H ℂ := fun g => (⟨C.shift g, C.shift_mem g⟩, coordChar C (C.form g))
  have inj : Function.Injective F := by
    intro g h e
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at e
    apply C.determined g h e.1
    intro z hz
    exact DFunLike.congr_fun e.2 ⟨z, hz⟩
  have hcard : Fintype.card D = Fintype.card (C.H × AddChar C.H ℂ) := by
    rw [Fintype.card_prod, AddChar.card_eq, ← Fintype.card_congr (coordEquiv C), card, sq]
  obtain ⟨g, hg⟩ := ((Fintype.bijective_iff_injective_and_card F).mpr ⟨inj, hcard⟩).2 (s, χ)
  exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩

end ShiftClock

namespace LabelledProd

open Matrix
open Structure
open ShiftClock

variable {r : Type} [Fintype r] [DecidableEq r] {par : r → ZMod 2}

open Classical in
/-- **Lemma 15.21(c): coordinates for factors whose graded tensor product is a matrix algebra.**
Let graded-simple factors `X i` of the matrix algebra of a nonzero graded space `(r, par)` pairwise
supercommute, with ordered products spanning the matrix algebra and dimensions multiplying to
`(dim)²`, and let each carry a basis `B i` of homogeneous unitaries in a finite abelian group,
spanning it. Then there are an even modulus `M`, coordinates `coord : r → (ZMod M)^rank`, injective with
image a subgroup `H`, and a unitary change of basis `Bm` with algebraic entries to homogeneous vectors
of parities `par'`, the parity being affine in the coordinates, such that every nonzero vector `v` with
the modulus property for every graded product `prodU B g` of the basis unitaries is, in the new basis,
a nonzero scalar `c` times the indicator of a coset `o + J` (`o ∈ H`, `J ≤ H`) times a quadratic phase
`q` on `J` with values roots of unity of order dividing `M`. -/
theorem factorCoordinates [Nonempty r] {m : ℕ} {X : Fin m → Algebra.Super.GradedStarSub par}
    (B : ∀ i, FactorBasis (X i))
    (hspanB : ∀ i, Submodule.span ℂ (Set.range (B i).u) = Subalgebra.toSubmodule (X i).carrier)
    (simple : ∀ i, Algebra.Super.GradedSimple (X i))
    (sc : ∀ i j, i ≠ j → ∀ x ∈ (X i).carrier, ∀ y ∈ (X j).carrier,
      Algebra.Super.Supercommutes par x y)
    (span : Submodule.span ℂ {x | ∃ f : Fin m → Matrix r r ℂ, (∀ i, f i ∈ (X i).carrier) ∧
      x = (List.ofFn f).prod} = ⊤)
    (dim : ∏ i, Module.finrank ℂ (X i).carrier = Fintype.card r ^ 2) :
    ∃ (M : ℕ) (_ : 2 ∣ M) (_ : 0 < M) (rank : ℕ) (coord : r → Fin rank → ZMod M)
      (H : AddSubgroup (Fin rank → ZMod M)) (Bm : Matrix r r ℂ) (par' : r → ZMod 2),
      Bmᴴ * Bm = 1 ∧ (∀ a b, IsAlgebraic ℚ (Bm a b)) ∧ (∀ a b, Bm a b ≠ 0 → par a = par' b) ∧
      Function.Injective coord ∧ (∀ x, x ∈ H ↔ ∃ a, coord a = x) ∧
      (∃ (e : Fin rank → ZMod M) (c : ZMod M), ∀ a,
        ((M / 2 : ℕ) : ZMod M) * ((par' a).val : ZMod M) = c + ∑ i, e i * coord a i) ∧
      ∀ v : r → ℂ, v ≠ 0 → (∀ g : (i : Fin m) → (B i).D, ModulusZeroOrNorm v (prodU B g)) →
        ∃ (c : ℂ) (o : Fin rank → ZMod M) (J : AddSubgroup (Fin rank → ZMod M))
          (q : (Fin rank → ZMod M) → ℂ),
          c ≠ 0 ∧ o ∈ H ∧ J ≤ H ∧ IsRootQuadratic M (fun j : J => q j.val) ∧
          ∀ b, (Bmᴴ *ᵥ v) b = if coord b - o ∈ J then c * q (coord b - o) else 0 := by
  classical
  have hbasis := isProjectiveBasis_prod B sc simple span
  have hcard : Fintype.card ((i : Fin m) → (B i).D) = Fintype.card r ^ 2 := by
    rw [Fintype.card_pi, ← dim]
    exact Finset.prod_congr rfl fun i _ => card_eq_finrank (B i) (hspanB i)
  set M := 2 * Fintype.card ((i : Fin m) → (B i).D) with hMdef
  have hMpos : 0 < M := Nat.mul_pos two_pos Fintype.card_pos
  haveI : NeZero M := ⟨hMpos.ne'⟩
  have hM : 2 ∣ M := dvd_mul_right 2 _
  have hD : Fintype.card ((i : Fin m) → (B i).D) ∣ M / 2 := by
    rw [hMdef, Nat.mul_div_cancel_left _ two_pos]
  obtain ⟨Cc⟩ := exists_siteCoords hbasis hcard hM hD
  refine ⟨M, hM, hMpos, Cc.rank, Cc.coord, Cc.H, Cc.mat, Cc.par', Cc.unitary,
    fun a b => mem_algNum.mp (Cc.algebraic a b), Cc.homogeneous, Cc.inj, Cc.mem_h,
    ⟨Cc.signE, Cc.signC, Cc.sign⟩, ?_⟩
  intro v hv hmod
  set e := coordEquiv Cc with he
  set v' := Cc.matᴴ *ᵥ v with hv'
  have hB' : Cc.mat * Cc.matᴴ = 1 := mul_eq_one_comm.mp Cc.unitary
  have vback : v = Cc.mat *ᵥ v' := by rw [hv', mulVec_mulVec, hB', one_mulVec]
  set vH : Cc.H → ℂ := fun z => v' (e.symm z) with hvH
  have vH0 : vH ≠ 0 := by
    intro h0
    apply hv
    rw [vback]
    have : v' = 0 := funext fun a => by
      have := congrFun h0 (e a)
      simpa [vH] using this
    rw [this, mulVec_zero]
  have hmodH : ∀ s χ, ‖StabCoset.amp vH s χ‖ = 0 ∨
      ‖StabCoset.amp vH s χ‖ = ‖StabCoset.nrm vH‖ := by
    intro s χ
    obtain ⟨g, hs, hχ⟩ := monomial_surjective Cc hcard s χ
    have h := hmod g
    unfold ModulusZeroOrNorm at h
    have eq1 : star v ⬝ᵥ (prodU B g *ᵥ v) = Cc.κ g * StabCoset.amp vH s χ := by
      rw [vback, dot_mulVec_left, mulVec_mulVec, mulVec_mulVec,
        dot_smon Cc (smon_basis Cc g) (Cc.shift_mem g) v', hs, hχ]
    have eq2 : star v ⬝ᵥ v = StabCoset.nrm vH := by
      rw [vback, dot_mulVec_left, mulVec_mulVec, Cc.unitary, one_mulVec, nrm_coord Cc v']
    have nκ : ‖Cc.κ g‖ = 1 := by
      have h1 : ‖star (Cc.κ g) * Cc.κ g‖ = 1 := by
        rw [Cc.κ_norm g (hbasis.unitary g), norm_one]
      rw [norm_mul, norm_star] at h1
      nlinarith [norm_nonneg (Cc.κ g)]
    rw [eq1, eq2, norm_mul, nκ, one_mul] at h
    exact h
  obtain ⟨o, J, q, ho, q0, supp, qpow, b, bsym, badd, bq⟩ :=
    StabCoset.exists_cosetQuadratic vH0 hmodH M hM (fun z => Subtype.ext (Cc.half z z.2))
  set J' := J.map Cc.H.subtype with hJ'
  have inH : ∀ j ∈ J', j ∈ Cc.H := by
    rintro j ⟨j', -, rfl⟩; exact j'.2
  have pre : ∀ (j) (hj : j ∈ J'), (⟨j, inH j hj⟩ : Cc.H) ∈ J := by
    rintro j ⟨j', hj', rfl⟩; exact hj'
  let qG : (Fin Cc.rank → ZMod M) → ℂ := fun z => if h : z ∈ Cc.H then q ⟨z, h⟩ else 1
  have qG_apply : ∀ z : Cc.H, qG z = q z := fun z => by simp [qG, z.2]
  refine ⟨vH o, o, J', qG, ho, o.2, fun j hj => inH j hj, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    rw [show qG j.val = q ⟨j.val, inH _ j.2⟩ from qG_apply ⟨j.val, inH _ j.2⟩]
    exact qpow _ (pre _ j.2)
  · show qG 0 = 1
    rw [show qG 0 = q 0 from qG_apply 0, q0]
  · refine ⟨fun j₁ j₂ => b ⟨j₁.val, inH _ j₁.2⟩ ⟨j₂.val, inH _ j₂.2⟩, fun j₁ j₂ =>
      bsym _ (pre _ j₁.2) _ (pre _ j₂.2), fun j₁ j₂ j₃ => ?_, fun j₁ j₂ => ?_⟩
    · have : (⟨(j₁ + j₂ : J').val, inH _ (j₁ + j₂).2⟩ : Cc.H) =
          ⟨j₁.val, inH _ j₁.2⟩ + ⟨j₂.val, inH _ j₂.2⟩ := rfl
      simp only [this, badd]
    · have : (⟨(j₁ + j₂ : J').val, inH _ (j₁ + j₂).2⟩ : Cc.H) =
          ⟨j₁.val, inH _ j₁.2⟩ + ⟨j₂.val, inH _ j₂.2⟩ := rfl
      show qG (j₁ + j₂ : J').val = qG j₁.val * qG j₂.val * _
      rw [show qG (j₁ + j₂ : J').val = q ⟨(j₁ + j₂ : J').val, inH _ (j₁ + j₂).2⟩ from
          qG_apply ⟨_, inH _ (j₁ + j₂).2⟩,
        show qG j₁.val = q ⟨j₁.val, inH _ j₁.2⟩ from qG_apply ⟨_, inH _ j₁.2⟩,
        show qG j₂.val = q ⟨j₂.val, inH _ j₂.2⟩ from qG_apply ⟨_, inH _ j₂.2⟩, this]
      exact bq _ (pre _ j₁.2) _ (pre _ j₂.2)
  · intro x
    have vx : v' x = vH (e x) := by simp [vH]
    have hx : ((e x : Cc.H) : Fin Cc.rank → ZMod M) = Cc.coord x := rfl
    rw [vx, supp (e x)]
    by_cases hmem : e x - o ∈ J
    · rw [if_pos hmem, if_pos (show Cc.coord x - (o : Fin Cc.rank → ZMod M) ∈ J' from
        ⟨e x - o, hmem, by rw [AddSubgroup.subtype_apply, AddSubgroup.coe_sub, hx]⟩)]
      congr 1
      rw [show Cc.coord x - (o : Fin Cc.rank → ZMod M) = ((e x - o : Cc.H) : Fin Cc.rank → ZMod M)
        by rw [AddSubgroup.coe_sub, hx], qG_apply]
    · rw [if_neg hmem, if_neg]
      rintro ⟨j', hj', hj⟩
      apply hmem
      have : e x - o = j' := Subtype.ext (by rw [AddSubgroup.coe_sub, hx]; exact hj.symm)
      rw [this]; exact hj'

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
