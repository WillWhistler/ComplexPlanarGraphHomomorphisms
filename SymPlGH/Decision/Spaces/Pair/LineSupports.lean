module

public import SymPlGH.Evaluation.Odd.Chains.BimLines
public import SymPlGH.Decision.Spaces.Pair.TwistLines
public import SymPlGH.Decision.Spaces.Pair.ColumnBound

/-!
# The supporting projections of a line (Section 44)

See Theorem 43.9 (the endomorphisms of `L_g` as a bimodule are multiplications by central elements, since
the right action ranges over all right multiplications, and `h` has finitely many possibilities in a commutative
matrix star algebra) and Lemma 42.3 (each support on a line is a sum of a subset of the common minimal projections
of its commutative matrix star algebra). There are at most `k` such projections by orthogonality (Theorem 44.4).

* `BimCat.refCoord`: the coordinates of an element of the reference in its orthonormal basis; the left and right
  regular actions act on them as the products (`leftMat_refCoord`, `rightMat_refCoord`);
* `BimCat.lineEnd_comm`: **the endomorphisms of a line commute**: each is the right multiplication by an element of the
  reference at its value at the unit, and that element is central since the twisted right action ranges over all right
  multiplications;
* `GroupBound.idempotents_finite_ncard`: **the idempotents of a commutative set of square matrices closed under
  products and differences are finitely many, at most `2^t`** for matrices of size `t`: every idempotent is the sum of
  the minimal nonzero idempotents below it (the atoms), which are orthogonal, hence linearly independent and at most
  `t`;
* `lineIdempotents_finite_ncard`: **the idempotent endomorphisms of a line are at most `2^k`**, `k` the dimension of
  the reference;
* `TwistLines.lineSupports_finite_ncard`: **a line of the table on twisted lines has at most `2^k` supporting
  projections**: they are idempotent endomorphisms of the line.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.GroupBound

open Module
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Atoms

variable (A : Set (Matrix n n ℂ))

/-- The idempotents of a set of matrices. -/
def Idem : Set (Matrix n n ℂ) := {p | p ∈ A ∧ p * p = p}

/-- **An atom**: a nonzero idempotent `p` of the set with `p q ∈ {0, p}` for every idempotent `q` of the set. -/
def IsAtom (p : Matrix n n ℂ) : Prop :=
  p ∈ Idem A ∧ p ≠ 0 ∧ ∀ q ∈ Idem A, p * q = 0 ∨ p * q = p

variable {A}
variable (hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)

include hmul hcomm in
/-- Products of idempotents of `A` lying in it are idempotents of `A`. -/
theorem idem_mul {p q : Matrix n n ℂ} (hp : p ∈ Idem A) (hq : q ∈ Idem A) : p * q ∈ Idem A := by
  refine ⟨hmul p hp.1 q hq.1, ?_⟩
  calc p * q * (p * q) = p * (q * p) * q := by simp only [Matrix.mul_assoc]
    _ = p * (p * q) * q := by rw [hcomm q hq.1 p hp.1]
    _ = p * q := by rw [← Matrix.mul_assoc, hp.2, Matrix.mul_assoc, hq.2]

/-- The range of an idempotent below another lies in the range of the larger one. -/
theorem range_le_of_mul_eq {p q : Matrix n n ℂ} (hqp : q * p = p) :
    LinearMap.range (Matrix.toLin' p) ≤ LinearMap.range (Matrix.toLin' q) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨p *ᵥ v, ?_⟩
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hqp]

/-- Two commuting idempotents, the first below the second, with the same range are equal. -/
theorem eq_of_range_eq {p q : Matrix n n ℂ} (hp : p * p = p) (hpq : p * q = p)
    (hr : LinearMap.range (Matrix.toLin' q) = LinearMap.range (Matrix.toLin' p)) : p = q := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have hv : Matrix.toLin' q v ∈ LinearMap.range (Matrix.toLin' p) := hr ▸ LinearMap.mem_range_self _ v
  obtain ⟨w, hw⟩ := hv
  simp only [Matrix.toLin'_apply] at hw ⊢
  calc p *ᵥ v = (p * q) *ᵥ v := by rw [hpq]
    _ = p *ᵥ (q *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = p *ᵥ (p *ᵥ w) := by rw [hw]
    _ = p *ᵥ w := by rw [Matrix.mulVec_mulVec, hp]
    _ = q *ᵥ v := hw

include hmul hcomm in
/-- **Every nonzero idempotent of the set dominates an atom**: by induction on the dimension of its range. -/
theorem exists_atom_le : ∀ (d : ℕ) (q : Matrix n n ℂ), q ∈ Idem A → q ≠ 0 →
    finrank ℂ (LinearMap.range (Matrix.toLin' q)) ≤ d → ∃ a, IsAtom A a ∧ a * q = a := by
  intro d
  induction d with
  | zero =>
    intro q _ hq0 hd
    exfalso
    apply hq0
    have h0 : LinearMap.range (Matrix.toLin' q) = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd)
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    have hv : Matrix.toLin' q v ∈ LinearMap.range (Matrix.toLin' q) := LinearMap.mem_range_self _ v
    rw [h0, Submodule.mem_bot] at hv
    rw [hv, map_zero, LinearMap.zero_apply]
  | succ d ih =>
    intro q hq hq0 hd
    by_cases hat : ∀ s ∈ Idem A, q * s = 0 ∨ q * s = q
    · exact ⟨q, ⟨hq, hq0, hat⟩, hq.2⟩
    push Not at hat
    obtain ⟨s, hs, hs0, hsq⟩ := hat
    have hr : q * s ∈ Idem A := idem_mul hmul hcomm hq hs
    have hle : q * (q * s) = q * s := by rw [← Matrix.mul_assoc, hq.2]
    have hle' : q * s * q = q * s := by rw [Matrix.mul_assoc, hcomm s hs.1 q hq.1, ← Matrix.mul_assoc, hq.2]
    have hlt : LinearMap.range (Matrix.toLin' (q * s)) < LinearMap.range (Matrix.toLin' q) := by
      refine lt_of_le_of_ne (range_le_of_mul_eq hle) fun heq => hsq ?_
      exact eq_of_range_eq hr.2 hle' heq.symm
    have hd' : finrank ℂ (LinearMap.range (Matrix.toLin' (q * s))) ≤ d := by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    obtain ⟨a, ha, haqs⟩ := ih (q * s) hr hs0 hd'
    refine ⟨a, ha, ?_⟩
    calc a * q = a * (q * s) * q := by rw [haqs]
      _ = a * (q * s * q) := by rw [Matrix.mul_assoc]
      _ = a * (q * s) := by rw [hle']
      _ = a := haqs

include hcomm in
/-- **Distinct atoms are orthogonal.** -/
theorem atom_mul_eq_zero {a a' : Matrix n n ℂ} (ha : IsAtom A a) (ha' : IsAtom A a') (hne : a ≠ a') :
    a * a' = 0 := by
  rcases ha.2.2 a' ha'.1 with h | h
  · exact h
  · exfalso
    rcases ha'.2.2 a ha.1 with h' | h'
    · rw [hcomm a' ha'.1.1 a ha.1.1, h] at h'
      exact ha.2.1 h'
    · rw [hcomm a' ha'.1.1 a ha.1.1, h] at h'
      exact hne h'

include hcomm in
/-- **Orthogonal nonzero idempotents are at most the size of the matrices**: a nonzero vector in the range of each,
the vectors linearly independent since each idempotent fixes its own vector and kills the others. -/
theorem card_atoms_le (s : Finset (Matrix n n ℂ)) (hs : ∀ a ∈ s, IsAtom A a) : s.card ≤ Fintype.card n := by
  classical
  have hv : ∀ a : s, ∃ w : n → ℂ, a.1 *ᵥ w ≠ 0 := by
    intro a
    by_contra hcon
    push Not at hcon
    apply (hs a.1 a.2).2.1
    ext i j
    have := congrFun (hcon (Pi.single j 1)) i
    rwa [Matrix.mulVec_single_one] at this
  choose w hw using hv
  let v : s → (n → ℂ) := fun a => a.1 *ᵥ w a
  have hfix : ∀ a : s, a.1 *ᵥ v a = v a := by
    intro a
    simp only [v, Matrix.mulVec_mulVec, (hs a.1 a.2).1.2]
  have hkill : ∀ a a' : s, a ≠ a' → a'.1 *ᵥ v a = 0 := by
    intro a a' hne
    have h0 : a'.1 * a.1 = 0 :=
      atom_mul_eq_zero hcomm (hs a'.1 a'.2) (hs a.1 a.2) fun h => hne (Subtype.ext h.symm)
    simp only [v, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro t c hsum i hit
    have e := congrArg (fun x => i.1 *ᵥ x) hsum
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] at e
    rw [Finset.sum_eq_single i (fun b _ hb => by rw [hkill b i hb, smul_zero]) (fun h => absurd hit h), hfix] at e
    exact (smul_eq_zero.mp e).resolve_right (hw i)
  have hc := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hc

include hcomm in
/-- The atoms are finitely many. -/
theorem atoms_finite : {a | IsAtom A a}.Finite := by
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Fintype.card n + 1)
  have := card_atoms_le hcomm s fun a ha => hs ha
  omega

variable (hsub : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A) (hzero : (0 : Matrix n n ℂ) ∈ A)

include hsub hzero in
/-- A subalgebra is closed under sums. -/
theorem add_mem_of_sub_mem {x y : Matrix n n ℂ} (hx : x ∈ A) (hy : y ∈ A) : x + y ∈ A := by
  have h := hsub x hx (0 - y) (hsub 0 hzero y hy)
  rwa [zero_sub, sub_neg_eq_add] at h

include hsub hzero in
/-- A subalgebra is closed under finite sums. -/
theorem sum_mem_of_sub_mem (s : Finset (Matrix n n ℂ)) (hs : ∀ a ∈ s, a ∈ A) : ∑ a ∈ s, a ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hzero
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact add_mem_of_sub_mem hsub hzero (hs a (Finset.mem_insert_self a s))
      (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))

include hmul hcomm hsub hzero in
/-- **Every idempotent of the set is the sum of the atoms below it.** -/
theorem eq_sum_atoms {q : Matrix n n ℂ} (hq : q ∈ Idem A) :
    q = ∑ a ∈ (atoms_finite hcomm).toFinset.filter (fun a => a * q = a), a := by
  classical
  set s := (atoms_finite hcomm).toFinset.filter (fun a => a * q = a) with hsdef
  have hsat : ∀ a ∈ s, IsAtom A a ∧ a * q = a := by
    intro a ha
    rw [hsdef, Finset.mem_filter, Set.Finite.mem_toFinset] at ha
    exact ha
  set σ := ∑ a ∈ s, a with hσ
  have hσA : σ ∈ A := sum_mem_of_sub_mem hsub hzero s fun a ha => (hsat a ha).1.1.1
  -- each atom of `s` is fixed by the sum
  have hmulσ : ∀ a ∈ s, a * σ = a := by
    intro a ha
    rw [hσ, Finset.mul_sum, Finset.sum_eq_single a]
    · exact (hsat a ha).1.1.2
    · intro b hb hba
      exact atom_mul_eq_zero hcomm (hsat a ha).1 (hsat b hb).1 (Ne.symm hba)
    · intro h; exact absurd ha h
  have hσq : σ * q = σ := by
    rw [hσ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => (hsat a ha).2
  have hqσ : q * σ = σ := by rw [← hcomm σ hσA q hq.1, hσq]
  have hσσ : σ * σ = σ := by
    conv_lhs => rw [hσ]
    rw [Finset.sum_mul]
    have : ∀ a ∈ s, a * σ = a := hmulσ
    rw [Finset.sum_congr rfl this]
  -- the difference is an idempotent of the set
  set r := q - σ with hr
  have hrA : r ∈ A := hsub q hq.1 σ hσA
  have hrr : r * r = r := by
    rw [hr, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hq.2, hqσ, hσq, hσσ]
    abel
  have hrq : r * q = r := by rw [hr, Matrix.sub_mul, hq.2, hσq]
  by_contra hne
  have hr0 : r ≠ 0 := fun h => hne (by rw [← sub_eq_zero]; exact h)
  obtain ⟨a, ha, har⟩ := exists_atom_le hmul hcomm (finrank ℂ (LinearMap.range (Matrix.toLin' r))) r ⟨hrA, hrr⟩
    hr0 le_rfl
  have haq : a * q = a := by rw [← har, Matrix.mul_assoc, hrq]
  have has : a ∈ s := by
    rw [hsdef, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨ha, haq⟩
  have h1 : a * r = 0 := by rw [hr, Matrix.mul_sub, haq, hmulσ a has, sub_self]
  exact ha.2.1 (by rw [← har, h1])

end Atoms

open Atoms in
/-- **The idempotents of a commutative set of square matrices closed under products and differences are finitely
many, at most `2^t`** for matrices of size `t` Lemma 42.3: each is the sum of a subset of the atoms,
which are orthogonal
nonzero idempotents, at most `t` of them. -/
theorem idempotents_finite_ncard (A : Set (Matrix n n ℂ)) (hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A)
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (hsub : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A) (hzero : (0 : Matrix n n ℂ) ∈ A) :
    {p | p ∈ A ∧ p * p = p}.Finite ∧ {p | p ∈ A ∧ p * p = p}.ncard ≤ 2 ^ Fintype.card n := by
  classical
  set At := (atoms_finite hcomm).toFinset with hAt
  have hsub' : {p | p ∈ A ∧ p * p = p} ⊆ ↑(At.powerset.image fun s => ∑ a ∈ s, a) := by
    intro q hq
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨At.filter (fun a => a * q = a), Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
    exact (eq_sum_atoms hmul hcomm hsub hzero hq).symm
  refine ⟨(Finset.finite_toSet _).subset hsub', ?_⟩
  calc {p | p ∈ A ∧ p * p = p}.ncard
      ≤ (↑(At.powerset.image fun s => ∑ a ∈ s, a) : Set (Matrix n n ℂ)).ncard :=
        Set.ncard_le_ncard hsub' (Finset.finite_toSet _)
    _ = (At.powerset.image fun s => ∑ a ∈ s, a).card := Set.ncard_coe_finset _
    _ ≤ At.powerset.card := Finset.card_image_le
    _ = 2 ^ At.card := Finset.card_powerset At
    _ ≤ 2 ^ Fintype.card n := Nat.pow_le_pow_right (by norm_num)
        (card_atoms_le hcomm At fun a ha => by rwa [hAt, Set.Finite.mem_toFinset] at ha)

end SymPlGH.Decision.GroupBound

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)

/-- The coordinates of an element of the reference in its orthonormal basis. -/
def refCoord (x : K) : Fin F.k → ℂ := fun i => F.τ (F.b i * x)

variable {F}

/-- The left regular action on the coordinates is the product on the left. -/
theorem leftMat_refCoord (x y : K) : F.leftMat x *ᵥ refCoord F y = refCoord F (x * y) := by
  ext i
  change ∑ j, F.τ (F.b i * (x * F.b j)) * F.τ (F.b j * y) = F.τ (F.b i * (x * y))
  conv_rhs => rw [← F.expand y]
  rw [Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

/-- The right regular action on the coordinates is the product on the right. -/
theorem rightMat_refCoord (x y : K) : F.rightMat (op x) *ᵥ refCoord F y = refCoord F (y * x) := by
  ext i
  change ∑ j, F.τ (F.b i * (F.b j * x)) * F.τ (F.b j * y) = F.τ (F.b i * (y * x))
  conv_rhs => rw [← F.expand y]
  rw [Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

/-- The unit vector of the reference is the reference coordinate of `1`. -/
theorem unitVec_eq_refCoord : unitVec F = refCoord F 1 := by
  ext i
  simp [unitVec, refCoord]

/-- Every coordinate vector is the coordinate vector of an element. -/
theorem refCoord_surjective (v : Fin F.k → ℂ) : refCoord F (∑ j, v j • F.b j) = v := by
  ext i
  simp only [refCoord, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, F.orthonormal]
  simp

/-- The coordinates determine the element. -/
theorem refCoord_injective : Function.Injective (refCoord F) := by
  intro x y h
  rw [← F.expand x, ← F.expand y]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (· • F.b i) (congrFun h i)

variable {a : K ≃⋆ₐ[ℂ] K}

/-- **An endomorphism of a line is the right multiplication by an element of the reference** at its value at the
unit (Theorem 43.9). -/
theorem lineEnd_mulVec_refCoord (h : lineObj F a ⟶ lineObj F a) (y : K) :
    mat h *ᵥ refCoord F y = refCoord F (y * ∑ j, (mat h *ᵥ unitVec F) j • F.b j) := by
  have hl := h.left_comm y
  change mat h * F.leftMat y = F.leftMat y * mat h at hl
  calc mat h *ᵥ refCoord F y = mat h *ᵥ (F.leftMat y *ᵥ unitVec F) := by
        rw [unitVec_eq_refCoord, leftMat_refCoord, mul_one]
    _ = (F.leftMat y * mat h) *ᵥ unitVec F := by rw [Matrix.mulVec_mulVec, hl]
    _ = F.leftMat y *ᵥ refCoord F (∑ j, (mat h *ᵥ unitVec F) j • F.b j) := by
        rw [← Matrix.mulVec_mulVec, refCoord_surjective]
    _ = _ := leftMat_refCoord _ _

/-- **The value of an endomorphism of a line is central** (Theorem 43.9). -/
theorem lineEnd_central (h : lineObj F a ⟶ lineObj F a) (c : K) :
    c * ∑ j, (mat h *ᵥ unitVec F) j • F.b j = (∑ j, (mat h *ᵥ unitVec F) j • F.b j) * c := by
  set z := ∑ j, (mat h *ᵥ unitVec F) j • F.b j
  obtain ⟨c', rfl⟩ := a.surjective c
  have hr := h.right_comm (op c')
  change mat h * F.rightMat (op (a c')) = F.rightMat (op (a c')) * mat h at hr
  have e := congrArg (· *ᵥ unitVec F) hr
  simp only [← Matrix.mulVec_mulVec] at e
  rw [unitVec_eq_refCoord, rightMat_refCoord, one_mul, lineEnd_mulVec_refCoord, ← unitVec_eq_refCoord] at e
  have hz : mat h *ᵥ unitVec F = refCoord F z := (refCoord_surjective _).symm
  rw [hz, rightMat_refCoord, show ∑ j, refCoord F z j • F.b j = z from F.expand z] at e
  exact refCoord_injective e

/-- **The endomorphisms of a line commute** (Theorem 43.9). -/
theorem lineEnd_comm (h h' : lineObj F a ⟶ lineObj F a) : mat h * mat h' = mat h' * mat h := by
  set z := ∑ j, (mat h *ᵥ unitVec F) j • F.b j
  set z' := ∑ j, (mat h' *ᵥ unitVec F) j • F.b j
  have key : ∀ y, (mat h * mat h') *ᵥ refCoord F y = (mat h' * mat h) *ᵥ refCoord F y := by
    intro y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, lineEnd_mulVec_refCoord h' y, lineEnd_mulVec_refCoord h y,
      lineEnd_mulVec_refCoord h (y * z'), lineEnd_mulVec_refCoord h' (y * z), mul_assoc, mul_assoc,
      lineEnd_central h' z]
  ext i j
  have e := congrFun (key (∑ l, (Pi.single j (1 : ℂ) : Fin F.k → ℂ) l • F.b l)) i
  rw [refCoord_surjective, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The idempotent endomorphisms of a line are finitely many, at most `2^{dim}`** (Lemma 42.3): the endomorphisms of
a line commute (`lineEnd_comm`). -/
theorem lineIdempotents_finite_ncard (a : K ≃⋆ₐ[ℂ] K) :
    {h : lineObj F a ⟶ lineObj F a | h ≫ h = h}.Finite ∧
      {h : lineObj F a ⟶ lineObj F a | h ≫ h = h}.ncard ≤ 2 ^ F.k := by
  classical
  set A : Set (Matrix (Fin F.k) (Fin F.k) ℂ) := Set.range (fun h : lineObj F a ⟶ lineObj F a => mat h) with hA
  have hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A := by
    rintro _ ⟨h, rfl⟩ _ ⟨h', rfl⟩
    exact ⟨h' ≫ h, mat_comp h' h⟩
  have hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    rintro _ ⟨h, rfl⟩ _ ⟨h', rfl⟩
    exact lineEnd_comm h h'
  have hsub : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A := by
    rintro _ ⟨h, rfl⟩ _ ⟨h', rfl⟩
    exact ⟨h - h', (matAddHom _ _).map_sub h h'⟩
  have hzero : (0 : Matrix (Fin F.k) (Fin F.k) ℂ) ∈ A := ⟨0, mat_zero⟩
  obtain ⟨hfin, hcard⟩ := SymPlGH.Decision.GroupBound.idempotents_finite_ncard A hmul hcomm hsub hzero
  have hinj : Set.InjOn (fun h : lineObj F a ⟶ lineObj F a => mat h) {h | h ≫ h = h} :=
    fun h _ h' _ e => mat_injective e
  have hmaps : Set.MapsTo (fun h : lineObj F a ⟶ lineObj F a => mat h) {h | h ≫ h = h}
      {p | p ∈ A ∧ p * p = p} := by
    intro h hh
    refine ⟨⟨h, rfl⟩, ?_⟩
    change mat h * mat h = mat h
    rw [← mat_comp, hh]
  refine ⟨Set.Finite.of_finite_image (hfin.subset ?_) hinj, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact hmaps hh
  · calc {h : lineObj F a ⟶ lineObj F a | h ≫ h = h}.ncard
        ≤ {p | p ∈ A ∧ p * p = p}.ncard := Set.ncard_le_ncard_of_injOn _ hmaps hinj hfin
      _ ≤ 2 ^ Fintype.card (Fin F.k) := hcard
      _ = 2 ^ F.k := by rw [Fintype.card_fin]

section Twist

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {G : BimFunctor d F}

/-- **A line of the table on twisted lines has at most `2^k` supporting projections** (Lemma 42.3 and Theorem 44.4), `k`
the dimension of the reference: every supporting projection is an idempotent endomorphism of the line
(`idem_of_gram`). -/
theorem TwistLines.lineSupports_finite_ncard (Tl : TwistLines D G) {m : ℕ} {ll : Fin m → Tl.Gl}
    {lw : Fin m → List Bool} {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))} (g : Tl.Gl) :
    {h | LineSupport (Tl.lineData m ll lw lst) g h}.Finite ∧
      {h | LineSupport (Tl.lineData m ll lw lst) g h}.ncard ≤ 2 ^ F.k := by
  have hsub : {h | LineSupport (Tl.lineData m ll lw lst) g h} ⊆
      {h : lineObj F (Tl.aut g) ⟶ lineObj F (Tl.aut g) | h ≫ h = h} := by
    rintro h ⟨e, c, hU, hh, -, hc⟩
    exact idem_of_gram hU hh hc
  obtain ⟨hfin, hcard⟩ := lineIdempotents_finite_ncard (F := F) (Tl.aut g)
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

end Twist

end SymPlGH.Decision.Spaces.Pair
