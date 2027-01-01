module

public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.RecordFamily

/-!
# Finitely many central idempotents

Lemma 15.17 (the minimal available projections), Lemma 15.24 (the
family of verification components reached from one component).

A finite-dimensional algebra has finitely many central idempotents (`finite_centralIdem`). The central idempotents
below a central idempotent `e` (`f e = f`) have smaller range of left multiplication unless equal to `e`
(`rank_lt`); the minimal nonzero ones (atoms) are pairwise orthogonal (`atom_mul_atom`), hence linearly independent and
finitely many; and every central idempotent is the sum of the atoms below it (`eq_sum_atoms`), by induction on the rank.
So a central idempotent is determined by a set of atoms. The members of a record family are available supports,
self-adjoint central idempotents, hence finitely many (`VerificationInput.finite_mem`, `memFintype`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **A central idempotent of `R`.** -/
def IsCentralIdem (e : R.Reg → L.K) : Prop := R.IsCentral e ∧ R.prod e e = e

/-- The product is additive in the right factor. -/
theorem prod_add_right' (u v w : R.Reg → L.K) : R.prod u (v + w) = R.prod u v + R.prod u w := by
  funext i
  simp only [prod, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The product is additive in the left factor. -/
theorem prod_add_left' (u v w : R.Reg → L.K) : R.prod (u + v) w = R.prod u w + R.prod v w := by
  funext i
  simp only [prod, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- The product respects subtraction in the left factor. -/
theorem prod_sub_left' (u v w : R.Reg → L.K) : R.prod (u - v) w = R.prod u w - R.prod v w := by
  funext i
  simp only [prod, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- The product respects subtraction in the right factor. -/
theorem prod_sub_right' (u v w : R.Reg → L.K) : R.prod u (v - w) = R.prod u v - R.prod u w := by
  funext i
  simp only [prod, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The product with zero on the left is zero. -/
theorem prod_zero_left' (w : R.Reg → L.K) : R.prod 0 w = 0 := by
  funext i
  simp [prod]

/-- The product with zero on the right is zero. -/
theorem prod_zero_right' (w : R.Reg → L.K) : R.prod w 0 = 0 := by
  funext i
  simp [prod]

include laws in
/-- The unit is a left unit for the product. -/
theorem prod_unit_left' (w : R.Reg → L.K) : R.prod R.unit w = w := by
  funext i
  simp only [prod]
  rw [Finset.sum_comm]
  have h : ∀ b, ∑ a, R.mul i (a, b) * R.unit a * w b = (∑ a, R.unit a * R.mul i (a, b)) * w b := fun b => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [h, laws.unit_mul i, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Central elements are closed under subtraction. -/
theorem isCentral_sub {u v : R.Reg → L.K} (hu : R.IsCentral u) (hv : R.IsCentral v) : R.IsCentral (u - v) := by
  unfold IsCentral at *
  ext i b
  have h1 := congrFun (congrFun hu i) b
  have h2 := congrFun (congrFun hv i) b
  simp only [leftMul, rightMul, Matrix.of_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h1 h2 ⊢
  rw [h1, h2]

include laws in
/-- The unit is a right unit for the product. -/
theorem prod_unit_right' (w : R.Reg → L.K) : R.prod w R.unit = w := by
  funext i
  simp only [prod]
  have h : ∀ a, ∑ b, R.mul i (a, b) * w a * R.unit b = (∑ b, R.unit b * R.mul i (a, b)) * w a := fun a => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [h, laws.mul_unit i, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- An element commuting with every element is central. -/
theorem isCentral_of_comm {z : R.Reg → L.K} (h : ∀ w, R.prod z w = R.prod w z) : R.IsCentral z := by
  have h1 : ∀ w, R.prod z w = R.leftMul z *ᵥ w := fun w => by
    funext i
    simp only [prod, leftMul, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ∀ w, R.prod w z = R.rightMul z *ᵥ w := fun w => by
    funext i
    simp only [prod, rightMul, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  unfold IsCentral
  ext i b
  have e := congrFun ((h1 (Pi.single b 1)).symm.trans ((h (Pi.single b 1)).trans (h2 (Pi.single b 1)))) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using e

variable {R}

include laws in
/-- The product of two central idempotents is a central idempotent. -/
theorem prod_central_idem {e f : R.Reg → L.K} (he : R.IsCentralIdem e) (hf : R.IsCentralIdem f) :
    R.IsCentralIdem (R.prod e f) := by
  have hc : ∀ w, R.prod (R.prod e f) w = R.prod w (R.prod e f) := fun w => by
    rw [R.prod_assoc laws, R.prod_comm_of_central hf.1, ← R.prod_assoc laws, R.prod_comm_of_central he.1,
      R.prod_assoc laws]
  refine ⟨R.isCentral_of_comm hc, ?_⟩
  rw [R.prod_assoc laws, ← R.prod_assoc laws f e f, R.prod_comm_of_central hf.1 e, R.prod_assoc laws e f f, hf.2,
    ← R.prod_assoc laws, he.2]

/-- Left multiplication by an element, as a linear map. -/
def lmul (e : R.Reg → L.K) : (R.Reg → L.K) →ₗ[L.K] (R.Reg → L.K) where
  toFun := R.prod e
  map_add' := R.prod_add_right' e
  map_smul' := fun c v => R.prod_smul_right c e v

/-- **The rank of a central idempotent**: of its left multiplication. -/
def lrank (e : R.Reg → L.K) : ℕ := Module.finrank L.K (LinearMap.range (lmul e))

include laws in
/-- A smaller central idempotent has a smaller range, strictly unless it is equal. -/
theorem rank_lt {e f : R.Reg → L.K} (he : R.IsCentralIdem e) (hf : R.IsCentralIdem f) (hfe : R.prod f e = f)
    (hne : f ≠ e) : lrank f < lrank e := by
  have hef : R.prod e f = f := by rw [R.prod_comm_of_central he.1, hfe]
  have hle : LinearMap.range (lmul f) ≤ LinearMap.range (lmul e) := by
    rintro v ⟨w, rfl⟩
    refine ⟨R.prod f w, ?_⟩
    change R.prod e (R.prod f w) = R.prod f w
    rw [← R.prod_assoc laws, hef]
  have he_mem : e ∈ LinearMap.range (lmul e) := ⟨R.unit, R.prod_unit_right' laws e⟩
  have hnot : e ∉ LinearMap.range (lmul f) := by
    rintro ⟨w, hw⟩
    change R.prod f w = e at hw
    apply hne
    rw [← hfe, ← hw, ← R.prod_assoc laws, hf.2]
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun h => hnot (h ▸ he_mem))

/-- **An atom**: a nonzero central idempotent with no central idempotent below it but `0` and itself. -/
def IsAtomIdem (a : R.Reg → L.K) : Prop :=
  R.IsCentralIdem a ∧ a ≠ 0 ∧ ∀ f, R.IsCentralIdem f → R.prod f a = f → f = 0 ∨ f = a

include laws in
/-- **Distinct atoms are orthogonal.** -/
theorem atom_mul_atom {a b : R.Reg → L.K} (ha : R.IsAtomIdem a) (hb : R.IsAtomIdem b) (hab : a ≠ b) :
    R.prod a b = 0 := by
  have hc := prod_central_idem laws ha.1 hb.1
  have h1 : R.prod (R.prod a b) a = R.prod a b := by
    rw [R.prod_assoc laws, R.prod_comm_of_central hb.1.1, ← R.prod_assoc laws, ha.1.2]
  have h2 : R.prod (R.prod a b) b = R.prod a b := by rw [R.prod_assoc laws, hb.1.2]
  rcases ha.2.2 _ hc h1 with h | h
  · exact h
  · rcases hb.2.2 _ hc h2 with h' | h'
    · exact h'
    · exact absurd (h.symm.trans h') hab

include laws in
/-- **The atoms are finitely many**: they are linearly independent. -/
theorem atoms_finite : Set.Finite {a : R.Reg → L.K | R.IsAtomIdem a} := by
  have hli : LinearIndependent L.K (fun a : {a : R.Reg → L.K // R.IsAtomIdem a} => (a : R.Reg → L.K)) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have h := congrArg (R.prod (j : R.Reg → L.K)) hg
    rw [R.prod_zero_right', R.prod_sum_right] at h
    rw [Finset.sum_eq_single j (fun b _ hb => by
        rw [R.prod_smul_right, atom_mul_atom laws j.2 b.2 (fun h => hb (Subtype.ext h.symm)), smul_zero])
      (fun h' => absurd hj h'), R.prod_smul_right, j.2.1.2] at h
    exact (smul_eq_zero.mp h).resolve_right j.2.2.1
  exact Set.finite_coe_iff.mp hli.finite

include laws in
/-- A nonzero central idempotent has an atom below it. -/
theorem exists_atom_le {e : R.Reg → L.K} (he : R.IsCentralIdem e) (hne : e ≠ 0) :
    ∃ a, R.IsAtomIdem a ∧ R.prod a e = a := by
  classical
  have hex : ∃ n, ∃ f, R.IsCentralIdem f ∧ f ≠ 0 ∧ R.prod f e = f ∧ lrank f = n :=
    ⟨_, e, he, hne, he.2, rfl⟩
  obtain ⟨f, hf, hf0, hfe, hfr⟩ := Nat.find_spec hex
  refine ⟨f, ⟨hf, hf0, fun g hg hgf => ?_⟩, hfe⟩
  by_contra hcon
  simp only [not_or] at hcon
  have hge : R.prod g e = g := by rw [← hgf, R.prod_assoc laws, hfe]
  have hlt := rank_lt laws hf hg hgf hcon.2
  exact Nat.find_min hex (hfr ▸ hlt) ⟨g, hg, hcon.1, hge, rfl⟩

include laws in
/-- The atoms below a central idempotent. -/
def atomsBelow (e : R.Reg → L.K) : Finset (R.Reg → L.K) :=
  @Finset.filter _ (fun a => R.prod a e = a) (Classical.decPred _) (atoms_finite laws).toFinset

include laws in
/-- **Every central idempotent is the sum of the atoms below it.** -/
theorem eq_sum_atoms : ∀ (n : ℕ) (e : R.Reg → L.K), R.IsCentralIdem e → lrank e = n →
    e = ∑ a ∈ atomsBelow laws e, a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e he hn
    classical
    by_cases h0 : e = 0
    · subst h0
      rw [Finset.sum_eq_zero]
      intro a ha
      simp only [atomsBelow, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
      exact absurd (ha.2.symm.trans (R.prod_zero_right' a)) ha.1.2.1
    · obtain ⟨a, ha, hae⟩ := exists_atom_le laws he h0
      have hea : R.prod e a = a := by rw [R.prod_comm_of_central he.1, hae]
      have hc' : R.IsCentralIdem (e - a) := by
        refine ⟨R.isCentral_sub he.1 ha.1.1, ?_⟩
        rw [R.prod_sub_left', R.prod_sub_right', R.prod_sub_right', he.2, hea, hae, ha.1.2]
        abel
      have hle : R.prod (e - a) e = e - a := by rw [R.prod_sub_left', he.2, hae]
      have hne : e - a ≠ e := fun h => ha.2.1 (by simpa using h)
      have hlt := rank_lt laws he hc' hle hne
      have hIH := ih _ (hn ▸ hlt) (e - a) hc' rfl
      have hnot : a ∉ atomsBelow laws (e - a) := by
        simp only [atomsBelow, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and]
        intro _ h
        rw [R.prod_sub_right', hae, ha.1.2, sub_self] at h
        exact ha.2.1 h.symm
      have hset : atomsBelow laws e = insert a (atomsBelow laws (e - a)) := by
        ext b
        simp only [atomsBelow, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert]
        constructor
        · rintro ⟨hb, hbe⟩
          by_cases hba : b = a
          · exact Or.inl hba
          · right
            refine ⟨hb, ?_⟩
            rw [R.prod_sub_right', hbe, atom_mul_atom laws hb ha hba, sub_zero]
        · rintro (rfl | ⟨hb, hbe⟩)
          · exact ⟨ha, hae⟩
          · refine ⟨hb, ?_⟩
            rw [← hbe, R.prod_assoc laws, hle]
      rw [hset, Finset.sum_insert hnot, ← hIH]
      abel

include laws in
/-- **A finite-dimensional algebra has finitely many central idempotents.** -/
theorem finite_centralIdem : Set.Finite {e : R.Reg → L.K | R.IsCentralIdem e} := by
  classical
  refine Set.Finite.subset (((atoms_finite laws).toFinset.powerset.finite_toSet).image
    fun S => ∑ a ∈ S, a) fun e he => ?_
  refine ⟨atomsBelow laws e, ?_, (eq_sum_atoms laws _ e he rfl).symm⟩
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
  intro a ha
  simp only [atomsBelow, Finset.mem_filter] at ha
  exact ha.1

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {I : VerificationInput R laws}

/-- **The members of a record family are finitely many**: they are available, hence central idempotents. -/
theorem finite_mem (P : I.FamilyInput) : Set.Finite {e : R.Reg → L.K | P.Mem e} :=
  (RecordDatum.finite_centralIdem laws).subset fun e he =>
    ⟨(I.avail_central e (P.avail e he)).1, (I.avail_central e (P.avail e he)).2.1⟩

/-- **The members of a record family form a finite type.** -/
@[instance_reducible]
noncomputable def memFintype (P : I.FamilyInput) : Fintype {e : R.Reg → L.K // P.Mem e} :=
  (finite_mem P).fintype

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
