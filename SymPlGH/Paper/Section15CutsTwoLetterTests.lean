module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReach
public import SymPlGH.Evaluation.Odd.Record.ReadingAtom
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReach

/-!
# Section 15.12, clause (CU): the algebra `𝒞` of the cuts with its test on the two-letter parts

The algebra `𝒞` of the cuts is tested on the lifts, at every place, of the objects of grade zero; by the finite test
of step 15.p.9.cuts it is the set of the central elements whose two actions agree on the lift of the host `B` and on
the lifts of the parts of grade zero of the two-letter strings `F_L F_L` and `F_R F_R`, at every place. Over whole
lifts `W` (whose scalars are the central elements agreeing on the hosts), a family of further tests `T` (bimodule
projections on opened words, the lifts of the two-letter parts) gives the algebra

`𝒞 = {z | z is a scalar of W and the two actions of z agree on every test}` (`TestScalar`).

* `testScalar_prod`, `testScalar_add`, `testScalar_sub`, `testScalar_smul`, `testScalar_unit`, `testScalar_star`:
  `𝒞` is a unital algebra closed under the involution; `testAlgebra`: as an algebra of central multiplications.
* `IsPrintedCut`: a cut, a minimal nonzero self-adjoint idempotent of `𝒞`; `IsPrintedCutUnder`: a cut under `k`.
* `printedCut_split`: **every element of `𝒞` is a scalar on each cut** when the field splits the centre.
* `printedCut_eq_sum_atoms`, `exists_atom_le_printedCut`: every cut is the sum of the atoms of the scalars of `W`
  below it, and there is at least one; `atom_prod_printedCut`: an atom lies below a cut or is orthogonal to it;
  `printedCut_orth`: two different cuts are orthogonal.
* `exists_printedCut_ge_atom`: **every atom of the scalars of `W` below a projection `k` of `𝒞` lies below exactly
  one cut under `k`** (`printedCut_unique_ge_atom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **Tests of the scalars**: bimodule self-adjoint maps on opened words (the lifts of the parts of grade zero of the
two-letter strings at every place). -/
structure LiftTests (R : RecordDatum L) (laws : R.Laws) where
  ι : Type
  word : ι → List (Fin R.letters)
  proj : ∀ i, R.OMap (word i) (word i)
  obimod : ∀ i, R.OBimod laws (proj i)
  adj : ∀ i, oadj laws (proj i) = proj i

variable (W : R.WholeLifts laws) (T : LiftTests R laws)

/-- **The algebra `𝒞` of the cuts with the tests**: the scalars of the whole lifts whose two actions agree on every
test. -/
def TestScalar (z : R.Reg → L.K) : Prop :=
  W.Scalar z ∧ ∀ i, ocut R z (T.proj i) = rcut laws z (T.proj i)

variable {W T}

theorem TestScalar.scalar {z : R.Reg → L.K} (h : TestScalar W T z) : W.Scalar z := h.1

theorem testScalar_prod {z z' : R.Reg → L.K} (hz : TestScalar W T z) (hz' : TestScalar W T z') :
    TestScalar W T (R.prod z z') := by
  refine ⟨W.scalar_prod hz.1 hz'.1, fun i => ?_⟩
  rw [← ocut_ocut laws, hz'.2 i, ← rcut_ocut laws hz.1.1, hz.2 i, rcut_rcut hz.1.1 hz'.1.1]

theorem testScalar_add {z z' : R.Reg → L.K} (hz : TestScalar W T z) (hz' : TestScalar W T z') :
    TestScalar W T (z + z') :=
  ⟨W.scalar_add hz.1 hz'.1, fun i => by rw [ocut_add_cuts, rcut_add_cuts, hz.2 i, hz'.2 i]⟩

theorem testScalar_smul (c : L.K) {z : R.Reg → L.K} (hz : TestScalar W T z) : TestScalar W T (c • z) :=
  ⟨W.scalar_smul c hz.1, fun i => by rw [ocut_smul_left, rcut_smul_left, hz.2 i]⟩

theorem testScalar_sub {z z' : R.Reg → L.K} (hz : TestScalar W T z) (hz' : TestScalar W T z') :
    TestScalar W T (z - z') := by
  have h := testScalar_add hz (testScalar_smul (-1) hz')
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

theorem testScalar_unit (hW : W.Laws) : TestScalar W T R.unit :=
  ⟨W.scalar_unit hW, fun i => by rw [ocut_unit laws, rcut_unit_left (T.obimod i).1]⟩

theorem testScalar_star (hW : W.Laws) {z : R.Reg → L.K} (hz : TestScalar W T z) : TestScalar W T (R.star z) := by
  refine ⟨W.scalar_star hW hz.1, fun i => ?_⟩
  have h := congrArg (oadj laws) (hz.2 i)
  rw [oadj_ocut laws hz.1.1 _ (T.obimod i).2.1, oadj_rcut hz.1.1 _ (T.obimod i).2.2, T.adj i] at h
  exact h

theorem testScalar_zero (hW : W.Laws) : TestScalar W T 0 := by
  have h := testScalar_smul (W := W) (T := T) (0 : L.K) (testScalar_unit hW)
  rwa [zero_smul] at h

variable (W T) in
/-- **The algebra `𝒞` as an algebra of central multiplications.** -/
def testAlgebra (hW : W.Laws) : Subalgebra L.K (Matrix R.Reg R.Reg L.K) where
  carrier := {M | ∃ z, TestScalar W T z ∧ M = R.leftMul z}
  mul_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨R.prod z z', testScalar_prod hz hz', leftMul_mul_leftMul laws z z'⟩
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', testScalar_add hz hz', (leftMul_add z z').symm⟩
  algebraMap_mem' c :=
    ⟨c • R.unit, testScalar_smul c (testScalar_unit hW), by
      rw [leftMul_smul, leftMul_unit laws, Algebra.algebraMap_eq_smul_one]⟩

theorem leftMul_mem_testAlgebra (hW : W.Laws) {z : R.Reg → L.K} :
    R.leftMul z ∈ testAlgebra W T hW ↔ TestScalar W T z := by
  constructor
  · rintro ⟨z', hz', h⟩
    rwa [leftMul_injective laws h]
  · exact fun hz => ⟨z, hz, rfl⟩

theorem testAlgebra_le (hW : W.Laws) : testAlgebra W T hW ≤ centralMul laws := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz.1.1, rfl⟩

theorem adj_mem_testAlgebra (hW : W.Laws) : ∀ M ∈ testAlgebra W T hW, R.adj M ∈ testAlgebra W T hW := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨R.star z, testScalar_star hW hz, adj_leftMul' laws z⟩

variable (W T) in
/-- **A cut** (clause (CU)): a nonzero self-adjoint idempotent of `𝒞` with no nonzero self-adjoint idempotent of `𝒞`
strictly below it. -/
def IsPrintedCut (e : R.Reg → L.K) : Prop :=
  TestScalar W T e ∧ R.star e = e ∧ R.prod e e = e ∧ e ≠ 0 ∧
    ∀ z, TestScalar W T z → R.star z = z → R.prod z z = z → R.prod e z = z → z = 0 ∨ z = e

variable (W T) in
/-- **A cut under `k`**: a cut below `k`. -/
def IsPrintedCutUnder (k e : R.Reg → L.K) : Prop := IsPrintedCut W T e ∧ R.prod k e = e

/-- **Every element of `𝒞` is a scalar on each cut** when the field splits the centre. -/
theorem printedCut_split (hW : W.Laws) (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a) {e : R.Reg → L.K}
    (he : IsPrintedCut W T e) {z : R.Reg → L.K} (hz : TestScalar W T z) : ∃ c : L.K, R.prod e z = c • e :=
  prod_eq_smul_of_minimal_algebra laws (testAlgebra_le hW) (adj_mem_testAlgebra hW) hmin
    ((leftMul_mem_testAlgebra hW).2 he.1) he.2.2.1 he.2.2.2.1
    (fun z' hz' hs hi hle => he.2.2.2.2 z' ((leftMul_mem_testAlgebra hW).1 hz') hs hi hle)
    ((leftMul_mem_testAlgebra hW).2 hz)

/-- **An atom of the scalars lies below a projection of `𝒞` or is orthogonal to it.** -/
theorem atom_prod_printedCut (a : W.Atom) {e : R.Reg → L.K} (he : TestScalar W T e) (hes : R.star e = e)
    (hee : R.prod e e = e) : R.prod a.1 e = a.1 ∨ R.prod a.1 e = 0 :=
  atom_prod_cases a he.1 hes hee

/-- **Two different cuts are orthogonal.** -/
theorem printedCut_orth {e e' : R.Reg → L.K} (he : IsPrintedCut W T e) (he' : IsPrintedCut W T e')
    (hne : e ≠ e') : R.prod e e' = 0 := by
  have hc : R.IsCentral e := he.1.1.1
  have hc' : R.IsCentral e' := he'.1.1.1
  have hz : TestScalar W T (R.prod e e') := testScalar_prod he.1 he'.1
  have hzs : R.star (R.prod e e') = R.prod e e' := by
    rw [star_prod laws, he.2.1, he'.2.1, prod_comm_of_central hc']
  have hzz : R.prod (R.prod e e') (R.prod e e') = R.prod e e' := by
    rw [R.prod_assoc laws, ← R.prod_assoc laws e', prod_comm_of_central hc' e, R.prod_assoc laws e,
      he'.2.2.1, ← R.prod_assoc laws, he.2.2.1]
  have h1 : R.prod e (R.prod e e') = R.prod e e' := by rw [← R.prod_assoc laws, he.2.2.1]
  have h2 : R.prod e' (R.prod e e') = R.prod e e' := by
    rw [prod_comm_of_central hc e', ← R.prod_assoc laws, he'.2.2.1]
  rcases he.2.2.2.2 _ hz hzs hzz h1 with h | h
  · exact h
  rcases he'.2.2.2.2 _ hz hzs hzz h2 with h' | h'
  · exact h'
  · exact absurd (h.symm.trans h') hne

variable [Fintype W.Atom]

open Classical in
variable (W) in
/-- The atoms of the scalars of `W` below `z`. -/
def atomsUnder (z : R.Reg → L.K) : Finset W.Atom := Finset.univ.filter fun e : W.Atom => R.prod e.1 z = e.1

omit [Fintype W.Atom] in
theorem prod_atom_ite (e k : W.Atom) [Decidable (e = k)] : R.prod e.1 k.1 = if e = k then e.1 else 0 := by
  split_ifs with h
  · subst h
    exact e.2.2.2.1
  · exact atom_prod_eq_zero_of_ne h

theorem mem_atomsUnder {z : R.Reg → L.K} {e : W.Atom} : e ∈ atomsUnder W z ↔ R.prod e.1 z = e.1 := by
  classical
  unfold atomsUnder
  simp

/-- **A self-adjoint idempotent scalar of `W` is the sum of the atoms below it.** -/
theorem sum_atomsUnder_eq {z : R.Reg → L.K} (hz : W.Scalar z) (hzs : R.star z = z) (hzz : R.prod z z = z) :
    z = ∑ e ∈ atomsUnder W z, e.1 := by
  classical
  obtain ⟨S, hS⟩ := exists_sum_atomsBelow (W := W) hz hzs hzz
  have h1 : ∀ a ∈ S, a.1.1 = ∑ e ∈ atomsUnder W z, R.prod e.1 a.1.1 := by
    intro a _
    simp_rw [prod_atom_ite]
    rw [Finset.sum_ite_eq' (atomsUnder W z) a.1 (fun e => e.1)]
    have ha : a.1 ∈ atomsUnder W z := mem_atomsUnder.2 a.2
    simp only [ha, ↓reduceIte]
  calc z = ∑ a ∈ S, a.1.1 := hS
    _ = ∑ a ∈ S, ∑ e ∈ atomsUnder W z, R.prod e.1 a.1.1 := Finset.sum_congr rfl h1
    _ = ∑ e ∈ atomsUnder W z, ∑ a ∈ S, R.prod e.1 a.1.1 := Finset.sum_comm
    _ = ∑ e ∈ atomsUnder W z, R.prod e.1 z := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← R.prod_sum_right, ← hS]
    _ = ∑ e ∈ atomsUnder W z, e.1 :=
        Finset.sum_congr rfl fun e he => mem_atomsUnder.1 he

/-- **Every cut is the sum of the atoms of the scalars of `W` below it.** -/
theorem printedCut_eq_sum_atoms {e : R.Reg → L.K} (he : IsPrintedCut W T e) :
    e = ∑ a ∈ atomsUnder W e, a.1 :=
  sum_atomsUnder_eq he.1.1 he.2.1 he.2.2.1

/-- **Below every cut lies an atom of the scalars of `W`.** -/
theorem exists_atom_le_printedCut {e : R.Reg → L.K} (he : IsPrintedCut W T e) :
    ∃ a : W.Atom, R.prod a.1 e = a.1 := by
  by_contra hno
  push Not at hno
  have hS : atomsUnder W e = ∅ := by
    ext a
    simp only [mem_atomsUnder, Finset.notMem_empty, iff_false]
    exact hno a
  have h := printedCut_eq_sum_atoms he
  rw [hS, Finset.sum_empty] at h
  exact he.2.2.2.1 h

omit [Fintype W.Atom] in
theorem prod_comm_testScalar {z z' : R.Reg → L.K} (hz : TestScalar W T z) : R.prod z z' = R.prod z' z :=
  prod_comm_of_central hz.1.1 z'

/-- **Every atom of the scalars of `W` below a projection `k` of `𝒞` lies below a cut under `k`.** -/
theorem exists_printedCut_ge_atom {k : R.Reg → L.K} (hk : TestScalar W T k) (hks : R.star k = k)
    (hkk : R.prod k k = k) (a : W.Atom) (hak : R.prod a.1 k = a.1) :
    ∃ e, IsPrintedCutUnder W T k e ∧ R.prod a.1 e = a.1 := by
  classical
  -- among the projections of `𝒞` below `k` containing `a`, take one with fewest atoms below it
  let P : (R.Reg → L.K) → Prop := fun e => TestScalar W T e ∧ R.star e = e ∧ R.prod e e = e ∧ R.prod k e = e ∧
    R.prod a.1 e = a.1
  have hPk : P k := ⟨hk, hks, hkk, hkk, hak⟩
  have hex : ∃ n, ∃ e, P e ∧ (atomsUnder W e).card = n := ⟨_, k, hPk, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨e, hPe, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ e', P e' → n₀ ≤ (atomsUnder W e').card := fun e' he' =>
    Nat.find_min' hex ⟨e', he', rfl⟩
  obtain ⟨heT, hes, hee, hke, hae⟩ := hPe
  have hec : R.IsCentral e := heT.1.1
  have ha0 : a.1 ≠ 0 := a.2.2.2.2.1
  have he0 : e ≠ 0 := by
    intro h
    rw [h, prod_zero_right'] at hae
    exact ha0 hae.symm
  -- the atoms below a projection `z ≤ e` of `𝒞` are among those below `e`
  have hsub : ∀ z, TestScalar W T z → R.prod e z = z →
      atomsUnder W z ⊆ atomsUnder W e := by
    intro z _ hez b hb
    rw [mem_atomsUnder] at hb ⊢
    calc R.prod b.1 e = R.prod (R.prod b.1 z) e := by rw [hb]
      _ = R.prod b.1 (R.prod z e) := R.prod_assoc laws _ _ _
      _ = R.prod b.1 (R.prod e z) := by rw [prod_comm_of_central hec z]
      _ = R.prod b.1 z := by rw [hez]
      _ = b.1 := hb
  refine ⟨e, ⟨⟨heT, hes, hee, he0, fun z hz hzs hzz hez => ?_⟩, hke⟩, hae⟩
  by_contra hne
  push Not at hne
  obtain ⟨hz0, hze⟩ := hne
  have hzc : R.IsCentral z := hz.1.1
  have hsumz := sum_atomsUnder_eq hz.1 hzs hzz
  have hsume := sum_atomsUnder_eq heT.1 hes hee
  -- the atoms below `z` form a proper subset of those below `e`
  have hproper : ∀ z', TestScalar W T z' → R.star z' = z' → R.prod z' z' = z' → R.prod e z' = z' → z' ≠ e →
      atomsUnder W z' ⊂ atomsUnder W e := by
    intro z' hz' hz's hz'z hez' hne'
    refine (Finset.ssubset_iff_subset_ne).2 ⟨hsub z' hz' hez', fun hEq => hne' ?_⟩
    rw [sum_atomsUnder_eq hz'.1 hz's hz'z, hEq, ← hsume]
  rcases atom_prod_printedCut a hz hzs hzz with haz | haz
  · -- `a ≤ z`: `z` has fewer atoms
    have hlt := Finset.card_lt_card (hproper z hz hzs hzz hez hze)
    have hPz : P z := ⟨hz, hzs, hzz, by
      calc R.prod k z = R.prod k (R.prod e z) := by rw [hez]
        _ = R.prod (R.prod k e) z := (R.prod_assoc laws _ _ _).symm
        _ = R.prod e z := by rw [hke]
        _ = z := hez, haz⟩
    have := hmin z hPz
    omega
  · -- `a ⊥ z`: `e - z` contains `a` and has fewer atoms
    have hd : TestScalar W T (e - z) := testScalar_sub heT hz
    have hds : R.star (e - z) = e - z := by
      rw [sub_eq_add_neg, ← neg_one_smul L.K z, PhaseMember.star_add, PhaseMember.star_smul, hes, hzs, map_neg, map_one]
    have hze' : R.prod z e = z := by rw [prod_comm_of_central hzc e, hez]
    have hdd : R.prod (e - z) (e - z) = e - z := by
      rw [prod_sub_left', prod_sub_right', prod_sub_right', hee, hez, hze', hzz]
      abel
    have hed : R.prod e (e - z) = e - z := by rw [prod_sub_right', hee, hez]
    have hdne : e - z ≠ e := by
      intro h
      apply hz0
      have : e - z - e = 0 := by rw [h, sub_self]
      rw [sub_sub_cancel_left, neg_eq_zero] at this
      exact this
    have hlt := Finset.card_lt_card (hproper (e - z) hd hds hdd hed hdne)
    have hPd : P (e - z) := ⟨hd, hds, hdd, by
      rw [prod_sub_right', hke]
      congr 1
      calc R.prod k z = R.prod k (R.prod e z) := by rw [hez]
        _ = R.prod (R.prod k e) z := (R.prod_assoc laws _ _ _).symm
        _ = R.prod e z := by rw [hke]
        _ = z := hez, by rw [prod_sub_right', hae, haz, sub_zero]⟩
    have := hmin (e - z) hPd
    omega

omit [Fintype W.Atom] in
/-- **The cut above an atom is unique.** -/
theorem printedCut_unique_ge_atom (a : W.Atom) {e e' : R.Reg → L.K} (he : IsPrintedCut W T e)
    (he' : IsPrintedCut W T e') (hae : R.prod a.1 e = a.1) (hae' : R.prod a.1 e' = a.1) : e = e' := by
  by_contra hne
  have h0 := printedCut_orth he he' hne
  have : R.prod a.1 (R.prod e e') = a.1 := by rw [← R.prod_assoc laws, hae, hae']
  rw [h0, prod_zero_right'] at this
  exact a.2.2.2.2.1 this.symm

end SymPlGH.Paper.Section15Steps
