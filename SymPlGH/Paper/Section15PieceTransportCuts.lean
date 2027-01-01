module

public import SymPlGH.Paper.Section15CutsScalarInclusion
public import SymPlGH.Paper.Section15CutsClassCornerTests
public import SymPlGH.Paper.Section15CutsTestStrandNat
public import SymPlGH.Evaluation.Odd.Record.VacuaCentralCut
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellDensity
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms

/-!
# Lemma 15.72(iii): the algebra `𝒞` of the cuts, clause (CU)

The printed `𝒞` (step 15.cuts) is the set of the central elements whose two actions agree on the lift of every object
of grade zero (`TestLifts.InPrintedC`); by the finite test it is the algebra of the scalars of the whole lifts with the
tests on the parts of grade zero of the two-letter strings (`TestLifts.inPrintedC_iff_testScalar`). Lemma 15.72(iii):

* `TestLifts.inPrintedC_algebra`: **`𝒞` is a commutative algebra closed under adjoints**;
* `TestLifts.inPrintedC_of_closed`: **`𝒞` contains the closed diagrams of the lifts**: a closed map passed by every
  whole type and every test is the cut of the identity of the empty word by an element of `𝒞`;
* `TestLifts.inPrintedC_agree_placeSum`: **the two actions of an element of `𝒞` agree on `𝒩 ⊗ X`**, the sum over the
  places of the parts `p_c X^♮_c` of the lifts of `X` cut by the place projections (L3);
* `TestLifts.inPrintedC_of_realised`: **`𝒞` contains every realisable central projection**, by the projection rule
  for the empty string on the vacua and on the tests;
* `TestLifts.printedCuts_under`: **the cuts under a projection `k` of `𝒞`** are finitely many orthogonal central
  projections with the sum `k`, and every element of `𝒞` and every closed diagram of the lifts is a scalar on each of
  them (the two properties of Lemma 15.71); the record field splits the centre (Lemma 15.19), and over such a field a
  minimal projection of the commutative algebra `𝒞` of central elements makes every element of `𝒞` a scalar;
* `TestLifts.lemma_15_72_iii`: the clause (iii) at the printed setting, the whole lifts of a cell with its fused
  letters over a field splitting the centre, the projection rules for the realised maps on the vacua and on the
  tests.

Paper: Lemma 15.72(iii); step 15.cuts; clause (CU); step 15.p.9.cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws}

namespace TestLifts

variable (G : TestLifts W T)

/-- **`𝒞` is a commutative algebra closed under adjoints** (Lemma 15.72(iii)): it contains `0` and the unit, is closed
under sums, scalar multiples, products and the involution, and its elements commute with every element. -/
theorem inPrintedC_algebra (hW : W.Laws) :
    G.InPrintedC R.unit ∧ G.InPrintedC 0 ∧
    (∀ z z', G.InPrintedC z → G.InPrintedC z' → G.InPrintedC (z + z')) ∧
    (∀ (c : L.K) z, G.InPrintedC z → G.InPrintedC (c • z)) ∧
    (∀ z z', G.InPrintedC z → G.InPrintedC z' → G.InPrintedC (R.prod z z')) ∧
    (∀ z, G.InPrintedC z → G.InPrintedC (R.star z)) ∧
    (∀ z z', G.InPrintedC z → R.prod z z' = R.prod z' z) := by
  simp only [G.inPrintedC_iff_testScalar hW]
  exact ⟨testScalar_unit hW, testScalar_zero hW, fun _ _ => testScalar_add, fun c _ => testScalar_smul c,
    fun _ _ => testScalar_prod, fun _ => testScalar_star hW, fun _ _ hz => prod_comm_testScalar hz⟩

/-- **`𝒞` contains the closed diagrams of the lifts** (Lemma 15.72(iii)): a closed map of the lifts, passed by every
whole type and by every test, is the cut of the identity of the empty word by an element of `𝒞`. -/
theorem inPrintedC_of_closed (hW : W.Laws) (Q : TestStrand T) {f : R.OMap [] []}
    (hf : W.NeutralMap (U := []) (U' := []) f) (hQ : ∀ i, Q.Nat i f) :
    ∃ z, G.InPrintedC z ∧ f = ocut R z (oid laws []) := by
  obtain ⟨z, hz, rfl⟩ := scalar_of_neutral_nil hW hf
  exact ⟨z, (G.inPrintedC_iff_testScalar hW z).2 ⟨hz, fun i => TestStrand.nat_closed i hz.1 (hQ i)⟩, rfl⟩

/-- **The two actions of an element of `𝒞` agree on `𝒩 ⊗ X`** (Lemma 15.72(iii)): for an object `X` of grade zero,
`𝒩 ⊗ X` is the sum over the places `c` of the parts `p_c X^♮_c` of its lifts cut by the place projections, which lie
in `𝒞` (L3); the two actions agree on each part. -/
theorem inPrintedC_agree_placeSum {z : R.Reg → L.K} (hz : G.InPrintedC z) {u : List (Fin R.letters)} {ι : Type}
    (s : Finset ι) (c : ι → R.Reg → L.K) (hc : ∀ j ∈ s, G.InPrintedC (c j)) (o : ι → G.O)
    (hu : ∀ j, G.word (o j) = u) {P : R.OMap u u}
    (hP : P = ∑ j ∈ s, ocut R (c j) (ocast R (hu j) (hu j) (G.lift (o j)))) :
    ocut R z P = rcut laws z P := by
  rw [hP, ocut_finsum_right, rcut_finsum_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ocut_ocut laws, prod_comm_of_central hz.1, ← ocut_ocut laws, ocut_ocast, hz.2 (o j), ← rcut_ocast,
    rcut_ocut laws (hc j hj).1]

/-- **`𝒞` contains every realisable central projection** (Lemma 15.72(iii); step 15.p.9.cuts: the projection rule for
the empty string at every place): over the whole lifts of a cell with fused letters, when the projection rule holds on
the words of wire letters of the vacua for a class of maps and the tests have the projection rule for a class
containing the maps carried into it, a central idempotent whose cut of the empty word is carried into the class lies
in `𝒞`. -/
theorem inPrintedC_of_realised {C : WireCell laws} (hC : C.Laws) (G : TestLifts (WireCell.lifts C) T)
    {F : C.vacua.FusedLetters} {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop}
    (hw : C.vacua.ProjRuleOn F.wire Act) (Q : TestStrand T)
    {ActQ : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop} (hQ : Q.ProjRule ActQ)
    (hsub : ∀ {u : List (Fin R.letters)} (J : R.OMap u u), Act (F.flatConj J) → ActQ J)
    {z : R.Reg → L.K} (hz : R.IsCentral z) (hzz : R.prod z z = z)
    (hA : Act (F.flatConj (ocut R z (oid laws [])))) : G.InPrintedC z := by
  have hS : (WireCell.lifts C).Scalar z :=
    WireCell.lifts_scalar_of_available hC (RecordVacua.availableCuts_of_projRule F hw hz hzz hA) rfl hz
  have hJb : R.OBimod laws (ocut R z (oid laws [])) := obimod_ocut hz (obimod_oid laws [])
  have hJi : ocomp laws (ocut R z (oid laws [])) (ocut R z (oid laws [])) = ocut R z (oid laws []) := by
    rw [← ocut_ocomp, ocomp_oid_left laws _ hJb.1, ocut_ocut laws, hzz]
  refine (G.inPrintedC_iff_testScalar (WireCell.lifts_laws hC) z).2 ⟨hS, fun i => ?_⟩
  refine TestStrand.nat_closed i hz (hQ i _ (hsub _ hA) hJb 1 one_ne_zero ?_)
  rw [inv_one, one_smul, hJi]

/-- **The cuts under a projection `k` of `𝒞`** (Lemma 15.72(iii)): over a field splitting the centre (the record field,
Lemma 15.19), the minimal projections of `𝒞` below `k` form a finite set `S` of orthogonal central projections with the
sum `k`, every element of `𝒞` is a scalar on each of them, and so is every closed diagram of the lifts (the two
properties of Lemma 15.71: the two actions agree on the lifts, and the closed diagrams are scalars). -/
theorem printedCuts_under (hW : W.Laws) (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a) (Q : TestStrand T)
    {k : R.Reg → L.K} (hk : G.InPrintedC k) (hkk : R.prod k k = k) :
    ∃ S : Finset (R.Reg → L.K), (∀ e, e ∈ S ↔ IsPrintedCutUnder W T k e) ∧ k = ∑ e ∈ S, e ∧
      (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → R.prod e e' = 0) ∧
      (∀ e ∈ S, G.InPrintedC e ∧ R.star e = e ∧ R.prod e e = e ∧ e ≠ 0) ∧
      (∀ e ∈ S, ∀ z, G.InPrintedC z → ∃ c : L.K, R.prod e z = c • e) ∧
      (∀ e ∈ S, ∀ f : R.OMap [] [], W.NeutralMap (U := []) (U' := []) f → (∀ i, Q.Nat i f) →
        ∃ c : L.K, ocut R e f = c • ocut R e (oid laws [])) := by
  classical
  have : Fintype W.Atom := (W.availSet_finite).fintype
  have hkT : TestScalar W T k := (G.inPrintedC_iff_testScalar hW k).1 hk
  have hkc : R.IsCentral k := hkT.1.1
  have hks : R.star k = k := star_eq_of_centralIdem laws hkc hkk
  have hcut_ci : ∀ e, IsPrintedCutUnder W T k e → R.IsCentralIdem e := fun e he => ⟨he.1.1.1.1, he.1.2.2.1⟩
  let S : Finset (R.Reg → L.K) :=
    (finite_centralIdem (R := R) (laws := laws)).toFinset.filter (IsPrintedCutUnder W T k)
  have hS : ∀ e, e ∈ S ↔ IsPrintedCutUnder W T k e := by
    intro e
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hcut_ci e h, h⟩⟩
  have horth : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → R.prod e e' = 0 := fun e he e' he' hne =>
    printedCut_orth ((hS e).1 he).1 ((hS e').1 he').1 hne
  have hT : ∀ e ∈ S, TestScalar W T e := fun e he => ((hS e).1 he).1.1
  -- the sum of the cuts
  set s := ∑ e ∈ S, e with hsdef
  have hsT : TestScalar W T s := testScalar_finsum hW S id hT
  have hsc : R.IsCentral s := hsT.1.1
  have hss : R.prod s s = s :=
    prod_finsum_self_of_orth S (fun e he => ((hS e).1 he).1.2.2.1) horth hsc
  have hes : ∀ e ∈ S, R.prod e s = e := by
    intro e he
    rw [hsdef, R.prod_sum_right, Finset.sum_eq_single e (fun e' he' hne => horth e he e' he' (Ne.symm hne))
      (fun hn => absurd he hn), ((hS e).1 he).1.2.2.1]
  have hsk : R.prod s k = s := by
    rw [hsdef, R.prod_sum_left]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [prod_comm_of_central ((hT e he).1.1), ((hS e).1 he).2]
  have hsum : k = s := by
    by_contra hne
    set d := k - s with hddef
    have hdT : TestScalar W T d := testScalar_sub hkT hsT
    have hks' : R.prod k s = s := by rw [prod_comm_of_central hkc, hsk]
    have hdd : R.prod d d = d := by
      rw [hddef, prod_sub_left', prod_sub_right', prod_sub_right', hkk, hks', hsk, hss]
      abel
    have hdc : R.IsCentral d := hdT.1.1
    have hds : R.star d = d := star_eq_of_centralIdem laws hdc hdd
    have hd0 : d ≠ 0 := fun h => hne (sub_eq_zero.1 h)
    obtain ⟨A, hA⟩ := exists_sum_atomsBelow (W := W) hdT.1 hds hdd
    obtain ⟨a, -⟩ : A.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      exact hd0 (hA.trans Finset.sum_empty)
    have had : R.prod a.1.1 d = a.1.1 := a.2
    have hdk : R.prod d k = d := by
      rw [hddef, prod_sub_left', hkk, hsk]
    have hak : R.prod a.1.1 k = a.1.1 := by rw [← had, R.prod_assoc laws, hdk]
    obtain ⟨e, he, hae⟩ := exists_printedCut_ge_atom hkT hks hkk a.1 hak
    have heS : e ∈ S := (hS e).2 he
    have has : R.prod a.1.1 s = a.1.1 := by rw [← hae, R.prod_assoc laws, hes e heS]
    have h0 : R.prod a.1.1 d = 0 := by
      refine (congrArg (R.prod a.1.1) hddef).trans ?_
      rw [prod_sub_right', hak, has, sub_self]
    exact a.1.2.2.2.2.1 (had.symm.trans h0)
  have hsplit : ∀ e ∈ S, ∀ z, G.InPrintedC z → ∃ c : L.K, R.prod e z = c • e := fun e he z hz =>
    printedCut_split hW hmin ((hS e).1 he).1 ((G.inPrintedC_iff_testScalar hW z).1 hz)
  refine ⟨S, hS, hsum, horth, fun e he => ⟨(G.inPrintedC_iff_testScalar hW e).2 (hT e he),
    ((hS e).1 he).1.2.1, ((hS e).1 he).1.2.2.1, ((hS e).1 he).1.2.2.2.1⟩, hsplit, fun e he f hf hQ => ?_⟩
  obtain ⟨x, hx, rfl⟩ := G.inPrintedC_of_closed hW Q hf hQ
  obtain ⟨c, hc⟩ := hsplit e he x hx
  exact ⟨c, by rw [ocut_ocut laws, hc, ocut_smul_left]⟩

/-- **Lemma 15.72(iii)** (clause (CU)) at the printed setting: the whole lifts of a cell with fused letters over a field
splitting the centre (the record field, Lemma 15.19), the lifts `G` of the objects of grade zero with the tests on the
two-letter parts and their strand `Q`, the projection rule for a class of maps on the words of wire letters of the
vacua and the projection rule of the tests for a class containing the maps carried into it. The realisable central projections are the central idempotents whose cut of the empty word
is carried into the class.

* the finite test: a central element lies in `𝒞` as soon as its two actions agree on the hosts and on the parts of
  grade zero of the two-letter strings;
* `𝒞` is a commutative algebra closed under adjoints;
* it contains every realisable central projection, and the closed diagrams of the lifts;
* the two actions of each of its elements agree on `𝒩 ⊗ X`, the sum of the parts `p_c X^♮_c` (L3);
* for a realisable central projection `k` the cuts under `k` are finitely many orthogonal central projections with the
  sum `k`, each in `𝒞`, and every element of `𝒞` and every closed diagram of the lifts is a scalar on each of them. -/
theorem lemma_15_72_iii {C : WireCell laws} (hC : C.Laws) (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a)
    (G : TestLifts (WireCell.lifts C) T)
    {F : C.vacua.FusedLetters} {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop}
    (hw : C.vacua.ProjRuleOn F.wire Act) (Q : TestStrand T)
    {ActQ : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop} (hQ : Q.ProjRule ActQ)
    (hsub : ∀ {u : List (Fin R.letters)} (J : R.OMap u u), Act (F.flatConj J) → ActQ J) :
    -- the finite test
    (∀ z, G.InPrintedC z ↔ TestScalar (WireCell.lifts C) T z) ∧
    -- a commutative algebra closed under adjoints
    (G.InPrintedC R.unit ∧ G.InPrintedC 0 ∧
      (∀ z z', G.InPrintedC z → G.InPrintedC z' → G.InPrintedC (z + z')) ∧
      (∀ (c : L.K) z, G.InPrintedC z → G.InPrintedC (c • z)) ∧
      (∀ z z', G.InPrintedC z → G.InPrintedC z' → G.InPrintedC (R.prod z z')) ∧
      (∀ z, G.InPrintedC z → G.InPrintedC (R.star z)) ∧
      (∀ z z', G.InPrintedC z → R.prod z z' = R.prod z' z)) ∧
    -- every realisable central projection
    (∀ z, R.IsCentral z → R.prod z z = z → Act (F.flatConj (ocut R z (oid laws []))) → G.InPrintedC z) ∧
    -- the closed diagrams of the lifts
    (∀ f : R.OMap [] [], (WireCell.lifts C).NeutralMap (U := []) (U' := []) f → (∀ i, Q.Nat i f) →
      ∃ z, G.InPrintedC z ∧ f = ocut R z (oid laws [])) ∧
    -- the two actions agree on `𝒩 ⊗ X`
    (∀ z, G.InPrintedC z → ∀ {u : List (Fin R.letters)} {ι : Type} (s : Finset ι) (c : ι → R.Reg → L.K),
      (∀ j ∈ s, G.InPrintedC (c j)) → ∀ (o : ι → G.O) (hu : ∀ j, G.word (o j) = u) {P : R.OMap u u},
      P = ∑ j ∈ s, ocut R (c j) (ocast R (hu j) (hu j) (G.lift (o j))) → ocut R z P = rcut laws z P) ∧
    -- the cuts under a realisable central projection
    (∀ k, R.IsCentral k → R.prod k k = k → Act (F.flatConj (ocut R k (oid laws []))) →
      ∃ S : Finset (R.Reg → L.K), (∀ e, e ∈ S ↔ IsPrintedCutUnder (WireCell.lifts C) T k e) ∧ k = ∑ e ∈ S, e ∧
        (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → R.prod e e' = 0) ∧
        (∀ e ∈ S, G.InPrintedC e ∧ R.star e = e ∧ R.prod e e = e ∧ e ≠ 0) ∧
        (∀ e ∈ S, ∀ z, G.InPrintedC z → ∃ c : L.K, R.prod e z = c • e) ∧
        (∀ e ∈ S, ∀ f : R.OMap [] [], (WireCell.lifts C).NeutralMap (U := []) (U' := []) f → (∀ i, Q.Nat i f) →
          ∃ c : L.K, ocut R e f = c • ocut R e (oid laws []))) := by
  have hW := WireCell.lifts_laws hC
  have hreal : ∀ z, R.IsCentral z → R.prod z z = z → Act (F.flatConj (ocut R z (oid laws []))) → G.InPrintedC z :=
    fun z hz hzz hA => inPrintedC_of_realised hC G hw Q hQ hsub hz hzz hA
  exact ⟨G.inPrintedC_iff_testScalar hW, G.inPrintedC_algebra hW, hreal,
    fun f hf hQf => G.inPrintedC_of_closed hW Q hf hQf,
    fun z hz _ _ s c hc o hu _ hP => G.inPrintedC_agree_placeSum hz s c hc o hu hP,
    fun k hk hkk hA => G.printedCuts_under hW hmin Q (hreal k hk hkk hA) hkk⟩

/-- A map `p` of a word `w` is cut out of an equal word `w'` by the identity, when the map of `w'` is `p`. -/
theorem ocomp_oadj_ocast_oid {w w' : List (Fin R.letters)} (h : w = w') {p : R.OMap w w} (hp : R.LeftLinear p)
    {P : R.OMap w' w'} (hP : HEq P p) :
    ocomp laws (oadj laws (ocast R rfl h (oid laws w))) (ocomp laws P (ocast R rfl h (oid laws w))) = p := by
  subst h
  obtain rfl := eq_of_heq hP
  rw [ocast_rfl, oadj_oid, ocomp_oid_right, ocomp_oid_left laws _ hp]

theorem obimod_ocast_oid {w w' : List (Fin R.letters)} (h : w = w') : R.OBimod laws (ocast R rfl h (oid laws w)) := by
  subst h
  exact obimod_oid laws _

theorem mixWord_eq_mixWWord_single (x : W.T ⊕ T.ι) : mixWord W T x = mixWWord W T [x] := by
  simp [mixWWord]

variable (W T) in
/-- **The lifts of the hosts and the tests** (clause (CU), the finite test): the objects of grade zero given by the
whole types and the tests themselves, each its own lift. -/
def generators (hW : W.Laws) : TestLifts W T where
  O := W.T ⊕ T.ι
  word := mixWord W T
  lift := mixProj W T
  ofMix := id
  word_ofMix _ := rfl
  lift_ofMix _ := HEq.rfl
  emb x := ⟨[x], ocast R rfl (mixWord_eq_mixWWord_single x) (oid laws _), obimod_ocast_oid _,
    ocomp_oadj_ocast_oid _ (obimod_mixProj hW x).1
      ((heq_ocast _ _ _).trans (heq_otensor_oid_nil laws (mixProj W T x) (obimod_mixProj hW x).1))⟩

/-- **On the lifts of the hosts and the tests the printed `𝒞` is the algebra of the scalars with the tests.** -/
theorem generators_inPrintedC_iff (hW : W.Laws) (z : R.Reg → L.K) :
    (generators W T hW).InPrintedC z ↔ TestScalar W T z :=
  (generators W T hW).inPrintedC_iff_testScalar hW z

end TestLifts

end SymPlGH.Paper.Section15Steps
