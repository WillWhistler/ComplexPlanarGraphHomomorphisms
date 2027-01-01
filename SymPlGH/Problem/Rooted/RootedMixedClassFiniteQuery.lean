module

public import SymPlGH.Problem.Rooted.RootedMixedClassBridges

/-!
# Costed selection of a rooted class in a labelled language

The attached probe words have presentation-fixed size. Their placement
uses the supplied root index of the input and the original mixed code.
A restricted language can choose probes only from its legal inputs,
then certify every attached probe word against its query predicate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedRootedClass

open SymPlGH.IsingAmbient
open SymPlGH.GHStatement (ComponentMomentGrid componentProbeMoment componentMomentRecover
  componentMomentRecover_ofFn fp_componentMomentRecover)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {C I K : Type} [Fintype C] [Fintype I] [Field K] {b : ℕ}

abbrev RootedMixedClassFiniteQuery.rootedBits := BitEncoding.nat.prod MixedCode.encoding
open RootedMixedClassFiniteQuery

theorem fp_attachProbeWord_rootedMixedClassFiniteQuery {b : ℕ} (word : List (LabelledProbe b)) (bridge : Fin b) :
    FP rootedBits MixedCode.encoding (attachProbeWord word bridge) := by
  induction word with
  | nil => exact fp_snd BitEncoding.nat MixedCode.encoding
  | cons probe rest ih =>
    have stage := (fp_fst BitEncoding.nat MixedCode.encoding).pair
      (fp_attachProbe probe.code probe.root bridge)
    exact (stage.comp ih).congr (fun _ => rfl)

variable (sourceGood : ℕ × MixedCode → Prop)
variable (rooted : ∀ input, sourceGood input → RootedValid b input)

abbrev pairsOfDistinctValues (M : Fin b → Matrix C C K) (classOf : C → I) :=
  {p : I × I // ∃ input : {input : ℕ × MixedCode // sourceGood input},
    rootedClassValue M classOf p.1 input.val ≠ rootedClassValue M classOf p.2 input.val}

local instance (M : Fin b → Matrix C C K) (classOf : C → I) :
    Fintype (pairsOfDistinctValues sourceGood M classOf) := Fintype.ofFinite _

def RootedMixedClassFiniteQuery.chosenProbe (M : Fin b → Matrix C C K) (classOf : C → I)
    (pair : pairsOfDistinctValues sourceGood M classOf) : LabelledProbe b :=
  let input := Classical.choose pair.property
  let valid := rooted input.val input.property
  ⟨input.val.2, valid.1, valid.2.1, ⟨input.val.1, valid.2.2⟩⟩

omit [Fintype I] in
private theorem chosenProbe_good (M : Fin b → Matrix C C K) (classOf : C → I)
    (pair : pairsOfDistinctValues sourceGood M classOf) :
    sourceGood ((chosenProbe sourceGood rooted M classOf pair).root.val,
      (chosenProbe sourceGood rooted M classOf pair).code) :=
  (Classical.choose pair.property).property

def RootedMixedClassFiniteQuery.probeProfile (M : Fin b → Matrix C C K) (classOf : C → I) (scale : K)
    (sector : I) (pair : pairsOfDistinctValues sourceGood M classOf) : K :=
  let probe := chosenProbe sourceGood rooted M classOf pair
  scale * atRoot M classOf sector probe.code probe.root

omit [Fintype I] in
theorem RootedMixedClassFiniteQuery.profile_complete (M : Fin b → Matrix C C K) (classOf : C → I)
    (scale : K) (nonzero : scale ≠ 0) (i j : I)
    (same : probeProfile sourceGood rooted M classOf scale i =
      probeProfile sourceGood rooted M classOf scale j)
    (input : {input : ℕ × MixedCode // sourceGood input}) :
    rootedClassValue M classOf i input.val = rootedClassValue M classOf j input.val := by
  by_contra different
  let pair : pairsOfDistinctValues sourceGood M classOf := ⟨(i, j), input, different⟩
  let witness := Classical.choose pair.property
  have valid := rooted witness.val witness.property
  have equalProbe := mul_left_cancel₀ nonzero (congrFun same pair)
  have test := Classical.choose_spec pair.property
  apply test
  let root : Fin witness.val.2.vertices := ⟨witness.val.1, valid.2.2⟩
  change atRoot M classOf i witness.val.2 root = atRoot M classOf j witness.val.2 root at equalProbe
  change rootedClassValue M classOf i witness.val = rootedClassValue M classOf j witness.val
  simpa only [rootedClassValue, dite_eq_left valid.2.2] using equalProbe

abbrev RootedMixedClassFiniteQuery.Grid (M : Fin b → Matrix C C K) (classOf : C → I) :=
  ComponentMomentGrid I (pairsOfDistinctValues sourceGood M classOf)

def RootedMixedClassFiniteQuery.probeWord (M : Fin b → Matrix C C K) (classOf : C → I)
    (t : Grid sourceGood M classOf) : List (LabelledProbe b) :=
  (List.ofFn fun j : Fin (Fintype.card (pairsOfDistinctValues sourceGood M classOf)) =>
    let pair := (Fintype.equivFin (pairsOfDistinctValues sourceGood M classOf)).symm j
    List.replicate (t pair).val (chosenProbe sourceGood rooted M classOf pair)).flatten

theorem RootedMixedClassFiniteQuery.probeWord_good (M : Fin b → Matrix C C K) (classOf : C → I)
    (t : Grid sourceGood M classOf) (probe : LabelledProbe b)
    (member : probe ∈ probeWord sourceGood rooted M classOf t) :
    sourceGood (probe.root.val, probe.code) := by
  unfold probeWord at member
  obtain ⟨copies, inList, inside⟩ := List.mem_flatten.mp member
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp inList
  let pair := (Fintype.equivFin (pairsOfDistinctValues sourceGood M classOf)).symm index
  have eq : probe = chosenProbe sourceGood rooted M classOf pair :=
    (List.mem_replicate.mp inside).2
  subst probe
  exact chosenProbe_good sourceGood rooted M classOf pair

theorem RootedMixedClassFiniteQuery.probeWord_product (M : Fin b → Matrix C C K) (classOf : C → I)
    (scale : K) (sector : I) (t : Grid sourceGood M classOf) :
    ((probeWord sourceGood rooted M classOf t).map
      (fun p => scale * atRoot M classOf sector p.code p.root)).prod =
      ∏ pair : pairsOfDistinctValues sourceGood M classOf,
        probeProfile sourceGood rooted M classOf scale sector pair ^ (t pair).val := by
  unfold probeWord
  simp only [List.map_flatten, List.prod_flatten, List.map_ofFn, List.prod_ofFn]
  refine Fintype.prod_equiv (Fintype.equivFin (pairsOfDistinctValues sourceGood M classOf)).symm _ _ ?_
  intro index
  simp only [Function.comp_apply, List.map_replicate, List.prod_replicate]
  rfl

/-- Select one rooted class using probes from the same supplied input
language. The query promise follows from closure under the actual
ordered probe attachments. -/
def rootedClassMixedFiniteQueryOn [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (classOf : C → I) (bridge : Fin b) (scale : K) (nonzero : scale ≠ 0)
    (bridgeRead : ∀ x y, M bridge x y = if classOf x = classOf y then scale else 0)
    (sector : I) (targetGood : MixedCode → Prop)
    (attachments : ∀ p, sourceGood p → ∀ word : List (LabelledProbe b),
      (∀ probe ∈ word, sourceGood (probe.root.val, probe.code)) →
      targetGood (attachProbeWord word bridge p)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict rootedBits.toFinEncoding sourceGood)
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding targetGood)
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun input : {input : ℕ × MixedCode // sourceGood input} =>
        rootedClassValue M classOf sector input.val)
      (fun g : {g : MixedCode // targetGood g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let F := numberFieldEncoding basis
  let y := probeProfile sourceGood rooted M classOf scale
  let order := (Fintype.equivFin (Grid sourceGood M classOf)).symm
  let queries := fun p : ℕ × MixedCode =>
    List.ofFn (fun index => attachProbeWord (probeWord sourceGood rooted M classOf (order index)) bridge p)
  have print : FP rootedBits encoding.list queries := by
    let assembled := PlanarHom.FixedVectorMachines.fp_assemble rootedBits encoding _ _
      (fun index => fp_attachProbeWord_rootedMixedClassFiniteQuery (probeWord sourceGood rooted M classOf (order index)) bridge)
    exact assembled.transportOutput (fun _ => rfl)
  apply sourceCertifiedBatchFiniteQuery rootedBits encoding F F sourceGood targetGood
    (rootedClassValue M classOf sector) (totalEvaluation M Fin.elim0 (fun _ => 1)) queries
    (fun _ answers => componentMomentRecover y sector order answers) print
    ((fp_snd rootedBits F.list).comp (fp_componentMomentRecover basis y sector order))
  · intro input valid query member
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact attachments input valid _ (probeWord_good sourceGood rooted M classOf (order index))
  · intro input legal
    have valid := rooted input legal
    let root : Fin input.2.vertices := ⟨input.1, valid.2.2⟩
    let z := fun i => rootedClassValue M classOf i input
    have moment (t : Grid sourceGood M classOf) :
        totalEvaluation M Fin.elim0 (fun _ => 1)
            (attachProbeWord (probeWord sourceGood rooted M classOf t) bridge input) =
          componentProbeMoment y z t := by
      have plane := attachProbeWord_planarValid (probeWord sourceGood rooted M classOf t)
        bridge input.2 valid.1 root
      rw [totalEvaluation_valid _ _ _ _ plane.1]
      rw [evaluate_attachProbeWord_eq_rootMoments M classOf bridge scale bridgeRead
        (probeWord sourceGood rooted M classOf t) input.2 valid.1 root]
      unfold componentProbeMoment
      apply Finset.sum_congr rfl
      intro i _
      have rootValue : atRoot M classOf i input.2 root = z i := by
        simp only [z, rootedClassValue, dite_eq_left valid.2.2]
        rfl
      rw [rootValue, probeWord_product]
    have samples :
        (queries input).map (totalEvaluation M Fin.elim0 (fun _ => 1)) =
          List.ofFn (fun index => componentProbeMoment y z (order index)) := by
      simp only [queries, List.map_ofFn]
      exact congrArg List.ofFn (funext fun index => moment (order index))
    rw [samples]
    let _ : CharZero K := Algebra.charZero_of_charZero ℚ K
    exact componentMomentRecover_ofFn y sector order z
      (fun _ same => profile_complete sourceGood rooted M classOf scale nonzero _ _ same ⟨input, legal⟩)

/-- The unrestricted rooted mixed reduction uses the usual plane
promise at all probes and queries. -/
def rootedClassMixedFiniteQuery [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (classOf : C → I) (bridge : Fin b) (scale : K) (nonzero : scale ≠ 0)
    (bridgeRead : ∀ x y, M bridge x y = if classOf x = classOf y then scale else 0)
    (sector : I) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict rootedBits.toFinEncoding (RootedValid b))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b 0))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun input : RootedInput b => rootedClassValue M classOf sector input.val)
      (fun g : {g : MixedCode // g.PlanarValid b 0} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val) :=
  rootedClassMixedFiniteQueryOn (RootedValid b) (fun _ valid => valid)
    basis M classOf bridge scale nonzero bridgeRead sector (PlanarValid b 0)
    (fun p pValid word _ => attachProbeWord_planarValid word bridge p.2 pValid.1 ⟨p.1, pValid.2.2⟩)

end SymPlGH.MixedRootedClass
