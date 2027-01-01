module

public import SymPlGH.Problem.Balanced.BalancedComponentQueries
public import SymPlGH.Hardness.Sorted.PaletteAccess
public import SymPlGH.Problem.Balanced.BalancedProductInterpolation
public import SymPlGH.Hardness.Ordinary.UndirectedBalance

/-!
# Restriction of a binary code palette to one block

Lemma 31.6: if the tables of a finite
bank vanish off the blocks of one partition, the plane problem
restricted to any one block reduces to the original problem.

The proof is the text's. Partition the colours by equality of all
rooted values; for every pair of colours with different rooted values
choose one rooted instance separating them. At the root of a connected
input glue a bounded number of copies of each test, joined to the root
by the code equality of arity two (the identity label `bridge`). The
answers are sums of pinned totals times monomials in the test values;
the fixed Lagrange coefficient row of `componentMomentRecover` recovers
every pinned total, also where test values vanish, and averages colours
with equal profiles, whose pinned values agree. Summing the recovered
pinned totals over the colours of the block gives the restricted value
of a connected input, since a nonzero connected assignment uses one
block. Disconnected inputs are split into components.

* `weightedRootedFiniteQueryOn`: one costed query for any fixed linear
  combination of the rooted class values.
* `blockRestrictionFiniteQuery`: the restricted palette on balanced
  plane inputs from the original palette on balanced plane inputs.
* `BinaryPaletteAccess`: access of a binary palette on a finite
  alphabet to a public host; `binaryPaletteAccess_block` and
  `paletteAccess_block` give Lemma 31.6 in this form, the second on the cube
  alphabet consumed by the frame theorem (Theorem 21.8).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.BlockRestriction

open SymPlGH.IsingAmbient
open SymPlGH.MixedRootedClass
open SymPlGH.GHStatement (ComponentMomentGrid componentProbeMoment componentMomentCoefficient
  componentMomentCoefficient_recovers)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {C I K : Type} [Fintype C] [Fintype I] [Field K] {b : ℕ}

abbrev rootedBits_blockRestriction := BitEncoding.nat.prod MixedCode.encoding

theorem fp_attachProbeWord' (word : List (LabelledProbe b)) (bridge : Fin b) :
    FP rootedBits_blockRestriction MixedCode.encoding (attachProbeWord word bridge) := by
  induction word with
  | nil => exact fp_snd BitEncoding.nat MixedCode.encoding
  | cons probe rest ih =>
    have stage := (fp_fst BitEncoding.nat MixedCode.encoding).pair
      (fp_attachProbe probe.code probe.root bridge)
    exact (stage.comp ih).congr (fun _ => rfl)

section Weighted

variable (sourceGood : ℕ × MixedCode → Prop)
variable (rooted : ∀ input, sourceGood input → RootedValid b input)

abbrev DistinctPairs (M : Fin b → Matrix C C K) (classOf : C → I) :=
  {p : I × I // ∃ input : {input : ℕ × MixedCode // sourceGood input},
    rootedClassValue M classOf p.1 input.val ≠ rootedClassValue M classOf p.2 input.val}

local instance (M : Fin b → Matrix C C K) (classOf : C → I) :
    Fintype (DistinctPairs sourceGood M classOf) := Fintype.ofFinite _

def OrdinaryBlockRestriction.separatingProbe (M : Fin b → Matrix C C K) (classOf : C → I)
    (pair : DistinctPairs sourceGood M classOf) : LabelledProbe b :=
  let input := Classical.choose pair.property
  let valid := rooted input.val input.property
  ⟨input.val.2, valid.1, valid.2.1, ⟨input.val.1, valid.2.2⟩⟩
open OrdinaryBlockRestriction

omit [Fintype I] in
private theorem separatingProbe_good (M : Fin b → Matrix C C K) (classOf : C → I)
    (pair : DistinctPairs sourceGood M classOf) :
    sourceGood ((separatingProbe sourceGood rooted M classOf pair).root.val,
      (separatingProbe sourceGood rooted M classOf pair).code) :=
  (Classical.choose pair.property).property

def separatingProfile (M : Fin b → Matrix C C K) (classOf : C → I) (scale : K)
    (sector : I) (pair : DistinctPairs sourceGood M classOf) : K :=
  let probe := separatingProbe sourceGood rooted M classOf pair
  scale * atRoot M classOf sector probe.code probe.root

omit [Fintype I] in
theorem separatingProfile_complete (M : Fin b → Matrix C C K) (classOf : C → I)
    (scale : K) (nonzero : scale ≠ 0) (i j : I)
    (same : separatingProfile sourceGood rooted M classOf scale i =
      separatingProfile sourceGood rooted M classOf scale j)
    (input : {input : ℕ × MixedCode // sourceGood input}) :
    rootedClassValue M classOf i input.val = rootedClassValue M classOf j input.val := by
  by_contra different
  let pair : DistinctPairs sourceGood M classOf := ⟨(i, j), input, different⟩
  let witness := Classical.choose pair.property
  have valid := rooted witness.val witness.property
  have equalProbe := mul_left_cancel₀ nonzero (congrFun same pair)
  have test := Classical.choose_spec pair.property
  apply test
  let root : Fin witness.val.2.vertices := ⟨witness.val.1, valid.2.2⟩
  change atRoot M classOf i witness.val.2 root = atRoot M classOf j witness.val.2 root at equalProbe
  change rootedClassValue M classOf i witness.val = rootedClassValue M classOf j witness.val
  simpa only [rootedClassValue, dite_eq_left valid.2.2] using equalProbe

abbrev SampleGrid (M : Fin b → Matrix C C K) (classOf : C → I) :=
  ComponentMomentGrid I (DistinctPairs sourceGood M classOf)

def OrdinaryBlockRestriction.sampleWord (M : Fin b → Matrix C C K) (classOf : C → I)
    (t : SampleGrid sourceGood M classOf) : List (LabelledProbe b) :=
  (List.ofFn fun j : Fin (Fintype.card (DistinctPairs sourceGood M classOf)) =>
    let pair := (Fintype.equivFin (DistinctPairs sourceGood M classOf)).symm j
    List.replicate (t pair).val (separatingProbe sourceGood rooted M classOf pair)).flatten

theorem sampleWord_good (M : Fin b → Matrix C C K) (classOf : C → I)
    (t : SampleGrid sourceGood M classOf) (probe : LabelledProbe b)
    (member : probe ∈ sampleWord sourceGood rooted M classOf t) :
    sourceGood (probe.root.val, probe.code) := by
  unfold sampleWord at member
  obtain ⟨copies, inList, inside⟩ := List.mem_flatten.mp member
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp inList
  let pair := (Fintype.equivFin (DistinctPairs sourceGood M classOf)).symm index
  have eq : probe = separatingProbe sourceGood rooted M classOf pair :=
    (List.mem_replicate.mp inside).2
  subst probe
  exact separatingProbe_good sourceGood rooted M classOf pair

theorem OrdinaryBlockRestriction.sampleWord_product (M : Fin b → Matrix C C K) (classOf : C → I)
    (scale : K) (sector : I) (t : SampleGrid sourceGood M classOf) :
    ((sampleWord sourceGood rooted M classOf t).map
      (fun p => scale * atRoot M classOf sector p.code p.root)).prod =
      ∏ pair : DistinctPairs sourceGood M classOf,
        separatingProfile sourceGood rooted M classOf scale sector pair ^ (t pair).val := by
  unfold sampleWord
  simp only [List.map_flatten, List.prod_flatten, List.map_ofFn, List.prod_ofFn]
  refine Fintype.prod_equiv (Fintype.equivFin (DistinctPairs sourceGood M classOf)).symm _ _ ?_
  intro index
  simp only [Function.comp_apply, List.map_replicate, List.prod_replicate]
  rfl

end Weighted

local instance (sourceGood : ℕ × MixedCode → Prop) (M : Fin b → Matrix C C K) (classOf : C → I) :
    Fintype (DistinctPairs sourceGood M classOf) := Fintype.ofFinite _

/-- The fixed coefficient row of a linear combination of recovered
classes. -/
def weightedMomentRecover {J : Type} [Fintype J] {n : ℕ} (y : I → J → K) (w : I → K)
    (order : Fin n ≃ ComponentMomentGrid I J) (answers : List K) : K :=
  (List.zipWith (· * ·)
    (List.ofFn (fun k => ∑ i, w i * componentMomentCoefficient y i (order k))) answers).sum

/-- Recovering from the probe moments returns the weighted sum `∑ w_i z_i`. -/
theorem weightedMomentRecover_ofFn [CharZero K] {J : Type} [Fintype J] {n : ℕ}
    (y : I → J → K) (w : I → K) (order : Fin n ≃ ComponentMomentGrid I J)
    (z : I → K) (constant : ∀ i j, y j = y i → z j = z i) :
    weightedMomentRecover y w order (List.ofFn fun k => componentProbeMoment y z (order k)) =
      ∑ i, w i * z i := by
  rw [weightedMomentRecover, PlanarHom.LagrangeRecoveryListSemantics.zipWith_ofFn, List.sum_ofFn]
  rw [Fintype.sum_equiv order _
    (fun t => (∑ i, w i * componentMomentCoefficient y i t) * componentProbeMoment y z t)
    (fun _ => rfl)]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc]
  rw [← Finset.mul_sum, componentMomentCoefficient_recovers y i z (constant i)]

/-- The weighted moment recovery is polynomial-time computable over the number field encoding. -/
theorem fp_weightedMomentRecover [Algebra ℚ K] {dimension n : ℕ} {J : Type} [Fintype J]
    (basis : Module.Basis (Fin dimension) ℚ K) (y : I → J → K) (w : I → K)
    (order : Fin n ≃ ComponentMomentGrid I J) :
    FP (numberFieldEncoding basis).list (numberFieldEncoding basis)
      (weightedMomentRecover y w order) := by
  let e := numberFieldEncoding basis
  let coefficients := List.ofFn fun k => ∑ i, w i * componentMomentCoefficient y i (order k)
  exact ((fp_const e.list e.list coefficients).pair (fp_id e.list)).comp
    (PlanarHom.FieldDotProductMachines.fp_dot basis)

/-- **A fixed linear combination of rooted class values** is computed
by one costed query of the same language, with probes chosen from its
legal rooted inputs and attached by the bridge. -/
def weightedRootedFiniteQueryOn [Algebra ℚ K] {dimension : ℕ}
    (sourceGood : ℕ × MixedCode → Prop)
    (rooted : ∀ input, sourceGood input → RootedValid b input)
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (classOf : C → I) (bridge : Fin b) (scale : K) (nonzero : scale ≠ 0)
    (bridgeRead : ∀ x y, M bridge x y = if classOf x = classOf y then scale else 0)
    (w : I → K) (targetGood : MixedCode → Prop)
    (attachments : ∀ p, sourceGood p → ∀ word : List (LabelledProbe b),
      (∀ probe ∈ word, sourceGood (probe.root.val, probe.code)) →
      targetGood (attachProbeWord word bridge p)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict rootedBits_blockRestriction.toFinEncoding sourceGood)
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding targetGood)
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun input : {input : ℕ × MixedCode // sourceGood input} =>
        ∑ i, w i * rootedClassValue M classOf i input.val)
      (fun g : {g : MixedCode // targetGood g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let F := numberFieldEncoding basis
  let y := separatingProfile sourceGood rooted M classOf scale
  let order := (Fintype.equivFin (SampleGrid sourceGood M classOf)).symm
  let queries := fun p : ℕ × MixedCode =>
    List.ofFn (fun index => attachProbeWord (OrdinaryBlockRestriction.sampleWord sourceGood rooted M classOf (order index)) bridge p)
  have print : FP rootedBits_blockRestriction encoding.list queries := by
    let assembled := PlanarHom.FixedVectorMachines.fp_assemble rootedBits_blockRestriction encoding _ _
      (fun index => fp_attachProbeWord' (OrdinaryBlockRestriction.sampleWord sourceGood rooted M classOf (order index)) bridge)
    exact assembled.transportOutput (fun _ => rfl)
  apply sourceCertifiedBatchFiniteQuery rootedBits_blockRestriction encoding F F sourceGood targetGood
    (fun input => ∑ i, w i * rootedClassValue M classOf i input)
    (totalEvaluation M Fin.elim0 (fun _ => 1)) queries
    (fun _ answers => weightedMomentRecover y w order answers) print
    ((fp_snd rootedBits_blockRestriction F.list).comp (fp_weightedMomentRecover basis y w order))
  · intro input valid query member
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact attachments input valid _ (sampleWord_good sourceGood rooted M classOf (order index))
  · intro input legal
    have valid := rooted input legal
    let root : Fin input.2.vertices := ⟨input.1, valid.2.2⟩
    let z := fun i => rootedClassValue M classOf i input
    have moment (t : SampleGrid sourceGood M classOf) :
        totalEvaluation M Fin.elim0 (fun _ => 1)
            (attachProbeWord (OrdinaryBlockRestriction.sampleWord sourceGood rooted M classOf t) bridge input) =
          componentProbeMoment y z t := by
      have plane := attachProbeWord_planarValid (OrdinaryBlockRestriction.sampleWord sourceGood rooted M classOf t)
        bridge input.2 valid.1 root
      rw [totalEvaluation_valid _ _ _ _ plane.1]
      rw [evaluate_attachProbeWord_eq_rootMoments M classOf bridge scale bridgeRead
        (OrdinaryBlockRestriction.sampleWord sourceGood rooted M classOf t) input.2 valid.1 root]
      unfold componentProbeMoment
      apply Finset.sum_congr rfl
      intro i _
      have rootValue : atRoot M classOf i input.2 root = z i := by
        simp only [z, rootedClassValue, dite_eq_left valid.2.2]
        rfl
      rw [rootValue, OrdinaryBlockRestriction.sampleWord_product]
    have samples :
        (queries input).map (totalEvaluation M Fin.elim0 (fun _ => 1)) =
          List.ofFn (fun index => componentProbeMoment y z (order index)) := by
      simp only [queries, List.map_ofFn]
      exact congrArg List.ofFn (funext fun index => moment (order index))
    rw [samples]
    let _ : CharZero K := Algebra.charZero_of_charZero ℚ K
    exact weightedMomentRecover_ofFn y w order z
      (fun i j same => separatingProfile_complete sourceGood rooted M classOf scale nonzero _ _ same
        ⟨input, legal⟩)

/-- The block value at a root is the sum of the pinned root values over
the colours of the block. -/
theorem atRoot_block_eq_sum {ι : Type} (M : Fin b → Matrix C C K) (block : C → ι) (β : ι)
    (g : MixedCode) (root : Fin g.vertices) :
    atRoot M block β g root =
      ∑ c : C, (if block c = β then 1 else 0) * atRoot M id c g root := by
  unfold atRoot
  simp only [ite_mul, one_mul, zero_mul, id]
  symm
  calc
    _ = ∑ c : C, ∑ colour : Fin g.vertices → C,
          if block c = β ∧ colour root = c then binaryWeight g M colour else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : block c = β
      · simp [h]
      · simp [h]
    _ = ∑ colour : Fin g.vertices → C, ∑ c : C,
          if block c = β ∧ colour root = c then binaryWeight g M colour else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro colour _
      rw [Finset.sum_eq_single (colour root)]
      · simp
      · intro c _ different
        simp [Ne.symm different]
      · simp

/-- **Promises closed under probes and components.** The promise `good`
on binary graphs implies plane validity, passes to connected components,
and is kept by attaching words of probes satisfying it to a connected
rooted input through the label `bridge`. -/
structure ProbeClosed (good : MixedCode → Prop) (b : ℕ) (bridge : Fin b) : Prop where
  planar : ∀ g, good g → g.PlanarValid b 0
  components : ∀ g c, good g → c ∈ PlanarHom.GraphComponentCode.components g → good c
  attach : ∀ p : ℕ × MixedCode, good p.2 → RootedValid b p → ∀ word : List (LabelledProbe b),
    (∀ probe ∈ word, good probe.code) → good (attachProbeWord word bridge p)

/-- The component reduction on any promise closed under components. -/
def componentFiniteQueryOn [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (good : MixedCode → Prop) (planar : ∀ g, good g → g.PlanarValid b 0)
    (closed : ∀ g c, good g → c ∈ PlanarHom.GraphComponentCode.components g → good c) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding good)
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (fun g => good g ∧ (PlanarHom.GraphComponentCode.support g).Connected ∧ 0 < g.vertices))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // good g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g // good g ∧ (PlanarHom.GraphComponentCode.support g).Connected ∧ 0 < g.vertices} =>
        totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let F := numberFieldEncoding basis
  let value := totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1)
  apply sourceCertifiedBatchFiniteQuery encoding encoding F F good
    (fun g => good g ∧ (PlanarHom.GraphComponentCode.support g).Connected ∧ 0 < g.vertices)
    value value PlanarHom.GraphComponentCode.components (fun _ answers => answers.prod)
    PlanarHom.GraphComponentMachines.fp_components
    ((fp_snd encoding F.list).comp (PlanarHom.MaterializedFieldListMachines.fp_product basis))
  · intro g h c mem
    exact ⟨closed g c h mem,
      (PlanarHom.GraphComponentCode.components_promises g (planar g h) c mem).2⟩
  · intro g h
    dsimp only [value]
    rw [totalEvaluation_valid _ _ _ _ (planar g h).1]
    exact (PlanarHom.GraphComponentCode.evaluate_components g (planar g h).1 M Fin.elim0
      (fun _ => 1)).symm

/-- **Lemma 31.6 as one costed query.** If every label of `M` vanishes off
the blocks of `block`, and the label `bridge` is the identity (the code
equality of arity two), the restriction of `M` to the block `β` reduces
to `M`, on any promise closed under probes and components. -/
def blockRestrictionFiniteQueryOn {ι : Type} [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (block : C → ι) (β : ι) (vanish : ∀ l x y, block x ≠ block y → M l x y = 0)
    (bridge : Fin b) (bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0)
    (good : MixedCode → Prop) (closed : ProbeClosed good b bridge) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding good)
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding good)
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // good g} =>
        totalEvaluation (supportComponentTables M block β) Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g // good g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let inputOk (g : MixedCode) :=
    good g ∧ (PlanarHom.GraphComponentCode.support g).Connected ∧ 0 < g.vertices
  let rgood (p : ℕ × MixedCode) := RootedValid b p ∧ good p.2
  let pairBits := BitEncoding.nat.prod encoding
  let rootedQueries (g : MixedCode) : List (ℕ × MixedCode) := [(0,g)]
  let R := supportComponentTables M block β
  let F := numberFieldEncoding basis
  let w : C → K := fun c => if block c = β then 1 else 0
  let target := fun input : ℕ × MixedCode => ∑ c, w c * rootedClassValue M id c input
  let roots := sourceCertifiedBatchFiniteQuery encoding pairBits F F inputOk
    rgood (totalEvaluation R Fin.elim0 (fun _ => 1))
    target rootedQueries (fun _ answers => answers.sum)
    (((fp_const encoding BitEncoding.nat 0).pair (fp_id encoding)).comp
      (PlanarHom.FisherCodeMachines.fp_singleton pairBits))
    ((fp_snd encoding F.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis))
    (by
      intro g hg p mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨⟨closed.planar g hg.1, hg.2⟩, hg.1⟩)
    (by
      intro g hg
      simp only [rootedQueries,List.map_singleton,List.sum_cons,List.sum_nil,add_zero]
      have valid := (closed.planar g hg.1).1
      rw [totalEvaluation_valid _ _ _ _ valid]
      rw [← atRoot_eq_supportComponent_evaluate g valid hg.2.1 M block vanish β ⟨0, hg.2.2⟩,
        atRoot_block_eq_sum]
      apply Finset.sum_congr rfl
      intro c _
      simp only [w, rootedClassValue, dite_eq_left hg.2.2])
  have bridgeId : ∀ x y, M bridge x y = if (id x : C) = id y then (1 : K) else 0 := bridgeRead
  let weighted := weightedRootedFiniteQueryOn rgood (fun _ h => by exact h.1)
    basis M id bridge 1 one_ne_zero bridgeId w good (by
      intro p hp word probes
      exact closed.attach p hp.2 hp.1 word (fun probe member => (probes probe member).2))
  exact weighted.comp (roots.comp (componentFiniteQueryOn basis R good closed.planar
    closed.components))

end SymPlGH.Hardness.Ordinary.BlockRestriction

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open SymPlGH.MixedRootedClass SymPlGH.IsingAmbient
open scoped Classical

/-- **Access of a binary palette on a promise**: the graphs over the
labels `M` satisfying the promise `good` are evaluated by one costed
finite query of the public problem `host`. -/
def BinaryPaletteAccessOn {h b : ℕ} {C : Type} [Fintype C] (good : MixedCode → Prop)
    (host : Presentation h) (F : ExactFieldPresentation) (M : Fin b → Matrix C C F.K) : Prop :=
  Nonempty (StructuredFiniteQuery
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding good)
    publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
    (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
    (fun g : {g // good g} =>
      totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
    (value host))

/-- **Access of a binary palette** on balanced plane graphs (directed
balance, `BalancedPlaneValid`). On the cube alphabet this is
`Sorted.PaletteAccess`. -/
def BinaryPaletteAccess {h b : ℕ} {C : Type} [Fintype C] (host : Presentation h)
    (F : ExactFieldPresentation) (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) : Prop :=
  BinaryPaletteAccessOn (BalancedPlaneValid charge) host F M

/-- **Access of a binary palette with undirected balance**: plane
graphs whose vertices see zero total charge (`UndirectedPlaneValid`),
the promise matching physical edges that are products of the phases of
their ends. -/
def BinaryPaletteAccessU {h b : ℕ} {C : Type} [Fintype C] (host : Presentation h)
    (F : ExactFieldPresentation) (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) : Prop :=
  BinaryPaletteAccessOn (UndirectedPlaneValid charge) host F M

variable {h b : ℕ} {C ι : Type} [Fintype C]

/-- Directed balance is closed under probes by a neutral bridge and
under components. -/
theorem probeClosed_balanced (charge : Fin b → ℤ) (bridge : Fin b) (neutral : charge bridge = 0) :
    BlockRestriction.ProbeClosed (BalancedPlaneValid charge) b bridge where
  planar _ h := h.choose
  components g c h mem := PlanarHom.GraphComponentCode.components_balancedPlaneValid charge g c h mem
  attach p hp rooted word probes := by
    let root : Fin p.2.vertices := ⟨p.1, rooted.2.2⟩
    let valid := attachProbeWord_planarValid word bridge p.2 rooted.1 root
    refine ⟨valid, (binaryChargeBalanced_iff_encoded _ valid.1 charge).mpr ?_⟩
    exact attachProbeWord_encodedChargeBalanced charge word bridge neutral p
      ((binaryChargeBalanced_iff_encoded _ hp.choose.1 charge).mp hp.choose_spec)
      (fun probe member => (binaryChargeBalanced_iff_encoded _ (probes probe member).choose.1
        charge).mp (probes probe member).choose_spec)

/-- Undirected balance is closed under probes by a neutral bridge and
under components. -/
theorem probeClosed_undirected (charge : Fin b → ℤ) (bridge : Fin b) (neutral : charge bridge = 0) :
    BlockRestriction.ProbeClosed (UndirectedPlaneValid charge) b bridge where
  planar _ h := h.1
  components g c h mem := components_undirectedPlaneValid charge g c h mem
  attach p hp rooted word probes := by
    let root : Fin p.2.vertices := ⟨p.1, rooted.2.2⟩
    exact ⟨attachProbeWord_planarValid word bridge p.2 rooted.1 root,
      attachProbeWord_undirectedBalanced charge word bridge neutral p hp.2
        (fun probe member => (probes probe member).2)⟩

/-- **(Lemma 31.6)**, on any promise
closed under probes and components. If the labels of a binary palette
with access vanish off the blocks of `block` and the label `bridge` is the
identity (the code equality of arity two), the palette restricted to any
block has access. -/
theorem binaryPaletteAccessOn_block (good : MixedCode → Prop) (host : Presentation h)
    (F : ExactFieldPresentation) (M : Fin b → Matrix C C F.K)
    (access : BinaryPaletteAccessOn good host F M)
    (block : C → ι) (vanish : ∀ l x y, block x ≠ block y → M l x y = 0)
    (bridge : Fin b) (bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0)
    (closed : BlockRestriction.ProbeClosed good b bridge) (β : ι) :
    BinaryPaletteAccessOn good host F (supportComponentTables M block β) := by
  obtain ⟨query⟩ := access
  exact ⟨query.comp (BlockRestriction.blockRestrictionFiniteQueryOn F.planarHomBasis M block β vanish
    bridge bridgeRead good closed)⟩

/-- Access is kept by numbering the colours through an equivalence. -/
theorem binaryPaletteAccessOn_reindex {D : Type} [Fintype D] (good : MixedCode → Prop)
    (planar : ∀ g, good g → g.PlanarValid b 0) (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (access : BinaryPaletteAccessOn good host F M) (e : D ≃ C) :
    BinaryPaletteAccessOn good host F (fun l x y => M l (e x) (e y)) := by
  obtain ⟨query⟩ := access
  let N : Fin b → Matrix D D F.K := fun l => (M l).submatrix e e
  have compare : (fun g : {g // good g} =>
      totalEvaluation N (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val) =
      fun g => totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val := by
    funext g
    have valid := (planar g.val g.property).1
    rw [totalEvaluation_valid N _ _ _ valid, totalEvaluation_valid M _ _ _ valid]
    have r := PlanarHom.Complexity.MixedCode.evaluate_colorReindex e g.val valid M
      (fun l : Fin 0 => l.elim0) (fun _ => (1 : F.K))
    have noUnaries : (fun (l : Fin 0) (i : D) => (fun l : Fin 0 => l.elim0 : Fin 0 → C → F.K) l (e i)) =
        fun l : Fin 0 => l.elim0 := funext fun l => l.elim0
    rw [noUnaries] at r
    exact r
  exact ⟨query.changeSemantics compare.symm rfl⟩

/-- **(Lemma 31.6)** with directed balance. -/
theorem binaryPaletteAccess_block (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ)
    (access : BinaryPaletteAccess host F M charge)
    (block : C → ι) (vanish : ∀ l x y, block x ≠ block y → M l x y = 0)
    (bridge : Fin b) (bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0)
    (neutral : charge bridge = 0) (β : ι) :
    BinaryPaletteAccess host F (supportComponentTables M block β) charge :=
  binaryPaletteAccessOn_block _ host F M access block vanish bridge bridgeRead
    (probeClosed_balanced charge bridge neutral) β

/-- **(Lemma 31.6)** with undirected balance. -/
theorem binaryPaletteAccessU_block (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ)
    (access : BinaryPaletteAccessU host F M charge)
    (block : C → ι) (vanish : ∀ l x y, block x ≠ block y → M l x y = 0)
    (bridge : Fin b) (bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0)
    (neutral : charge bridge = 0) (β : ι) :
    BinaryPaletteAccessU host F (supportComponentTables M block β) charge :=
  binaryPaletteAccessOn_block _ host F M access block vanish bridge bridgeRead
    (probeClosed_undirected charge bridge neutral) β

/-- **(Lemma 31.6) on the cube alphabet**: the restriction to a block
whose colours are numbered by the cube `Fin d → Bool` has the access
consumed by the frame theorem (Theorem 21.8). -/
theorem paletteAccess_block_core {d : ℕ} (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ)
    (access : BinaryPaletteAccess host F M charge)
    (block : C → ι) (vanish : ∀ l x y, block x ≠ block y → M l x y = 0)
    (bridge : Fin b) (bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0)
    (neutral : charge bridge = 0) (β : ι)
    (e : PlanarHom.Boolean.Cube d ≃ {x : C // block x = β}) :
    Sorted.PaletteAccess host F (fun l x y => M l (e x) (e y)) charge :=
  binaryPaletteAccessOn_reindex _ (fun _ h => h.choose) host F _
    (binaryPaletteAccess_block host F M charge access block vanish bridge bridgeRead neutral β) e

end SymPlGH.Hardness.Ordinary
