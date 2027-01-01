module

public import SymPlGH.Problem.Rooted.RootedPairClass

/-!
# Costed selection of a pair of root classes in a labelled language

Section 32. The pinned value of an input with two roots
at one pair of root classes is computed from the total values of the input
with fixed words of probes glued at both roots (`attachPairWord`). The
probes are inputs of the source language itself, one for every pair of pairs
of classes whose pinned values differ on some input; a probe profile then
determines the pinned value, and the moment grid recovers it
(`rootedPairMixedFiniteQueryOn`). The promise of the queried graphs is a
parameter closed under the gluing of probe words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedRootedPair

open SymPlGH.IsingAmbient
open SymPlGH.GHStatement (ComponentMomentGrid componentProbeMoment componentMomentRecover
  componentMomentRecover_ofFn fp_componentMomentRecover)
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {C I₀ I₁ K : Type} [Fintype C] [Fintype I₀] [Fintype I₁] [Field K] {b : ℕ}

/-- The encoding of an input with two roots. -/
abbrev pairBits := (BitEncoding.nat.prod BitEncoding.nat).prod MixedCode.encoding

/-- Attaching a pair probe is polynomial-time computable. -/
theorem fp_attachPair (probe : MixedCode) (p₀ p₁ : Fin probe.vertices) (bridge₀ bridge₁ : Fin b) :
    FP pairBits MixedCode.encoding (attachPair probe p₀ p₁ bridge₀ bridge₁) := by
  let input := pairBits
  have r₀ : FP input BitEncoding.nat (fun h : (ℕ × ℕ) × MixedCode => h.1.1) :=
    (fp_fst _ _).comp (fp_fst _ _)
  have r₁ : FP input BitEncoding.nat (fun h : (ℕ × ℕ) × MixedCode => h.1.2) :=
    (fp_fst _ _).comp (fp_snd _ _)
  have tail : FP input BitEncoding.nat.list (fun h : (ℕ × ℕ) × MixedCode => [h.1.2]) :=
    (r₁.pair (fp_const input BitEncoding.nat.list [])).comp
      (PlanarHom.ListMutationMachines.fp_cons BitEncoding.nat)
  have two : FP input BitEncoding.nat.list (fun h : (ℕ × ℕ) × MixedCode => [h.1.1, h.1.2]) :=
    (r₀.pair tail).comp (PlanarHom.ListMutationMachines.fp_cons BitEncoding.nat)
  have reorder : FP input (MixedCode.encoding.prod BitEncoding.nat.list)
      (fun h : (ℕ × ℕ) × MixedCode => (h.2, [h.1.1, h.1.2])) :=
    (fp_snd _ _).pair two
  exact reorder.comp (fp_attachTemplate (pairTemplate probe p₀ p₁ bridge₀ bridge₁))

/-- Attaching a pair word is polynomial-time computable. -/
theorem fp_attachPairWord (word : List (PairProbe b)) (bridge₀ bridge₁ : Fin b) :
    FP pairBits MixedCode.encoding (attachPairWord word bridge₀ bridge₁) := by
  induction word with
  | nil => exact fp_snd _ MixedCode.encoding
  | cons probe rest ih =>
    have stage := (fp_fst (BitEncoding.nat.prod BitEncoding.nat) MixedCode.encoding).pair
      (fp_attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁)
    exact (stage.comp ih).congr (fun _ => rfl)

variable (sourceGood : (ℕ × ℕ) × MixedCode → Prop)
variable (rooted : ∀ input, sourceGood input → pairValid b input)

abbrev RootedPairQuery.Pairs (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁) :=
  {p : (I₀ × I₁) × (I₀ × I₁) // ∃ input : {input : (ℕ × ℕ) × MixedCode // sourceGood input},
    rootedPairValue M cls₀ cls₁ p.1 input.val ≠ rootedPairValue M cls₀ cls₁ p.2 input.val}
open RootedPairQuery

local instance (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁) :
    Fintype (Pairs sourceGood M cls₀ cls₁) := Fintype.ofFinite _

def RootedPairQuery.chosenProbe (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁)
    (pair : Pairs sourceGood M cls₀ cls₁) : PairProbe b :=
  let input := Classical.choose pair.property
  let valid := rooted input.val input.property
  ⟨input.val.2, valid.1, ⟨input.val.1.1, valid.2.1⟩, ⟨input.val.1.2, valid.2.2⟩⟩

omit [Fintype I₀] [Fintype I₁] in
private theorem chosenProbe_good (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁)
    (pair : Pairs sourceGood M cls₀ cls₁) :
    sourceGood (((chosenProbe sourceGood rooted M cls₀ cls₁ pair).root₀.val,
      (chosenProbe sourceGood rooted M cls₀ cls₁ pair).root₁.val),
      (chosenProbe sourceGood rooted M cls₀ cls₁ pair).code) :=
  (Classical.choose pair.property).property

def RootedPairQuery.probeProfile (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁) (scale : K)
    (s : I₀ × I₁) (pair : Pairs sourceGood M cls₀ cls₁) : K :=
  let probe := chosenProbe sourceGood rooted M cls₀ cls₁ pair
  scale * atPair M cls₀ cls₁ s probe.code probe.root₀ probe.root₁

omit [Fintype I₀] [Fintype I₁] in
theorem RootedPairQuery.profile_complete (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁)
    (scale : K) (nonzero : scale ≠ 0) (i j : I₀ × I₁)
    (same : probeProfile sourceGood rooted M cls₀ cls₁ scale i =
      probeProfile sourceGood rooted M cls₀ cls₁ scale j)
    (input : {input : (ℕ × ℕ) × MixedCode // sourceGood input}) :
    rootedPairValue M cls₀ cls₁ i input.val = rootedPairValue M cls₀ cls₁ j input.val := by
  by_contra different
  let pair : Pairs sourceGood M cls₀ cls₁ := ⟨(i, j), input, different⟩
  let witness := Classical.choose pair.property
  have valid := rooted witness.val witness.property
  have equalProbe := mul_left_cancel₀ nonzero (congrFun same pair)
  have test := Classical.choose_spec pair.property
  apply test
  change atPair M cls₀ cls₁ i witness.val.2 ⟨witness.val.1.1, valid.2.1⟩ ⟨witness.val.1.2, valid.2.2⟩ =
    atPair M cls₀ cls₁ j witness.val.2 ⟨witness.val.1.1, valid.2.1⟩ ⟨witness.val.1.2, valid.2.2⟩
    at equalProbe
  change rootedPairValue M cls₀ cls₁ i witness.val = rootedPairValue M cls₀ cls₁ j witness.val
  simpa only [rootedPairValue, dite_eq_left valid.2] using equalProbe

abbrev RootedPairQuery.Grid (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁) :=
  ComponentMomentGrid (I₀ × I₁) (Pairs sourceGood M cls₀ cls₁)

def RootedPairQuery.probeWord (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁)
    (t : Grid sourceGood M cls₀ cls₁) : List (PairProbe b) :=
  (List.ofFn fun j : Fin (Fintype.card (Pairs sourceGood M cls₀ cls₁)) =>
    let pair := (Fintype.equivFin (Pairs sourceGood M cls₀ cls₁)).symm j
    List.replicate (t pair).val (chosenProbe sourceGood rooted M cls₀ cls₁ pair)).flatten

theorem RootedPairQuery.probeWord_good (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁)
    (t : Grid sourceGood M cls₀ cls₁) (probe : PairProbe b)
    (member : probe ∈ probeWord sourceGood rooted M cls₀ cls₁ t) :
    sourceGood ((probe.root₀.val, probe.root₁.val), probe.code) := by
  unfold probeWord at member
  obtain ⟨copies, inList, inside⟩ := List.mem_flatten.mp member
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp inList
  let pair := (Fintype.equivFin (Pairs sourceGood M cls₀ cls₁)).symm index
  have eq : probe = chosenProbe sourceGood rooted M cls₀ cls₁ pair := (List.mem_replicate.mp inside).2
  subst probe
  exact chosenProbe_good sourceGood rooted M cls₀ cls₁ pair

theorem RootedPairQuery.probeWord_product (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁)
    (scale : K) (s : I₀ × I₁) (t : Grid sourceGood M cls₀ cls₁) :
    ((probeWord sourceGood rooted M cls₀ cls₁ t).map
      (fun p => scale * atPair M cls₀ cls₁ s p.code p.root₀ p.root₁)).prod =
      ∏ pair : Pairs sourceGood M cls₀ cls₁,
        probeProfile sourceGood rooted M cls₀ cls₁ scale s pair ^ (t pair).val := by
  unfold probeWord
  simp only [List.map_flatten, List.prod_flatten, List.map_ofFn, List.prod_ofFn]
  refine Fintype.prod_equiv (Fintype.equivFin (Pairs sourceGood M cls₀ cls₁)).symm _ _ ?_
  intro index
  simp only [Function.comp_apply, List.map_replicate, List.prod_replicate]
  rfl

/-- **The pinned value at a pair of root classes from total values**, over a
promise closed under the gluing of probe words at both roots. -/
def rootedPairMixedFiniteQueryOn [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (cls₀ : C → I₀) (cls₁ : C → I₁) (bridge₀ bridge₁ : Fin b) (scale₀ scale₁ : K)
    (nonzero₀ : scale₀ ≠ 0) (nonzero₁ : scale₁ ≠ 0)
    (read₀ : ∀ x y, M bridge₀ x y = if cls₀ x = cls₀ y then scale₀ else 0)
    (read₁ : ∀ x y, M bridge₁ x y = if cls₁ x = cls₁ y then scale₁ else 0)
    (s : I₀ × I₁) (targetGood : MixedCode → Prop)
    (attachments : ∀ p, sourceGood p → ∀ word : List (PairProbe b),
      (∀ probe ∈ word, sourceGood ((probe.root₀.val, probe.root₁.val), probe.code)) →
      targetGood (attachPairWord word bridge₀ bridge₁ p)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict pairBits.toFinEncoding sourceGood)
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding targetGood)
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun input : {input : (ℕ × ℕ) × MixedCode // sourceGood input} =>
        rootedPairValue M cls₀ cls₁ s input.val)
      (fun g : {g : MixedCode // targetGood g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let F := numberFieldEncoding basis
  let scale := scale₀ * scale₁
  have nonzero : scale ≠ 0 := mul_ne_zero nonzero₀ nonzero₁
  let y := probeProfile sourceGood rooted M cls₀ cls₁ scale
  let order := (Fintype.equivFin (Grid sourceGood M cls₀ cls₁)).symm
  let queries := fun p : (ℕ × ℕ) × MixedCode =>
    List.ofFn (fun index => attachPairWord (probeWord sourceGood rooted M cls₀ cls₁ (order index))
      bridge₀ bridge₁ p)
  have print : FP pairBits MixedCode.encoding.list queries := by
    let assembled := PlanarHom.FixedVectorMachines.fp_assemble pairBits MixedCode.encoding _ _
      (fun index => fp_attachPairWord (probeWord sourceGood rooted M cls₀ cls₁ (order index))
        bridge₀ bridge₁)
    exact assembled.transportOutput (fun _ => rfl)
  apply sourceCertifiedBatchFiniteQuery pairBits MixedCode.encoding F F sourceGood targetGood
    (rootedPairValue M cls₀ cls₁ s) (totalEvaluation M Fin.elim0 (fun _ => 1)) queries
    (fun _ answers => componentMomentRecover y s order answers) print
    ((fp_snd pairBits F.list).comp (fp_componentMomentRecover basis y s order))
  · intro input valid query member
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact attachments input valid _ (probeWord_good sourceGood rooted M cls₀ cls₁ (order index))
  · intro input legal
    have valid := rooted input legal
    let r₀ : Fin input.2.vertices := ⟨input.1.1, valid.2.1⟩
    let r₁ : Fin input.2.vertices := ⟨input.1.2, valid.2.2⟩
    let z := fun i => rootedPairValue M cls₀ cls₁ i input
    have moment (t : Grid sourceGood M cls₀ cls₁) :
        totalEvaluation M Fin.elim0 (fun _ => 1)
            (attachPairWord (probeWord sourceGood rooted M cls₀ cls₁ t) bridge₀ bridge₁ input) =
          componentProbeMoment y z t := by
      have hinput : input = ((r₀.val, r₁.val), input.2) := rfl
      rw [hinput, evaluate_attachPairWord_eq_pairMoments M cls₀ cls₁ bridge₀ bridge₁ scale₀ scale₁ read₀ read₁
        (probeWord sourceGood rooted M cls₀ cls₁ t) input.2 valid.1 r₀ r₁]
      unfold componentProbeMoment
      apply Finset.sum_congr rfl
      intro i _
      have rootValue : atPair M cls₀ cls₁ i input.2 r₀ r₁ = z i := by
        simp only [z, rootedPairValue, dite_eq_left valid.2]; rfl
      rw [rootValue, probeWord_product]
    have samples :
        (queries input).map (totalEvaluation M Fin.elim0 (fun _ => 1)) =
          List.ofFn (fun index => componentProbeMoment y z (order index)) := by
      simp only [queries, List.map_ofFn]
      exact congrArg List.ofFn (funext fun index => moment (order index))
    rw [samples]
    let _ : CharZero K := Algebra.charZero_of_charZero ℚ K
    exact componentMomentRecover_ofFn y s order z
      (fun _ same => profile_complete sourceGood rooted M cls₀ cls₁ scale nonzero _ _ same ⟨input, legal⟩)

end SymPlGH.MixedRootedPair
