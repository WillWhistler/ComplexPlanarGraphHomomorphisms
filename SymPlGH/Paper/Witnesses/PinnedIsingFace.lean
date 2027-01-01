module

public import SymPlGH.Paper.Witnesses.PinnedIsingFaceValue
public import SymPlGH.Paper.Witnesses.PinnedAssemblyStatement

/-!
# Pinned Ising sums on one face in polynomial time

Section 48, for the evaluation formula with pins
(`PinnedIsingOneFace`). For every bit `ν` a polynomial-time machine reads the
multigraph code and the pins of a pinned plane input. It writes the gadget
code of `PinnedIsingFaceCode`, evaluates it with the labelled planar Ising
machine for the weights `![κ_ν, 0, 2, -1/2]` with sign insertions, and
multiplies by `1/2 · (2/3)^{#pins to 1}`. The site bit of a vertex depends on
its degree only modulo a period, so a finite table computes it. The product
over the bits is then polynomial time on the input word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open scoped BigOperators

/-! ### Small machines -/

/-- A Boolean function of a natural number below `N`, extended by `false`. -/
theorem fp_rangeTable (f : ℕ → Bool) : ∀ N : ℕ,
    FP BitEncoding.nat BitEncoding.bool (fun r => if r < N then f r else false)
  | 0 => (fp_const _ _ false).congr fun r => by simp
  | N + 1 => by
    have hb := ((fp_id BitEncoding.nat).pair (fp_const BitEncoding.nat BitEncoding.nat N)).comp
      PlanarHom.NatListSumMachines.fp_equal
    refine (hb.ite (fp_const _ _ (f N)) (fp_rangeTable f N)).congr fun r => ?_
    by_cases h : r = N
    · subst h
      simp
    · have hlt : r < N + 1 ↔ r < N := by omega
      simp [h, hlt]

/-- The bit `ν` of the word of a colour, read from its index. -/
def wordBit {q e : ℕ} (word : Fin q → Fin e → Bool) (ν : Fin e) (c : ℕ) : Bool :=
  if h : c < q then word ⟨c, h⟩ ν else false

theorem fp_wordBit {q e : ℕ} (word : Fin q → Fin e → Bool) (ν : Fin e) :
    FP BitEncoding.nat BitEncoding.bool (wordBit word ν) :=
  (fp_rangeTable (wordBit word ν) q).congr fun c => by
    unfold wordBit
    by_cases h : c < q <;> simp [h]

/-- A periodic Boolean function of a degree given in unary. -/
theorem fp_periodic (f : ℕ → Bool) (N : ℕ) (hN : 0 < N) (hper : ∀ d, f d = f (d % N)) :
    FP BitEncoding.unaryNat BitEncoding.bool f := by
  have hb : FP BitEncoding.unaryNat BitEncoding.nat id :=
    PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hm := PlanarHom.RadialPotts.Numeric.fp_mod hb
      (fp_const BitEncoding.unaryNat BitEncoding.nat N)
  refine (hm.comp (fp_rangeTable f N)).congr fun d => ?_
  simp [Nat.mod_lt d hN, ← hper d]

theorem fp_finsetProd {K : Type} [Field K] [Algebra ℚ K] {dimension : ℕ} {α I : Type}
    [DecidableEq I] (basis : Module.Basis (Fin dimension) ℚ K)
    (ea : PlanarHom.Complexity.BitEncoding α) (S : Finset I) (f : α → I → K)
    (hf : ∀ i ∈ S, FP ea (numberFieldEncoding basis) (fun a => f a i)) :
    FP ea (numberFieldEncoding basis) (fun a => ∏ i ∈ S, f a i) := by
  induction S using Finset.induction_on with
  | empty => simpa using fp_const ea (numberFieldEncoding basis) (1 : K)
  | @insert i S hi ih =>
    have ht := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact (((hf i (Finset.mem_insert_self _ _)).pair ht).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication basis)).congr (fun a => by simp [hi])

/-! ### The machine of one bit -/

/-- The raw input: the multigraph code and the pins. -/
abbrev rawFace := MixedCode.encoding.prod pinPairBits.list

abbrev nb := BitEncoding.nat.prod BitEncoding.bool
abbrev PinnedIsingFace.nn := BitEncoding.nat.prod BitEncoding.nat
open PinnedIsingFace
private abbrev triple := BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)
private abbrev vertexCtx := BitEncoding.nat.list.prod BitEncoding.nat.list

/-- The raw input with a list of pairs that the site rule may read, such as
the shore pairs. -/
abbrev rawShore := rawFace.prod pinPairBits.list

private abbrev shoreCtx := pinPairBits.list.prod vertexCtx

section OneBit

variable (pinBit : ℕ → Bool) (hpin : FP BitEncoding.nat BitEncoding.bool pinBit)
  (siteAt : List (ℕ × ℕ) → ℕ → ℕ → Bool)
  (hsite : FP (pinPairBits.list.prod (BitEncoding.nat.prod BitEncoding.unaryNat)) BitEncoding.bool
    (fun p => siteAt p.1 p.2.1 p.2.2))

include hpin in
theorem fp_faceSpokes : FP pinPairBits.list nb.list (faceSpokes pinBit) := by
  have hmap : FP pinPairBits.list nb.list (faceBitPins pinBit) :=
    PlanarHom.ListMapMachines.fp_map pinPairBits nb _
      ((fp_fst BitEncoding.nat BitEncoding.nat).pair
        ((fp_snd BitEncoding.nat BitEncoding.nat).comp hpin))
  have htest : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.bool keyTest :=
    PlanarHom.NatListSumMachines.fp_equal.congr fun _ => rfl
  exact hmap.comp (PlanarHom.ListDedupMachines.fp_dedupByFirst BitEncoding.nat BitEncoding.bool
    keyTest htest)

include hpin in
theorem fp_faceStarEdges : FP rawFace nn.list (fun r => faceStarEdges pinBit r.1 r.2) := by
  have hg : FP rawFace MixedCode.encoding Prod.fst := fp_fst _ _
  have hsp : FP rawFace nb.list (fun r => faceSpokes pinBit r.2) :=
    (fp_snd _ _).comp (fp_faceSpokes pinBit hpin)
  have hn : FP rawFace BitEncoding.nat (fun r => r.1.vertices) :=
    (hg.comp MixedCode.fp_vertices).comp PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hends : FP rawFace nn.list (fun r => faceEnds r.1) :=
    (hg.comp MixedCode.fp_edges).comp (PlanarHom.ListMapMachines.fp_map triple nn _
      ((fp_fst BitEncoding.nat _).pair
        ((fp_snd BitEncoding.nat _).comp (fp_fst BitEncoding.nat BitEncoding.nat))))
  have hspokes : FP rawFace nn.list
      (fun r => (faceSpokes pinBit r.2).map fun s => (r.1.vertices, s.1)) :=
    ((hn.pair hsp).comp (PlanarHom.ListContextMachines.fp_mapWithContext BitEncoding.nat nb nn
      (fun p => (p.1, p.2.1))
      ((fp_fst _ _).pair ((fp_snd _ _).comp (fp_fst BitEncoding.nat BitEncoding.bool))))).congr
      fun _ => rfl
  exact ((hends.pair hspokes).comp (PlanarHom.ListMutationMachines.fp_append nn)).congr
    fun _ => rfl

include hpin in
theorem fp_faceGadgetCode :
    FP rawFace PlanarHom.Complexity.GraphCode.encoding
      (fun r => faceGadgetCode pinBit r.1 r.2) := by
  have hg : FP rawFace MixedCode.encoding Prod.fst := fp_fst _ _
  have hstar := fp_faceStarEdges pinBit hpin
  have hn1 : FP rawFace BitEncoding.nat (fun r => r.1.vertices + 1) :=
    PlanarHom.RadialPotts.Numeric.fp_add
      ((hg.comp MixedCode.fp_vertices).comp PlanarHom.UnaryNatConversionMachine.fp_conversion)
      (fp_const _ _ 1)
  have hz : FP rawFace (nn.prod BitEncoding.nat).list
      (fun r => (faceStarEdges pinBit r.1 r.2).zipIdx) :=
    hstar.comp (PlanarHom.ListIndexMachines.fp_zipIdx nn)
  have hlo : FP rawFace nn.list (fun r => (faceStarEdges pinBit r.1 r.2).zipIdx.map
      (fun x => (x.1.1, r.1.vertices + 1 + x.2))) := by
    have hrow : FP (BitEncoding.nat.prod (nn.prod BitEncoding.nat)) nn
        (fun p : ℕ × ((ℕ × ℕ) × ℕ) => (p.2.1.1, p.1 + p.2.2)) :=
      (((fp_snd _ _).comp (fp_fst _ _)).comp (fp_fst BitEncoding.nat BitEncoding.nat)).pair
        (PlanarHom.RadialPotts.Numeric.fp_add (fp_fst _ _) ((fp_snd _ _).comp (fp_snd _ _)))
    exact ((hn1.pair hz).comp (PlanarHom.ListContextMachines.fp_mapWithContext BitEncoding.nat
      (nn.prod BitEncoding.nat) nn _ hrow)).congr fun _ => rfl
  have hhi : FP rawFace nn.list (fun r => (faceStarEdges pinBit r.1 r.2).zipIdx.map
      (fun x => (r.1.vertices + 1 + x.2, x.1.2))) := by
    have hrow : FP (BitEncoding.nat.prod (nn.prod BitEncoding.nat)) nn
        (fun p : ℕ × ((ℕ × ℕ) × ℕ) => (p.1 + p.2.2, p.2.1.2)) :=
      (PlanarHom.RadialPotts.Numeric.fp_add (fp_fst _ _) ((fp_snd _ _).comp (fp_snd _ _))).pair
        (((fp_snd _ _).comp (fp_fst _ _)).comp (fp_snd BitEncoding.nat BitEncoding.nat))
    exact ((hn1.pair hz).comp (PlanarHom.ListContextMachines.fp_mapWithContext BitEncoding.nat
      (nn.prod BitEncoding.nat) nn _ hrow)).congr fun _ => rfl
  have hedges : FP rawFace nn.list (fun r => faceGadgetEdges pinBit r.1 r.2) :=
    ((hlo.pair hhi).comp (PlanarHom.ListMutationMachines.fp_append nn)).congr fun _ => rfl
  have hverts : FP rawFace BitEncoding.unaryNat
      (fun r => r.1.vertices + 1 + (faceStarEdges pinBit r.1 r.2).length) :=
    (((hg.comp MixedCode.fp_vertices).comp PlanarHom.UnaryArithmeticMachines.fp_succ).pair
      (hstar.comp (PlanarHom.ListUnaryLengthMachine.fp_length nn))).comp
      PlanarHom.UnaryArithmeticMachines.fp_add
  exact (hverts.pair hedges).transportOutput (fun _ => rfl)

include hpin in
theorem fp_faceLabels : FP rawFace BitEncoding.nat.list (fun r => faceLabels pinBit r.1 r.2) := by
  have hg : FP rawFace MixedCode.encoding Prod.fst := fp_fst _ _
  have hsp : FP rawFace nb.list (fun r => faceSpokes pinBit r.2) :=
    (fp_snd _ _).comp (fp_faceSpokes pinBit hpin)
  have hconst (c : ℕ) : FP rawFace BitEncoding.nat.list (fun r => r.1.edges.map fun _ => c) :=
    (hg.comp MixedCode.fp_edges).comp
      (PlanarHom.ListMapMachines.fp_map triple BitEncoding.nat _ (fp_const _ _ c))
  have hspoke (a b : ℕ) : FP rawFace BitEncoding.nat.list
      (fun r => (faceSpokes pinBit r.2).map fun s => if s.2 then a else b) :=
    hsp.comp (PlanarHom.ListMapMachines.fp_map nb BitEncoding.nat _
      ((fp_snd BitEncoding.nat BitEncoding.bool).comp
        (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.nat
          fun t => if t then a else b)))
  have happ := PlanarHom.ListMutationMachines.fp_append BitEncoding.nat
  exact ((((hconst 0).pair (hspoke 2 1)).comp happ).pair
    (((hconst 1).pair (hspoke 3 1)).comp happ)).comp happ

include hpin hsite in
theorem fp_faceSites :
    FP rawShore BitEncoding.bool.list (fun r => faceSites pinBit (siteAt r.2) r.1.1 r.1.2) := by
  have hr0 : FP rawShore rawFace Prod.fst := fp_fst _ _
  have hpairs : FP rawShore pinPairBits.list Prod.snd := fp_snd _ _
  have hg : FP rawShore MixedCode.encoding (fun r => r.1.1) := hr0.comp (fp_fst _ _)
  have hsp : FP rawShore nb.list (fun r => faceSpokes pinBit r.1.2) :=
    hr0.comp ((fp_snd _ _).comp (fp_faceSpokes pinBit hpin))
  have hctx : FP rawShore shoreCtx (fun r =>
      (r.2, (PlanarHom.GraphDegreeMachines.endpoints r.1.1.edges,
      (faceSpokes pinBit r.1.2).map Prod.fst))) :=
    hpairs.pair ((hg.comp (MixedCode.fp_edges.comp PlanarHom.GraphDegreeMachines.fp_endpoints)).pair
      (hsp.comp (PlanarHom.ListMapMachines.fp_map nb BitEncoding.nat Prod.fst
        (fp_fst BitEncoding.nat BitEncoding.bool))))
  have hrow : FP (shoreCtx.prod BitEncoding.nat) BitEncoding.bool
      (fun p : (List (ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ =>
        siteAt p.1.1 p.2 ((p.1.2.1.filter fun x => decide (x = p.2)).length) &&
          !decide (p.2 ∈ p.1.2.2)) := by
    have hdeg : FP (shoreCtx.prod BitEncoding.nat) BitEncoding.unaryNat
        (fun p : (List (ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ =>
          (p.1.2.1.filter fun x => decide (x = p.2)).length) :=
      ((((fp_fst shoreCtx BitEncoding.nat).comp (fp_snd _ _)).comp (fp_fst _ _)).pair
        (fp_snd shoreCtx BitEncoding.nat)).comp PlanarHom.GraphDegreeMachines.fp_count
    have hs : FP (shoreCtx.prod BitEncoding.nat) BitEncoding.bool
        (fun p : (List (ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ =>
          siteAt p.1.1 p.2 ((p.1.2.1.filter fun x => decide (x = p.2)).length)) :=
      (((fp_fst shoreCtx BitEncoding.nat).comp (fp_fst _ _)).pair
        ((fp_snd shoreCtx BitEncoding.nat).pair hdeg)).comp hsite
    have hmem : FP (shoreCtx.prod BitEncoding.nat) BitEncoding.bool
        (fun p : (List (ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ => decide (p.2 ∈ p.1.2.2)) :=
      ((fp_snd shoreCtx BitEncoding.nat).pair (((fp_fst shoreCtx BitEncoding.nat).comp
        (fp_snd _ _)).comp (fp_snd _ _))).comp PlanarHom.GraphComponentMachines.fp_mem
    have hnot := hmem.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool
        not)
    exact (hs.pair hnot).comp
      ⟨PlanarHom.ArithmeticCircuitPrimitives.gateComputer fun p => p.1 && p.2⟩
  have hrange : FP rawShore BitEncoding.nat.list (fun r => List.range r.1.1.vertices) :=
    (hg.comp MixedCode.fp_vertices).comp PlanarHom.UnaryArithmeticMachines.fp_range
  have hfree : FP rawShore BitEncoding.bool.list
      (fun r => faceFreeList pinBit (siteAt r.2) r.1.1 r.1.2) :=
    ((hctx.pair hrange).comp (PlanarHom.ListContextMachines.fp_mapWithContext shoreCtx
      BitEncoding.nat BitEncoding.bool _ hrow)).congr fun _ => rfl
  have hcount : FP rawShore BitEncoding.nat
      (fun r => ((faceFreeList pinBit (siteAt r.2) r.1.1 r.1.2).filter id).length) :=
    ((hfree.comp (PlanarHom.ListFilterMachines.fp_filter BitEncoding.bool id
      (fp_id BitEncoding.bool))).comp (PlanarHom.ListUnaryLengthMachine.fp_length _)).comp
      PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hpar : FP rawShore BitEncoding.bool
      (fun r => decide (Odd ((faceFreeList pinBit (siteAt r.2) r.1.1 r.1.2).filter id).length)) :=
    (PlanarHom.RadialPotts.Numeric.fp_eq (PlanarHom.RadialPotts.Numeric.fp_mod hcount
      (fp_const _ _ 2)) (fp_const _ _ 1)).congr fun r => by simp [Nat.odd_iff]
  have hsingle : FP rawShore BitEncoding.bool.list
      (fun r => [decide (Odd ((faceFreeList pinBit (siteAt r.2) r.1.1 r.1.2).filter id).length)]) :=
    (hpar.pair (fp_const _ _ [])).comp (PlanarHom.ListMutationMachines.fp_cons BitEncoding.bool)
  have hmid : FP rawShore BitEncoding.bool.list
      (fun r => (faceStarEdges pinBit r.1.1 r.1.2).map fun _ => false) :=
    (hr0.comp (fp_faceStarEdges pinBit hpin)).comp
      (PlanarHom.ListMapMachines.fp_map nn BitEncoding.bool _ (fp_const _ _ false))
  have happ := PlanarHom.ListMutationMachines.fp_append BitEncoding.bool
  exact (((hfree.pair hsingle).comp happ).pair hmid).comp happ

include hpin in
theorem fp_faceScale (L : ExactFieldPresentation) :
    FP rawFace (numberFieldEncoding L.planarHomBasis) (fun r => faceScale pinBit L.K r.2) := by
  have hsp : FP rawFace nb.list (fun r => faceSpokes pinBit r.2) :=
    (fp_snd _ _).comp (fp_faceSpokes pinBit hpin)
  have hcount := (hsp.comp (PlanarHom.ListFilterMachines.fp_filter nb (fun s => s.2)
    (fp_snd BitEncoding.nat BitEncoding.bool))).comp (PlanarHom.ListUnaryLengthMachine.fp_length nb)
  have hpow := hcount.comp (PlanarHom.FixedPowerMachines.fp_power L.planarHomBasis (2 / 3 : L.K))
  exact ((fp_const _ _ (1 / 2 : L.K)).pair hpow).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)

include hpin hsite in
/-- The machine of one bit: the scalar times the labelled Ising sum of the
gadget code, for any machine `Fs` on labelled inputs with sites. -/
theorem fp_faceBit (L : ExactFieldPresentation)
    (Fs : PlanarHom.Complexity.GraphCode × (List ℕ × List Bool) → L.K)
    (hFs : FP labelSiteRaw (numberFieldEncoding L.planarHomBasis) Fs) :
    FP rawShore (numberFieldEncoding L.planarHomBasis) (fun r => faceScale pinBit L.K r.1.2 *
      Fs (faceGadgetCode pinBit r.1.1 r.1.2,
        (faceLabels pinBit r.1.1 r.1.2, faceSites pinBit (siteAt r.2) r.1.1 r.1.2))) := by
  have hr0 : FP rawShore rawFace Prod.fst := fp_fst _ _
  exact ((hr0.comp (fp_faceScale pinBit hpin L)).pair
      ((((hr0.comp (fp_faceGadgetCode pinBit hpin)).pair
    ((hr0.comp (fp_faceLabels pinBit hpin)).pair (fp_faceSites pinBit hpin siteAt hsite))).comp
        hFs))).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)

end OneBit

/-! ### The theorem -/

theorem pinBits_wordBit {q e : ℕ} (input : PinnedFaceInput q) (word : Fin q → Fin e → Bool)
    (ν : Fin e) :
    input.pinBits (wordBit word ν) = fun v => (pinOfList input.pins v).map fun x => word x ν := by
  funext v
  unfold PinnedFaceInput.pinBits
  congr 1
  funext x
  simp [wordBit, x.isLt]

/-- **Pinned Ising sums on one face are computed in polynomial time** (Theorem 5.1): for a fixed exact field,
couplings `κ_ν`, a site rule periodic in the degree and a word table, the product over the bits of the
pinned Ising sums of a pinned plane input is computed in polynomial time from
its input word. -/
theorem pinned_ising_one_face : PinnedIsingOneFace := by
  intro L q e κ site N hN hper word
  have : CharZero L.K := Algebra.charZero_of_charZero ℚ L.K
  have hbit : ∀ ν : Fin e, ∃ F : MixedCode × List (ℕ × ℕ) → L.K,
      FP rawFace (numberFieldEncoding L.planarHomBasis) F ∧
        ∀ input : PinnedFaceInput q, F (input.graph.toPlanarHomMixedCode, input.pinPairs) =
          pinnedSiteIsingSum (input.graph.toGraph input.valid) (κ ν)
            (fun v => site ((input.graph.toGraph input.valid).degree v) ν)
            (fun v => (pinOfList input.pins v).map fun x => word x ν) := by
    intro ν
    obtain ⟨Fs, hFs, hcs⟩ := exists_fp_labelSiteRaw L (![κ ν, 0, 2, -1 / 2] : Fin 4 → L.K)
    have hsite : FP (pinPairBits.list.prod (BitEncoding.nat.prod BitEncoding.unaryNat))
        BitEncoding.bool (fun p => (fun (_ : List (ℕ × ℕ)) (_ d : ℕ) => site d ν) p.1 p.2.1
            p.2.2) :=
      ((fp_snd _ _).comp (fp_snd _ _)).comp
        (fp_periodic (fun d => site d ν) N hN fun d => by rw [hper d])
    have hF := fp_faceBit (wordBit word ν) (fp_wordBit word ν)
      (fun (_ : List (ℕ × ℕ)) (_ d : ℕ) => site d ν) hsite L Fs hFs
    refine ⟨_, ((fp_id rawFace).pair (fp_const rawFace pinPairBits.list [])).comp hF,
      fun input => ?_⟩
    have hv := input.faceGadget_value (wordBit word ν) (fun _ d => site d ν) (κ ν)
    beta_reduce at hv
    rw [pinBits_wordBit] at hv
    rw [hv, ← hcs (input.gadgetInput (wordBit word ν) (fun _ d => site d ν))]
    rfl
  choose F hF hc using hbit
  have hprod := fp_finsetProd L.planarHomBasis rawFace Finset.univ (fun r ν => F ν r)
    (fun ν _ => hF ν)
  unfold PlanarCounting.Statement.HasPolynomialTimeAlgorithm
  have h1 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    pinnedRecord_parse_polytime hprod
  have h2 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h1
    L.planar_hom_answer_writer
  exact tm2_pullback h2 PinnedFaceInput.record encodePinnedFaceInput_eq_record
    (fun input => by
      unfold pinnedIsingProduct
      rw [Finset.prod_congr rfl fun ν _ => (hc ν input).symm]
      rfl)

end SymPlGH.Paper.Witnesses
