module

public import SymPlGH.Evaluation.Odd.Record.PhaseDensityBlocksAt
public import SymPlGH.Evaluation.Odd.Record.BlockIndexRecipe
public import SymPlGH.Evaluation.Odd.Record.PhaseSpinorsAt
public import SymPlGH.Evaluation.Odd.Record.RealizationDataAt
public import SymPlGH.Evaluation.Odd.Record.PhaseBridges
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEncodingParts

/-!
# the realization condition at a member from the block densities at block indices

Lemmas 15.17 and 15.24 and Theorem 15.20.

At a member `C` of the phase calculation over an abstract action on shared data with a table of pieces:

* `PhaseComp.phaseRecipeIdxAt`: the phase data whose sites are the pieces with their spin dimensions at the member
  (zero on the dead pieces), whose spinors are the block spinors over `L′`, and whose product pair is the pair at block
  indices of the word read by the table, on a domain of shaped inputs over whose words the read words lie;
* `PhaseComp.treeSpans_of_densitiesAt`, `PhaseComp.capSpans_of_densitiesAt`: from the block densities at the member
  (`DensityAtBlocksAt`, its witnesses in the domain of realization data), the two density fields of
  the realization condition at the inputs
  whose indices are those of the member, `j` reading the coordinates of the blocks of nonzero densities;
* `PhaseComp.realizesIdxAt`: the realization condition at the member for the tree format with `v′`,
  its pair printed on the domain by a
  given program (at block indices printed on the domain).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix sgn signOf ActualCollection RawProductPair rawProductPairBits)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} (C : PhaseComp A)
  (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
  (Jx Jcx : V.InputIdxFn) (hfit : V.BlocksFitIdxAt pa Jx Jcx)
  (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
  (coeff : Fin V.blockCount → List ℕ → L'.K) (collection : ActualCollection L' C.liveAlphabet conj')
  (spinorsActual : collection.SpinorsActual (C.liveBlockSpinors coeff))
  (dom : ShapedInput R → Prop) (hbase : ∀ x, dom x → (V.pieceWordAt pa x).map V.base = x.word)

/-- **The phase data at a member at block indices, the words read by a table** (Theorem 15.20 and Lemma 15.24): the
sites are the pieces with their spin dimensions at the member, zero on the dead pieces; the product pair is
`pairOfIdxAt`, the blocks fitting the pieces; the domain is a set of shaped inputs over whose words
the read words lie. -/
def phaseRecipeIdxAt : PhaseRecipe R laws where
  L' := L'
  ι := ι
  conj' := conj'
  sites := C.liveAlphabet
  spinors := C.liveBlockSpinors coeff
  collection := collection
  spinorsActual := spinorsActual
  overlapInput := V.pairOfIdxAt pa Jx Jcx
  overlapValid := V.overlapValid_pairOfIdxAt pa coeff hfit
  siteLetter := V.base
  dom := dom
  overlap_word := hbase

variable {C pa Jx Jcx hfit L' ι conj' coeff collection spinorsActual dom hbase}

/-- The realized image of a state of the domain is the graded density of the product of the block coordinates, when
its complex image is the complex graded density of the product of the block spinors and `j` reads the coordinates of
the blocks of the list. -/
theorem omega'_eq_gradedDensity_idxAt
    (D : C.RealizationData (phaseRecipeIdxAt C pa Jx Jcx hfit L' ι conj' coeff collection spinorsActual dom hbase))
    (U : List (Fin V.pieces)) (blocks : List (Fin V.blockCount × List ℕ))
    (hcoeff : ∀ b ∈ blocks, ∀ l, D.j (coeff b.1 l) = V.blockCoeff b.1 l)
    (y : R.OMap (A.nw []) (A.nw U)) (hy : y ∈ D.dom [] U)
    (hω : C.omega [] U (cplx y) = spinorDensity (spin := V.spin) (parity := V.parity) U fun s =>
      blockProductC V.parity V.blockCoeff U blocks (wordIdxNats s)) :
    D.omega' [] U y = gradedDensity conj' U fun s =>
      listProductValue (C.liveBlockSpinors coeff) U blocks (wordIdxNats s) := by
  apply D.map_injective
  have hlp : ∀ idx : List ℕ, D.j (listProductValue (C.liveBlockSpinors coeff) U blocks idx) =
      blockProductC V.parity V.blockCoeff U blocks idx := fun idx => by
    unfold listProductValue blockProductC
    rw [map_mul, map_signOf_hom D.j, map_list_prod, List.map_map]
    congr 2
    exact List.map_congr_left fun b hb => hcoeff b hb _
  rw [D.map_omega' y hy, hω]
  exact ((map_gradedDensity_hom (S := V) D.j D.j_conj U _).trans
    (congrArg (spinorDensity U) (funext fun s => hlp _))).symm

/-- **The tree field of the realization condition from the block densities at the member, at block
indices**: on a set of inputs of the
domain whose indices `Jx` are those of the member, the witnesses of the densities lying in the domain of the
realization data and `j` reading the coordinates of the blocks of nonzero densities; at a zero density the state and
the scale are zero. -/
theorem treeSpans_of_densitiesAt
    (D : C.RealizationData (phaseRecipeIdxAt C pa Jx Jcx hfit L' ι conj' coeff collection spinorsActual dom hbase))
    (Jt : V.TreeIndexFn) (inputs : ShapedInput R → Prop) (inputs_dom : ∀ x, inputs x → dom x)
    (hJx : ∀ x, inputs x → Jx x = Jt (V.pieceWordAt pa x) x.tree x.treeLabels)
    (hT : ∀ x (hx : inputs x), C.DensityAtBlocksAt (fun U => (D.dom [] U : Set (R.OMap (A.nw []) (A.nw U))))
      (V.pieceWordAt pa x) (hbase x (inputs_dom x hx)) x.tree x.treeLabels
      (V.blocksIdx Jt (V.pieceWordAt pa x) x.tree x.treeLabels))
    (hcoeff : ∀ x (hx : inputs x), C.stateDensity (V.pieceWordAt pa x)
        (ocast R rfl (hbase x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) ≠ 0 →
      ∀ b ∈ V.blocksIdx Jt (V.pieceWordAt pa x) x.tree x.treeLabels, ∀ l, D.j (coeff b.1 l) = V.blockCoeff b.1 l) :
    ∀ (x : ShapedInput R) (hx : inputs x),
      ∃ y ∈ D.toRealization.dom [] (V.pieceWordAt pa x),
        A.act (V.pieceWordAt pa x) y = C.stateDensity (V.pieceWordAt pa x)
          (ocast R rfl (hbase x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) ∧
        ∃ c : L'.K, (c = 0 → C.stateDensity (V.pieceWordAt pa x)
            (ocast R rfl (hbase x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) = 0) ∧
          D.toRealization.omega' [] (V.pieceWordAt pa x) y =
            c • gradedDensity conj' (V.pieceWordAt pa x) fun s =>
              listProductValue (C.liveBlockSpinors coeff) (V.pairOfIdxAt pa Jx Jcx x).1
                (V.pairOfIdxAt pa Jx Jcx x).2.1 (wordIdxNats s) := by
  intro x hx
  by_cases h0 : C.stateDensity (V.pieceWordAt pa x)
      (ocast R rfl (hbase x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) = 0
  · refine ⟨0, Submodule.zero_mem _, (map_zero (A.act _)).trans h0.symm, 0, fun _ => h0, ?_⟩
    rw [map_zero]
    erw [zero_smul]
    rfl
  obtain ⟨a, -, y, -, hyD, hact, hω⟩ := hT x hx
  have hblk : V.blocksIdx Jt (V.pieceWordAt pa x) x.tree x.treeLabels = (V.pairOfIdxAt pa Jx Jcx x).2.1 := by
    show _ = treeBlockListP R.slotAct (fun n _ => Jx x n) x.tree x.treeLabels
    rw [hJx x hx]
  have ha : a ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hact, zero_smul]
    exact map_zero (A.act _)
  refine ⟨a • y, Submodule.smul_mem _ a hyD, hact, ι a, fun h => absurd ((map_eq_zero ι).mp h) ha, ?_⟩
  change D.omega' [] _ (a • y) = _
  rw [map_smulₛₗ, omega'_eq_gradedDensity_idxAt D _ _ (fun b hb l => hcoeff x hx h0 b hb l) y hyD (hω ha),
    hblk]
  rfl

/-- **The cap field of the realization condition from the block densities at the member, at block indices.** -/
theorem capSpans_of_densitiesAt
    (D : C.RealizationData (phaseRecipeIdxAt C pa Jx Jcx hfit L' ι conj' coeff collection spinorsActual dom hbase))
    (Jc : V.CapIndexFn) (inputs : ShapedInput R → Prop) (inputs_dom : ∀ x, inputs x → dom x)
    (hJcx : ∀ x, inputs x → Jcx x = Jc (V.pieceWordAt pa x) x.caps x.capLabels)
    (hC : ∀ x (hx : inputs x), C.DensityAtBlocksCapAt (fun U => (D.dom [] U : Set (R.OMap (A.nw []) (A.nw U))))
      (V.pieceWordAt pa x) (hbase x (inputs_dom x hx)) x.caps x.capLabels
      (V.capBlocksIdx Jc (V.pieceWordAt pa x) x.caps x.capLabels))
    (hcoeff : ∀ x (hx : inputs x), C.costateDensity (V.pieceWordAt pa x)
        (ocast R (hbase x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) ≠ 0 →
      ∀ b ∈ V.capBlocksIdx Jc (V.pieceWordAt pa x) x.caps x.capLabels, ∀ l, D.j (coeff b.1 l) = V.blockCoeff b.1 l) :
    ∀ (x : ShapedInput R) (hx : inputs x),
      ∃ y ∈ D.toRealization.dom [] (V.pieceWordAt pa x),
        A.act (V.pieceWordAt pa x) y = C.costateDensity (V.pieceWordAt pa x)
          (ocast R (hbase x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) ∧
        ∃ c : L'.K, (c = 0 → C.costateDensity (V.pieceWordAt pa x)
            (ocast R (hbase x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) = 0) ∧
          D.toRealization.omega' [] (V.pieceWordAt pa x) y =
            c • gradedDensity conj' (V.pieceWordAt pa x) fun s =>
              listProductValue (C.liveBlockSpinors coeff) (V.pairOfIdxAt pa Jx Jcx x).1
                (V.pairOfIdxAt pa Jx Jcx x).2.2 (wordIdxNats s) := by
  intro x hx
  by_cases h0 : C.costateDensity (V.pieceWordAt pa x)
      (ocast R (hbase x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) = 0
  · refine ⟨0, Submodule.zero_mem _, (map_zero (A.act _)).trans h0.symm, 0, fun _ => h0, ?_⟩
    rw [map_zero]
    erw [zero_smul]
    rfl
  obtain ⟨a, -, y, -, hyD, hact, hω⟩ := hC x hx
  have hblk : V.capBlocksIdx Jc (V.pieceWordAt pa x) x.caps x.capLabels = (V.pairOfIdxAt pa Jx Jcx x).2.2 := by
    show _ = capBlockListTwP (fun n _ => Jcx x n) x.caps x.capLabels
    rw [hJcx x hx]
  have ha : a ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hact, zero_smul]
    exact map_zero (A.act _)
  refine ⟨a • y, Submodule.smul_mem _ a hyD, hact, ι a, fun h => absurd ((map_eq_zero ι).mp h) ha, ?_⟩
  change D.omega' [] _ (a • y) = _
  rw [map_smulₛₗ, omega'_eq_gradedDensity_idxAt D _ _ (fun b hb l => hcoeff x hx h0 b hb l) y hyD (hω ha),
    hblk]
  rfl

/-- **The realization at a member from the block densities at block indices** (Lemmas 15.17 and 15.24):
for the phase data at block indices on a domain, the realization of realization data whose domain holds the witnesses
of the densities, the word of every input of the domain read by a table of pieces with its slot law, the sites the
pieces with their spin dimensions at the member, the two density fields on a set of inputs of the domain whose indices
are those of the member, and a program printing the pair on the domain. -/
def realizesIdxAt (pa_slot : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (pa a (some i)) : ℕ) = i.val)
    (ov : ∀ {d : ℕ} (_code : R.Perms ↪ Fin d),
      Program (List ExprToken × List (Fin d)) (RawProductPair V.pieceAlphabet V.blockCount)
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
        (rawProductPairBits V.pieceAlphabet V.blockCount))
    (hov : ∀ {d : ℕ} (code : R.Perms ↪ Fin d), (∀ a, R.readerCount a ≤ d) →
      ∀ x : ShapedInput R, dom x → x.gate → ∀ z : Fin (Expr.arity x.expr) → Fin d,
        Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          (ov code).run (x.expr.tokens, List.ofFn z) = V.pairOfIdxAt pa Jx Jcx x)
    (D : C.RealizationData (phaseRecipeIdxAt C pa Jx Jcx hfit L' ι conj' coeff collection spinorsActual dom hbase))
    (Jt : V.TreeIndexFn) (Jc : V.CapIndexFn) (inputs : ShapedInput R → Prop) (inputs_dom : ∀ x, inputs x → dom x)
    (hJx : ∀ x, inputs x → Jx x = Jt (V.pieceWordAt pa x) x.tree x.treeLabels)
    (hJcx : ∀ x, inputs x → Jcx x = Jc (V.pieceWordAt pa x) x.caps x.capLabels)
    (hT : ∀ x (hx : inputs x), C.DensityAtBlocksAt (fun U => (D.dom [] U : Set (R.OMap (A.nw []) (A.nw U))))
      (V.pieceWordAt pa x) (hbase x (inputs_dom x hx)) x.tree x.treeLabels
      (V.blocksIdx Jt (V.pieceWordAt pa x) x.tree x.treeLabels))
    (hC : ∀ x (hx : inputs x), C.DensityAtBlocksCapAt (fun U => (D.dom [] U : Set (R.OMap (A.nw []) (A.nw U))))
      (V.pieceWordAt pa x) (hbase x (inputs_dom x hx)) x.caps x.capLabels
      (V.capBlocksIdx Jc (V.pieceWordAt pa x) x.caps x.capLabels))
    (hcoeffT : ∀ x (hx : inputs x), C.stateDensity (V.pieceWordAt pa x)
        (ocast R rfl (hbase x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) ≠ 0 →
      ∀ b ∈ V.blocksIdx Jt (V.pieceWordAt pa x) x.tree x.treeLabels, ∀ l, D.j (coeff b.1 l) = V.blockCoeff b.1 l)
    (hcoeffC : ∀ x (hx : inputs x), C.costateDensity (V.pieceWordAt pa x)
        (ocast R (hbase x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) ≠ 0 →
      ∀ b ∈ V.capBlocksIdx Jc (V.pieceWordAt pa x) x.caps x.capLabels, ∀ l, D.j (coeff b.1 l) = V.blockCoeff b.1 l)
    {d : ℕ} (code : R.Perms ↪ Fin d) :
    C.Realizes (phaseRecipeIdxAt C pa Jx Jcx hfit L' ι conj' coeff collection spinorsActual dom hbase)
      (R.recordTreeEncodingV laws (phaseRecipeIdxAt C pa Jx Jcx hfit L' ι conj' coeff collection spinorsActual dom
        hbase) code code.injective R.slotAct) where
  realization := D.toRealization
  pieceWord := V.pieceWordAt pa
  pieceWord_base := hbase
  selAt := pa
  selAt_slot := pa_slot
  pieceWord_sel _ _ := rfl
  siteOf := id
  spin_eq _ ha := liveSpin_of_live ha
  spin_dead _ ha := liveSpin_of_dead ha
  parity_eq _ _ := rfl
  pair_word _ _ := (List.map_id _).symm
  base_eq _ := rfl
  site_letter _ := rfl
  inputs := inputs
  inputs_dom := inputs_dom
  tree_spans := treeSpans_of_densitiesAt D Jt inputs inputs_dom hJx hT hcoeffT
  cap_spans := capSpans_of_densitiesAt D Jc inputs inputs_dom hJcx hC hcoeffC
  overlapProgram code := ov code
  overlapProgram_run := hov

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
