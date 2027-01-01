module

public import SymPlGH.Paper.Witnesses.PinnedAssemblySorted
public import SymPlGH.Paper.Witnesses.PinnedSortedSheetBridge
public import SymPlGH.Paper.Witnesses.PinnedSortedVertexFP
public import SymPlGH.Paper.Witnesses.PinnedIsingFaceShores

/-!
# Pinned evaluation with shores of a sorted block from its sheet

Theorem 4.1 with pins as an algorithm, sorted mode. In
one exact field `L`, the value of the block with shores is zero unless the
shore is proper and every pin names a colour of the shore of its vertex, and
then it is the edge scalar per edge, the vertex factors, the value of the zero
sheet with shores on the input with recoloured pins, and the pinned Ising sums
with the characters of the two shores (`sorted_shorePinnedValue_closedForm`).
Every factor is computed in polynomial time, which gives
`shorePinnedEvaluation_sorted` and `sortedBlockPinnedEvaluation_of_ising`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Structure.SortedLift SymPlGH.Assembly SymPlGH.Core SymPlGH.Problem
open SymPlGH.Paper.Formula
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines SymPlGH.Bridge
open scoped BigOperators

variable {l r : ℕ}

/-! ### Ring maps -/

theorem map_pinVertexFactor {K K' : Type} [Field K] [Field K'] (φ : K →+* K') {q : ℕ}
    (ratio : Fin q → K) (R : ℕ → K) (d : ℕ) (cs : List ℕ) :
    φ (pinVertexFactor ratio R d cs) = pinVertexFactor (fun x => φ (ratio x))
        (fun d => φ (R d)) d cs := by
  simp [pinVertexFactor, map_list_prod, Function.comp_def, apply_ite φ]

theorem map_doubleRec {K K' : Type} (φ : K → K') (f : Fin l → K) (g : Fin r → K) (c : Fin (l + r)) :
    φ (doubleRec f g c) = doubleRec (fun x => φ (f x)) (fun y => φ (g y)) c := by
  unfold doubleRec
  cases finSumFinEquiv.symm c <;> rfl

/-! ### The test that the pins name colours of their shores -/

/-- The pins name colours of the shores of their vertices. -/
def compatTest (l : ℕ) (pins pairs : List (ℕ × ℕ)) : Bool :=
  !(pins.any fun p => decide (p.2 < l) != sideAt pairs p.1)

theorem isLeftColour_iff_lt (c : Fin (l + r)) : isLeftColour c = decide (c.val < l) := by
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
  cases y with
  | inl x => simp [isLeftColour]
  | inr y => simp [isLeftColour]

theorem compatTest_iff (si : PinnedShoreInput l r) :
    compatTest l si.input.pinPairs (shorePairs si.shore) = true ↔
      ∀ p ∈ si.input.pins, isLeftColour p.2 = si.shore p.1 := by
  unfold compatTest PinnedFaceInput.pinPairs
  rw [Bool.not_eq_true', List.any_eq_false]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p _ => ?_
  rw [sideAt_shorePairs, isLeftColour_iff_lt]
  cases decide (p.2.val < l) <;> cases si.shore p.1 <;> simp

theorem fp_compatTest (l : ℕ) :
    FP ((BitEncoding.nat.prod BitEncoding.nat).list.prod
        (BitEncoding.nat.prod BitEncoding.nat).list)
      BitEncoding.bool (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => compatTest l p.1 p.2) := by
  let E := (BitEncoding.nat.prod BitEncoding.nat)
  have hlt : FP (E.list.prod E) BitEncoding.bool
      (fun c : List (ℕ × ℕ) × (ℕ × ℕ) => decide (c.2.2 < l)) := by
    exact PlanarHom.RadialPotts.Numeric.fp_lt
      ((fp_snd E.list E).comp (fp_snd BitEncoding.nat BitEncoding.nat))
      (fp_const (E.list.prod E) BitEncoding.nat l)
  have hside : FP (E.list.prod E) BitEncoding.bool
      (fun c : List (ℕ × ℕ) × (ℕ × ℕ) => sideAt c.1 c.2.1) :=
    ((fp_fst E.list E).pair ((fp_snd E.list E).comp (fp_fst BitEncoding.nat BitEncoding.nat))).comp
      fp_sideAt
  have hpair := (hlt.pair hside).comp
    (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun b => b.1 != b.2)
  have hmap := ((fp_snd E.list E.list).pair (fp_fst E.list E.list)).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext E.list E BitEncoding.bool _ hpair)
  have hany := hmap.comp (PlanarHom.ListPredicateMachines.fp_any BitEncoding.bool id (fp_id _))
  refine (hany.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool
      not)).congr
    fun p => ?_
  unfold compatTest
  simp [List.any_map, Function.comp_def]


/-! ### The closed form in one exact field -/

theorem shorePinnedValue_eq_zero_of_inconsistent {K : Type} [Field K] (B : Fin l → Fin r → K)
    (si : PinnedShoreInput l r) (h : ¬ PinsConsistent si.input.pins) : shorePinnedValue B si =
        0 := by
  classical
  unfold shorePinnedValue
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with hσ
  · refine absurd ?_ h
    intro p hp p' hp' he
    rw [← hσ.1 p hp, ← hσ.1 p' hp', he]
  · rfl

section ClosedForm

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

/-- **Formula (5) with pins in one exact field, sorted mode.** -/
theorem sorted_shorePinnedValue_closedForm (F : ExactFieldPresentation) (A : Fin l → Fin r → F.K)
    (I : SortedLift.Input l r) (k : ℕ) (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k)
    (G : GridPresentation (I.lift k).entry)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (hco : ∀ x y, IsPurified π (I.rows.A x y) ∧
      transport π γ (I.rows.A x y) = F.complexEmbedding (A x y))
    (pL : Fin l → {i // G.leftWord i = fun _ => false})
    (hpL : ∀ x, G.leftCore (pL x).1 =
      G.leftCore (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x))
    (pR : Fin r → {j // G.rightWord j = fun _ => false})
    (hpR : ∀ y, G.rightCore (pR y).1 =
      G.rightCore (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y))
    (bL bR : ℕ → G.Axis → Bool)
    (hbL : ∀ a s d, classMoment G.leftCore G.leftWord G.leftPhase a s d =
      classMoment G.leftCore G.leftWord G.leftPhase a (fun _ => false) d * wordSign (bL d) s)
    (hbR : ∀ a s d, classMoment G.rightCore G.rightWord G.rightPhase a s d =
      classMoment G.rightCore G.rightWord G.rightPhase a (fun _ => false) d * wordSign (bR d) s)
    (L : ExactFieldPresentation) (e : F.K →+* L.K) (e₀ : I.F.K →+* L.K) (scalar : L.K)
    (coupling : G.Axis → L.K) (gaugeL : Fin (I.lift k).rows → L.K)
        (gaugeR : Fin (I.lift k).cols → L.K)
    (phaseL : Fin l → L.K) (phaseR : Fin r → L.K) (RL RR : ℕ → L.K)
    (he : ∀ x, L.complexEmbedding (e x) = F.complexEmbedding x)
    (he₀ : ∀ x, L.complexEmbedding (e₀ x) = I.F.complexEmbedding x)
    (hscalar : L.complexEmbedding scalar = transport π γ G.scale / G.scale)
    (hcoupling : ∀ ν, L.complexEmbedding (coupling ν) = transport π γ (G.axis ν))
    (hgaugeL : ∀ p, L.complexEmbedding (gaugeL p) = G.leftPhase p)
    (hgaugeR : ∀ p, L.complexEmbedding (gaugeR p) = G.rightPhase p)
    (hphaseL : ∀ x, L.complexEmbedding (phaseL x) =
      G.leftPhase (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) *
        (transport π γ (I.rows.w x))⁻¹)
    (hphaseR : ∀ y, L.complexEmbedding (phaseR y) =
      G.rightPhase (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) *
        (transport π γ (I.cols.w y))⁻¹)
    (hRL : ∀ d, L.complexEmbedding (RL d) = shoreFactor π γ I.rows k d)
    (hRR : ∀ d, L.complexEmbedding (RR d) = shoreFactor π γ I.cols k d)
    (si : PinnedShoreInput l r) (hs : IsProperShore
        (codeGraph si.input.graph si.input.valid) si.shore)
    (compat : ∀ p ∈ si.input.pins, isLeftColour p.2 = si.shore p.1) :
    e (shorePinnedValue A si) =
      scalar ^ si.input.graph.edges.length *
        (∏ w : Fin si.input.graph.vertices, pinVertexFactor
          (doubleRec (fun x => phaseL x / gaugeL (pL x).1) (fun y => phaseR y / gaugeR (pR y).1))
          (fun d => if si.shore w then RL d else RR d)
          ((si.input.graph.toGraph si.input.valid).degree w)
              (pinColourList si.input.pinPairs w.val)) *
        e₀ (shorePinnedValue (fun i j => (I.liftPres k 0).block
            (EdgeProblem.zeroRow (S := I.lift k) G i) (EdgeProblem.zeroCol (S := I.lift k) G j))
          ⟨si.input.mapPins (sortedPinColour I.F (I.liftPres k 0).block G pL pR), si.shore⟩) *
        ∏ ν, pinnedSiteIsingSum (si.input.graph.toGraph si.input.valid) (coupling ν)
          (fun v => (if si.shore v then bL else bR)
              ((si.input.graph.toGraph si.input.valid).degree v) ν)
          (fun v => (pinOfList si.input.pins v).map (doubleRec
            (fun x => G.leftWord (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) ν)
            (fun y => G.rightWord (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y)
                ν))) := by
  classical
  by_cases hc : PinsConsistent si.input.pins
  · apply L.complexEmbedding.injective
    rw [he, sorted_complex_closedForm F A I k hk G inj pos hco pL hpL pR hpR bL bR hbL hbR si hs
        compat hc]
    simp only [map_mul, map_pow, map_prod]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
    · rw [hscalar]
    · refine Finset.prod_congr rfl fun w _ => ?_
      rw [map_pinVertexFactor]
      congr 1
      · funext c
        induction c using Fin.addCases with
        | left x => simp only [doubleRec_castAdd]; rw [map_div₀, hphaseL, hgaugeL]
        | right y => simp only [doubleRec_natAdd]; rw [map_div₀, hphaseR, hgaugeR]
      · funext d
        split_ifs
        · exact (hRL d).symm
        · exact (hRR d).symm
    · rw [he₀]
      exact (complex_shorePinnedValue_sortedZeroSheet I.F
          (I.liftPres k 0).block G pL pR si hs compat
        (pinsConsistent_pinsLeft si.shore si.input.pins hc)
        (pinsConsistent_pinsRight si.shore si.input.pins hc)).symm
    · refine Finset.prod_congr rfl fun ν _ => ?_
      rw [map_pinnedSiteIsingSum, hcoupling]
  · rw [shorePinnedValue_eq_zero_of_inconsistent A si hc, map_zero]
    obtain ⟨p, hp, p', hp', he', hne⟩ :
        ∃ p ∈ si.input.pins, ∃ p' ∈ si.input.pins, p.1 = p'.1 ∧ p.2 ≠ p'.2 := by
      by_contra h
      apply hc
      intro p hp p' hp' he'
      by_contra hne
      exact h ⟨p, hp, p', hp', he', hne⟩
    have hzero : pinVertexFactor
        (doubleRec (fun x => phaseL x / gaugeL (pL x).1) (fun y => phaseR y / gaugeR (pR y).1))
        (fun d => if si.shore p.1 then RL d else RR d)
        ((si.input.graph.toGraph si.input.valid).degree p.1)
            (pinColourList si.input.pinPairs p.1.val) = 0 :=
      pinVertexFactor_of_ne _ _ _ ((mem_pinColourList si.input p.1 p.2.val).mpr ⟨p, hp, rfl, rfl⟩)
        ((mem_pinColourList si.input p.1 p'.2.val).mpr ⟨p', hp', he'.symm, rfl⟩) fun h => hne
            (Fin.ext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ p.1) hzero]
    ring

end ClosedForm


/-! ### The machine -/

section Assembly

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

/-- **Pinned evaluation with shores of a sorted block from its sheet.** -/
theorem shorePinnedEvaluation_sorted (F : ExactFieldPresentation) (A : Fin l → Fin r → F.K)
    (I : SortedLift.Input l r) (k : ℕ) (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k)
    (G : GridPresentation (I.lift k).entry)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (hco : ∀ x y, IsPurified π (I.rows.A x y) ∧
      transport π γ (I.rows.A x y) = F.complexEmbedding (A x y))
    (pL : Fin l → {i // G.leftWord i = fun _ => false})
    (hpL : ∀ x, G.leftCore (pL x).1 =
      G.leftCore (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x))
    (pR : Fin r → {j // G.rightWord j = fun _ => false})
    (hpR : ∀ y, G.rightCore (pR y).1 =
      G.rightCore (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y))
    (bL bR : ℕ → G.Axis → Bool) (N : ℕ) (hN : 0 < N) (hperL : ∀ d, bL d = bL (d % N))
    (hperR : ∀ d, bR d = bR (d % N))
    (hbL : ∀ a s d, classMoment G.leftCore G.leftWord G.leftPhase a s d =
      classMoment G.leftCore G.leftWord G.leftPhase a (fun _ => false) d * wordSign (bL d) s)
    (hbR : ∀ a s d, classMoment G.rightCore G.rightWord G.rightPhase a s d =
      classMoment G.rightCore G.rightWord G.rightPhase a (fun _ => false) d * wordSign (bR d) s)
    (L : ExactFieldPresentation) (e : F.K →+* L.K) (e₀ : I.F.K →+* L.K) (scalar : L.K)
    (coupling : G.Axis → L.K) (gaugeL : Fin (I.lift k).rows → L.K)
        (gaugeR : Fin (I.lift k).cols → L.K)
    (phaseL : Fin l → L.K) (phaseR : Fin r → L.K) (RL RR : ℕ → L.K)
    (he : ∀ x, L.complexEmbedding (e x) = F.complexEmbedding x)
    (he₀ : ∀ x, L.complexEmbedding (e₀ x) = I.F.complexEmbedding x)
    (hscalar : L.complexEmbedding scalar = transport π γ G.scale / G.scale)
    (hcoupling : ∀ ν, L.complexEmbedding (coupling ν) = transport π γ (G.axis ν))
    (hgaugeL : ∀ p, L.complexEmbedding (gaugeL p) = G.leftPhase p)
    (hgaugeR : ∀ p, L.complexEmbedding (gaugeR p) = G.rightPhase p)
    (hphaseL : ∀ x, L.complexEmbedding (phaseL x) =
      G.leftPhase (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) *
        (transport π γ (I.rows.w x))⁻¹)
    (hphaseR : ∀ y, L.complexEmbedding (phaseR y) =
      G.rightPhase (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) *
        (transport π γ (I.cols.w y))⁻¹)
    (hRL : ∀ d, L.complexEmbedding (RL d) = shoreFactor π γ I.rows k d)
    (hRR : ∀ d, L.complexEmbedding (RR d) = shoreFactor π γ I.cols k d)
    {τL τR : Type} [Fintype τL] [Fintype τR] (aL βL : τL → L.K) (aR βR : τR → L.K)
    (hRLexp : ∀ d, RL d = ∑ i, aL i * βL i ^ d) (hRRexp : ∀ d, RR d = ∑ i, aR i * βR i ^ d)
    (sheet : ShorePinnedEvaluation I.F (fun i j => (I.liftPres k 0).block
      (EdgeProblem.zeroRow (S := I.lift k) G i) (EdgeProblem.zeroCol (S := I.lift k) G j)))
    (ising : PinnedIsingOneFaceShores) :
    ShorePinnedEvaluation F A := by
  classical
  rw [shorePinnedEvaluation_iff_fp]
  let basisL := L.planarHomBasis
  let ratio : Fin (l + r) → L.K :=
    doubleRec (fun x => phaseL x / gaugeL (pL x).1) (fun y => phaseR y / gaugeR (pR y).1)
  have hRLf : RL = fun d => ∑ i, aL i * βL i ^ d := funext hRLexp
  have hRRf : RR = fun d => ∑ i, aR i * βR i ^ d := funext hRRexp
  have hin := fp_shoreInput (l := l) (r := r)
  have hpairs := fp_shorePairs (l := l) (r := r)
  -- the vertex form
  have hvert : FP (shoreBits l r) (numberFieldEncoding basisL) (fun si : PinnedShoreInput l r =>
      scalar ^ si.input.graph.edges.length *
        ∏ w : Fin si.input.graph.vertices, pinVertexFactor ratio
          (fun d => if si.shore w then RL d else RR d)
          ((si.input.graph.toGraph si.input.valid).degree w)
              (pinColourList si.input.pinPairs w.val)) := by
    rw [hRLf, hRRf]
    exact fp_sideVertexForm basisL scalar ratio aL βL aR βR
  -- the zero sheet
  have hsheet := ((fp_withShore (fun si : PinnedShoreInput l r =>
      si.input.mapPins (sortedPinColour I.F (I.liftPres k 0).block G pL pR)) (fun si => si.shore)
      (hin.comp (fp_mapPins _)) hpairs).comp ((shorePinnedEvaluation_iff_fp _ _).mp sheet)).comp
    (PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding _ basisL e₀.toRatAlgHom)
  -- the pinned Ising sums
  let eA := Fintype.equivFin G.Axis
  have hising : FP (shoreBits l r) (numberFieldEncoding basisL) (fun si : PinnedShoreInput l r =>
      ∏ ν, pinnedSiteIsingSum (si.input.graph.toGraph si.input.valid) (coupling ν)
        (fun v => (if si.shore v then bL else bR)
            ((si.input.graph.toGraph si.input.valid).degree v) ν)
        (fun v => (pinOfList si.input.pins v).map (doubleRec
          (fun x => G.leftWord (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) ν)
          (fun y => G.rightWord (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y)
              ν)))) := by
    have h := fp_of_shoreAlgorithm L (ising L (fun j => coupling (eA.symm j))
      (fun d j => bL d (eA.symm j)) (fun d j => bR d (eA.symm j)) N hN (fun d => by rw [hperL d])
      (fun d => by rw [hperR d])
      (fun c j => doubleRec
        (fun x => G.leftWord (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) (eA.symm j))
        (fun y => G.rightWord (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y)
            (eA.symm j)) c))
    refine h.congr fun si => ?_
    unfold pinnedIsingProductShores
    refine Fintype.prod_equiv eA.symm _ _ fun j => ?_
    congr 1
    funext v
    split_ifs <;> rfl
  -- the tests
  have hedges : FP (shoreBits l r) (BitEncoding.nat.prod BitEncoding.nat).list
      (fun si : PinnedShoreInput l r => si.input.graph.edges) :=
    (hin.comp (fp_ofRecord fp_recordGraphEdges)).congr fun _ => rfl
  have hpins : FP (shoreBits l r) (BitEncoding.nat.prod BitEncoding.nat).list
      (fun si : PinnedShoreInput l r => si.input.pinPairs) :=
    ((hin.comp fp_pinnedRecord).comp (fp_snd _ _)).congr fun _ => rfl
  have htest : FP (shoreBits l r) BitEncoding.bool (fun si : PinnedShoreInput l r =>
      decide (properTest si.input.graph.edges (shorePairs si.shore) = true ∧
        compatTest l si.input.pinPairs (shorePairs si.shore) = true)) :=
    ((((hedges.pair hpairs).comp fp_properTest).pair
        ((hpins.pair hpairs).comp (fp_compatTest l))).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun b => b.1 && b.2)).congr fun si => by
      simp
  have hclosed := (((hvert.pair hsheet).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication basisL)).pair hising).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication basisL)
  obtain ⟨rt, hrt, hfpr⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    F.planarHomBasis basisL e.toRatAlgHom.toLinearMap e.injective
  refine ((FP.ite htest hclosed (fp_const _ _ 0)).comp hfpr).congr fun si => ?_
  by_cases ht : properTest si.input.graph.edges (shorePairs si.shore) = true ∧
      compatTest l si.input.pinPairs (shorePairs si.shore) = true
  · simp only [Function.comp_apply]
    rw [ite_eq_left ht]
    have hs := (properTest_iff si.input si.shore).mp ht.1
    have hcompat := (compatTest_iff si).mp ht.2
    have hc := sorted_shorePinnedValue_closedForm F A I k hk G inj pos hco pL hpL pR hpR bL bR hbL
        hbR
      L e e₀ scalar coupling gaugeL gaugeR phaseL phaseR RL RR he he₀ hscalar hcoupling hgaugeL
          hgaugeR
      hphaseL hphaseR hRL hRR si hs hcompat
    exact (congrArg rt hc).symm.trans (hrt _)
  · simp only [Function.comp_apply]
    rw [ite_eq_right ht, map_zero]
    by_cases hp : properTest si.input.graph.edges (shorePairs si.shore) = true
    · have hcompat : ¬ ∀ p ∈ si.input.pins, isLeftColour p.2 = si.shore p.1 := fun h =>
        ht ⟨hp, (compatTest_iff si).mpr h⟩
      obtain ⟨p, hp', hne⟩ : ∃ p ∈ si.input.pins, isLeftColour p.2 ≠ si.shore p.1 := by
        by_contra h
        apply hcompat
        intro p hp
        by_contra hne
        exact h ⟨p, hp, hne⟩
      exact (shorePinnedValue_eq_zero_of_pin A si hp' hne).symm
    · obtain ⟨e', he'⟩ : ∃ e', si.shore ((codeGraph si.input.graph si.input.valid).src e') =
          si.shore ((codeGraph si.input.graph si.input.valid).dst e') := by
        by_contra hne
        apply hp
        exact (properTest_iff si.input si.shore).mpr fun e' heq => hne ⟨e', heq⟩
      exact (shorePinnedValue_eq_zero_of_edge A si he').symm

end Assembly


/-! ### The statement for sorted blocks -/

/-- **`SortedBlockPinnedEvaluation` from pinned Ising sums on one face with
shores.** -/
theorem sortedBlockPinnedEvaluation_of_ising (ising : PinnedIsingOneFaceShores) :
    SortedBlockPinnedEvaluation := by
  intro l r F A hl hr zeroFree
  classical
  let P0 := SymPlGH.TwoSorted.unmarkedPresentation F A
  let Asym := P0.symmetricBlockPresentation
  obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation Asym
  let C := primePurifiedCrossPresentation P0 pure
  have same : C.symmetricBlockPresentation = primePurifiedExactPresentation Asym pure :=
    primePurifiedCross_symmetricBlock_eq P0 pure hpure
  let queries := primePurificationPublicQueries Asym pure hpure
  have forward : PublicFiniteQuery Asym C.symmetricBlockPresentation := by
    rw [same]
    exact queries.1
  have reverse : PublicFiniteQuery C.symmetricBlockPresentation Asym := by
    rw [same]
    exact queries.2
  have live : ∀ a b, Asym.interaction.table (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0 := by
    intro a b
    change SymPlGH.TwoSorted.symmetricBlock A (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0
    rw [SymPlGH.TwoSorted.symmetricBlock_left_right]
    exact zeroFree a b
  obtain ⟨J, hJ, γ, coords⟩ := exists_purifiedCoordinates_of_ne Asym pure hpure
  have hcoord : ∀ a b, IsPurified (finiteRationalPrimeCharacter J)
      (F.complexEmbedding (C.block a b)) ∧
      transport (finiteRationalPrimeCharacter J) γ (F.complexEmbedding (C.block a b)) =
        F.complexEmbedding (A a b) := by
    intro a b
    have h := coords _ _ (live a b)
    refine ⟨h.1, h.2.trans ?_⟩
    change F.complexEmbedding (SymPlGH.TwoSorted.symmetricBlock A (Fin.castAdd r a)
      (Fin.natAdd l b)) = _
    rw [SymPlGH.TwoSorted.symmetricBlock_left_right]
  have zf : (EdgeProblem.sorted F C.block).ZeroFree := fun a b =>
    (map_ne_zero _).mpr ((primePurifiedExact_zero_iff Asym pure hpure _ _).not.mp (live a b))
  have sp : (EdgeProblem.sorted F C.block).Specialized := by
    intro a b
    obtain ⟨ζ, hζ, u, hu⟩ := (hcoord a b).1
    exact ⟨ζ, ((finiteRationalPrimeCharacter J u : ℚˣ) : ℚ), hζ,
      finiteRationalPrimeCharacter_pos J u, hu⟩
  refine ⟨C.block, zf, sp,
    Transfers.of_queries (S := .sorted F A) (T := .sorted F C.block) forward reverse,
    fun pass k hk G sheet => ?_⟩
  let I : SortedLift.Input l r := ⟨F, C.block, hl, hr, zf, sp, pass.2⟩
  have inj := finiteRationalPrimeCharacter_injective J
  have pos := finiteRationalPrimeCharacter_pos J
  obtain ⟨L, e, e₀, scalar, coupling, gaugeL, gaugeR, phaseL, phaseR, RL, RR, he, he₀, hscalar,
    hcoupling, hgaugeL, hgaugeR, hphaseL, hphaseR, hRL, hRR, ⟨τL, hτL, aL, βL, hRLexp⟩,
    ⟨τR, hτR, aR, βR, hRRexp⟩, -, -⟩ :=
      sorted_formulaField (γ := γ) I k hk G inj pos F F A hcoord
  obtain ⟨NL, bL, hNL, hperL, hbL⟩ := exists_periodicCharacter G
  obtain ⟨NR, bR, hNR, hperR, hbR⟩ := exists_periodicCharacter_right G
  have hperL' : ∀ d, bL d = bL (d % (NL * NR)) := fun d => by
    rw [hperL d, hperL (d % (NL * NR)), Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  have hperR' : ∀ d, bR d = bR (d % (NL * NR)) := fun d => by
    rw [hperR d, hperR (d % (NL * NR)), Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  have hpL : ∀ x, ∃ y : {i // G.leftWord i = fun _ => false},
      G.leftCore y.1 = G.leftCore (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) :=
        fun x => by
    obtain ⟨y, hy, hw⟩ := G.left_onto (G.leftCore
        (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x))
      fun _ => false
    exact ⟨⟨y, hw⟩, hy⟩
  have hpR : ∀ y, ∃ z : {j // G.rightWord j = fun _ => false},
      G.rightCore z.1 = G.rightCore (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) :=
        fun y => by
    obtain ⟨z, hz, hw⟩ := G.right_onto (G.rightCore
        (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y))
      fun _ => false
    exact ⟨⟨z, hw⟩, hz⟩
  choose pL hpL using hpL
  choose pR hpR using hpR
  exact shorePinnedEvaluation_sorted F A I k hk G inj pos hcoord pL hpL pR hpR bL bR (NL * NR)
    (Nat.mul_pos hNL hNR) hperL' hperR' hbL hbR L e e₀ scalar coupling gaugeL gaugeR phaseL phaseR
        RL RR
    he he₀ hscalar hcoupling hgaugeL hgaugeR hphaseL hphaseR hRL hRR aL βL aR βR hRLexp hRRexp sheet
        ising

end SymPlGH.Paper.Witnesses
