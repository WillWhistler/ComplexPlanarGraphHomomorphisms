module

public import SymPlGH.Paper.RealHadamard.PrefixSumsTransferPairingCode
public import SymPlGH.Paper.RealHadamard.PrefixSumsIndexOrders
public import SymPlGH.Paper.Witnesses.PairingTransport

/-!
# The direct pairing of the native witnesses of a two-sorted input

Lemma 49.4, with Lemma 48.1 and Theorem 48.2. Given a polynomial-time program `pv` for the
prefix sums of the recoded colourings in the field (`prefixValue`, in the orders `orderW` and
`orderC`), the integer prefix sums `D₀ D^|E|` times the coordinate `j` are computed in polynomial
time (`sortedImbalanceProgram`): the scale `D^|E|` is the product over the left vertices of `D` to their
degrees. They are additive above the leaves, which are the recoded words, so the prefix lemma gives
a direct pairing of the leaf witnesses. Decoding and encoding the recoded words carries it to the
native witnesses, the colour lists of the colourings with their ranks
(`sortedWitnesses_directPairing`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.GHStatement.CountingEvaluation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

abbrev PrefixSumsTransferPairing.Nb := natBitEncoding
open PrefixSumsTransferPairing
abbrev PrefixSumsTransferPairing.Ub := unaryNatBitEncoding
abbrev Zb := intBitEncoding
abbrev PrefixSumsTransferPairing.Pb {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b

/-- The empty two-sorted input. -/
def emptySortedInput : PlaneInput := by
  let g : SymPlGH.TwoSorted.GraphCode := ⟨0, 0, []⟩
  have valid : g.Valid := fun e => Fin.elim0 e
  letI : IsEmpty (Fin g.edges.length) := by dsimp [g]; infer_instance
  exact ⟨g, valid, fromPlanarHomGraph_isPlane
    (PlanarHom.MultiGraph.planar_of_isEmpty_edges (toPlanarHomGraph (g.toGraph valid)))⟩

instance emptySortedInput.inhabited : Inhabited PlaneInput := ⟨emptySortedInput⟩

/-- The degrees of the left vertices add up to the number of edges. -/
theorem sum_leftDegree_eq (g : SymPlGH.TwoSorted.GraphCode) (valid : g.Valid) :
    (∑ v : Fin g.leftVertices, g.leftDegree v) = g.edges.length := by
  classical
  let endpoint (e : Fin g.edges.length) : Fin g.leftVertices := ⟨(g.edges.get e).1, (valid e).1⟩
  simpa [SymPlGH.TwoSorted.GraphCode.leftDegree, endpoint, Fin.ext_iff] using
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ endpoint

variable {F : ExactFieldPresentation} {l r e q : ℕ}

/-! ### The integer imbalance -/

/-- The scale `D₀ D^|E|` of an input, in the field: `D^|E|` is the product over the left vertices
of `D` to their degrees. -/
def sortedScaleProgram (A : Fin l → Fin r → F.K) :
    Program PlaneInput F.K publicInputBits (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation) :=
  (SymPlGH.Bridge.bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
    ((constant publicInputBits (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation)
        ((sortedUnitScale F : ℕ) : F.K)).fanout
      (leftDegreeProductProgram F (fun d => ((sortedTableScale A : ℕ) : F.K) ^ d)
        (PlanarHom.FixedPowerMachines.fp_power F.planarHomBasis _)))

theorem sortedScaleProgram_run (A : Fin l → Fin r → F.K) (g : PlaneInput) :
    (sortedScaleProgram A).run g =
      ((sortedUnitScale F : ℕ) : F.K) * ((sortedTableScale A : ℕ) : F.K) ^ g.val.edges.length := by
  show ((sortedUnitScale F : ℕ) : F.K) *
      (leftDegreeProductProgram F (fun d => ((sortedTableScale A : ℕ) : F.K) ^ d)
        (PlanarHom.FixedPowerMachines.fp_power F.planarHomBasis _)).run g = _
  rw [leftDegreeProductProgram_run, leftDegreeProduct, Finset.prod_pow_eq_pow_sum,
    sum_leftDegree_eq g.val (Classical.choose g.property)]

/-- The numerator of the coordinate `j` of a field value. -/
def coordinateNumProgram (j : Fin F.dimension) :
    Program F.K ℤ (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation) Zb :=
  ((projectFirst Zb Nb).comp rationalPartsProgram).comp
    ((F.toValueCodecPresentation.coordinateReadProgram j).comp
      (SymPlGH.Bridge.presentation_value_encoding_adapters F.toValueCodecPresentation).toCoordinatesProgram)

theorem coordinateNumProgram_run (j : Fin F.dimension) (x : F.K) :
    (coordinateNumProgram j).run x = (F.coordinates x j).num := rfl

/-- **The imbalance program**: the numerator of the coordinate `j` of `D₀ D^|E|` times the value of
`pv`. -/
def sortedImbalanceProgram (A : Fin l → Fin r → F.K) (j : Fin F.dimension)
    (pv : Program (PlaneInput × List Bool) F.K (Pb publicInputBits Witnesses.pathBits)
      (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation)) :
    Program (PlaneInput × List Bool) ℤ (Pb publicInputBits Witnesses.pathBits) Zb :=
  (coordinateNumProgram j).comp ((SymPlGH.Bridge.bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
    (((sortedScaleProgram A).comp (projectFirst publicInputBits Witnesses.pathBits)).fanout pv))

theorem sortedImbalanceProgram_run (A : Fin l → Fin r → F.K) (j : Fin F.dimension)
    (pv : Program (PlaneInput × List Bool) F.K (Pb publicInputBits Witnesses.pathBits)
      (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation)) (g : PlaneInput) (u : List Bool) :
    (sortedImbalanceProgram A j pv).run (g, u) =
      (F.coordinates (((sortedUnitScale F : ℕ) : F.K) *
        ((sortedTableScale A : ℕ) : F.K) ^ g.val.edges.length * pv.run (g, u)) j).num := by
  show (F.coordinates ((sortedScaleProgram A).run g * pv.run (g, u)) j).num = _
  rw [sortedScaleProgram_run]

/-! ### The depth -/

/-- The depth of the reading tree in unary: one marker per bit of a recoded word. -/
def sortedDepthProgram (e q l r : ℕ) : Program PlaneInput (List Unit) publicInputBits Witnesses.levelBits :=
  (flattenFramedList unitBitEncoding).comp
    ((mapFramedList (constant Ub Witnesses.levelBits (List.replicate (e + (q + 1) + (l + r + 1)) ()))).comp
      ((appendFramedList Ub).comp OneClassIsingGrid.unaryDegreeRowsProgram))

theorem sortedDepthProgram_length (g : PlaneInput) :
    ((sortedDepthProgram e q l r).run g).length = codeLength e q l r g := by
  simp only [sortedDepthProgram, Program.comp_run, mapFramedList_run, appendFramedList_run,
    flattenFramedList_run, OneClassIsingGrid.unaryDegreeRowsProgram_run, constant_run,
    List.length_flatten, List.map_map, Function.comp_def, List.length_replicate, List.map_const',
    List.sum_replicate, List.length_append, List.length_ofFn, smul_eq_mul, codeLength]
  ring

/-! ### The pairing -/

section Pairing

variable (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) (A : Fin l → Fin r → F.K)
  (j : Fin F.dimension)
  (pv : Program (PlaneInput × List Bool) F.K (Pb publicInputBits Witnesses.pathBits)
    (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation))

variable {SL SR A j pv}

theorem readAt_sortedImbalanceProgram
    (hpv : ∀ g u, u.length ≤ codeLength e q l r g →
      pv.run (g, u) = prefixValue g SL SR A (orderW g) (orderC g) u)
    (g : PlaneInput) (u : List Bool) (hu : u.length ≤ codeLength e q l r g) :
    Witnesses.readAt (sortedImbalanceProgram A j pv) g u = prefixInt g SL SR A j (orderW g) (orderC g) u := by
  have key : F.coordinates (((sortedUnitScale F : ℕ) : F.K) *
      ((sortedTableScale A : ℕ) : F.K) ^ g.val.edges.length * prefixValue g SL SR A (orderW g) (orderC g) u) j =
      ((prefixInt g SL SR A j (orderW g) (orderC g) u : ℤ) : ℚ) := by
    rw [cast_prefixInt, ← Nat.cast_pow, ← Nat.cast_mul, ← nsmul_eq_mul, map_nsmul, Pi.smul_apply,
      nsmul_eq_mul]
    push_cast
    ring
  simp only [Witnesses.readAt]
  rw [sortedImbalanceProgram_run, hpv g u hu, key, Rat.num_intCast]

theorem sortedImbalance_additive
    (hpv : ∀ g u, u.length ≤ codeLength e q l r g →
      pv.run (g, u) = prefixValue g SL SR A (orderW g) (orderC g) u) (g : PlaneInput) :
    Witnesses.Additive (Witnesses.readAt (sortedImbalanceProgram A j pv) g)
      ((sortedDepthProgram e q l r).run g).length := by
  rw [sortedDepthProgram_length]
  intro u hu
  have hW : (orderW g).length = g.val.leftVertices + g.val.rightVertices := by
    rw [(orderW_perm g).length_eq, List.length_range]
  have hC : (orderC g).length = g.val.leftVertices + g.val.rightVertices := by
    rw [(orderC_perm g).length_eq, List.length_range]
  rw [readAt_sortedImbalanceProgram hpv g u hu.le, readAt_sortedImbalanceProgram hpv g _ (by simp; omega),
    readAt_sortedImbalanceProgram hpv g _ (by simp; omega)]
  exact prefixInt_additive hW hC u hu

theorem mem_prefixWitnesses_sortedImbalance
    (hpv : ∀ g u, u.length ≤ codeLength e q l r g →
      pv.run (g, u) = prefixValue g SL SR A (orderW g) (orderC g) u)
    (pos : Bool) (g : PlaneInput) (w : List Bool × ℕ) :
    w ∈ Witnesses.prefixWitnesses (sortedImbalanceProgram A j pv) (sortedDepthProgram e q l r) pos g ↔
      ∃ (σL : Fin g.val.leftVertices → Fin l) (σR : Fin g.val.rightVertices → Fin r),
        w = (sortedCode SL SR (orderW g) (orderC g) σL σR, w.2) ∧
        (if pos then 0 < sortedWeightInt A j g σL σR else sortedWeightInt A j g σL σR < 0) ∧
        w.2 < (sortedWeightInt A j g σL σR).natAbs := by
  have hW := orderW_perm g
  have hC := orderC_perm g
  have hlW : (orderW g).length = g.val.leftVertices + g.val.rightVertices := by
    rw [hW.length_eq, List.length_range]
  have hlC : (orderC g).length = g.val.leftVertices + g.val.rightVertices := by
    rw [hC.length_eq, List.length_range]
  rw [Witnesses.prefixWitnesses, Witnesses.mem_leafWitnesses, sortedDepthProgram_length]
  constructor
  · rintro ⟨⟨hl, hr⟩, hs⟩
    rw [readAt_sortedImbalanceProgram hpv g _ hl.le] at hr hs
    by_cases hex : ∃ (σL : Fin g.val.leftVertices → Fin l) (σR : Fin g.val.rightVertices → Fin r),
        w.1 = sortedCode SL SR (orderW g) (orderC g) σL σR
    · obtain ⟨σL, σR, hσ⟩ := hex
      rw [hσ, prefixInt_sortedCode hW hC] at hr hs
      exact ⟨σL, σR, by rw [← hσ], hs, hr⟩
    · simp only [not_exists] at hex
      rw [prefixInt_leaf_eq_zero hlW hlC _ hl hex] at hr
      simp at hr
  · rintro ⟨σL, σR, hw, hs, hr⟩
    have hl : w.1.length = codeLength e q l r g := by
      rw [hw]; exact length_sortedCode SL SR hlW hlC σL σR
    refine ⟨⟨hl, ?_⟩, ?_⟩
    · rw [readAt_sortedImbalanceProgram hpv g _ hl.le, hw, prefixInt_sortedCode hW hC]; exact hr
    · rw [readAt_sortedImbalanceProgram hpv g _ hl.le, hw, prefixInt_sortedCode hW hC]; exact hs

theorem sorted_signed_bijection
    (hpv : ∀ g u, u.length ≤ codeLength e q l r g →
      pv.run (g, u) = prefixValue g SL SR A (orderW g) (orderC g) u) :
    Witnesses.SignedBijection
      (Witnesses.prefixWitnesses (sortedImbalanceProgram A j pv) (sortedDepthProgram e q l r) true)
      (Witnesses.prefixWitnesses (sortedImbalanceProgram A j pv) (sortedDepthProgram e q l r) false)
      (sortedWitnesses A j true) (sortedWitnesses A j false)
      (sortedDecodeProgram SL SR orderWProgram orderCProgram).run
      (sortedEncodeProgram SL SR orderWProgram orderCProgram).run := by
  have henc : ∀ (g : PlaneInput) (σL : Fin g.val.leftVertices → Fin l)
      (σR : Fin g.val.rightVertices → Fin r) (k : ℕ),
      (sortedEncodeProgram SL SR orderWProgram orderCProgram).run
          (g, ((Witnesses.colourList σL, Witnesses.colourList σR), k)) =
        (sortedCode SL SR (orderW g) (orderC g) σL σR, k) := by
    intro g σL σR k
    rw [sortedEncodeProgram_run, orderWProgram_run, orderCProgram_run,
      encodeLists_flatRecords SL SR (fun v hv => List.mem_range.mp ((orderW_perm g).subset hv))
        (fun v hv => List.mem_range.mp ((orderC_perm g).subset hv))]
  have hdec : ∀ (g : PlaneInput) (σL : Fin g.val.leftVertices → Fin l)
      (σR : Fin g.val.rightVertices → Fin r) (k : ℕ),
      (sortedDecodeProgram SL SR orderWProgram orderCProgram).run
          (g, (sortedCode SL SR (orderW g) (orderC g) σL σR, k)) =
        ((Witnesses.colourList σL, Witnesses.colourList σR), k) := by
    intro g σL σR k
    rw [sortedDecodeProgram_run, orderWProgram_run, orderCProgram_run,
      decodeLists_sortedCode SL SR (orderW_perm g) (orderC_perm g)]
  have back : ∀ pos g (w : (List ℕ × List ℕ) × ℕ), w ∈ sortedWitnesses A j pos g →
      (sortedEncodeProgram SL SR orderWProgram orderCProgram).run (g, w) ∈
        Witnesses.prefixWitnesses (sortedImbalanceProgram A j pv) (sortedDepthProgram e q l r) pos g := by
    intro pos g w hw
    obtain ⟨σL, σR, hσ, hs, hk⟩ := (mem_sortedWitnesses A j pos g w).mp hw
    rw [mem_prefixWitnesses_sortedImbalance hpv]
    refine ⟨σL, σR, ?_, hs, ?_⟩
    · rw [hσ, henc]
    · rw [hσ, henc]; exact hk
  have mapAny : ∀ pos g (w : List Bool × ℕ),
      w ∈ Witnesses.prefixWitnesses (sortedImbalanceProgram A j pv) (sortedDepthProgram e q l r) pos g →
      (sortedDecodeProgram SL SR orderWProgram orderCProgram).run (g, w) ∈ sortedWitnesses A j pos g := by
    intro pos g w hw
    obtain ⟨σL, σR, hσ, hs, hk⟩ := (mem_prefixWitnesses_sortedImbalance hpv pos g w).mp hw
    rw [hσ, hdec, mem_sortedWitnesses]
    exact ⟨σL, σR, rfl, hs, hk⟩
  refine ⟨mapAny true, mapAny false, back true, back false, ?_, ?_⟩
  · intro g w hw
    obtain ⟨pos, hp⟩ : ∃ pos, w ∈ Witnesses.prefixWitnesses (sortedImbalanceProgram A j pv)
        (sortedDepthProgram e q l r) pos g := by
      rcases Finset.mem_union.mp hw with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨σL, σR, hσ, -, -⟩ := (mem_prefixWitnesses_sortedImbalance hpv pos g w).mp hp
    rw [hσ, hdec, henc]
  · intro g w hw
    obtain ⟨pos, hp⟩ : ∃ pos, w ∈ sortedWitnesses A j pos g := by
      rcases Finset.mem_union.mp hw with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨σL, σR, hσ, -, -⟩ := (mem_sortedWitnesses A j pos g w).mp hp
    rw [hσ, henc, hdec]

variable (SL SR A j pv)

/-- **The direct pairing of the native witnesses** of the coordinate `j`, from a polynomial-time
program for the prefix sums of the recoded colourings. -/
def sortedDirectPairing
    (hpv : ∀ g u, u.length ≤ codeLength e q l r g →
      pv.run (g, u) = prefixValue g SL SR A (orderW g) (orderC g) u) :
    Witnesses.DirectPairing publicInputBits sortedWitnessBits (sortedWitnesses A j true)
      (sortedWitnesses A j false) :=
  (Witnesses.prefixDirectPairing (sortedImbalanceProgram A j pv) (sortedDepthProgram e q l r)
      (sortedImbalance_additive hpv)).transport
    (sortedDecodeProgram SL SR orderWProgram orderCProgram).run
    (sortedEncodeProgram SL SR orderWProgram orderCProgram).run
    (sortedDecodeProgram SL SR orderWProgram orderCProgram).polytime
    (sortedEncodeProgram SL SR orderWProgram orderCProgram).polytime
    (sorted_signed_bijection hpv)

end Pairing

/-- **The native witnesses of a two-sorted input have a direct pairing** (Lemma 49.4, with Lemma 48.1
and Theorem 48.2): for the colourings of the original edge `A` of a sorted lift, read
through their recoded words in the orders `orderW` and `orderC`, a polynomial-time program `pv`
for the prefix sums at every node of depth at most the length of a recoded word gives a direct
pairing of the native witnesses of every coordinate `j`. -/
theorem sortedWitnesses_directPairing {l' r' : ℕ} {A : Fin l → Fin r → F.K}
    {D : TwinPhaseCompletionData F l' r' q q} (S : SortedLiftData F A D e) (j : Fin F.dimension)
    (pv : Program (PlaneInput × List Bool) F.K (prodBitEncoding publicInputBits Witnesses.pathBits)
      (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation))
    (hpv : ∀ g u, u.length ≤ e * (g.val.leftVertices + g.val.rightVertices) +
        (g.val.leftVertices + g.val.rightVertices) * (q + 1) +
          (g.val.leftVertices + g.val.rightVertices) * (l + r + 1) →
      pv.run (g, u) = prefixValue g S.left S.right A (orderW g) (orderC g) u) :
    Nonempty (Witnesses.DirectPairing publicInputBits sortedWitnessBits (sortedWitnesses A j true)
      (sortedWitnesses A j false)) :=
  ⟨sortedDirectPairing S.left S.right A j pv hpv⟩

end SymPlGH.Paper.RealHadamard
