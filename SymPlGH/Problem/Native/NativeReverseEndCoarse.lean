module

public import SymPlGH.Problem.Native.NativeReverseEndCable
public import SymPlGH.Problem.Marked.MarkedChargedHostTrace
public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers
public import SymPlGH.Core.Finite.FiniteAnchoredRangeTransport

/-!
# Finite raw type of the original reverse endomorphism host

The physical projected cable and its genuine mate give the
transported diagonal. Trace out only the neutral site, keeping
both old marked currents. Serial powers of that return supply
the two-anchor preservation law and the neutral coarse exchange.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)

local notation "site" => (fun _ : Fin 1 => side)
local notation "p[" x "]" => (fun _ : Fin 1 => x)
local notation "two" => Fin.append site site
local notation "charged" => Fin.append p[-d] p[d]
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "U" => H * T.coarseChart
local notation "V" => Matrix.map U (starRingEnd ℂ)
local notation "D" => T.neutralCoarseChart
local notation "K" => orderedProductChart V U
local notation "Δ" => coordinateCopy (C := C)

variable (wire : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) p[0] p[0])
  (G : MarkedRectangularOperator R (Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side))
    (Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side))
    (Fin.append p[0] p[d]) (Fin.append p[d] p[0]))
  (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conj (P.rightFields.get m x))

omit [Nonempty I] [DecidableEq I] in
private theorem coarse_width_live : (T.coarseWidth : P.field.K) ≠ 0 := by
  apply (map_ne_zero embed).mp
  rw [map_natCast]
  exact Nat.cast_ne_zero.mpr T.coarsePositive.ne'

omit [Nonempty I] [DecidableEq I] in
private theorem reverse_cable_scale_live {w s : P.field.K} (hw : w ≠ 0) (hs : s ≠ 0) :
    T.reverseEndCableScale conj w s ≠ 0 := by
  have hv := (map_ne_zero conj).mpr T.coarseLive
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hv hs) (mul_ne_zero hs T.coarseLive))
    (mul_ne_zero hw (mul_ne_zero hv T.coarseLive))

omit [Nonempty I] [DecidableEq I] in
private theorem reverse_diagonal_scale_live : T.reverseDiagonalScale conj ≠ 0 := by
  have hs := mul_ne_zero ((map_ne_zero conj).mpr T.coarseLive) T.coarseLive
  exact div_ne_zero (mul_ne_zero hs ((map_ne_zero conj).mpr hs)) T.coarse_width_live

omit [Nonempty I] [DecidableEq I] in
private theorem reverse_coarse_scale_live {w s : P.field.K} (hw : w ≠ 0) (hs : s ≠ 0) :
    T.reverseCoarsePassageScale conj w s ≠ 0 := by
  have ht := mul_ne_zero ((map_ne_zero conj).mpr T.coarseLive) T.coarseLive
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero ((map_ne_zero conj).mpr ht) hw)
      (mul_ne_zero (T.reverse_cable_scale_live conj hw hs) (mul_ne_zero hw ht))) T.coarse_width_live

include compatible edge left right in
/-- The coarse diagonal is invariant under the original reverse
cable. The finite raw type belongs to its charged two-site return,
so neither original host current is erased by the probe trace. -/
theorem reverseEndPassage_keeps_of_frt
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (L : Matrix (C × I) (I × C) ℂ) (laws : CheckerboardBlockProjections L)
    (w s : P.field.K) (wLive : w ≠ 0) (sLive : s ≠ 0)
    (readWire : wire.table.map embed = embed w • (H * Hᴴ))
    (readG : G.table.map embed = embed s •
      (orderedProductChart U H * L * (orderedProductChart H U)ᴴ))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour two two)).Finite) :
    ∀ z y (v : C → ℂ), ∃ t : C → ℂ,
      passageBlock (reverseEndPassage L) z y *ᵥ (Δ *ᵥ v) = Δ *ᵥ t := by
  let A := T.coarseProj
  let B := A.conjugate mirror
  let e := conj T.coarseScale * T.coarseScale
  let Q := T.placedReverseDiagonal mirror
  let q := T.reverseDiagonalScale conj
  let cable := T.placedReverseEndCable wire G mirror
  let sCable := T.reverseEndCableScale conj w s
  let M := Δ * (Δ)ᴴ
  let E := reverseEndPassage L
  let H₀ := (1 : Matrix I I ℂ)
  let Z := E * (H₀ ⊗ₖ M) * Eᴴ
  let kIso := orderedProductChart_isometry V U T.dualCoarseChart_isometry T.physicalCoarseChart_isometry
  let hIso := physicalPinChart_isometry (singleHostNumbering colour)
  have er (i j) := (congrArg embed (edge i j)).trans (compatible _)
  have lr (m i) := (congrArg embed (left m i)).trans (compatible _)
  have rr (m i) := (congrArg embed (right m i)).trans (compatible _)
  have plain : (B.parallel A).table.map embed = embed e • (K * (K)ᴴ) :=
    table_map_parallel_projection B A embed V U (conj T.coarseScale) T.coarseScale
      (T.conjugateCoarseProjector_table mirror conj compatible edge left right) T.coarseRead
  have readQ : Q.table.map embed = embed q • (K * M * (K)ᴴ) :=
    T.placedReverseDiagonal_table mirror conj compatible edge left right complete
  have readCable : cable.table.map embed = embed sCable •
      (orderedProductChart K H * E * (orderedProductChart H K)ᴴ) :=
    T.placedReverseEndCable_table wire G mirror conj compatible edge left right L w s readWire readG
  have readBack : (cable.adjoint mirror).table.map embed = embed (conj sCable) •
      (orderedProductChart H K * Eᴴ * (orderedProductChart K H)ᴴ) := by
    rw [cable.table_map_adjoint mirror embed er lr rr, readCable, Matrix.conjTranspose_smul, ← compatible]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have pad := table_map_parallel_supported wire Q embed H H K K H₀ M w q
    (by simpa only [H₀, Matrix.mul_one] using readWire) readQ
  let g := (sCable * ((w*q) * conj sCable))
  let W := ((cable.adjoint mirror).series (wire.parallel Q)).series cable
  have initial := table_map_series_supported (cable.adjoint mirror) (wire.parallel Q) embed
    (orderedProductChart K H) (orderedProductChart H K) (orderedProductChart H K)
    Eᴴ (H₀ ⊗ₖ M) (conj sCable) (w*q) (orderedProductChart_isometry H K hIso kIso) readBack pad
  have wRead : W.table.map embed = embed g • (orderedProductChart K H * Z * (orderedProductChart K H)ᴴ) := by
    simpa only [W, g, Z, Matrix.mul_assoc] using
      table_map_series_supported ((cable.adjoint mirror).series (wire.parallel Q)) cable embed
        (orderedProductChart K H) (orderedProductChart H K) (orderedProductChart K H)
        ((H₀ ⊗ₖ M) * Eᴴ) E ((w*q) * conj sCable) sCable
        (orderedProductChart_isometry H K hIso kIso) initial readCable
  have real (x : Fin 1 → Fin l ⊕ Fin r) (i : I) : star (H x i) = H x i := by
    by_cases same : x = singleHostNumbering colour i <;> simp [physicalPinChart, same]
  obtain ⟨F, fRead⟩ := exists_markedChargedHostTrace (B.parallel A) wire W mirror embed
    conj compatible er lr rr K H kIso hIso real Z e w g plain readWire wRead
  let f := conj (e*w) * ((g*w)*(e*w))
  have eLive : e ≠ 0 := mul_ne_zero ((map_ne_zero conj).mpr T.coarseLive) T.coarseLive
  have sCableLive := T.reverse_cable_scale_live conj wLive sLive
  have gLive : g ≠ 0 := mul_ne_zero sCableLive
    (mul_ne_zero (mul_ne_zero wLive (T.reverse_diagonal_scale_live conj)) ((map_ne_zero conj).mpr sCableLive))
  have fLive : f ≠ 0 := mul_ne_zero ((map_ne_zero conj).mpr (mul_ne_zero eLive wLive))
    (mul_ne_zero (mul_ne_zero gLive wLive) (mul_ne_zero eLive wLive))
  have mass_live : embed (Fintype.card I : P.field.K) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have normalized : traceSecondFactor Z = embed (Fintype.card I : P.field.K) • anchoredProjectionMarginal E M := by
    rw [map_natCast, anchoredProjectionMarginal, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  rw [normalized, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← map_mul] at fRead
  have powers := F.finite_serialPowerRays_of_supportedRead embed K kIso (anchoredProjectionMarginal E M)
    (embed (f * (Fintype.card I : P.field.K)))
    (by rw [map_mul]; exact mul_ne_zero ((map_ne_zero embed).mpr fLive) mass_live) fRead finite
  let anchor := Δ *ᵥ (fun _ : C => (1 : ℂ))
  let _ : Nonempty C := ‹Nonempty I›.map (T.parent ∘ T.fine)
  have anchorLive : anchor ≠ 0 := by
    intro vanished
    let c := Classical.choice (inferInstance : Nonempty C)
    have atc := congrFun vanished (c,c)
    rw [show anchor = Δ *ᵥ (fun _ : C => (1 : ℂ)) from rfl, coordinateCopy_mulVec_diagonal] at atc
    simp [ChannelProjection.entries] at atc
  have neutralLive : (fun _ : I => (1 : ℂ)) ≠ 0 :=
    fun zero => one_ne_zero (congrFun zero (Classical.choice ‹Nonempty I›))
  have anchorFixed : M *ᵥ anchor = anchor := by
    change (Δ * (Δ)ᴴ) *ᵥ (Δ *ᵥ (fun _ : C => 1)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc Δ, coordinateCopy_isometry, Matrix.mul_one]
  have adj : M.IsHermitian := by
    simp only [M, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have idem : IsIdempotentElem M := by
    change (Δ * (Δ)ᴴ) * (Δ * (Δ)ᴴ) = Δ * (Δ)ᴴ
    rw [Matrix.mul_assoc Δ, ← Matrix.mul_assoc (Δ)ᴴ, coordinateCopy_isometry, Matrix.one_mul]
  have matrixLaws := reverseEndPassage_blocks laws
  have support := anchoredProjection_commute_of_two_units E M matrixLaws.unitary.1 adj idem anchor
    (fun _ : I => 1) anchorLive neutralLive anchorFixed
    (probePassage_flip_point E anchor (reverseEndPassage_identity_flip L laws))
    (probePassage_flip_uniformUnit E matrixLaws.rowSum) powers
  intro z y v
  refine ⟨passageBlock (reverseEndCoarsePassage L) z y *ᵥ v, ?_⟩
  rw [Matrix.mulVec_mulVec, restrictProbePassage_block_slide_of_projection E Δ
    coordinateCopy_isometry support, ← Matrix.mulVec_mulVec]
  rfl

include compatible edge left right in
/-- The exact neutral coarse passage from the original placed
powered crossing, with both COPY structures and its field scale. -/
theorem exists_reverseEndCoarseExchange
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (L : Matrix (C × I) (I × C) ℂ) (laws : CheckerboardBlockProjections L)
    (w s : P.field.K) (wLive : w ≠ 0) (sLive : s ≠ 0)
    (readWire : wire.table.map embed = embed w • (H * Hᴴ))
    (readG : G.table.map embed = embed s •
      (orderedProductChart U H * L * (orderedProductChart H U)ᴴ))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour two two)).Finite) :
    ∃ X : NativeProbeExchange R embed site site H D,
      X.exchange = reverseEndCoarsePassage L ∧
      X.placement.table = (T.placedReverseCoarsePassage wire G mirror).table ∧
      X.scale = T.reverseCoarsePassageScale conj w s ∧
      (∀ z y (co ci h : C), passageBlock L z y co ci * carryCoarseDelta ci h =
        ∑ k, passageBlock L k y co ci * passageBlock X.exchange z k co h) ∧
      (∀ y (c : C), L *ᵥ Pi.single (y,c) 1 = Pi.single (c,y) 1 →
        X.exchange *ᵥ Pi.single (y,c) 1 = Pi.single (c,y) 1) ∧
      (∀ z y (c d : C), (∑ a : I, ∑ h : C,
        passageBlock X.exchange a y c h * passageBlock X.exchange z a d h) =
        if z = y then carryCoarseDelta c d else 0) := by
  have keeps := T.reverseEndPassage_keeps_of_frt wire G mirror conj compatible edge left right
    complete L laws w s wLive sLive readWire readG finite
  have blocks := (reverseEndPassage_blocks laws).restrictProbe Δ coordinateCopy_isometry keeps
  let X : NativeProbeExchange R embed site site H D := {
    exchange := reverseEndCoarsePassage L
    iso := blocks.unitary.1
    coiso := blocks.unitary.2
    copyLeft := (matrixPassNatural_copyProduct_iff _).mpr blocks.rowProduct
    copyRight := reverseEndCoarsePassage_copyRight L laws keeps
    units := reverseEndCoarsePassage_units L laws keeps
    placement := (T.placedReverseCoarsePassage wire G mirror).castWordsAndCurrents rfl rfl
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    scale := T.reverseCoarsePassageScale conj w s
    scaleLive := T.reverse_coarse_scale_live conj wLive sLive
    read := by
      rw [table_castWordsAndCurrents]
      exact T.placedReverseCoarsePassage_table wire G mirror conj compatible edge left right
        complete L w s readWire readG
    }
  exact ⟨X,rfl,table_castWordsAndCurrents _ _ _ _ _,rfl,
    reverseEndCoarsePassage_rightAction L laws keeps, reverseEndCoarsePassage_at_matched L laws keeps,
    reverseEndCoarsePassage_cup L laws keeps⟩

end SymPlGH.TwoSorted.NativeCarryChart
