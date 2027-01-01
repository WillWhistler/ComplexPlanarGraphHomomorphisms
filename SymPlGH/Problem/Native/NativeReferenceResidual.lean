module

public import SymPlGH.Core.CofacialCoefficientDiagonals
public import SymPlGH.Problem.Marked.MarkedCofacialCoefficientCut
public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers
public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid
public import SymPlGH.Core.MixedProbeProjectedPoint

/-!
# Compare independently placed exchanges at their original cuts

The residual uses the far-side genuine adjoint. The cofacial
coefficient Gram and its COPY sandwich are placed on the same
retained word. The literal anchor at each discarded coordinate
fixes the residual there, and finite type fixes its full diagonal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeProbeExchange

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {embed : P.field.K →+* ℂ}

/-- The placed unitary and its two original unit flips are enough
for the cofacial comparison, with a separate physical COPY test. -/
structure UnitaryPlacement (R : ResiduePalette P) (embed : P.field.K →+* ℂ)
    (u : Fin a → Bool) (v : Fin b → Bool)
    (J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ) (K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ) where
  exchange : Matrix (B × A) (A × B) ℂ
  iso : exchangeᴴ * exchange = 1
  coiso : exchange * exchangeᴴ = 1
  units : ProbeExchangeUnits exchange
  placement : MarkedRectangularOperator R (Fin.append u v) (Fin.append v u) 0 0
  scale : P.field.K
  scaleLive : scale ≠ 0
  read : placement.table.map embed = embed scale •
    (orderedProductChart K J * exchange * (orderedProductChart J K)ᴴ)

/-- Read an original COPY exchange as a placed unitary. -/
def unitaryPlacement (X : NativeProbeExchange R embed u v J K) : UnitaryPlacement R embed u v J K :=
  ⟨X.exchange,X.iso,X.coiso,X.units,X.placement,X.scale,X.scaleLive,X.read⟩

namespace UnitaryPlacement

private theorem flip_left (X : UnitaryPlacement R embed u v J K) (w : B → ℂ) :
    X.exchange *ᵥ (fun p => w p.2) = fun p => w p.1 := by
  have unit (j : A) : (∑ i, passageBlock X.exchange j i) = 1 := by
    ext y x
    simpa only [Matrix.sum_apply, passageBlock, Matrix.one_apply] using X.units.first y j x
  simpa only [one_mul, mul_one] using probePassage_flip_uniformUnit X.exchange unit w

private theorem flipRight (X : UnitaryPlacement R embed u v J K) (w : A → ℂ) :
    X.exchange *ᵥ (fun p => w p.1) = fun p => w p.2 := by
  have unit (j i : A) : passageBlock X.exchange j i *ᵥ (fun _ : B => (1 : ℂ)) =
      if j = i then (fun _ : B => (1 : ℂ)) else 0 := by
    funext y
    have entry := X.units.second y j i
    by_cases same : j = i <;> simpa [Matrix.mulVec, dotProduct, passageBlock, same] using entry
  simpa only [one_mul, mul_one] using
    probePassage_flip_point X.exchange (fun _ : B => (1 : ℂ)) unit w

private theorem residual_units (X Y : UnitaryPlacement R embed u v J K) :
    let M := Y.exchangeᴴ * X.exchange
    (∀ x y z, (∑ i : A, M (x,y) (i,z)) = if y = z then 1 else 0) ∧
    (∀ x y z, (∑ j : B, M (x,y) (z,j)) = if x = z then 1 else 0) := by
  intro M
  have first (w : B → ℂ) : M *ᵥ (fun p => w p.2) = fun p => w p.2 := by
    change (Y.exchangeᴴ * X.exchange) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, flip_left X, ← flip_left Y w, Matrix.mulVec_mulVec, Y.iso, Matrix.one_mulVec]
  have last (w : A → ℂ) : M *ᵥ (fun p => w p.1) = fun p => w p.1 := by
    change (Y.exchangeᴴ * X.exchange) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, flipRight X, ← flipRight Y w, Matrix.mulVec_mulVec, Y.iso, Matrix.one_mulVec]
  constructor
  · intro x y z
    have h := congrFun (first (Pi.single z 1)) (x,y)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite] using h
  · intro x y z
    have h := congrFun (last (Pi.single z 1)) (x,y)
    change (∑ p : A × B, M (x,y) p * (Pi.single z 1 : A → ℂ) p.1) = _ at h
    simp only [Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_eq_single z] at h
    · simpa only [ite_true] using h
    · intro i _ off
      simp [off]
    · simp

/-- Two actual exchanges with a common anchor on every discarded
coordinate have the same normalized matrix. Their raw tables agree
after paying the other exchange's exact field scalar. -/
theorem eq_of_cofacialPlacedAnchors [Nonempty A] [Nonempty B]
    (X Y : UnitaryPlacement R embed u v J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (word : u ∘ Fin.rev = u) (selfDual : reverseDualProbeChart J = J)
    (copy : MarkedRectangularOperator R u (Fin.append u u) 0 0)
    (c : P.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map embed = embed c •
      (orderedProductChart J J * (coordinateCopy (C := A)) * Jᴴ))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (M.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (M.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite)
    (anchor : B → A)
    (agree : ∀ b₀, X.exchange *ᵥ Pi.single (anchor b₀,b₀) 1 =
      Y.exchange *ᵥ Pi.single (anchor b₀,b₀) 1) :
    X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table := by
  let T := Y.exchangeᴴ * X.exchange
  let s := conj Y.scale * X.scale
  let JK := orderedProductChart J K
  let KJ := orderedProductChart K J
  let JJ := orderedProductChart J J
  let C := cofacialCoefficientMatrix T
  let δ := coordinateCopy (C := A)
  let G := C * Cᴴ
  let P₀ := δ * δᴴ
  let H := reverseDualProbeChart (orderedProductChart K (reverseDualProbeChart K))
  let F := X.placement.series (Y.placement.adjoint M)
  have adjY : (Y.placement.adjoint M).table.map embed =
      embed (conj Y.scale) • (JK * Y.exchangeᴴ * KJᴴ) := by
    rw [Y.placement.table_map_adjoint M embed edge left right, Y.read]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      compatible, Matrix.mul_assoc, JK, KJ]
  have sLive : s ≠ 0 := mul_ne_zero ((map_ne_zero conj).mpr Y.scaleLive) X.scaleLive
  have residualRead : F.table.map embed = embed s • (JK * T * JKᴴ) :=
    table_map_series_supported X.placement (Y.placement.adjoint M) embed JK KJ JK X.exchange
      Y.exchangeᴴ X.scale (conj Y.scale) (orderedProductChart_isometry K J kIso jIso) X.read adjY
  obtain ⟨L₀, raw⟩ := exists_nativeCofacialCoefficientPlacement F J K T embed s residualRead
  let L := L₀.castWordsAndCurrents rfl (congrArg (fun x => Fin.append x u) word) rfl rfl
  have readL : L.table.map embed = embed s • (JJ * C * Hᴴ) := by
    dsimp only [L]
    rw [table_castWordsAndCurrents, raw, selfDual]
  have hIso : Hᴴ * H = 1 := reverseDualProbeChart_isometry _
    (orderedProductChart_isometry K _ kIso (reverseDualProbeChart_isometry K kIso))
  have jjIso := orderedProductChart_isometry J J jIso jIso
  have adjL : (L.adjoint M).table.map embed = embed (conj s) • (H * Cᴴ * JJᴴ) := by
    rw [L.table_map_adjoint M embed edge left right, readL]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      compatible, Matrix.mul_assoc]
  let gramGadget := (L.adjoint M).series L
  let g := s * conj s
  have gLive : g ≠ 0 := mul_ne_zero sLive ((map_ne_zero conj).mpr sLive)
  have gramRead : gramGadget.table.map embed = embed g • (JJ * G * JJᴴ) :=
    table_map_series_supported (L.adjoint M) L embed JJ H JJ Cᴴ C (conj s) s hIso adjL readL
  have finiteGram := gramGadget.finite_serialPowerRays_of_supportedRead embed JJ jjIso G
    (embed g) ((map_ne_zero embed).mpr gLive) gramRead finite
  have adjCopy : (copy.adjoint M).table.map embed = embed (conj c) • (J * δᴴ * JJᴴ) := by
    rw [copy.table_map_adjoint M embed edge left right, copyRead]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      compatible, Matrix.mul_assoc, δ, JJ]
  let projector := (copy.adjoint M).series copy
  let d := c * conj c
  have dLive : d ≠ 0 := mul_ne_zero cLive ((map_ne_zero conj).mpr cLive)
  have projectRead : projector.table.map embed = embed d • (JJ * P₀ * JJᴴ) :=
    table_map_series_supported (copy.adjoint M) copy embed JJ J JJ δᴴ δ (conj c) c jIso adjCopy copyRead
  let twice := gramGadget.series projector
  have twiceRead : twice.table.map embed = embed (d * g) • (JJ * (P₀ * G) * JJᴴ) :=
    table_map_series_supported gramGadget projector embed JJ JJ JJ G P₀ g d jjIso gramRead projectRead
  let sandwich := twice.series gramGadget
  have sandwichRead : sandwich.table.map embed = embed (g * (d * g)) • (JJ * (G * P₀ * G) * JJᴴ) := by
    simpa only [Matrix.mul_assoc] using table_map_series_supported twice gramGadget embed JJ JJ JJ
      (P₀ * G) G (d * g) g jjIso twiceRead gramRead
  have finiteCopy := sandwich.finite_serialPowerRays_of_supportedRead embed JJ jjIso (G * P₀ * G)
    (embed (g * (d * g))) ((map_ne_zero embed).mpr (mul_ne_zero gLive (mul_ne_zero dLive gLive)))
    sandwichRead finite
  have units := residual_units X Y
  have idSpan : ∃ w, C *ᵥ w = fun p => if p.1 = p.2 then 1 else 0 := by
    let b₀ := Classical.choice ‹Nonempty B›
    refine ⟨fun p => if p.1 = b₀ then 1 else 0, ?_⟩
    funext ⟨x,y⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single b₀]
    · simpa [C, cofacialCoefficientMatrix, eq_comm] using units.2 y b₀ x
    · intro j _ off
      simp [off]
    · simp
  have rows (k : B × B) (i j : A) : (∑ a, C (a,i) k) = ∑ a, C (a,j) k :=
    (units.1 i k.1 k.2).trans (units.1 j k.1 k.2).symm
  have diag := cofacialCoefficient_diagonal_constant C idSpan rows finiteGram finiteCopy
  have tIso : Tᴴ * T = 1 := by
    change (Y.exchangeᴴ * X.exchange)ᴴ * (Y.exchangeᴴ * X.exchange) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc X.exchangeᴴ,
      ← Matrix.mul_assoc Y.exchange, Y.coiso, Matrix.one_mul, X.iso]
  have fixed (b₀ : B) : T (anchor b₀,b₀) (anchor b₀,b₀) = 1 := by
    have h : T *ᵥ Pi.single (anchor b₀,b₀) 1 = Pi.single (anchor b₀,b₀) 1 := by
      change (Y.exchangeᴴ * X.exchange) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, agree b₀, Matrix.mulVec_mulVec, Y.iso, Matrix.one_mulVec]
    rw [Matrix.mulVec_single] at h
    simpa using congrFun h (anchor b₀,b₀)
  have one : T = 1 := eq_one_of_isometry_of_diagonal_one T tIso (fun p => by
    rcases p with ⟨a₀,b₀⟩
    exact (diag (b₀,b₀) a₀ (anchor b₀)).trans (fixed b₀))
  have equal : X.exchange = Y.exchange := by
    have h := congrArg (Y.exchange * ·) one
    change Y.exchange * (Y.exchangeᴴ * X.exchange) = Y.exchange * 1 at h
    rwa [← Matrix.mul_assoc Y.exchange, Y.coiso, Matrix.one_mul, Matrix.mul_one] at h
  refine ⟨equal, ?_⟩
  ext o i
  apply embed.injective
  have xRead := congrFun (congrFun X.read o) i
  have yRead := congrFun (congrFun Y.read o) i
  change embed (X.placement.table o i) =
    embed X.scale * (KJ * X.exchange * JKᴴ) o i at xRead
  change embed (Y.placement.table o i) =
    embed Y.scale * (KJ * Y.exchange * JKᴴ) o i at yRead
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, xRead, yRead, equal]
  ring

end UnitaryPlacement

/-- Two actual exchanges with a common anchor on every discarded
coordinate have the same normalized matrix. Their raw tables agree
after paying the other exchange's exact field scalar. -/
theorem eq_of_cofacialPlacedAnchors [Nonempty A] [Nonempty B]
    (X Y : NativeProbeExchange R embed u v J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (word : u ∘ Fin.rev = u) (selfDual : reverseDualProbeChart J = J)
    (copy : MarkedRectangularOperator R u (Fin.append u u) 0 0)
    (c : P.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map embed = embed c •
      (orderedProductChart J J * (coordinateCopy (C := A)) * Jᴴ))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (M.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (M.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite)
    (anchor : B → A)
    (agree : ∀ b₀, X.exchange *ᵥ Pi.single (anchor b₀,b₀) 1 =
      Y.exchange *ᵥ Pi.single (anchor b₀,b₀) 1) :
    X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table :=
  X.unitaryPlacement.eq_of_cofacialPlacedAnchors Y.unitaryPlacement jIso kIso word selfDual copy c cLive
    copyRead M conj compatible edge left right finite anchor agree

end SymPlGH.TwoSorted.NativeProbeExchange
