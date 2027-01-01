module

public import SymPlGH.Paper.Section14LeafF8Coarse

/-!
# `𝒪 = {c₁, c₃}` under every letter of the table, for `F₈` (Section 14)

The family of label wires of Section 14 uses the orbit `𝒪` of `c₁` under the permutations of the factors; for `F₈`,
`𝒪 = {c₁, c₃}`. The formal table has carriers of every half-degree `k` and the letters of the banks; the letters of
the banks permute the variants by one. This file proves, at every choice of the route data:

* `carrierClassPassage_any`: the class passage through a carrier of half-degree `k`: the reflection `K + K' = 2J`
  for odd `k`, the exchange `K' = K` for even `k`;
* `carrier_slide_odd`, `carrier_slide_even`: the relation `F_{AD}(c_u ⊗ 1) = (1 ⊗ c_{u'}) F_{DA}` with `u' ≡ -u`
  for odd `k` and `u' = u` for even `k`;
* `carryVariantMap_odd`, `carryVariantMap_even`: the carrier of odd half-degree exchanges the two variants, that of
  even half-degree fixes both;
* `sourceVariants_closed`: every letter of the table sends a variant of a source to a variant of a source;
* `orbit_all_F8`: the variants of the sources are exactly the two variants `c₁ ≠ c₃` of a carrier of half-degree
  one, which exchanges them, and they are permuted among themselves by every letter: `𝒪 = {c₁, c₃}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition Complex SymPlGH.Record.Direct
open scoped Matrix Kronecker

theorem slide_positions_odd (s t : ZMod 8) (hs : s.val % 2 = 1) (ht : t.val % 4 = 2) (x : Fin 8) (m n : ZMod 4) :
    po s (s - t) (sh x (-((red s + 2) * m))) (2 * m + n) = sh (po s (s - t) x n) (-(red s * -m)) := by
  revert s t x m n; decide

theorem slide_positions_even (s t : ZMod 8) (hs : s.val % 2 = 1) (ht : t.val % 4 = 0) (u : ZMod 4)
    (hu : u.val % 2 = 1) (x : Fin 8) (m n : ZMod 4) :
    po s (s - t) (sh x (-(u * m))) n = sh (po s (s - t) x n) (-(u * m)) := by
  revert s t u x m n; decide

section RouteGeneral

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

local notation "conj" => DR.control.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

include C fourier in
theorem tag_law_mod8 (tag : RightCarryLabel period phasePeriod) :
    ((tag.start.val.val : ℕ) : ZMod 8) = ((tag.finish.val.val : ℕ) : ZMod 8) + 2 * ((tag.power.val : ℕ) : ZMod 8) := by
  have h8 : 8 ∣ period := eight_dvd_of_torsion D fourier (C.torsion 1 1)
  have law : tag.start.val.val % 8 = (2 * tag.power.val + tag.finish.val.val) % 8 :=
    (tag.property).of_dvd h8
  rw [(ZMod.natCast_eq_natCast_iff' _ _ 8).mpr law]
  push_cast; ring

include fourier in
/-- **The class passage through a carrier of any half-degree, at every choice of the carriers**: on the line `J` of
the carrier the label `K` goes to `K'` with `K + K' = 2J` if the half-degree is odd, and to `K' = K` if it is even. -/
theorem carrierClassPassage_any (tag : RightCarryLabel period phasePeriod) (k o n k₂ : Fine) :
    SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag (k, o) (n, k₂) =
      if k = k₂ ∧ (if tag.power.val % 2 = 1 then classNum conj o + classNum conj n = 2 * classNum conj k
        else classNum conj o = classNum conj n) then 1 else 0 := by
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  have hE : DR.control.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader DL.control tag).chart =
      (D.rightCarryChartForControl (half := tag.power.val) DR.control C.positive C.hadamard C.fine
        (C.coarse tag.power)).neutralChart := by
    rw [C.originalNeutralCarryReader_chart DL.control tag, ← Matrix.mul_assoc]
    change (physicalPinChart (MarkedRectangularOperator.singleHostNumbering (rightCarryColour 8 8)))ᴴ *
      physicalPinChart (MarkedRectangularOperator.singleHostNumbering (rightCarryColour 8 8)) * _ = _
    rw [physicalPinChart_isometry, Matrix.one_mul]
  unfold SymPlGH.Paper.LeafF8.carrierPass
  rw [hE, C.packetAt_rightRead DL.control tag]
  exact carryClassPassage_general D DR.control fourier tag.power.val C.positive C.hadamard C.fine
    (C.coarse tag.power) tag.start.val tag.finish.val C.baseStart.val C.baseFinish.val
    (odd_of_coprime h8' tag.finish.property) (tag_law_mod8 D DR C fourier tag)
    (odd_of_coprime h8' C.baseStart.property) (odd_of_coprime h8' C.baseFinish.property) k o n k₂

include fourier in
theorem carrierPass_mulVec_odd (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val % 2 = 1) (m N : ZMod 4) :
    SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag *ᵥ (fun q : Fine × Fine => chi D DR m q.1 * chi D DR N q.2) =
      fun r : Fine × Fine => chi D DR (2 * m + N) r.1 * chi D DR (-m) r.2 := by
  funext ⟨k, o⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    carrierClassPassage_any D DL DR C fourier tag, hk, ite_true, ite_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  simp only [chi]
  let g : ZMod 4 → ℂ := fun j => if classNum conj o + j = 2 * classNum conj k then
    ii (m * j) / 2 * (ii (N * classNum conj k) / 2) else 0
  have h2 : ∀ c : Fine, (if classNum conj o + classNum conj c = 2 * classNum conj k then
      ii (m * classNum conj c) / 2 * (ii (N * classNum conj k) / 2) else 0) = g (classNum conj c) := fun c => rfl
  rw [Finset.sum_congr rfl (fun c _ => h2 c), sum_fine D DR fourier g]
  simp only [g]
  rw [Finset.sum_eq_single (2 * classNum conj k - classNum conj o)]
  · simp only [add_sub_cancel, ite_true]
    rw [div_mul_div_comm, div_mul_div_comm, ← ii_add, ← ii_add]
    congr 2
    ring
  · intro j _ hj
    have : ¬ classNum conj o + j = 2 * classNum conj k := fun h => hj (by rw [← h]; ring)
    simp [this]
  · simp

include fourier in
theorem carrierPass_mulVec_even (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val % 2 = 0)
    (m N : ZMod 4) :
    SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag *ᵥ (fun q : Fine × Fine => chi D DR m q.1 * chi D DR N q.2) =
      fun r : Fine × Fine => chi D DR N r.1 * chi D DR m r.2 := by
  have hk' : ¬ tag.power.val % 2 = 1 := by omega
  funext ⟨k, o⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    carrierClassPassage_any D DL DR C fourier tag, hk', ite_false, ite_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_eq_single o]
  · simp only [ite_true]; ring
  · intro j _ hj
    have : ¬ classNum conj o = classNum conj j := fun h =>
      hj (classNum_injective (P := D.presentation) _ conj DR.control.compatible fourier h).symm
    simp [this]
  · simp

include fourier in
theorem carrier_slide_odd (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val % 2 = 1)
    (u : NativeSourceUnit period phasePeriod) (hu : u.val.val % 4 = (tag.start.val.val + 2) % 4) :
    TypedReferenceNatural
      (successiveCablePassage (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag) (carrierLeft D DL DR C tag))
      (successiveCablePassage (carrierLeft D DL DR C tag) (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag))
      (leftClassPass D DL DR C u) (leftClassPass D DL DR C tag.start) := by
  have h8 : 8 ∣ period := eight_dvd_of_torsion D fourier (C.torsion 1 1)
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  set sv : ZMod 8 := ((tag.start.val.val : ℕ) : ZMod 8) with hsv
  have hs : sv.val % 2 = 1 := natCast_val_mod_two (odd_of_coprime h8' tag.start.property)
  set tt : ZMod 8 := 2 * ((tag.power.val : ℕ) : ZMod 8) with htt
  have hb : ((tag.finish.val.val : ℕ) : ZMod 8) = sv - tt := by
    rw [hsv, tag_law_mod8 D DR C fourier tag, htt]; ring
  have htv : tt.val % 4 = 2 := by
    rw [htt]; have := hk; revert this; generalize tag.power.val = p; intro hp
    rw [show (2 * ((p : ℕ) : ZMod 8)) = ((2 * p : ℕ) : ZMod 8) by push_cast; ring, ZMod.val_natCast]; omega
  have hu4 : ((u.val.val : ℕ) : ZMod 4) = red sv + 2 := by
    rw [hsv, map_natCast]
    have := (ZMod.natCast_eq_natCast_iff' u.val.val (tag.start.val.val + 2) 4).mpr hu
    rw [this]; push_cast; ring
  have hs4 : ((tag.start.val.val : ℕ) : ZMod 4) = red sv := by rw [hsv, map_natCast]
  unfold TypedReferenceNatural
  apply eq_of_mulVec_inVec D DR fourier
  intro m x n
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  -- the left side: `c_u` first, then the carrier
  have l1 : (leftClassPass D DL DR C u ⊗ₖ (1 : Matrix Fine Fine ℂ)) *ᵥ inVec D DR m x n =
      fun r : (Fin 8 × Fine) × Fine => (if r.1.1 = sh x (-((red sv + 2) * m)) then 1 else 0) * chi D DR m r.1.2 *
        chi D DR n r.2 := by
    have := kronecker_one_mulVec (Y := Fine) (leftClassPass D DL DR C u)
      (fun q : Fine × Fin 8 => chi D DR m q.1 * (if q.2 = x then 1 else 0)) (chi D DR n)
    rw [leftClassPass_mulVec D DL DR C fourier u m x, hu4] at this
    exact this
  have lhs := successiveCablePassage_mulVec (carrierLeft D DL DR C tag)
    (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag)
    (fun a => if a = sh x (-((red sv + 2) * m)) then 1 else 0) (chi D DR m) (chi D DR n)
    (chi D DR (2 * m + n)) (chi D DR (-m)) (chi D DR (2 * m + n))
    (fun a => if a = po sv ((tag.finish.val.val : ℕ) : ZMod 8) (sh x (-((red sv + 2) * m))) (2 * m + n) then 1 else 0)
    (carrierPass_mulVec_odd D DL DR C fourier tag hk m n)
    (carrierLeft_mulVec D DL DR C fourier tag (sh x (-((red sv + 2) * m))) (2 * m + n))
  try simp only at lhs
  rw [l1, lhs]
  have rhs1 := successiveCablePassage_mulVec (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag)
    (carrierLeft D DL DR C tag)
    (chi D DR m) (fun a => if a = x then 1 else 0) (chi D DR n)
    (chi D DR n) (fun a => if a = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0)
    (chi D DR (2 * m + n)) (chi D DR (-m))
    (carrierLeft_mulVec D DL DR C fourier tag x n)
    (carrierPass_mulVec_odd D DL DR C fourier tag hk m n)
  try simp only at rhs1
  have hin : inVec D DR m x n = fun q : (Fine × Fin 8) × Fine =>
      chi D DR m q.1.1 * (if q.1.2 = x then 1 else 0) * chi D DR n q.2 := rfl
  rw [hin, rhs1]
  have regroup : (fun r : Fine × (Fine × Fin 8) => chi D DR (2 * m + n) r.1 * chi D DR (-m) r.2.1 *
      (if r.2.2 = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0)) =
      fun r : Fine × (Fine × Fin 8) => chi D DR (2 * m + n) r.1 *
        (fun p : Fine × Fin 8 => chi D DR (-m) p.1 *
          (if p.2 = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0)) r.2 := by
    funext r; simp only; ring
  rw [regroup]
  have hk1 := one_kronecker_mulVec (Y := Fine) (leftClassPass D DL DR C tag.start) (chi D DR (2 * m + n))
    (fun p : Fine × Fin 8 => chi D DR (-m) p.1 *
      (if p.2 = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0))
  rw [hk1]
  rw [leftClassPass_mulVec D DL DR C fourier tag.start (-m), hs4, hb]
  funext ⟨y, a, d⟩
  simp only
  rw [slide_positions_odd sv tt hs htv x m n]
  ring

include fourier in
/-- **The relation `F_{AD}(c_u ⊗ 1) = (1 ⊗ c_u) F_{DA}`** at a carrier of even half-degree, for every source `u`. -/
theorem carrier_slide_even (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val % 2 = 0)
    (u : NativeSourceUnit period phasePeriod) :
    TypedReferenceNatural
      (successiveCablePassage (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag) (carrierLeft D DL DR C tag))
      (successiveCablePassage (carrierLeft D DL DR C tag) (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag))
      (leftClassPass D DL DR C u) (leftClassPass D DL DR C u) := by
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  set sv : ZMod 8 := ((tag.start.val.val : ℕ) : ZMod 8) with hsv
  have hs : sv.val % 2 = 1 := natCast_val_mod_two (odd_of_coprime h8' tag.start.property)
  set tt : ZMod 8 := 2 * ((tag.power.val : ℕ) : ZMod 8) with htt
  have hb : ((tag.finish.val.val : ℕ) : ZMod 8) = sv - tt := by
    rw [hsv, tag_law_mod8 D DR C fourier tag, htt]; ring
  have htv : tt.val % 4 = 0 := by
    rw [htt]; have := hk; revert this; generalize tag.power.val = p; intro hp
    rw [show (2 * ((p : ℕ) : ZMod 8)) = ((2 * p : ℕ) : ZMod 8) by push_cast; ring, ZMod.val_natCast]; omega
  set u4 : ZMod 4 := ((u.val.val : ℕ) : ZMod 4) with hu4
  have hu4v : u4.val % 2 = 1 := by
    have := odd_of_coprime h8' u.property
    rw [hu4, ZMod.val_natCast]; omega
  unfold TypedReferenceNatural
  apply eq_of_mulVec_inVec D DR fourier
  intro m x n
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have l1 : (leftClassPass D DL DR C u ⊗ₖ (1 : Matrix Fine Fine ℂ)) *ᵥ inVec D DR m x n =
      fun r : (Fin 8 × Fine) × Fine => (if r.1.1 = sh x (-(u4 * m)) then 1 else 0) * chi D DR m r.1.2 *
        chi D DR n r.2 := by
    have := kronecker_one_mulVec (Y := Fine) (leftClassPass D DL DR C u)
      (fun q : Fine × Fin 8 => chi D DR m q.1 * (if q.2 = x then 1 else 0)) (chi D DR n)
    rw [leftClassPass_mulVec D DL DR C fourier u m x] at this
    exact this
  have lhs := successiveCablePassage_mulVec (carrierLeft D DL DR C tag)
    (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag)
    (fun a => if a = sh x (-(u4 * m)) then 1 else 0) (chi D DR m) (chi D DR n)
    (chi D DR n) (chi D DR m) (chi D DR n)
    (fun a => if a = po sv ((tag.finish.val.val : ℕ) : ZMod 8) (sh x (-(u4 * m))) n then 1 else 0)
    (carrierPass_mulVec_even D DL DR C fourier tag hk m n)
    (carrierLeft_mulVec D DL DR C fourier tag (sh x (-(u4 * m))) n)
  try simp only at lhs
  rw [l1, lhs]
  have rhs1 := successiveCablePassage_mulVec (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag)
    (carrierLeft D DL DR C tag)
    (chi D DR m) (fun a => if a = x then 1 else 0) (chi D DR n)
    (chi D DR n) (fun a => if a = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0)
    (chi D DR n) (chi D DR m)
    (carrierLeft_mulVec D DL DR C fourier tag x n)
    (carrierPass_mulVec_even D DL DR C fourier tag hk m n)
  try simp only at rhs1
  have hin : inVec D DR m x n = fun q : (Fine × Fin 8) × Fine =>
      chi D DR m q.1.1 * (if q.1.2 = x then 1 else 0) * chi D DR n q.2 := rfl
  rw [hin, rhs1]
  have regroup : (fun r : Fine × (Fine × Fin 8) => chi D DR n r.1 * chi D DR m r.2.1 *
      (if r.2.2 = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0)) =
      fun r : Fine × (Fine × Fin 8) => chi D DR n r.1 *
        (fun p : Fine × Fin 8 => chi D DR m p.1 *
          (if p.2 = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0)) r.2 := by
    funext r; simp only; ring
  rw [regroup]
  have hk1 := one_kronecker_mulVec (Y := Fine) (leftClassPass D DL DR C u) (chi D DR n)
    (fun p : Fine × Fin 8 => chi D DR m p.1 *
      (if p.2 = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0))
  rw [hk1]
  rw [leftClassPass_mulVec D DL DR C fourier u m, hb]
  funext ⟨y, a, d⟩
  simp only
  rw [slide_positions_even sv tt hs htv u4 hu4v x m n]
  ring

end RouteGeneral

section OrbitAll

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fixed : ∀ n ≤ 8, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

include fixed finite fourier in
/-- **A carrier of odd half-degree `k` from `a` carries `c_{a+2}` to `c_a`.** -/
theorem carryVariantPerm_odd (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val % 2 = 1)
    (u : NativeSourceUnit period phasePeriod) (hu : u.val.val % 4 = (tag.start.val.val + 2) % 4) :
    carryVariantPerm D DL DR C fixed finite tag (sourceVariant D DL DR C u) = sourceVariant D DL DR C tag.start := by
  have : Nonempty (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :=
    entranceCodeType_nonempty D DL DR .classCode
  have slide := (carryVariantMap_slide_mem D DL DR C fixed finite tag
    (codeStrandL_classCode_mem D DL DR C u)).1
  have unitF := (carryClassPass_blocks D DL DR C tag).unitary
  have unitG := (carryLeftPass_blocks D DL DR C tag).unitary
  have onto := (successiveCablePassage_unitary (carryClassPass D DL DR C tag) (carryLeftPass D DL DR C tag)
    unitF.1 unitF.2 unitG.1 unitG.2).2
  exact Subtype.ext (slide.target_unique (carrier_slide_odd D DL DR C fourier tag hk u hu) onto)

include fixed finite fourier in
/-- **A carrier of even half-degree fixes every variant of a source.** -/
theorem carryVariantPerm_even (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val % 2 = 0)
    (u : NativeSourceUnit period phasePeriod) :
    carryVariantPerm D DL DR C fixed finite tag (sourceVariant D DL DR C u) = sourceVariant D DL DR C u := by
  have : Nonempty (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :=
    entranceCodeType_nonempty D DL DR .classCode
  have slide := (carryVariantMap_slide_mem D DL DR C fixed finite tag
    (codeStrandL_classCode_mem D DL DR C u)).1
  have unitF := (carryClassPass_blocks D DL DR C tag).unitary
  have unitG := (carryLeftPass_blocks D DL DR C tag).unitary
  have onto := (successiveCablePassage_unitary (carryClassPass D DL DR C tag) (carryLeftPass D DL DR C tag)
    unitF.1 unitF.2 unitG.1 unitG.2).2
  exact Subtype.ext (slide.target_unique (carrier_slide_even D DL DR C fourier tag hk u) onto)

include fixed finite fourier in
/-- **Every carrier sends a variant of a source to a variant of a source, both ways.** -/
theorem carryVariantPerm_closed (tag : RightCarryLabel period phasePeriod) (u : NativeSourceUnit period phasePeriod) :
    (∃ u', carryVariantPerm D DL DR C fixed finite tag (sourceVariant D DL DR C u) = sourceVariant D DL DR C u') ∧
    (∃ u', (carryVariantPerm D DL DR C fixed finite tag)⁻¹ (sourceVariant D DL DR C u) =
      sourceVariant D DL DR C u') := by
  have h8 : 8 ∣ period := eight_dvd_of_torsion D fourier (C.torsion 1 1)
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  have hs := odd_of_coprime h8' tag.start.property
  have huo := odd_of_coprime h8' u.property
  have law : tag.start.val.val % 4 = (2 * tag.power.val + tag.finish.val.val) % 4 :=
    (tag.property).of_dvd ((by norm_num : 4 ∣ 8).trans h8)
  have hsf := carryVariantPerm_sourceVariant D DL DR C fixed finite tag
  have eqm := sourceVariant_eq_of_mod D DL DR C fourier
  rcases Nat.mod_two_eq_zero_or_one tag.power.val with hk | hk
  · -- even half-degree: every variant is fixed
    have fix := carryVariantPerm_even D DL DR C fixed finite fourier tag hk
    exact ⟨⟨u, fix u⟩, ⟨u, by rw [Equiv.Perm.inv_eq_iff_eq, fix u]⟩⟩
  · have hodd := carryVariantPerm_odd D DL DR C fixed finite fourier tag hk
    by_cases hu : u.val.val % 4 = tag.start.val.val % 4
    · refine ⟨⟨tag.finish, by rw [eqm u tag.start hu, hsf]⟩, ⟨tag.finish, ?_⟩⟩
      rw [Equiv.Perm.inv_eq_iff_eq, hodd tag.finish (by omega), eqm u tag.start hu]
    · have hu' : u.val.val % 4 = (tag.start.val.val + 2) % 4 := by omega
      refine ⟨⟨tag.start, hodd u hu'⟩, ⟨tag.start, ?_⟩⟩
      rw [Equiv.Perm.inv_eq_iff_eq, hsf, eqm u tag.finish (by omega)]

include fixed finite fourier in
/-- **Every letter of the table permutes the variants of the sources among themselves.** -/
theorem sourceVariants_closed (x : Letter) (u : NativeSourceUnit period phasePeriod) :
    ∃ u', tablePerm D DL DR C fixed finite x (sourceVariant D DL DR C u) = sourceVariant D DL DR C u' := by
  unfold tablePerm
  generalize keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) x.1 = k
  rcases k with (tag | _ | _) | _
  · obtain ⟨h1, h2⟩ := carryVariantPerm_closed D DL DR C fixed finite fourier tag u
    dsimp only
    split_ifs
    · exact h2
    · exact h1
  all_goals exact ⟨u, rfl⟩

include fixed finite fourier in
/-- **`𝒪 = {c₁, c₃}`** (Section 14, `F₈`): for a carrier of half-degree one from `a` to `b`, the variants of `a` and `b`
are the two variants `c₁ ≠ c₃`; every variant of a source is one of them; the letter of the carrier and its dual
exchange them; and every letter of the table sends a variant of a source to a variant of a source. So the orbit of
`c₁` under the letters of the table is `{c₁, c₃}`. -/
theorem orbit_all_F8 (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1) :
    sourceVariant D DL DR C tag.start ≠ sourceVariant D DL DR C tag.finish ∧
    (∀ u : NativeSourceUnit period phasePeriod,
      sourceVariant D DL DR C u = sourceVariant D DL DR C tag.start ∨
        sourceVariant D DL DR C u = sourceVariant D DL DR C tag.finish) ∧
    tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), false)
        (sourceVariant D DL DR C tag.start) = sourceVariant D DL DR C tag.finish ∧
    tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), false)
        (sourceVariant D DL DR C tag.finish) = sourceVariant D DL DR C tag.start ∧
    ∀ (x : Letter) (u : NativeSourceUnit period phasePeriod),
      ∃ u', tablePerm D DL DR C fixed finite x (sourceVariant D DL DR C u) = sourceVariant D DL DR C u' := by
  obtain ⟨e1, e2, -, -, hne, hall⟩ := orbit_F8 D DL DR C fixed finite fourier tag hk
  exact ⟨hne, hall, e1, e2, sourceVariants_closed D DL DR C fixed finite fourier⟩

end OrbitAll

end SymPlGH.Paper.LeafF8
