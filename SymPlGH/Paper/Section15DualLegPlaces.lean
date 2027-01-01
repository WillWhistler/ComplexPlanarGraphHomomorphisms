module

public import SymPlGH.Evaluation.Odd.Structure.ShoreWirePin

@[expose] public section

attribute [local simp] Function.swap

/-!
# Every place is full on the dual leg (Theorem 15.11(f), the leg `L_{-1}`)

Theorem 15.11(f) says that a place `z_c` has the trace `Tr(l(z_c) r(k)) = m τ(k)` against every
element `k` of the algebra of numberings, and the mirror identity `Tr(l(k) r(z_c)) = m τ(k)`, on
the leg of degree one with a numbering adjoined and on its dual. The library proves the two
identities on the leg of degree one, the carrier `V = L1` of the shore matrices
(`OddSupportPair.ShoreMatrices.trace_wire_cell`, `trace_wire_cell_right`). Here they are proved on
the dual leg, the carrier `Vᵛ = Lv`.

The blocks of the passages of the two outer codes through `Vᵛ` are the transposes of those through
`V` with the two indices exchanged (`ShoreMatrices.Lv_mate`). Hence a product of a block of `O_R`
out of its point with a block of `O_L` out of its point on `Vᵛ` has the trace of the product of
the corresponding blocks into the two points on `V`, and conversely; both traces are
`|S| |T| / q`, the constant `m` of the paper.

* `trace_Lv_cellBlocks`, `trace_Lv_cellReaders`: the traces of the products of blocks on `Vᵛ`;
* `trace_dualLeg_place`: `Tr(l(z_c) r(k)) = m τ(k)` on `Vᵛ`;
* `trace_dualLeg_place_right`: `Tr(l(k) r(z_c)) = m τ(k)` on `Vᵛ`;
* `dualLeg_place_scale_ne_zero`: the constant `m` is not zero, so that the trace of a place
  against `k` vanishes exactly when `τ(k)` does.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.DualLegPlaces

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- On the dual leg `Vᵛ`, the product of a block of `O_R` out of its point with a block of `O_L`
out of its point has the trace `|S| |T| / q`. -/
theorem trace_Lv_cellBlocks (b₁ : Fin (Fintype.card (Fin q) / pair.rightSupport.card))
    (b₂ : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) :
    (passageBlock (M.Lv.pass true) b₁ charts.right.referenceClass *
        passageBlock (M.Lv.pass false) b₂ charts.left.referenceClass).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  rw [M.Lv_mate true b₁ charts.right.referenceClass, M.Lv_mate false b₂ charts.left.referenceClass,
    ← Matrix.transpose_mul, Matrix.trace_transpose]
  exact M.trace_L1_cellReaders b₂ b₁

/-- On the dual leg `Vᵛ`, the product of a block of `O_L` into its point with a block of `O_R`
into its point has the trace `|S| |T| / q`. -/
theorem trace_Lv_cellReaders (x : Fin (Fintype.card (Fin q) / pair.leftSupport.card))
    (y : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    (passageBlock (M.Lv.pass false) charts.left.referenceClass x *
        passageBlock (M.Lv.pass true) charts.right.referenceClass y).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  rw [M.Lv_mate false charts.left.referenceClass x, M.Lv_mate true charts.right.referenceClass y,
    ← Matrix.transpose_mul, Matrix.trace_transpose]
  exact M.trace_L1_cellBlocks y x

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (pLv : CPass O.res V M.Lv)

/-- **Every place is full on the dual leg, the right support** (Theorem 15.11(f) on `L_{-1}`): on
the dual leg `Vᵛ` with a numbering adjoined, at a passing component, the place `z_c` of the cell of
the slot `l` of `O_L` and the slot `j` of `O_R` satisfies `Tr(l(z_c) r(k)) = m τ(k)` for every
element `k` of the algebra of numberings, with `m = |S| |T| / q`. -/
theorem trace_dualLeg_place (l j : Fin (O.n + 2)) (hl : O.sort l = false) (hj : O.sort j = true)
    (k : cornerAlg hV) :
    ((carrierData O.res M.Lv hV hp pLv).letter.bim.left
        (O.cornerPos hV (s := true) charts.right.referenceClass j *
          O.cornerPos hV (s := false) charts.left.referenceClass l) *
      (carrierData O.res M.Lv hV hp pLv).letter.bim.right (op k)).trace =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ k :=
  O.trace_wire_cell_at hV hp M.Lv pLv (s₁ := true) (s₂ := false) charts.right.referenceClass
    charts.left.referenceClass j l hj hl _ (fun b₁ b₂ => trace_Lv_cellBlocks M b₁ b₂) k

/-- **Every place is full on the dual leg, the left support** (Theorem 15.11(f) on `L_{-1}`, left
and right exchanged): on the dual leg `Vᵛ` with a numbering adjoined, at a passing component,
`Tr(l(k) r(z_c)) = m τ(k)` for every element `k` of the algebra of numberings, with
`m = |S| |T| / q`. -/
theorem trace_dualLeg_place_right (l j : Fin (O.n + 2)) (hl : O.sort l = false) (hj : O.sort j = true)
    (k : cornerAlg hV) :
    ((carrierData O.res M.Lv hV hp pLv).letter.bim.left k *
      (carrierData O.res M.Lv hV hp pLv).letter.bim.right
        (op (O.cornerPos hV (s := true) charts.right.referenceClass j *
          O.cornerPos hV (s := false) charts.left.referenceClass l))).trace =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ k :=
  O.trace_wire_cell_right_at hV hp M.Lv pLv (s₁ := true) (s₂ := false) charts.right.referenceClass
    charts.left.referenceClass j l hj hl _ (by simp) (fun x y => trace_Lv_cellReaders M x y) k

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The constant `m = |S| |T| / q` of the places is not zero. -/
theorem dualLeg_place_scale_ne_zero [hS : Nonempty pair.rightSupport] [hT : Nonempty pair.leftSupport] :
    (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ ≠ 0 := by
  obtain ⟨⟨a, ha⟩⟩ := hS
  obtain ⟨⟨b, hb⟩⟩ := hT
  have h₁ : (pair.rightSupport.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  have h₂ : (pair.leftSupport.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨b, hb⟩).ne'
  have h₃ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos a).ne'
  exact mul_ne_zero (mul_ne_zero h₁ h₂) (inv_ne_zero h₃)

end SymPlGH.Paper.DualLegPlaces
