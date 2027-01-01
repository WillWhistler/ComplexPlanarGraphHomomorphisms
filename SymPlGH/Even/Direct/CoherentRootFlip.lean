module

public import SymPlGH.Even.Direct.RootFlip
public import SymPlGH.Problem.Native.NativeCoherentProbeExchange
public import SymPlGH.Problem.Native.NativeOwnerBankChart

/-!
# A coherent exchange flips the root of its host code

Lemmas 14.13 and 14.24: the exchange of a code `Q` of a bank with the
code of a probe through the strand of the bank is the restriction of the matrix cable of the probe to the
atom chart of `Q`. The cable fixes `Ω = η η*` (the unit flips of the probe), and the projection of `Ω` on the
code is a nonzero multiple of the vacuum atom (the root of the bank fixes `η`, the other atoms kill it).
So the root of `Q` passes the exchange: `X (e_root ⊗ e_d) = e_d ⊗ e_root`.

* `matrixPassage_fixesOnes`, `matrixPassage_hermitianBlock`: the cable fixes `Ω` and has Hermitian
  blocks.
* `codeAtomProbeChart_readsOnes`: the chart reads `Ω` as a multiple of the root coordinate.
* `coherentExchange_rootFlip`: the root flip of the exchange and of its adjoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

/-- **The matrix cable of a probe fixes `Ω`** (the unit flips of the probe). -/
theorem matrixPassage_fixesOnes (V : NativeProbePlacement R colour embed side probe J) (a c : D) :
    passageBlock V.matrixPassage a c *ᵥ (fun _ : I × I => (1 : ℂ)) =
      if a = c then (fun _ : I × I => (1 : ℂ)) else 0 := by
  have row (k i : D) (u : I) : ∑ x, passageBlock V.passage k i u x = if k = i then 1 else 0 := by
    have h := congrFun (V.hostUnit k i) u
    simp only [Matrix.mulVec, dotProduct, mul_one] at h
    rw [h]
    split_ifs <;> rfl
  have col (k i : D) (v : I) : ∑ x, passageBlock V.passage k i x v = if k = i then 1 else 0 := by
    have h := row k i v
    have herm := V.hermitian_block k i
    calc ∑ x, passageBlock V.passage k i x v = ∑ x, star (passageBlock V.passage k i v x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Matrix.conjTranspose_apply, herm.eq]
      _ = star (∑ x, passageBlock V.passage k i v x) := by rw [star_sum]
      _ = _ := by rw [h]; split_ifs <;> simp
  funext ⟨u, v⟩
  simp only [Matrix.mulVec, dotProduct, mul_one, Fintype.sum_prod_type]
  change ∑ x, ∑ y, V.matrixPassage ((u, v), a) (c, (x, y)) = _
  simp only [NativeProbePlacement.matrixPassage, mixedProbePassage_apply]
  calc ∑ x, ∑ y, ∑ k, passageBlock V.passage k c u x * passageBlock V.passage k a y v
      = ∑ k, (∑ x, passageBlock V.passage k c u x) * (∑ y, passageBlock V.passage k a y v) := by
        symm
        simp only [Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
        simp only [row, col, mul_ite, mul_one, mul_zero]
        by_cases e : a = c
        · subst e
          simp
        · simp only [e, ↓reduceIte, Pi.zero_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with h1 h2 <;> first | rfl | (exfalso; exact e (h1.symm.trans h2))

/-- **The blocks of the matrix cable of a probe are Hermitian.** -/
theorem matrixPassage_hermitianBlock (V : NativeProbePlacement R colour embed side probe J) (a c : D) :
    (passageBlock V.matrixPassage a c).IsHermitian := by
  ext ⟨u, v⟩ ⟨x, y⟩
  simp only [Matrix.conjTranspose_apply]
  change star (V.matrixPassage ((x, y), a) (c, (u, v))) = V.matrixPassage ((u, v), a) (c, (x, y))
  simp only [NativeProbePlacement.matrixPassage, mixedProbePassage_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := congrFun (congrFun (V.hermitian_block k c).eq u) x
  have h2 := congrFun (congrFun (V.hermitian_block k a).eq y) v
  simp only [Matrix.conjTranspose_apply] at h1 h2
  rw [h1, h2]

variable (C : NativeUniformCodeModel R side colour embed) (Bk : NativeBankShoreData C)

/-- **The atom chart reads `Ω` at the root** (Section 13): `B* Ω` is `card I / ℓ` times the root coordinate,
`ℓ` the length of the atoms. -/
theorem codeAtomProbeChart_readsOnes :
    (C.codeAtomProbeChart Bk.root)ᴴ *ᵥ (fun _ : I × I => (1 : ℂ)) =
      ((Fintype.card I : ℂ) * (C.codeAtomLength Bk.root)⁻¹) • Pi.single Bk.root 1 := by
  funext g
  have rowSum : ∀ i, ∑ j, C.split.codeAtom g i j = if g = Bk.root then 1 else 0 := by
    intro i
    have h := congrFun (Bk.line g) i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h
    rw [h]
    split_ifs <;> rfl
  have herm : ∀ i j, star (C.split.codeAtom g i j) = C.split.codeAtom g j i := by
    intro i j
    have h := congrFun (congrFun (C.split.codeAtom_hermitian g).eq j) i
    simpa only [Matrix.conjTranspose_apply] using h
  have lenReal : star (C.codeAtomLength Bk.root) = C.codeAtomLength Bk.root := Complex.conj_ofReal _
  calc ((C.codeAtomProbeChart Bk.root)ᴴ *ᵥ (fun _ : I × I => (1 : ℂ))) g
      = ∑ p : I × I, star ((C.codeAtomLength Bk.root)⁻¹ * C.split.codeAtom g p.1 p.2) := by
        simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.conjTranspose_apply]
        rfl
    _ = (C.codeAtomLength Bk.root)⁻¹ * ∑ j, ∑ i, C.split.codeAtom g j i := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        simp only [star_mul', star_inv₀, lenReal, herm, Finset.mul_sum]
        exact Finset.sum_comm
    _ = (C.codeAtomLength Bk.root)⁻¹ * ∑ _j : I, (if g = Bk.root then (1 : ℂ) else 0) := by
        simp only [rowSum]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
        by_cases e : g = Bk.root
        · subst e
          simp [mul_comm]
        · simp [e]

/-- **A coherent exchange flips the root of its host code** (Section 13): for the
exchange `X` of the code of a bank, at its root, with the code of a probe through the strand of the bank,
whose adjoint is the restriction of the matrix cable of the probe to the atom chart and slides along it,
the adjoint sends `e_d ⊗ e_root` to `e_root ⊗ e_d` and the exchange sends `e_root ⊗ e_d` to
`e_d ⊗ e_root`. -/
theorem coherentExchange_rootFlip [Nonempty I] (V : NativeProbePlacement R colour embed side probe J)
    (X : NativeProbeExchange R embed (MarkedRectangularOperator.neutralChannelWord side) probe
      (C.physicalCodeAtomProbeChart Bk.root) J)
    (slide : ∀ a c, passageBlock V.matrixPassage a c * C.codeAtomProbeChart Bk.root =
      C.codeAtomProbeChart Bk.root * passageBlock X.exchangeᴴ a c)
    (restrict : X.exchangeᴴ = restrictProbePassage (C.codeAtomProbeChart Bk.root) V.matrixPassage) :
    (∀ d, X.exchangeᴴ *ᵥ Pi.single (d, Bk.root) 1 = Pi.single (Bk.root, d) 1) ∧
      ∀ d, X.exchange *ᵥ Pi.single (Bk.root, d) 1 = Pi.single (d, Bk.root) 1 := by
  let B := C.codeAtomProbeChart Bk.root
  have hermS : ∀ a c, (passageBlock X.exchangeᴴ a c).IsHermitian := by
    intro a c
    show (passageBlock X.exchangeᴴ a c)ᴴ = passageBlock X.exchangeᴴ a c
    rw [restrict, restrictProbePassage_block, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (matrixPassage_hermitianBlock V a c).eq, Matrix.mul_assoc]
  have cLive : (Fintype.card I : ℂ) * (C.codeAtomLength Bk.root)⁻¹ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (inv_ne_zero (C.atomChartLength_live Bk.root))
  have flip := restrictedCable_rootFlip V.matrixPassage X.exchangeᴴ B (C.codeAtomProbeChart_isometry Bk.root)
    slide (matrixPassage_hermitianBlock V) hermS _ (matrixPassage_fixesOnes V) Bk.root _ cLive
    (codeAtomProbeChart_readsOnes C Bk)
  have first : ∀ d, X.exchangeᴴ *ᵥ Pi.single (d, Bk.root) 1 = Pi.single (Bk.root, d) 1 := by
    intro d
    funext ⟨g, d'⟩
    have h := congrFun (flip d' d) g
    rw [Matrix.mulVec_single_one] at h ⊢
    change X.exchangeᴴ (g, d') (d, Bk.root) = _
    change passageBlock X.exchangeᴴ d' d g Bk.root = _ at h
    refine h.trans ?_
    by_cases e : d' = d
    · subst e
      by_cases eg : g = Bk.root
      · subst eg
        simp
      · simp [eg]
    · have ne : (g, d') ≠ (Bk.root, d) := fun h' => e (Prod.ext_iff.mp h').2
      simp [e, ne]
  refine ⟨first, fun d => ?_⟩
  have h := congrArg (fun v => X.exchange *ᵥ v) (first d)
  simp only [Matrix.mulVec_mulVec, X.coiso, Matrix.one_mulVec] at h
  exact h.symm

/-- **The cable at a transparent probe point** (Section 13): if the probe point `p` passes the whole
strand (its column of blocks is the identity), the cable blocks of the column `p` are the identity on the
matrix host. -/
theorem matrixPassage_pointColumn (V : NativeProbePlacement R colour embed side probe J) (p : D)
    (point : ∀ k, passageBlock V.passage k p = if k = p then 1 else 0) (d : D) :
    passageBlock V.matrixPassage d p = if d = p then 1 else 0 := by
  have blocks := checkerboardBlockProjections_of_copyNatural V.passage V.iso V.coiso V.copyNatural V.probeUnit
  have rowP : ∀ d, passageBlock V.passage p d = if d = p then 1 else 0 := by
    intro d
    by_cases e : d = p
    · subst e
      simpa using point d
    · have h := blocks.rowProduct p p d
      rw [point p] at h
      simp only [↓reduceIte, Matrix.one_mul, Ne.symm e] at h
      simp [h, e]
  ext ⟨u, v⟩ ⟨a', b'⟩
  change V.matrixPassage ((u, v), d) (p, (a', b')) = _
  simp only [NativeProbePlacement.matrixPassage, mixedProbePassage_apply, point]
  rw [Finset.sum_eq_single p]
  · simp only [↓reduceIte, rowP]
    by_cases e : d = p
    · subst e
      by_cases h1 : u = a' <;> by_cases h2 : v = b' <;> simp [Matrix.one_apply, h1, h2, eq_comm]
    · simp [e]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **A coherent exchange flips a transparent probe point** (Section 13): if the probe point `p` passes
the whole strand, the exchange sends `e_g ⊗ e_p` to `e_p ⊗ e_g`. -/
theorem coherentExchange_probePointFlip (V : NativeProbePlacement R colour embed side probe J)
    (X : NativeProbeExchange R embed (MarkedRectangularOperator.neutralChannelWord side) probe
      (C.physicalCodeAtomProbeChart Bk.root) J)
    (restrict : X.exchangeᴴ = restrictProbePassage (C.codeAtomProbeChart Bk.root) V.matrixPassage)
    (p : D) (point : ∀ k, passageBlock V.passage k p = if k = p then 1 else 0) (g : Fin C.split.blockCount) :
    X.exchange *ᵥ Pi.single (g, p) 1 = Pi.single (p, g) 1 := by
  have block : ∀ d, passageBlock X.exchangeᴴ d p = if d = p then 1 else 0 := by
    intro d
    rw [restrict, restrictProbePassage_block, matrixPassage_pointColumn V p point d]
    split_ifs
    · rw [Matrix.mul_one, C.codeAtomProbeChart_isometry Bk.root]
    · simp
  have adjoint : X.exchangeᴴ *ᵥ Pi.single (p, g) 1 = Pi.single (g, p) 1 := by
    funext ⟨g', d⟩
    rw [Matrix.mulVec_single_one]
    change passageBlock X.exchangeᴴ d p g' g = _
    rw [block d]
    by_cases e : d = p
    · subst e
      by_cases eg : g' = g
      · subst eg
        simp
      · simp [eg]
    · have ne : (g', d) ≠ (g, p) := fun h' => e (Prod.ext_iff.mp h').2
      simp [e, ne]
  have h := congrArg (fun v => X.exchange *ᵥ v) adjoint
  simp only [Matrix.mulVec_mulVec, X.coiso, Matrix.one_mulVec] at h
  exact h.symm

end SymPlGH.Record.Direct
