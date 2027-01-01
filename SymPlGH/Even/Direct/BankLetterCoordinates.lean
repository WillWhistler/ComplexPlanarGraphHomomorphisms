module

public import SymPlGH.Even.Direct.BankLetterBlocks
public import SymPlGH.Problem.Native.NativeCurrentMarkedVacuum

/-!
# The matrix coordinates of a bank letter

See Section 14 (the orthonormal chart `X_g = W P_g / d_Q^(1/2)` of a saturated current, isometric onto `Rect`; the
vacuum; the row sums of a current and the vacuum). The coordinate `a` of the letter of a current
`M` of `Bank_L` is a matrix `M_a` on the colours of `A_L` (its entry at `(u, v)` is the coordinate at the physical
colouring of the pair). These matrices are orthonormal, their columns are orthogonal with squared norm `q⁻¹`,
every row of `M_a` has the same sum, and the flagged vacuum of `M` is a unit of the table field times these row
sums.

* `EvenTableLetters.bankCoordL_read`: the matrix coordinate in `ℂ`.
* `bankCoordL_orthonormal`, `bankCoordL_column`, `bankCoordL_row`, `bankVacuumL_row`, and the same for `Bank_R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The matrix coordinate `a` of the letter of a current of `Bank_L` at `(u, v)`. -/
def bankCoordL (M : TableBank DL DR false) (a : ℕ) (u v : Fin q) : E.K.K :=
  E.embed (E.bankN false M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (u, v)))

/-- The complex embedding of a left bank coordinate is the matching entry of the probe chart times
the adjoint of the left bank block. -/
theorem bankCoordL_read (M : TableBank DL DR false) (a : Fin (E.dim (E.bankN false M))) (u v : Fin q) :
    E.K.complexEmbedding (E.bankCoordL M a.val u v) =
      (L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root * (E.bankBL M)ᴴ) (u, v)
        (E.coordEquiv (bankKey DL DR false M) a) := by
  rw [E.chartCoordL M, pinChart_conjTranspose_mul]
  have e := E.embed_read (bankKey DL DR false M) (Fin.cast (E.dim_index (bankKey DL DR false M)) a)
    (physicalChannelNumbering (bankShoreColour q false) (u, v))
  simp only [Fin.val_cast] at e
  exact e

/-- The left bank block is a coisometry. -/
theorem bankBL_coiso (M : TableBank DL DR false) : E.bankBL M * (E.bankBL M)ᴴ = 1 := by
  have range := E.range (bankKey DL DR false M)
  have iso := E.iso (bankKey DL DR false M)
  change E.bankJL M * (E.bankJL M)ᴴ = (DL.labelPacketCut M).chart * (DL.labelPacketCut M).chartᴴ at range
  unfold bankBL
  calc (E.bankJL M)ᴴ * (DL.labelPacketCut M).chart * ((E.bankJL M)ᴴ * (DL.labelPacketCut M).chart)ᴴ
      = (E.bankJL M)ᴴ * ((DL.labelPacketCut M).chart * (DL.labelPacketCut M).chartᴴ) * E.bankJL M := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ((E.bankJL M)ᴴ * E.bankJL M) * ((E.bankJL M)ᴴ * E.bankJL M) := by
        rw [← range]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [iso, Matrix.one_mul]

/-- **The matrix coordinates are orthonormal** (Section 14): `Σ_(u v) conj(M_(a')(u, v)) M_a(u, v) = [a' = a]`. -/
theorem bankCoordL_orthonormal (M : TableBank DL DR false) (a' a : ℕ) (ha' : a' < E.dim (E.bankN false M))
    (ha : a < E.dim (E.bankN false M)) :
    ∑ u : Fin q, ∑ v : Fin q, star (E.bankCoordL M a' u v) * E.bankCoordL M a u v = if a' = a then 1 else 0 := by
  apply E.K.complexEmbedding_injective
  let af : Fin (E.dim (E.bankN false M)) := ⟨a', ha'⟩
  let bf : Fin (E.dim (E.bankN false M)) := ⟨a, ha⟩
  change E.K.complexEmbedding (∑ u : Fin q, ∑ v : Fin q, star (E.bankCoordL M af.val u v) * E.bankCoordL M bf.val u v) = _
  simp only [map_sum, map_mul, E.star_emb, E.bankCoordL_read]
  set X := L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root * (E.bankBL M)ᴴ
  have hX : Xᴴ * X = 1 := by
    have jiso := L.carriedAtomProbeChart_isometry (show DL.Label from M).selected.representative
      (show DL.Label from M).selected.iso (show DL.Label from M).selected.coiso DL.root
    calc Xᴴ * X = E.bankBL M * ((L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root)ᴴ *
          L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root) * (E.bankBL M)ᴴ := by
          simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [jiso, Matrix.mul_one, E.bankBL_coiso M]
  have e := congrFun (congrFun hX (E.coordEquiv (bankKey DL DR false M) af)) (E.coordEquiv (bankKey DL DR false M) bf)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.conjTranspose_apply] at e
  rw [e, Matrix.one_apply]
  by_cases h : a' = a
  · have : E.coordEquiv (bankKey DL DR false M) af = E.coordEquiv (bankKey DL DR false M) bf := by
      congr 1; exact Fin.ext h
    simp [this, h]
  · have : E.coordEquiv (bankKey DL DR false M) af ≠ E.coordEquiv (bankKey DL DR false M) bf := fun e' =>
      h (congrArg Fin.val ((E.coordEquiv _).injective e'))
    simp [this, h]

/-- The columns of the probe chart of a current of `Bank_L` on one column colour are orthogonal with squared
norm `q⁻¹` (Section 14: the right chart of the current is an isometry). -/
theorem probeColumnL (M : TableBank DL DR false) (c : Fin q) (m m' : Fin L.split.blockCount) :
    ∑ d : Fin q, star (L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root (d, c) m) *
      L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root (d, c) m' =
        if m = m' then (q : ℂ)⁻¹ else 0 := by
  let Mp := (show DL.Label from M).selected
  have line : L.split.codeAtom DL.root *ᵥ (1 : Fin q → ℂ) = 1 := (DL.line DL.root).trans (ite_eq_left rfl)
  obtain ⟨p, atoms⟩ := L.carriedCurrent_atomPermutation_of_channel DL.control DL.finiteHost DL.root line Mp
  have rightIso := (L.carriedAtomProbeChart_ownPassage_of_components DL.root DL.finiteSite
    Mp.representative Mp.iso p atoms DL.classes DL.size DL.sizeLive DL.sizes DL.average
    Mp.componentPermutation Mp.components).1
  have e := congrFun (congrFun rightIso (m, c)) (m', c)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, checkerboardCurrentRightChart, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, and_true] at e
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr inferInstance).ne'
  have hs : star ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) * ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) =
      (q : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have e' : ∑ d : Fin q, star ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) * ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) *
      (star (L.carriedAtomProbeChart Mp.representative DL.root (d, c) m) *
        L.carriedAtomProbeChart Mp.representative DL.root (d, c) m') = if m = m' then 1 else 0 := by
    rw [← e]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, star_mul']
    ring
  rw [hs, ← Finset.mul_sum] at e'
  split_ifs at e' ⊢ with h
  · exact eq_inv_of_mul_eq_one_right e'
  · exact (mul_eq_zero.mp e').resolve_left hq

/-- **The columns of the matrix coordinates** (Section 14): `Σ_u conj(M_(a')(u, w)) M_a(u, w) = [a' = a] q⁻¹`. -/
theorem bankCoordL_column (M : TableBank DL DR false) (a' a : ℕ) (ha' : a' < E.dim (E.bankN false M))
    (ha : a < E.dim (E.bankN false M)) (w : Fin q) :
    ∑ u : Fin q, star (E.bankCoordL M a' u w) * E.bankCoordL M a u w = if a' = a then (q : E.K.K)⁻¹ else 0 := by
  apply E.K.complexEmbedding_injective
  let af : Fin (E.dim (E.bankN false M)) := ⟨a', ha'⟩
  let bf : Fin (E.dim (E.bankN false M)) := ⟨a, ha⟩
  change E.K.complexEmbedding (∑ u : Fin q, star (E.bankCoordL M af.val u w) * E.bankCoordL M bf.val u w) = _
  simp only [map_sum, map_mul, E.star_emb, E.bankCoordL_read]
  set J := L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root
  set B := E.bankBL M
  let Jw : Matrix (Fin q) (Fin L.split.blockCount) ℂ := fun u g => J (u, w) g
  have hJw : Jwᴴ * Jw = (q : ℂ)⁻¹ • 1 := by
    ext m m'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jw, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [probeColumnL M w m m']
    split_ifs <;> simp
  have step : ∑ u : Fin q, star ((J * Bᴴ) (u, w) (E.coordEquiv (bankKey DL DR false M) af)) *
      (J * Bᴴ) (u, w) (E.coordEquiv (bankKey DL DR false M) bf) =
      (q : ℂ)⁻¹ * (B * Bᴴ) (E.coordEquiv (bankKey DL DR false M) af) (E.coordEquiv (bankKey DL DR false M) bf) := by
    have e : (Jw * Bᴴ)ᴴ * (Jw * Bᴴ) = (q : ℂ)⁻¹ • (B * Bᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Jwᴴ,
        hJw, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    have e' := congrFun (congrFun e (E.coordEquiv (bankKey DL DR false M) af)) (E.coordEquiv (bankKey DL DR false M) bf)
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at e'
    rw [← e']
    rfl
  first | rw [step, E.bankBL_coiso M, Matrix.one_apply] | (rw [step]; dsimp only; rw [E.bankBL_coiso M, Matrix.one_apply])
  by_cases h : a' = a
  · have : E.coordEquiv (bankKey DL DR false M) af = E.coordEquiv (bankKey DL DR false M) bf := by
      congr 1; exact Fin.ext h
    simp [this, h]
  · have : E.coordEquiv (bankKey DL DR false M) af ≠ E.coordEquiv (bankKey DL DR false M) bf := fun e' =>
      h (congrArg Fin.val ((E.coordEquiv _).injective e'))
    simp [this, h]

/-- The row sums of the matrix coordinates in `ℂ` (Section 14): `Σ_v M_a(u, v) = α⁻¹ conj(B(a, root))`. -/
theorem bankCoordL_rowRead (M : TableBank DL DR false) (a : Fin (E.dim (E.bankN false M))) (u : Fin q) :
    E.K.complexEmbedding (∑ v : Fin q, E.bankCoordL M a.val u v) =
      (L.codeAtomLength DL.root)⁻¹ * star (E.bankBL M (E.coordEquiv (bankKey DL DR false M) a) DL.root) := by
  have line : ∀ b, L.split.codeAtom b *ᵥ (1 : Fin q → ℂ) = if b = DL.root then 1 else 0 := DL.line
  simp only [map_sum, E.bankCoordL_read, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, L.carriedCurrent_rowSum DL.root _ (show DL.Label from M).selected.unit line]
  simp

/-- **Every row of a matrix coordinate has the same sum** (Section 14). -/
theorem bankCoordL_row (M : TableBank DL DR false) (a : ℕ) (ha : a < E.dim (E.bankN false M)) (u u' : Fin q) :
    ∑ v : Fin q, E.bankCoordL M a u v = ∑ v : Fin q, E.bankCoordL M a u' v := by
  apply E.K.complexEmbedding_injective
  have e := E.bankCoordL_rowRead M ⟨a, ha⟩
  simp only at e
  rw [e u, e u']

/-- **The flagged vacuum is a unit times the row sums of the coordinates** (for Lemma 14.13). -/
theorem bankVacuumL_row (M : TableBank DL DR false) :
    ∃ σ : E.K.Kˣ, ∀ a, a < E.dim (E.bankN false M) → ∀ u : Fin q,
      E.vacStateL M [a] = σ * ∑ v : Fin q, E.bankCoordL M a u v := by
  let u₀ : Fin q := Classical.arbitrary _
  obtain ⟨n₀, hn₀⟩ := E.vacStateL_exists_ne M
  have hα := L.atomChartLength_live DL.root
  have key : ∀ a, a < E.dim (E.bankN false M) → E.K.complexEmbedding (E.vacStateL M [a]) =
      (star (vacScaleL (DR := DR) M) * L.codeAtomLength DL.root) *
        E.K.complexEmbedding (∑ v : Fin q, E.bankCoordL M a u₀ v) := by
    intro a ha
    have e1 := E.vacStateL_read M ⟨a, ha⟩
    have e2 := E.bankCoordL_rowRead M ⟨a, ha⟩ u₀
    simp only at e1 e2
    rw [e1, e2, star_mul']
    field_simp
  have hg : ∑ v : Fin q, E.bankCoordL M n₀.val u₀ v ≠ 0 := by
    intro h
    apply hn₀
    apply E.K.complexEmbedding_injective
    rw [key n₀.val n₀.isLt, h, map_zero, mul_zero]
  obtain ⟨σ, hσ⟩ := exists_unit_of_proportional E.K.complexEmbedding_injective
    (fun a => a < E.dim (E.bankN false M)) (fun a => E.vacStateL M [a])
    (fun a => ∑ v : Fin q, E.bankCoordL M a u₀ v) _
    (mul_ne_zero (star_ne_zero.mpr (vacScaleL_ne_zero M)) hα) key n₀.val n₀.isLt hg
  exact ⟨σ, fun a ha u => by rw [hσ a ha, E.bankCoordL_row M a ha u₀ u]⟩

/-- The matrix coordinate `a` of the letter of a current of `Bank_R` at `(u, v)`. -/
def bankCoordR (M : TableBank DL DR true) (a : ℕ) (u v : Fin q) : E.K.K :=
  E.embed (E.bankN true M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (u, v)))

/-- The complex embedding of a right bank coordinate is the matching entry of the probe chart times
the adjoint of the right bank block. -/
theorem bankCoordR_read (M : TableBank DL DR true) (a : Fin (E.dim (E.bankN true M))) (u v : Fin q) :
    E.K.complexEmbedding (E.bankCoordR M a.val u v) =
      (T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root * (E.bankBR M)ᴴ) (u, v)
        (E.coordEquiv (bankKey DL DR true M) a) := by
  rw [E.chartCoordR M, pinChart_conjTranspose_mul]
  have e := E.embed_read (bankKey DL DR true M) (Fin.cast (E.dim_index (bankKey DL DR true M)) a)
    (physicalChannelNumbering (bankShoreColour q true) (u, v))
  simp only [Fin.val_cast] at e
  exact e

/-- The right bank block is a coisometry. -/
theorem bankBR_coiso (M : TableBank DL DR true) : E.bankBR M * (E.bankBR M)ᴴ = 1 := by
  have range := E.range (bankKey DL DR true M)
  have iso := E.iso (bankKey DL DR true M)
  change E.bankJR M * (E.bankJR M)ᴴ = (DR.labelPacketCut M).chart * (DR.labelPacketCut M).chartᴴ at range
  unfold bankBR
  calc (E.bankJR M)ᴴ * (DR.labelPacketCut M).chart * ((E.bankJR M)ᴴ * (DR.labelPacketCut M).chart)ᴴ
      = (E.bankJR M)ᴴ * ((DR.labelPacketCut M).chart * (DR.labelPacketCut M).chartᴴ) * E.bankJR M := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ((E.bankJR M)ᴴ * E.bankJR M) * ((E.bankJR M)ᴴ * E.bankJR M) := by
        rw [← range]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [iso, Matrix.one_mul]

/-- **The matrix coordinates are orthonormal** (Section 14): `Σ_(u v) conj(M_(a')(u, v)) M_a(u, v) = [a' = a]`. -/
theorem bankCoordR_orthonormal (M : TableBank DL DR true) (a' a : ℕ) (ha' : a' < E.dim (E.bankN true M))
    (ha : a < E.dim (E.bankN true M)) :
    ∑ u : Fin q, ∑ v : Fin q, star (E.bankCoordR M a' u v) * E.bankCoordR M a u v = if a' = a then 1 else 0 := by
  apply E.K.complexEmbedding_injective
  let af : Fin (E.dim (E.bankN true M)) := ⟨a', ha'⟩
  let bf : Fin (E.dim (E.bankN true M)) := ⟨a, ha⟩
  change E.K.complexEmbedding (∑ u : Fin q, ∑ v : Fin q, star (E.bankCoordR M af.val u v) * E.bankCoordR M bf.val u v) = _
  simp only [map_sum, map_mul, E.star_emb, E.bankCoordR_read]
  set X := T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root * (E.bankBR M)ᴴ
  have hX : Xᴴ * X = 1 := by
    have jiso := T.carriedAtomProbeChart_isometry (show DR.Label from M).selected.representative
      (show DR.Label from M).selected.iso (show DR.Label from M).selected.coiso DR.root
    calc Xᴴ * X = E.bankBR M * ((T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root)ᴴ *
          T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root) * (E.bankBR M)ᴴ := by
          simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [jiso, Matrix.mul_one, E.bankBR_coiso M]
  have e := congrFun (congrFun hX (E.coordEquiv (bankKey DL DR true M) af)) (E.coordEquiv (bankKey DL DR true M) bf)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.conjTranspose_apply] at e
  rw [e, Matrix.one_apply]
  by_cases h : a' = a
  · have : E.coordEquiv (bankKey DL DR true M) af = E.coordEquiv (bankKey DL DR true M) bf := by
      congr 1; exact Fin.ext h
    simp [this, h]
  · have : E.coordEquiv (bankKey DL DR true M) af ≠ E.coordEquiv (bankKey DL DR true M) bf := fun e' =>
      h (congrArg Fin.val ((E.coordEquiv _).injective e'))
    simp [this, h]

/-- The columns of the probe chart of a current of `Bank_R` on one column colour are orthogonal with squared
norm `q⁻¹` (Section 14: the right chart of the current is an isometry). -/
theorem probeColumnR (M : TableBank DL DR true) (c : Fin q) (m m' : Fin T.split.blockCount) :
    ∑ d : Fin q, star (T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root (d, c) m) *
      T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root (d, c) m' =
        if m = m' then (q : ℂ)⁻¹ else 0 := by
  let Mp := (show DR.Label from M).selected
  have line : T.split.codeAtom DR.root *ᵥ (1 : Fin q → ℂ) = 1 := (DR.line DR.root).trans (ite_eq_left rfl)
  obtain ⟨p, atoms⟩ := T.carriedCurrent_atomPermutation_of_channel DR.control DR.finiteHost DR.root line Mp
  have rightIso := (T.carriedAtomProbeChart_ownPassage_of_components DR.root DR.finiteSite
    Mp.representative Mp.iso p atoms DR.classes DR.size DR.sizeLive DR.sizes DR.average
    Mp.componentPermutation Mp.components).1
  have e := congrFun (congrFun rightIso (m, c)) (m', c)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, checkerboardCurrentRightChart, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, and_true] at e
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr inferInstance).ne'
  have hs : star ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) * ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) =
      (q : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have e' : ∑ d : Fin q, star ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) * ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) *
      (star (T.carriedAtomProbeChart Mp.representative DR.root (d, c) m) *
        T.carriedAtomProbeChart Mp.representative DR.root (d, c) m') = if m = m' then 1 else 0 := by
    rw [← e]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, star_mul']
    ring
  rw [hs, ← Finset.mul_sum] at e'
  split_ifs at e' ⊢ with h
  · exact eq_inv_of_mul_eq_one_right e'
  · exact (mul_eq_zero.mp e').resolve_left hq

/-- **The columns of the matrix coordinates** (Section 14): `Σ_u conj(M_(a')(u, w)) M_a(u, w) = [a' = a] q⁻¹`. -/
theorem bankCoordR_column (M : TableBank DL DR true) (a' a : ℕ) (ha' : a' < E.dim (E.bankN true M))
    (ha : a < E.dim (E.bankN true M)) (w : Fin q) :
    ∑ u : Fin q, star (E.bankCoordR M a' u w) * E.bankCoordR M a u w = if a' = a then (q : E.K.K)⁻¹ else 0 := by
  apply E.K.complexEmbedding_injective
  let af : Fin (E.dim (E.bankN true M)) := ⟨a', ha'⟩
  let bf : Fin (E.dim (E.bankN true M)) := ⟨a, ha⟩
  change E.K.complexEmbedding (∑ u : Fin q, star (E.bankCoordR M af.val u w) * E.bankCoordR M bf.val u w) = _
  simp only [map_sum, map_mul, E.star_emb, E.bankCoordR_read]
  set J := T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root
  set B := E.bankBR M
  let Jw : Matrix (Fin q) (Fin T.split.blockCount) ℂ := fun u g => J (u, w) g
  have hJw : Jwᴴ * Jw = (q : ℂ)⁻¹ • 1 := by
    ext m m'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jw, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [probeColumnR M w m m']
    split_ifs <;> simp
  have step : ∑ u : Fin q, star ((J * Bᴴ) (u, w) (E.coordEquiv (bankKey DL DR true M) af)) *
      (J * Bᴴ) (u, w) (E.coordEquiv (bankKey DL DR true M) bf) =
      (q : ℂ)⁻¹ * (B * Bᴴ) (E.coordEquiv (bankKey DL DR true M) af) (E.coordEquiv (bankKey DL DR true M) bf) := by
    have e : (Jw * Bᴴ)ᴴ * (Jw * Bᴴ) = (q : ℂ)⁻¹ • (B * Bᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Jwᴴ,
        hJw, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    have e' := congrFun (congrFun e (E.coordEquiv (bankKey DL DR true M) af)) (E.coordEquiv (bankKey DL DR true M) bf)
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at e'
    rw [← e']
    rfl
  first | rw [step, E.bankBR_coiso M, Matrix.one_apply] | (rw [step]; dsimp only; rw [E.bankBR_coiso M, Matrix.one_apply])
  by_cases h : a' = a
  · have : E.coordEquiv (bankKey DL DR true M) af = E.coordEquiv (bankKey DL DR true M) bf := by
      congr 1; exact Fin.ext h
    simp [this, h]
  · have : E.coordEquiv (bankKey DL DR true M) af ≠ E.coordEquiv (bankKey DL DR true M) bf := fun e' =>
      h (congrArg Fin.val ((E.coordEquiv _).injective e'))
    simp [this, h]

/-- The row sums of the matrix coordinates in `ℂ` (Section 14): `Σ_v M_a(u, v) = α⁻¹ conj(B(a, root))`. -/
theorem bankCoordR_rowRead (M : TableBank DL DR true) (a : Fin (E.dim (E.bankN true M))) (u : Fin q) :
    E.K.complexEmbedding (∑ v : Fin q, E.bankCoordR M a.val u v) =
      (T.codeAtomLength DR.root)⁻¹ * star (E.bankBR M (E.coordEquiv (bankKey DL DR true M) a) DR.root) := by
  have line : ∀ b, T.split.codeAtom b *ᵥ (1 : Fin q → ℂ) = if b = DR.root then 1 else 0 := DR.line
  simp only [map_sum, E.bankCoordR_read, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, T.carriedCurrent_rowSum DR.root _ (show DR.Label from M).selected.unit line]
  simp

/-- **Every row of a matrix coordinate has the same sum** (Section 14). -/
theorem bankCoordR_row (M : TableBank DL DR true) (a : ℕ) (ha : a < E.dim (E.bankN true M)) (u u' : Fin q) :
    ∑ v : Fin q, E.bankCoordR M a u v = ∑ v : Fin q, E.bankCoordR M a u' v := by
  apply E.K.complexEmbedding_injective
  have e := E.bankCoordR_rowRead M ⟨a, ha⟩
  simp only at e
  rw [e u, e u']

/-- **The flagged vacuum is a unit times the row sums of the coordinates** (for Lemma 14.13). -/
theorem bankVacuumR_row (M : TableBank DL DR true) :
    ∃ σ : E.K.Kˣ, ∀ a, a < E.dim (E.bankN true M) → ∀ u : Fin q,
      E.vacStateR M [a] = σ * ∑ v : Fin q, E.bankCoordR M a u v := by
  let u₀ : Fin q := Classical.arbitrary _
  obtain ⟨n₀, hn₀⟩ := E.vacStateR_exists_ne M
  have hα := T.atomChartLength_live DR.root
  have key : ∀ a, a < E.dim (E.bankN true M) → E.K.complexEmbedding (E.vacStateR M [a]) =
      (star (vacScaleR (DL := DL) M) * T.codeAtomLength DR.root) *
        E.K.complexEmbedding (∑ v : Fin q, E.bankCoordR M a u₀ v) := by
    intro a ha
    have e1 := E.vacStateR_read M ⟨a, ha⟩
    have e2 := E.bankCoordR_rowRead M ⟨a, ha⟩ u₀
    simp only at e1 e2
    rw [e1, e2, star_mul']
    field_simp
  have hg : ∑ v : Fin q, E.bankCoordR M n₀.val u₀ v ≠ 0 := by
    intro h
    apply hn₀
    apply E.K.complexEmbedding_injective
    rw [key n₀.val n₀.isLt, h, map_zero, mul_zero]
  obtain ⟨σ, hσ⟩ := exists_unit_of_proportional E.K.complexEmbedding_injective
    (fun a => a < E.dim (E.bankN true M)) (fun a => E.vacStateR M [a])
    (fun a => ∑ v : Fin q, E.bankCoordR M a u₀ v) _
    (mul_ne_zero (star_ne_zero.mpr (vacScaleR_ne_zero M)) hα) key n₀.val n₀.isLt hg
  exact ⟨σ, fun a ha u => by rw [hσ a ha, E.bankCoordR_row M a ha u₀ u]⟩

end EvenTableLetters

end SymPlGH.Record.Direct
