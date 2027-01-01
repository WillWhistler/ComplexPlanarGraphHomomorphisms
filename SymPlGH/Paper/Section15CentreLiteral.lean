module

public import SymPlGH.Evaluation.Odd.Fine.CentreRealization
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre code realized from a carrier that passes the centre unchanged

Let `Y₀` be a carrier of the fine codes and `emb : Y₀ → I` an isometry onto a space of points (the span of the units
of the summands of the grade-zero algebra). If every block of the passage of every fine code through `Y₀` acts on the
points as the corresponding block of the literal exchange, `R_(a b) emb = δ_(a b) emb`, then:

* the passages keep the range of the points, and their restriction to the points is the literal exchange
  (`restrict_eq_literal_of_literalOnPoints`);
* the data form a realization of the centre code over the fine codes (`centreRealizationOfLiteral`): the mixed
  crossings of the fine codes with the centre code are literal, so they are magic arrays fixing both units and their
  blocks commute.

A passage of `Y₀` through a further carrier of the fine codes that carries every point across unchanged,
`c (emb ⊗ 1) = (1 ⊗ emb) X`, `X` the literal exchange (the summands of the grade-zero algebra are passed unchanged
by every string of fine classes), keeps the range of the points, compresses there to the literal exchange
(`passCompress_eq_literal`), and so gives a half-passage of the centre code through the carrier
(`centrePassOfLiteral`), once it is unitary, braided with the passages of the fine codes and carries the COPY of
the carrier.

When the passages of the fine codes through `Y₀` are graded by translations of an abelian group, a block depending
on the two points only through their difference `e y - e x`, the condition holds as soon as the points have grade
zero (`literalOnPoints_of_translation`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SymPlGH.TwoSorted.SupportFinePalette H S T}
  {CR : SymPlGH.TwoSorted.MaskedHadamardClassNumbering H S}
  {CL : SymPlGH.TwoSorted.MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

section Carrier

variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀] (car : d.codeFamily.Carrier Y₀)
  {I : Type} [Fintype I] [DecidableEq I] (emb : Matrix Y₀ I ℂ)

/-- **Every fine code passes the points unchanged**: each block of its passage through `Y₀` acts on the points as the
block of the literal exchange. -/
def LiteralOnPoints : Prop :=
  ∀ s (a b : d.codeFamily.X s), passageBlock (car.pass s) a b * emb = if a = b then emb else 0

variable {car emb}

/-- **The points have grade zero for passages graded by translations**: if each block of the passage of a code
through `Y₀` is a matrix `Π_(e a - e b)` depending only on the difference of the two points, and `Π_g` fixes the
points for `g = 0` and kills them otherwise, the codes pass the points unchanged. -/
theorem literalOnPoints_of_translation {G : Type} [AddCommGroup G] [DecidableEq G] (e : ∀ s, d.codeFamily.X s ≃ G)
    (Pi : ∀ _ : Bool, G → Matrix Y₀ Y₀ ℂ)
    (h : ∀ s (a b : d.codeFamily.X s), passageBlock (car.pass s) a b = Pi s (e s a - e s b))
    (hPi : ∀ s g, Pi s g * emb = if g = 0 then emb else 0) : LiteralOnPoints car emb := by
  intro s a b
  rw [h, hPi]
  have hiff : e s a - e s b = 0 ↔ a = b := ⟨fun h0 => (e s).injective (sub_eq_zero.mp h0),
    fun hab => by rw [hab, sub_self]⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- **The passages keep the range of the points.** -/
theorem keep_of_literalOnPoints (hlit : LiteralOnPoints car emb) (s : Bool) :
    car.pass s * ((1 : Matrix (d.codeFamily.X s) (d.codeFamily.X s) ℂ) ⊗ₖ (emb * embᴴ)) =
      ((emb * embᴴ) ⊗ₖ (1 : Matrix (d.codeFamily.X s) (d.codeFamily.X s) ℂ)) * car.pass s := by
  refine (matrixCarrierNaturality_iff_block (car.pass s) (car.pass s) (emb * embᴴ)).mpr fun a b => ?_
  have hl : embᴴ * passageBlock (car.pass s) a b = if a = b then embᴴ else 0 := by
    have e1 := congrArg conjTranspose (hlit s a b)
    rw [conjTranspose_mul, (car.magic s).hermitian a b] at e1
    rw [e1]
    split_ifs <;> simp
  rw [← Matrix.mul_assoc, hlit s a b, Matrix.mul_assoc, hl]
  split_ifs <;> simp

/-- **On the points the passage of a fine code is the literal exchange.** -/
theorem restrict_eq_literal_of_literalOnPoints (emb_iso : embᴴ * emb = 1) (hlit : LiteralOnPoints car emb)
    (s : Bool) :
    restrictProbePassage emb (car.pass s) = coordinateCodeExchange (D := d.codeFamily.X s) (X := I) := by
  ext ⟨i, a⟩ ⟨b, j⟩
  change (embᴴ * passageBlock (car.pass s) a b * emb) i j = _
  rw [Matrix.mul_assoc, hlit s a b]
  rw [coordinateCodeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id,
    Matrix.one_apply]
  split_ifs with hab hp hp
  · have hij : i = j := (Prod.ext_iff.mp hp).2
    rw [emb_iso, hij, Matrix.one_apply_eq]
  · rw [emb_iso, Matrix.one_apply_ne fun hij => hp (Prod.ext hab hij)]
  · exact absurd (Prod.ext_iff.mp hp).1 hab
  · rw [Matrix.mul_zero, Matrix.zero_apply]

theorem restrict_block_of_literalOnPoints (emb_iso : embᴴ * emb = 1) (hlit : LiteralOnPoints car emb)
    (s : Bool) (a b : d.codeFamily.X s) :
    passageBlock (restrictProbePassage emb (car.pass s)) a b = if a = b then 1 else 0 := by
  rw [restrict_eq_literal_of_literalOnPoints emb_iso hlit, literal_block]

theorem restrict_adjoint_block_of_literalOnPoints (emb_iso : embᴴ * emb = 1) (hlit : LiteralOnPoints car emb)
    (s : Bool) (a b : I) :
    passageBlock (restrictProbePassage emb (car.pass s))ᴴ a b = if a = b then 1 else 0 := by
  rw [restrict_eq_literal_of_literalOnPoints emb_iso hlit, literal_adjoint, literal_block]

variable (car emb)

/-- **The centre code realized over the fine codes from a carrier passing the points unchanged.** -/
def centreRealizationOfLiteral (emb_iso : embᴴ * emb = 1) (hlit : LiteralOnPoints car emb) :
    FineCodeData.CentreRealization d where
  Y₀ := Y₀
  car := car
  I := I
  emb := emb
  emb_iso := emb_iso
  keep_car := keep_of_literalOnPoints hlit
  magic_mix s := by
    rw [restrict_eq_literal_of_literalOnPoints emb_iso hlit, literal_adjoint]
    exact literal_magic
  unitFlip_mix s a b := by
    rw [restrict_block_of_literalOnPoints emb_iso hlit]
    split_ifs <;> simp
  unitFlip_mix_adj s a b := by
    rw [restrict_adjoint_block_of_literalOnPoints emb_iso hlit]
    split_ifs
    · funext x
      simp only [Matrix.mulVec, dotProduct, mul_one]
      rw [Finset.sum_eq_single x (fun i _ hi => Matrix.one_apply_ne (Ne.symm hi))
        (fun h => absurd (Finset.mem_univ x) h), Matrix.one_apply_eq]
    · exact Matrix.zero_mulVec _
  comm_mix s a c b e := by
    rw [restrict_adjoint_block_of_literalOnPoints emb_iso hlit, restrict_adjoint_block_of_literalOnPoints emb_iso hlit]
    simp only [ite_mul, mul_ite, Matrix.mul_one, Matrix.mul_zero]
    split_ifs <;> rfl

/-- **The centre code realized over the fine codes from a carrier keeping the points** (step 15.p.4): the passages
of the fine codes keep the range of the points, and on the points they are magic arrays in both orientations
fixing both units, with commuting blocks in the orientation of the points. -/
def centreRealizationOfPoints (emb_iso : embᴴ * emb = 1)
    (keep : ∀ s (a b : d.codeFamily.X s), passageBlock (car.pass s) a b * (emb * embᴴ) =
      (emb * embᴴ) * passageBlock (car.pass s) a b)
    (magic : ∀ s, CheckerboardBlockProjections (restrictProbePassage emb (car.pass s))ᴴ)
    (unitFlip : ∀ s (a b : d.codeFamily.X s), passageBlock (restrictProbePassage emb (car.pass s)) a b *ᵥ
      (fun _ : I => (1 : ℂ)) = if a = b then (fun _ : I => (1 : ℂ)) else 0)
    (unitFlip_adj : ∀ s (a b : I), passageBlock (restrictProbePassage emb (car.pass s))ᴴ a b *ᵥ
      (fun _ : d.codeFamily.X s => (1 : ℂ)) = if a = b then (fun _ : d.codeFamily.X s => (1 : ℂ)) else 0)
    (comm : ∀ s (a c b e : I), passageBlock (restrictProbePassage emb (car.pass s))ᴴ a c *
      passageBlock (restrictProbePassage emb (car.pass s))ᴴ b e =
        passageBlock (restrictProbePassage emb (car.pass s))ᴴ b e *
          passageBlock (restrictProbePassage emb (car.pass s))ᴴ a c) :
    FineCodeData.CentreRealization d where
  Y₀ := Y₀
  car := car
  I := I
  emb := emb
  emb_iso := emb_iso
  keep_car s := (matrixCarrierNaturality_iff_block (car.pass s) (car.pass s) (emb * embᴴ)).mpr (keep s)
  magic_mix := magic
  unitFlip_mix := unitFlip
  unitFlip_mix_adj := unitFlip_adj
  comm_mix := comm

theorem centreRealizationOfLiteral_I (emb_iso : embᴴ * emb = 1) (hlit : LiteralOnPoints car emb) :
    (centreRealizationOfLiteral car emb emb_iso hlit).I = I := rfl

theorem centreRealizationOfLiteral_mix (emb_iso : embᴴ * emb = 1) (hlit : LiteralOnPoints car emb) (s : Bool) :
    (centreRealizationOfLiteral car emb emb_iso hlit).mix s =
      coordinateCodeExchange (D := d.codeFamily.X s) (X := I) :=
  restrict_eq_literal_of_literalOnPoints emb_iso hlit s

end Carrier

section Pass

variable {Y₀ Xc I : Type} [Fintype Y₀] [DecidableEq Y₀] [Fintype Xc] [DecidableEq Xc] [Fintype I] [DecidableEq I]
  {emb : Matrix Y₀ I ℂ} {c : Matrix (Xc × Y₀) (Y₀ × Xc) ℂ}

/-- The passage carries the points across: from `c (emb ⊗ 1) = (1 ⊗ emb) X` and unitarity, `(1 ⊗ embᴴ) c = X (embᴴ ⊗ 1)`. -/
theorem compress_left_of_pointsPass (iso : cᴴ * c = 1)
    (hz : c * (emb ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      ((1 : Matrix Xc Xc ℂ) ⊗ₖ emb) * coordinateCodeExchange (D := I) (X := Xc)) :
    ((1 : Matrix Xc Xc ℂ) ⊗ₖ embᴴ) * c =
      coordinateCodeExchange (D := I) (X := Xc) * (embᴴ ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
  have h1 : emb ⊗ₖ (1 : Matrix Xc Xc ℂ) =
      cᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ emb) * coordinateCodeExchange (D := I) (X := Xc) := by
    rw [Matrix.mul_assoc, ← hz, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  have h2 : (emb ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (coordinateCodeExchange (D := I) (X := Xc))ᴴ =
      cᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ emb) := by
    rw [h1, Matrix.mul_assoc, literal_unitary.2, Matrix.mul_one]
  have h3 := congrArg conjTranspose h2
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one] at h3
  exact h3.symm

/-- **A passage carrying the points across keeps their range.** -/
theorem keep_of_pointsPass (iso : cᴴ * c = 1)
    (hz : c * (emb ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      ((1 : Matrix Xc Xc ℂ) ⊗ₖ emb) * coordinateCodeExchange (D := I) (X := Xc)) :
    MatrixPassNatural c c (emb * embᴴ) := by
  unfold MatrixPassNatural
  have k1 : (emb * embᴴ) ⊗ₖ (1 : Matrix Xc Xc ℂ) = (emb ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (embᴴ ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have k2 : (1 : Matrix Xc Xc ℂ) ⊗ₖ (emb * embᴴ) = ((1 : Matrix Xc Xc ℂ) ⊗ₖ emb) * ((1 : Matrix Xc Xc ℂ) ⊗ₖ embᴴ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [k1, k2, ← Matrix.mul_assoc, hz, Matrix.mul_assoc, Matrix.mul_assoc, compress_left_of_pointsPass iso hz]

/-- **A passage carrying the points across compresses on them to the literal exchange.** -/
theorem passCompress_eq_literal (emb_iso : embᴴ * emb = 1) (hz : c * (emb ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      ((1 : Matrix Xc Xc ℂ) ⊗ₖ emb) * coordinateCodeExchange (D := I) (X := Xc)) :
    passCompress emb c = coordinateCodeExchange (D := I) (X := Xc) := by
  unfold passCompress
  rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, emb_iso,
    Matrix.one_kronecker_one, Matrix.one_mul]

variable {Z : FineCodeData.CentreRealization d} {Pq : d.codeFamily.Carrier Xc}

/-- **The half-passage of the centre code through a carrier that passes the points unchanged.** -/
def centrePassOfLiteral (c : Matrix (Xc × Z.Y₀) (Z.Y₀ × Xc) ℂ) (iso : cᴴ * c = 1) (coiso : c * cᴴ = 1)
    (braid_code : ∀ s, ProbeHalfBraid (Z.car.pass s) (Pq.pass s) c)
    (magic : CarrierMagic c) (rowUnit : CarrierRowUnit c)
    (hz : c * (Z.emb ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      ((1 : Matrix Xc Xc ℂ) ⊗ₖ Z.emb) * coordinateCodeExchange (D := Z.I) (X := Xc)) :
    Z.Pass Xc Pq where
  c := c
  iso := iso
  coiso := coiso
  keep := keep_of_pointsPass iso hz
  braid_code := braid_code
  magic := magic
  rowUnit := rowUnit
  magic_pts := by
    rw [passCompress_eq_literal Z.emb_iso hz]
    exact literal_magic
  comm_pts a e b f := by
    rw [passCompress_eq_literal Z.emb_iso hz, literal_block, literal_block]
    split_ifs <;> simp

theorem centrePassOfLiteral_zpass (c : Matrix (Xc × Z.Y₀) (Z.Y₀ × Xc) ℂ) (iso : cᴴ * c = 1) (coiso : c * cᴴ = 1)
    (braid_code : ∀ s, ProbeHalfBraid (Z.car.pass s) (Pq.pass s) c)
    (magic : CarrierMagic c) (rowUnit : CarrierRowUnit c)
    (hz : c * (Z.emb ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      ((1 : Matrix Xc Xc ℂ) ⊗ₖ Z.emb) * coordinateCodeExchange (D := Z.I) (X := Xc)) :
    (centrePassOfLiteral c iso coiso braid_code magic rowUnit hz).zpass =
      coordinateCodeExchange (D := Z.I) (X := Xc) :=
  passCompress_eq_literal Z.emb_iso hz

end Pass

end SymPlGH.Paper.Section15
