module

public import SymPlGH.Evaluation.Odd.Structure.FineRightSquareCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# The label-transposed masked passage and its squares on the corner (Lemma 15.16)

Lemma 15.16 (on the corner `pWp (pWp)ᵛ = pK ⊗ End(U Y)` it is `I ⊗ U ĉ U^*`; the left and the right square of
the masked passage with the twist `R_L`; `χ` restricted to `pWp` is the opening of `U c U^*`).

On the corner of the wire, in the coordinates of the masked source `U`, the passage induced by the
S-host is the label transpose `c~(x,z)(y,b) = c(b,y)(z,x)` of the masked passage `c`, and the right
action of the fine algebra is `d ↦ U^* Δ_d U = j_L(d)ᵀ`. For the charged fine crossing,
`c~` is the charged fine crossing with the conjugate state (`chargedFineCrossing_star`).

* `labelTranspose`, `familyTranspose`: `c~` and `J~(d) = J(d)ᵀ`;
* `restrict_conj_swap`: when `conj c(x,z)(y,b) = c(b,z)(y,x)` and `conj J(s,t) = J(t,s)`, the
  compression `R` of the cable of `c` by `J` satisfies `conj R(i,a)(d,l) = R(i,d)(a,l)`;
* `transposed_rightSquare`, `transposed_leftSquare`: the right (left) square of `c~` with the action
  `J~` and the twist `R` is the conjugate of the left (right) square of `c` with `J` and `R`;
* `SupportFinePalette.transposedSquares`: both squares of `c~` with the twist `R_L` at the fine palette
  of a support pair, with `R_L` unitary.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {Y D D' : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] [Fintype D']
  [DecidableEq D']

/-- **The label transpose of a passage**: `c~(x,z)(y,b) = c(b,y)(z,x)`. -/
def labelTranspose (c : Matrix (Y × D) (D × Y) ℂ) : Matrix (Y × D) (D × Y) ℂ :=
  Matrix.of fun xz yb => c (yb.2, yb.1) (xz.2, xz.1)

/-- **The transposed family**: `J~(s,t) l = J(t,s) l`, the transposes of the matrices `J(l)`. -/
def familyTranspose (J : Matrix (Y × Y) D' ℂ) : Matrix (Y × Y) D' ℂ :=
  Matrix.of fun st l => J (st.2, st.1) l

/-- The entries of the cable of a passage through `End(Y)` with its genuine mate. -/
theorem endCable_apply (c : Matrix (Y × D) (D × Y) ℂ) (x x' p q : Y) (a d : D) :
    reverseEndPassage (checkerboardMatePassage c) ((x, x'), a) (d, (p, q)) =
      ∑ h, c (x, h) (d, p) * c (q, h) (a, x') := by
  rw [reverseEndPassage, checkerboardMatePassage_mate, successiveCarrierPassage_apply]
  rfl

/-- The entries of the compression of the cable. -/
theorem restrictEndCable_apply (c : Matrix (Y × D) (D × Y) ℂ) (J : Matrix (Y × Y) D' ℂ) (i l : D')
    (a d : D) :
    restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)) (i, a) (d, l) =
      ∑ p, ∑ q, ∑ u, ∑ v, ∑ h, star (J (u, v) i) * (c (u, h) (d, p) * c (q, h) (a, v)) * J (p, q) l := by
  simp only [restrictProbePassage, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply,
    Fintype.sum_prod_type, passageBlock, endCable_apply, Finset.sum_mul, Finset.mul_sum]

variable {c : Matrix (Y × D) (D × Y) ℂ} {J : Matrix (Y × Y) D' ℂ}

/-- **Swapping the passing labels of the compressed cable conjugates it**, for a passage whose
conjugate is its transpose in the passed space and a family of self-adjoint matrices. -/
theorem restrict_conj_swap (hc : ∀ x z y b, star (c (x, z) (y, b)) = c (b, z) (y, x))
    (hJ : ∀ s t l, star (J (s, t) l) = J (t, s) l) (i : D') (a d : D) (l : D') :
    star (restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)) (i, a) (d, l)) =
      restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)) (i, d) (a, l) := by
  rw [restrictEndCable_apply, restrictEndCable_apply]
  simp only [star_sum, star_mul', hc, hJ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun h _ => ?_
  ring

/-- **The right square of the label transpose** (Lemma 15.16): the conjugate of the left square of
`c`, with the same twist. -/
theorem transposed_rightSquare (hc : ∀ x z y b, star (c (x, z) (y, b)) = c (b, z) (y, x))
    (hJ : ∀ s t l, star (J (s, t) l) = J (t, s) l)
    (hL : ∀ (x : Y) (z d : D) (l : D') (t : Y), ∑ s, c (x, z) (d, s) * J (s, t) l =
      ∑ i, ∑ a, ∑ x', J (x, x') i * c (x', z) (a, t) *
        restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)) (i, a) (d, l))
    (x : Y) (a d : D) (l : D') (t : Y) :
    ∑ s, labelTranspose c (x, a) (d, s) * familyTranspose J (s, t) l =
      ∑ i, ∑ z, ∑ x', familyTranspose J (x, x') i *
        restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)) (i, a) (z, l) *
          labelTranspose c (x', z) (d, t) := by
  have h := congrArg star (hL x d a l t)
  simp only [star_sum, star_mul', hc, hJ, restrict_conj_swap hc hJ] at h
  simp only [labelTranspose, familyTranspose, Matrix.of_apply]
  calc ∑ s, c (s, d) (a, x) * J (t, s) l = ∑ s, c (s, d) (a, x) * J (t, s) l := rfl
    _ = _ := h
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ =>
        Finset.sum_congr rfl fun x' _ => by ring

/-- **The left square of the label transpose** (Lemma 15.16): the conjugate of the right square of
`c`, with the same twist. -/
theorem transposed_leftSquare (hc : ∀ x z y b, star (c (x, z) (y, b)) = c (b, z) (y, x))
    (hJ : ∀ s t l, star (J (s, t) l) = J (t, s) l)
    (hR : ∀ (x : Y) (a d : D) (l : D') (t : Y), ∑ s, c (x, a) (d, s) * J (s, t) l =
      ∑ i, ∑ z, ∑ x', J (x, x') i *
        restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)) (i, a) (z, l) *
          c (x', z) (d, t))
    (x : Y) (z d : D) (l : D') (t : Y) :
    ∑ s, labelTranspose c (x, z) (d, s) * familyTranspose J (s, t) l =
      ∑ i, ∑ a, ∑ x', familyTranspose J (x, x') i * labelTranspose c (x', z) (a, t) *
        restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)) (i, a) (d, l) := by
  have h := congrArg star (hR x d z l t)
  simp only [star_sum, star_mul', hc, hJ, restrict_conj_swap hc hJ] at h
  simp only [labelTranspose, familyTranspose, Matrix.of_apply]
  refine h.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun x' _ => by ring)

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

namespace MaskedDoubleHadamardForm

variable {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)

/-- The entries of the charged fine crossing. -/
theorem chargedFineCrossing_entry (w : S → ℂ) (x z y b : S) :
    F.chargedFineCrossing w (x, z) (y, b) =
      w x * ((Fintype.card S : ℂ)⁻¹ * (F.columnFactor C.referenceClass y x *
        star (F.columnFactor C.referenceClass y b)) *
        star (F.columnFactor C.referenceClass z x * star (F.columnFactor C.referenceClass z b))) *
      star (w b) := by
  change passageBlock (F.chargedFineCrossing w) z y x b = _
  rw [chargedFineCrossing, transportCodePassage_block]
  simp only [diagonal_conjTranspose, mul_diagonal, diagonal_mul, passageBlock,
    checkerboardSourceCrossing, of_apply, checkerboardEncoderPhase_apply, transpose_apply, Pi.star_apply]

/-- **The conjugate of the charged fine crossing is its transpose in the passed space.** -/
theorem chargedFineCrossing_star_entry (w : S → ℂ) (x z y b : S) :
    star (F.chargedFineCrossing w (x, z) (y, b)) = F.chargedFineCrossing w (b, z) (y, x) := by
  rw [F.chargedFineCrossing_entry, F.chargedFineCrossing_entry]
  simp only [star_mul', star_star, star_inv₀, star_natCast]
  ring

/-- **The label transpose of the charged fine crossing is the crossing with the conjugate state.** -/
theorem labelTranspose_chargedFineCrossing (w : S → ℂ) :
    labelTranspose (F.chargedFineCrossing w) = F.chargedFineCrossing (star w) := by
  ext ⟨x, z⟩ ⟨y, b⟩
  simp only [labelTranspose, of_apply]
  rw [F.chargedFineCrossing_entry, F.chargedFineCrossing_entry]
  simp only [Pi.star_apply, star_star, star_mul']
  ring

/-- The fine end inclusion consists of self-adjoint matrices. -/
theorem referenceSourceEndInclusion_star (s t l : S) :
    star (F.referenceSourceEndInclusion (s, t) l) = F.referenceSourceEndInclusion (t, s) l := by
  rw [F.referenceSourceEndInclusion_apply, F.referenceSourceEndInclusion_apply, star_mul', star_star,
    mul_comm]

end MaskedDoubleHadamardForm

/-- **`R_L` is unitary at the fine palette of a support pair** (Lemma 15.16): the compression of the
cable of the masked passage by the fine end inclusion is the exchange of the paid fine self-passage. -/
theorem SupportFinePalette.restrict_unitary {T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let V := FR.referenceSourceEndInclusion
    let RL := restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c))
    RLᴴ * RL = 1 ∧ RL * RLᴴ = 1 := by
  intro w c V RL
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, hL, hR, readL, readR, maskR, placedMaskR, readMaskR, fieldR, placedFieldR, offR, unitR, maskL,
    placedMaskL, readMaskL, fieldL, placedFieldL, offL, unitL⟩ := X
  subst core
  let _ : Nonempty S := ⟨CR.anchor⟩
  have flat (s : S) : star (w s) * w s = 1 := by
    apply unitR
    apply (CR.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  obtain ⟨G⟩ := nonempty_placedMaskedReturn (R := R) common periodic maskR placedMaskR S readMaskR
  obtain ⟨QL⟩ := G.nonempty_fineClassProjection CR FR hadamard M edge left right
  have wire := R.paid_neutralRightBankIdentity M (Fin.pos CR.anchor.val) power hadamard
  obtain ⟨Xr, hXr, -, -⟩ := QL.exists_paidFineSelfPassage FR hadamard M power edge left right conj keep
    placedMaskR readMaskR placedFieldR offR flat wire (finite _)
  have hRL : RL = Xr.exchange := hXr.symm
  rw [hRL]
  exact ⟨Xr.iso, Xr.coiso⟩

/-- **The two squares of the label-transposed masked passage** at the fine palette of a support pair
(Lemma 15.16): `c~ = chargedFineCrossing (star w)` satisfies the right and the left square with
the transposed fine end inclusion `j_L(d)ᵀ` and the twist `R_L` (the compression of the cable of
`c = chargedFineCrossing w` by `j_L`). -/
theorem SupportFinePalette.transposedSquares {T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let ct := FR.chargedFineCrossing (star w)
    let V := FR.referenceSourceEndInclusion
    let Vt := familyTranspose V
    let RL := restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c))
    (∀ (x a d l t : S), ∑ s, ct (x, a) (d, s) * Vt (s, t) l =
      ∑ i, ∑ z, ∑ x', Vt (x, x') i * RL (i, a) (z, l) * ct (x', z) (d, t)) ∧
    (∀ (x z d l t : S), ∑ s, ct (x, z) (d, s) * Vt (s, t) l =
      ∑ i, ∑ a, ∑ x', Vt (x, x') i * ct (x', z) (a, t) * RL (i, a) (d, l)) := by
  intro w c ct V Vt RL
  have _ : Nonempty S := ⟨CR.anchor⟩
  have flat (s : S) : star (w s) * w s = 1 := by
    apply X.unitR
    apply (CR.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  have hct : ct = labelTranspose c := (FR.labelTranspose_chargedFineCrossing w).symm
  have hc := FR.chargedFineCrossing_star_entry w
  have hJ := FR.referenceSourceEndInclusion_star
  have rsq := X.rightSquare CR FR
  have hleft : ∀ (x : S) (z d l : S) (t : S), ∑ s, c (x, z) (d, s) * V (s, t) l =
      ∑ i, ∑ a, ∑ x', V (x, x') i * c (x', z) (a, t) * RL (i, a) (d, l) :=
    leftSquare_of_restrict_isometry (FR.chargedFineCrossing_blocks w flat) V
      FR.referenceSourceEndInclusion_isometry (X.restrict_unitary CR FR).1
  rw [hct]
  exact ⟨transposed_rightSquare hc hJ hleft, transposed_leftSquare hc hJ rsq⟩

/-- **The corner action in the coordinates of the masked source is the transposed fine end
inclusion**: `U^* Δ_d U = j_L(d)ᵀ`. -/
theorem MaskedDoubleHadamardForm.fineSourceCorner_eq_transpose {C : MaskedHadamardClassNumbering H S}
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (d : S) :
    C.fineSourceCorner d = Matrix.of fun s t => familyTranspose F.referenceSourceEndInclusion (s, t) d := by
  have e := F.endInclusion_eq_conjSource hadamard d
  ext s t
  have et := congrFun (congrFun e t) s
  simp only [Matrix.of_apply] at et
  simp only [familyTranspose, Matrix.of_apply, et, MaskedHadamardClassNumbering.fineSourceCorner,
    MaskedHadamardClassNumbering.classDiagonal, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply,
    star_star, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

end SymPlGH.TwoSorted
