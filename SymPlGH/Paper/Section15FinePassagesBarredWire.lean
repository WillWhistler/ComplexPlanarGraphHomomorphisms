module

public import SymPlGH.Paper.Section15FinePassagesSupportWire
public import SymPlGH.Evaluation.Odd.Structure.FineTransposedPassage
public import SymPlGH.Problem.CurrentDoubledProbe

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.26 (iii) with the cable crossing `Y` first

At the fine palette of a support pair, with the class chart `C` of the rows on `S`, its form `F` and the flat
field `w` of the palette on the support, Lemma 15.26 (iii) reads with the data of the text:

* `Y` is the wire on the support at the current `-p` (its dual `Y^∨` at `p`);
* `c = F.chargedFineCrossing (star w)` is the passage of `F_L` through `Y` with the entries of the text,
  realisable, with magic arrays of projections, for which the weight `star w` is transparent;
* `ȷ = familyTranspose F.referenceSourceEndInclusion`, `ȷ(e_φ) = C^* P_φ C`, is the projection onto the unit
  vector `s ↦ |S|^{-1/2} conj Ψ(φ, s)`, a realisable isometric homomorphism for the entrywise product;
* `ĉ = fineEndPass c`, `ĉ(e_φ ⊗ Z) = ∑_{φ₁, φ'} π_{φ₁ φ} Z π_{φ₁ φ'} ⊗ e_{φ'}`, is realisable through
  `End(Y) = Y ⊗ Y^∨`, keeps the range of `ȷ`, and satisfies `ĉ (1 ⊗ ȷ) = (ȷ ⊗ 1) R`, where `R` is the
  self-passage of `F_L`; hence `R = (ȷ^* ⊗ 1) ĉ (1 ⊗ ȷ)` (`lemma_15_26_iii_barred`).

The intertwining comes from the square of `c` with the twist `R` (`SupportFinePalette.transposedSquares`):
right multiplication by `π_{z f}` and the two resolutions of the blocks give
`∑_z π_{z d} ȷ(e_l) π_{z f} = ∑_i R(i, f; d, l) ȷ(e_i)` (`passageSquare_sandwich`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

/-! ### The sandwich of a square -/

section Sandwich

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]

/-- **The sandwich of a square**: if a passage `B` with magic arrays of projections satisfies
`π_{z d} J_l = ∑_{i, a} R(i, a; d, l) J_i π_{z a}` for every `z`, then
`∑_z π_{z d} J_l π_{z f} = ∑_i R(i, f; d, l) J_i`. -/
theorem passageSquare_sandwich (B : Matrix (Y × D) (D × Y) ℂ) (hb : CheckerboardBlockProjections B)
    (J : D → Matrix Y Y ℂ) (R : Matrix (D × D) (D × D) ℂ) (d l f : D)
    (hs : ∀ z, passageBlock B z d * J l =
      ∑ i, ∑ a, R (i, a) (d, l) • (J i * passageBlock B z a)) :
    ∑ z, passageBlock B z d * J l * passageBlock B z f = ∑ i, R (i, f) (d, l) • J i := by
  have onez (z : D) :
      passageBlock B z d * J l * passageBlock B z f =
        ∑ i, R (i, f) (d, l) • (J i * passageBlock B z f) := by
    rw [hs z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_eq_single f]
    · rw [smul_mul_assoc, Matrix.mul_assoc, hb.rowProduct]
      simp
    · intro a _ ha
      rw [smul_mul_assoc, Matrix.mul_assoc, hb.rowProduct]
      simp [ha]
    · simp
  simp only [onez]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum, ← Finset.mul_sum, hb.columnSum, Matrix.mul_one]

/-- **The cable intertwines the inclusion**: if every square of `B` holds with the family
`J_i = (V(s, t) i)_{s,t}` and the twist `R`, then `ĉ (1 ⊗ V) = (V ⊗ 1) R` for `ĉ = fineEndPass B`. -/
theorem fineEndPass_intertwines (B : Matrix (Y × Y) (Y × Y) ℂ) (hb : CheckerboardBlockProjections B)
    (V : Matrix (Y × Y) Y ℂ) (R : Matrix (Y × Y) (Y × Y) ℂ)
    (hs : ∀ z d l, passageBlock B z d * Matrix.of (fun s t => V (s, t) l) =
      ∑ i, ∑ a, R (i, a) (d, l) • (Matrix.of (fun s t => V (s, t) i) * passageBlock B z a)) :
    fineEndPass B * ((1 : Matrix Y Y ℂ) ⊗ₖ V) = (V ⊗ₖ (1 : Matrix Y Y ℂ)) * R := by
  ext ⟨⟨x, y⟩, a⟩ ⟨d, l⟩
  have sw := passageSquare_sandwich B hb (fun i => Matrix.of fun s t => V (s, t) i) R d l a (hs · d l)
  have key := congrFun (fineEndPass_block B d a (Matrix.of fun s t => V (s, t) l)) (x, y)
  rw [sw] at key
  have lhs : (fineEndPass B * ((1 : Matrix Y Y ℂ) ⊗ₖ V)) ((x, y), a) (d, l) =
      (passageBlock (fineEndPass B) a d *ᵥ entries (Matrix.of fun s t => V (s, t) l)) (x, y) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, passageBlock, entries, Matrix.of_apply]
    rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [lhs, key]
  simp only [entries, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Sandwich

/-! ### The transposed inclusion -/

section Transposed

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)

theorem familyTranspose_isometry :
    (familyTranspose F.referenceSourceEndInclusion)ᴴ * familyTranspose F.referenceSourceEndInclusion = 1 := by
  have h := F.referenceSourceEndInclusion_isometry
  ext i j
  have e := congrFun (congrFun h i) j
  rw [← e]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, familyTranspose, Matrix.of_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem familyTranspose_eq_map_star :
    familyTranspose F.referenceSourceEndInclusion = F.referenceSourceEndInclusion.map star := by
  ext ⟨s, t⟩ l
  simp only [familyTranspose, Matrix.of_apply, Matrix.map_apply]
  exact (F.referenceSourceEndInclusion_star s t l).symm

/-- `ȷ` on matrix coordinates: `v ↦ (fineEndMatrix v)ᵀ = ∑_φ v_φ conj(u_φ) conj(u_φ)^*`. -/
theorem familyTranspose_mulVec (v : S → ℂ) :
    familyTranspose F.referenceSourceEndInclusion *ᵥ v = entries (fineEndMatrix F v)ᵀ := by
  funext ⟨s, t⟩
  have e := congrFun (fineEnd_mulVec F v) (t, s)
  simpa only [Matrix.mulVec, dotProduct, familyTranspose, Matrix.of_apply, entries,
    Matrix.transpose_apply] using e

theorem fineEndMatrix_transpose_mul (u v : S → ℂ) :
    (fineEndMatrix F (u * v))ᵀ = (fineEndMatrix F u)ᵀ * (fineEndMatrix F v)ᵀ := by
  rw [← Matrix.transpose_mul, ← fineEndMatrix_mul, mul_comm]

theorem fineEndMatrix_transpose_one : (fineEndMatrix F 1)ᵀ = 1 := by
  rw [fineEndMatrix_one, Matrix.transpose_one]

theorem fineEndMatrix_transpose_single (φ : S) :
    (fineEndMatrix F (Pi.single φ 1))ᵀ =
      Matrix.vecMulVec (star (fineSupportVector F φ)) (fineSupportVector F φ) := by
  rw [fineEndMatrix_single, Matrix.transpose_vecMulVec]

theorem fineSupportVector_star_orthonormal (φ φ' : S) :
    star (star (fineSupportVector F φ)) ⬝ᵥ star (fineSupportVector F φ') = if φ = φ' then 1 else 0 := by
  rw [star_star, dotProduct_comm, fineSupportVector_orthonormal F φ' φ]
  by_cases e : φ = φ' <;> simp [e, eq_comm]

end Transposed

/-! ### The palette -/

section Palette

variable {q : ℕ}

/-- **The cable through `End(Y)` and the self-passage** at the fine palette of a support pair: for
`c = F.chargedFineCrossing (star w)` and `ȷ = familyTranspose V`, `ĉ (1 ⊗ ȷ) = (ȷ ⊗ 1) R_L`, so that
`R_L = (ȷ^* ⊗ 1) ĉ (1 ⊗ ȷ)`, and `ĉ` keeps the range of `ȷ`. -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.barredCable {H : Matrix (Fin q) (Fin q) ℂ}
    {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let ct := FR.chargedFineCrossing (star w)
    let V := FR.referenceSourceEndInclusion
    let Vt := familyTranspose V
    let RL := restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c))
    fineEndPass ct * ((1 : Matrix S S ℂ) ⊗ₖ Vt) = (Vt ⊗ₖ (1 : Matrix S S ℂ)) * RL ∧
      RL = (Vt ⊗ₖ (1 : Matrix S S ℂ))ᴴ * fineEndPass ct * ((1 : Matrix S S ℂ) ⊗ₖ Vt) ∧
      fineEndPass ct * ((1 : Matrix S S ℂ) ⊗ₖ (Vt * Vtᴴ)) = ((Vt * Vtᴴ) ⊗ₖ (1 : Matrix S S ℂ)) * fineEndPass ct := by
  intro w c ct V Vt RL
  have flat (s : S) : star (w s) * w s = 1 := by
    apply X.unitR
    apply (CR.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  have flatt (s : S) : star ((star w) s) * (star w) s = 1 := by
    simp only [Pi.star_apply, star_star]
    rw [mul_comm]
    exact flat s
  have hb : CheckerboardBlockProjections ct := FR.chargedFineCrossing_blocks (star w) flatt
  have sq := (X.transposedSquares CR FR).2
  have hs : ∀ z d l, passageBlock ct z d * Matrix.of (fun s t => Vt (s, t) l) =
      ∑ i, ∑ a, RL (i, a) (d, l) • (Matrix.of (fun s t => Vt (s, t) i) * passageBlock ct z a) := by
    intro z d l
    ext x t
    have e := sq x z d l t
    simp only [Matrix.mul_apply, passageBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [e]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun x' _ => by ring
  have hTA := fineEndPass_intertwines ct hb Vt RL hs
  have hVt : Vtᴴ * Vt = 1 := familyTranspose_isometry FR
  have hB : (Vt ⊗ₖ (1 : Matrix S S ℂ))ᴴ * (Vt ⊗ₖ (1 : Matrix S S ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hVt,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hT : (fineEndPass ct)ᴴ * fineEndPass ct = 1 := by
    rw [← fineEndPass_eq_reverseEnd]
    exact (reverseEndPassage_blocks hb.matePassage).unitary.1
  have hR : RL * RLᴴ = 1 := (X.restrict_unitary CR FR).2
  have formula : RL = (Vt ⊗ₖ (1 : Matrix S S ℂ))ᴴ * fineEndPass ct * ((1 : Matrix S S ℂ) ⊗ₖ Vt) := by
    rw [Matrix.mul_assoc, hTA, ← Matrix.mul_assoc, hB, Matrix.one_mul]
  refine ⟨hTA, formula, ?_⟩
  set T := fineEndPass ct
  set A := (1 : Matrix S S ℂ) ⊗ₖ Vt
  set B := Vt ⊗ₖ (1 : Matrix S S ℂ)
  have hA : A = Tᴴ * B * RL := by
    rw [Matrix.mul_assoc, ← hTA, ← Matrix.mul_assoc, hT, Matrix.one_mul]
  have hAh : Aᴴ = RLᴴ * Bᴴ * T := by
    rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have eA : (1 : Matrix S S ℂ) ⊗ₖ (Vt * Vtᴴ) = A * Aᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have eB : (Vt * Vtᴴ) ⊗ₖ (1 : Matrix S S ℂ) = B * Bᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [eA, eB, ← Matrix.mul_assoc, hTA, hAh]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc RL RLᴴ, hR, Matrix.one_mul]

/-- **The rows through the support wire, with the data of the text** (Lemma 15.26 (iii), first two clauses, for
`F_L`). At the fine palette of a support pair, with `w` the flat field of the palette on the support `S`, `p` its
port current and the weight `star w` of the text:

* the wire `Y` (chart `JR = K * C.referenceMaskInclusion`, current `-p`) and its dual `Y^∨` (current `p`,
  of grade `p.2 = 1`) carry realisable identities;
* `c = F.chargedFineCrossing (star w)` is a realisable unitary passage of `F_L` through `Y` whose entries form
  magic arrays of orthogonal projections, and `star w` is transparent to it;
* `ȷ = familyTranspose F.referenceSourceEndInclusion` is realisable into `End(Y) = Y ⊗ Y^∨` up to the nonzero
  factor `referenceSourceEndScale`, an isometry, with `ȷ(e_φ) = C^* P_φ C` (`fineSourceCorner`), the
  projection onto the unit vector `conj u_φ`, `u_φ(s) = |S|^{-1/2} Ψ(φ, s)`, and on matrix coordinates the
  homomorphism `v ↦ (fineEndMatrix v)ᵀ` for the entrywise product;
* the passage `ĉ = fineEndPass c` through `End(Y)` is realisable, acts by
  `ĉ(e_φ ⊗ Z) = ∑_{φ₁, φ'} π_{φ₁ φ} Z π_{φ₁ φ'} ⊗ e_{φ'}`, and keeps the range of `ȷ`. -/
def _root_.SymPlGH.TwoSorted.SupportFinePalette.FineSupportWireBarred {H : Matrix (Fin q) (Fin q) ℂ}
    {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) : Prop :=
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing (star w)
    let V := familyTranspose FR.referenceSourceEndInclusion
    let JL := physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)
    let JR := physicalPinChart (controlEmbedding q q) * CR.referenceMaskInclusion
    let J := orderedProductChart JR JR
    let p : X.palette.PortCurrent := X.placedFieldR.gadget.portCurrent 0
    let cur := fun x : X.palette.PortCurrent => fun _ : Fin 1 => x
    let ls := fun _ : Fin 1 => false
    let rs := fun _ : Fin 1 => true
    -- the wire `Y` and its dual
    p.2 = 1 ∧
    (1 : Matrix S S ℂ) ∈ X.palette.currentCodeMapBank rs rs (cur (-p)) (cur (-p)) JR JR ∧
    (1 : Matrix S S ℂ) ∈ X.palette.currentCodeMapBank rs rs (cur p) (cur p) JR JR ∧
    -- the passage `c` of `F_L` through `Y`
    c ∈ X.palette.currentCodeMapBank (Fin.append ls rs) (Fin.append rs ls)
      (Fin.append (cur 0) (cur (-p))) (Fin.append (cur (-p)) (cur 0)) (orderedProductChart JL JR)
      (orderedProductChart JR JL) ∧
    cᴴ * c = 1 ∧ c * cᴴ = 1 ∧ CheckerboardBlockProjections c ∧
    (∀ φ φ', passageBlock c φ' φ *ᵥ star w = if φ' = φ then star w else 0) ∧
    (∀ s, star ((star w) s) * (star w) s = 1) ∧
    -- the homomorphism `ȷ`
    MaskedDoubleHadamardForm.referenceSourceEndScale CR ≠ 0 ∧
    MaskedDoubleHadamardForm.referenceSourceEndScale CR • V ∈ X.palette.currentCodeMapBank ls (Fin.append rs rs)
      (cur 0) (Fin.append (cur (-p)) (cur p)) JL J ∧
    Vᴴ * V = 1 ∧
    (∀ φ, CR.fineSourceCorner φ = Matrix.of fun s t => V (s, t) φ) ∧
    (∀ v, V *ᵥ v = entries (fineEndMatrix FR v)ᵀ) ∧
    (∀ u v, (fineEndMatrix FR (u * v))ᵀ = (fineEndMatrix FR u)ᵀ * (fineEndMatrix FR v)ᵀ) ∧
    (fineEndMatrix FR 1)ᵀ = 1 ∧
    (∀ φ, (fineEndMatrix FR (Pi.single φ 1))ᵀ =
      Matrix.vecMulVec (star (fineSupportVector FR φ)) (fineSupportVector FR φ)) ∧
    (∀ φ φ', star (star (fineSupportVector FR φ)) ⬝ᵥ star (fineSupportVector FR φ') =
      if φ = φ' then 1 else 0) ∧
    -- the passage `ĉ` through `End(Y)`
    fineEndPass c ∈ X.palette.currentCodeMapBank (Fin.append ls (Fin.append rs rs)) (Fin.append (Fin.append rs rs) ls)
      (Fin.append (cur 0) (Fin.append (cur (-p)) (cur p))) (Fin.append (Fin.append (cur (-p)) (cur p)) (cur 0))
      (orderedProductChart JL J) (orderedProductChart J JL) ∧
    (∀ φ φ' (Z : Matrix S S ℂ), passageBlock (fineEndPass c) φ' φ *ᵥ entries Z =
      entries (∑ φ₁, passageBlock c φ₁ φ * Z * passageBlock c φ₁ φ')) ∧
    fineEndPass c * ((1 : Matrix S S ℂ) ⊗ₖ (V * Vᴴ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix S S ℂ)) * fineEndPass c

set_option maxHeartbeats 3000000 in
/-- **Lemma 15.26 (iii), the support wire, the passage `c`, the homomorphism `ȷ` and the passage `ĉ`** for the
fine classes of rows, with the data of the text (`SupportFinePalette.FineSupportWireBarred`). -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.fineSupportWireBarred {H : Matrix (Fin q) (Fin q) ℂ}
    {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) :
    X.FineSupportWireBarred CR FR := by
  unfold SupportFinePalette.FineSupportWireBarred
  intro w ct Vt JL JR J p cur ls rs
  obtain ⟨grade, rightWire, rightDual, cMem, -, -, -, -, flat, tLive, split, -, -, -, -, -, -, -, -, -⟩ :=
    X.fineSupportWire CR FR
  obtain ⟨-, -, range⟩ := X.barredCable CR FR
  have hadamard : H.IsHadamard := X.core ▸ X.hadamard
  let c := FR.chargedFineCrossing w
  have flatt (s : S) : star ((star w) s) * (star w) s = 1 := by
    simp only [Pi.star_apply, star_star]
    rw [mul_comm]
    exact flat s
  have hb : CheckerboardBlockProjections ct := FR.chargedFineCrossing_blocks (star w) flatt
  obtain ⟨seed, -⟩ := FR.chargedFineCrossing_units (star w) flatt
  have hct : ct = oppositeProbePassage c := by
    rw [show ct = labelTranspose c from (FR.labelTranspose_chargedFineCrossing w).symm]
    ext ⟨x, z⟩ ⟨y, b⟩
    rfl
  have hmate : checkerboardMatePassage ct = c := by
    rw [show ct = labelTranspose c from (FR.labelTranspose_chargedFineCrossing w).symm]
    ext ⟨x, z⟩ ⟨y, b⟩
    rfl
  have rIso : JRᴴ * JR = 1 := by
    rw [show JR = physicalPinChart (controlEmbedding q q) * CR.referenceMaskInclusion from rfl,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart _)ᴴ,
      physicalPinChart_isometry, Matrix.one_mul, CR.referenceMaskInclusion_isometry]
  have lIso : JLᴴ * JL = 1 := by
    have : Nonempty (Fin (Fintype.card (Fin q) / S.card)) := ⟨CR.referenceClass⟩
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart _)ᴴ,
      physicalPinChart_isometry, Matrix.one_mul, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      hadamardClassIncidence_isometry, Matrix.submatrix_one_equiv]
  have rReal : JR.map star = JR := by
    ext x i
    simp only [JR, Matrix.map_apply, Matrix.mul_apply, physicalPinChart,
      MaskedHadamardClassNumbering.referenceMaskInclusion, Matrix.of_apply, star_sum, star_mul',
      apply_ite star, star_one, star_zero]
  have lReal : JL.map star = JL := SymmetricCycleRead.finePhysicalChart_real CR (leftColourEmbedding q q)
  have negCurrent : -cur p = cur (-p) := funext fun i => Pi.neg_apply (cur p) i
  -- `c` placed at `-p`
  have ctMem : ct ∈ X.palette.currentCodeMapBank (Fin.append ls rs) (Fin.append rs ls)
      (Fin.append (cur 0) (cur (-p))) (Fin.append (cur (-p)) (cur 0)) (orderedProductChart JL JR)
      (orderedProductChart JR JL) := by
    have h := X.palette.currentCodeMapBank_oppositeOneSiteProbe lReal cMem
    rw [rReal, negCurrent, ← hct] at h
    exact h
  -- `ĉ` placed at `(-p, p)`
  have endMem : fineEndPass ct ∈ X.palette.currentCodeMapBank (Fin.append ls (Fin.append rs rs))
      (Fin.append (Fin.append rs rs) ls) (Fin.append (cur 0) (Fin.append (cur (-p)) (cur p)))
      (Fin.append (Fin.append (cur (-p)) (cur p)) (cur 0)) (orderedProductChart JL J) (orderedProductChart J JL) := by
    have h := X.palette.currentCodeMapBank_reverseEndOneSiteProbe rIso lIso lReal cMem rightWire
    rw [← fineEndPass_eq_reverseEnd, hmate]
    have zeroCurrent : (0 : Fin 1 → X.palette.PortCurrent) = cur 0 := funext fun _ => rfl
    have negC : -(fun _ : Fin 1 => X.placedFieldR.gadget.portCurrent 0) = cur (-p) := negCurrent
    have posC : (fun _ : Fin 1 => X.placedFieldR.gadget.portCurrent 0) = cur p := rfl
    simp only [rReal, negC, zeroCurrent] at h
    rw [posC] at h
    exact h
  -- `ȷ` placed at `(-p, p)`
  have vMem : MaskedDoubleHadamardForm.referenceSourceEndScale CR • Vt ∈ X.palette.currentCodeMapBank ls
      (Fin.append rs rs) (cur 0) (Fin.append (cur (-p)) (cur p)) JL J := by
    have tReal := MaskedDoubleHadamardForm.referenceSourceEndScale_star CR
    have h := X.palette.currentCodeMapBank_conjugate X.mirror X.conj X.keep X.edge X.left X.right split
    have e1 : (MaskedDoubleHadamardForm.referenceSourceEndScale CR • FR.referenceSourceEndInclusion).map
        (starRingEnd ℂ) = MaskedDoubleHadamardForm.referenceSourceEndScale CR • Vt := by
      rw [show Vt = FR.referenceSourceEndInclusion.map star from familyTranspose_eq_map_star FR]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, starRingEnd_apply, star_mul', tReal]
    have e2 : JL.map (starRingEnd ℂ) = JL := lReal
    have e3 : J.map (starRingEnd ℂ) = J := by
      rw [show J.map (starRingEnd ℂ) = J.map star from rfl, orderedProductChart_mapStar, rReal]
    have e4 : -(cur 0) = cur 0 := by funext i; simp [cur]
    have e5 : -Fin.append (cur p) (cur (-p)) = Fin.append (cur (-p)) (cur p) := by
      funext i
      fin_cases i <;> simp [cur, Fin.append, Fin.addCases]
    rw [e1, e2, e3, e4, e5] at h
    exact h
  exact ⟨grade, rightDual, rightWire, ctMem, hb.unitary.1, hb.unitary.2, hb, fun φ φ' => seed φ' φ, flatt,
    tLive, vMem, familyTranspose_isometry FR, FR.fineSourceCorner_eq_transpose hadamard,
    familyTranspose_mulVec FR, fineEndMatrix_transpose_mul FR, fineEndMatrix_transpose_one FR,
    fineEndMatrix_transpose_single FR, fineSupportVector_star_orthonormal FR, endMem, fineEndPass_block ct,
    range⟩

/-- **Lemma 15.26 (iii)** (Step 1: the passage of the rows through the support wire, the homomorphism `ȷ`,
and the self-passage), with the data of the text. At the fine palette of a support pair, with the class charts
`CR` of `H` on `S` and `CL` of `Hᵀ` on `T` and their forms, there is a fine code datum `d` (so that Lemma 15.26
(i), (ii) apply to its passages) such that:

* for `F_L`: the part `Y` of the leg on `S`, the realisable passage `c` of `F_L` through `Y` for which the
  weight is transparent, the realisable isometric homomorphism `ȷ` of `F_L`, with the entrywise product, into
  `End(Y)`, `ȷ(e_φ)` the projection onto `s ↦ |S|^{-1/2} conj Ψ(φ, s)`, and the passage `ĉ` through
  `End(Y) = Y ⊗ Y^∨` that `c` and its mate induce (`SupportFinePalette.FineSupportWireBarred`); and the
  passage of `F_L` through itself is `(ȷ^* ⊗ 1) ĉ (1 ⊗ ȷ)`;
* the same for `F_R`, at the transposed palette (the second form `Hᵀ`, the flat field of the other side and the
  other leg). -/
theorem lemma_15_26_iii_barred {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    ∃ d : Evaluation.Odd.Fine.FineCodeData X CR CL,
      X.FineSupportWireBarred CR FR ∧
      finePass d false false = (familyTranspose FR.referenceSourceEndInclusion ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
        fineEndPass (FR.chargedFineCrossing (star fun s : S =>
          X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s))))) *
        ((1 : Matrix S S ℂ) ⊗ₖ familyTranspose FR.referenceSourceEndInclusion) ∧
      X.transpose.FineSupportWireBarred CL FL ∧
      finePass d true true = (familyTranspose FL.referenceSourceEndInclusion ⊗ₖ (1 : Matrix T T ℂ))ᴴ *
        fineEndPass (FL.chargedFineCrossing (star fun t : T =>
          X.presentation.field.complexEmbedding (X.fieldL (CL.column.symm (CL.referenceClass, t))))) *
        ((1 : Matrix T T ℂ) ⊗ₖ familyTranspose FL.referenceSourceEndInclusion) := by
  obtain ⟨d, selfL, selfR⟩ := X.exists_fineCodeData_selfPassages CR FR CL FL
  refine ⟨d, X.fineSupportWireBarred CR FR, ?_, X.transpose.fineSupportWireBarred CL FL, ?_⟩
  · rw [selfL]
    exact (X.barredCable CR FR).2.1
  · rw [selfR]
    exact (X.transpose.barredCable CL FL).2.1

end Palette

end SymPlGH.Paper.Section15Steps
