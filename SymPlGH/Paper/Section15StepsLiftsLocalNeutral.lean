module

public import SymPlGH.Paper.Section15StepsReaderCurrents
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeeps
public import SymPlGH.Paper.Section15StepsLiftsMapRuleRange
public import SymPlGH.Paper.Section15StepsSeedTransparent
public import SymPlGH.Paper.Section15StepsLiftsPassesOn
public import SymPlGH.Evaluation.Odd.Record.CurrentLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, (10d): the local neutral relation at wires given as ranges of projections

Let `T₁`, `T₂` be wires of the fine palette with currents, `Q₁`, `Q₂` realisable projections on them and `c₁`, `c₂`
realisable passages of the fine classes on the ranges of `Q₁`, `Q₂` with transparent vectors in the ranges. For a
realisable nonzero map `f` between the ranges and a string of fine classes of one side and their duals, the object
`(c₂, c̄₁)` passes the bent vector of `f` up to a map of the part of grade zero (`local_passesVectorOn`): Lemma
15.31 at the wire `T₂ ⊗ T̄₁`, read on the ranges.

* `PassageOnRange.mate`, `mate_rangeCompressPass`: the mate of a passage on the range of `Q` is a passage on the range
  of `Qᵀ`, and compression by `J` and the mate interchange (the mate compressed by `J̄`).
* `rangeCompressPass_isPassage`: the compression of a passage on the range is a passage.
* `stringPass_pairPass`: the passage of a string through `T₂ ⊗ T̄₁`, letter by letter, is `(c₂ X, c̄₁ X)`.
* `transparent_pairPass`: the pair passes `t₂ ⊗ t̄₁` when `c₂` passes `t₂` and `c₁` passes `t₁`.
* `passesVectorOn_of_compPass`: passing a vector of the range, read back from the compression.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Ranges

variable {Tw U D : Type} [Fintype Tw] [DecidableEq Tw] [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]

theorem passageBlock_mate_apply (c : Matrix (Tw × D) (D × Tw) ℂ) (a' a : D) (x φ : Tw) :
    passageBlock (SymPlGH.Paper.StepsDualYB.mate c) a' a x φ = star (c (x, a) (a', φ)) := by
  simp [passageBlock, SymPlGH.Paper.StepsDualYB.mate, Matrix.conjTranspose_apply]

/-- **The mate of a passage on the range of `Q` is a passage on the range of `Qᵀ`.** -/
theorem PassageOnRange.mate {Q : Matrix Tw Tw ℂ} {c : Matrix (Tw × D) (D × Tw) ℂ} (h : PassageOnRange Q c) :
    PassageOnRange Qᵀ (SymPlGH.Paper.StepsDualYB.mate c) := by
  have herm := fun a b => h.block_herm a b
  have hm : ∀ a' a, passageBlock (SymPlGH.Paper.StepsDualYB.mate c) a' a = (passageBlock c a a')ᵀ :=
    SymPlGH.Paper.StepsDualYB.passageBlock_mate_of_hermitian c fun a b => herm a b
  have hTh : ∀ a b, ((passageBlock c a b)ᵀ)ᴴ = (passageBlock c a b)ᵀ := fun a b => by
    ext i j
    have e := congrFun (congrFun (herm a b) i) j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at e ⊢
    rw [← e, star_star]
  have hrow := fun k a b => PassageOnRange.rowProduct h k a b
  obtain ⟨-, -, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hostSupply_adj_mul_iff]
    intro a b
    have e : ∀ d', (passageBlock (SymPlGH.Paper.StepsDualYB.mate c) d' a)ᴴ *
        passageBlock (SymPlGH.Paper.StepsDualYB.mate c) d' b = (passageBlock c b d' * passageBlock c a d')ᵀ := by
      intro d'; rw [hm, hm, hTh, Matrix.transpose_mul]
    simp only [e, h4]
    by_cases hab : a = b
    · subst hab; simp only [if_true]; rw [← Matrix.transpose_sum, h5]
    · simp [hab, Ne.symm hab]
  · rw [hostSupply_mul_adj_iff]
    intro a b
    have e : ∀ d', passageBlock (SymPlGH.Paper.StepsDualYB.mate c) a d' *
        (passageBlock (SymPlGH.Paper.StepsDualYB.mate c) b d')ᴴ = (passageBlock c d' b * passageBlock c d' a)ᵀ := by
      intro d'; rw [hm, hm, hTh, Matrix.transpose_mul]
    simp only [e, hrow]
    by_cases hab : a = b
    · subst hab; simp only [if_true]; rw [← Matrix.transpose_sum, h6]
    · simp [hab]
  · intro a b
    rw [hm]
    exact ⟨by rw [← Matrix.transpose_mul, (h3 b a).2], by rw [← Matrix.transpose_mul, (h3 b a).1]⟩
  · intro x a b
    rw [hm, hm, ← Matrix.transpose_mul, hrow]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · intro a
    simp only [hm]
    rw [← Matrix.transpose_sum, h6]
  · intro x
    simp only [hm]
    rw [← Matrix.transpose_sum, h5]

/-- **Compression and the mate interchange**: the mate of `c` compressed by `J` is the mate compressed by `J̄`. -/
theorem mate_rangeCompressPass (J : Matrix Tw U ℂ) (c : Matrix (Tw × D) (D × Tw) ℂ) :
    SymPlGH.Paper.StepsDualYB.mate (rangeCompressPass J c) =
      rangeCompressPass (J.map star) (SymPlGH.Paper.StepsDualYB.mate c) := by
  apply compress_passage_ext
  intro a' a
  rw [SymPlGH.Paper.StepsDualYB.passageBlock_mate, passageBlock_rangeCompressPass, passageBlock_rangeCompressPass,
    SymPlGH.Paper.StepsDualYB.passageBlock_mate]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]

/-- The range of `Qᵀ` has the coordinates `J̄`. -/
theorem isoMat_map_star {J : Matrix Tw U ℂ} {Q : Matrix Tw Tw ℂ} (hJ : Jᴴ * J = 1 ∧ J * Jᴴ = Q) (hQ : Qᴴ = Q) :
    (J.map star)ᴴ * J.map star = 1 ∧ J.map star * (J.map star)ᴴ = Qᵀ := by
  refine ⟨map_star_isometry hJ.1, ?_⟩
  rw [← hJ.2]
  ext i j
  have e := congrFun (congrFun hQ j) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply, star_star]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **The compression of a passage on the range is a passage.** -/
theorem rangeCompressPass_isPassage {J : Matrix Tw U ℂ} {Q : Matrix Tw Tw ℂ} (hJ : Jᴴ * J = 1 ∧ J * Jᴴ = Q)
    {c : Matrix (Tw × D) (D × Tw) ℂ} (hc : PassageOnRange Q c) :
    SymPlGH.Paper.StepsDualYB.IsPassage (rangeCompressPass J c) := by
  have hJQ : Jᴴ * Q = Jᴴ := by rw [← hJ.2, ← Matrix.mul_assoc, hJ.1, Matrix.one_mul]
  have hQJ : Q * J = J := by rw [← hJ.2, Matrix.mul_assoc, hJ.1, Matrix.mul_one]
  refine (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries _).2 ⟨fun a a' => compressPass_herm hJ hc a a',
    fun a a' => ?_, fun a => compressPass_rowSum hJ hc a, fun x => ?_⟩
  · show passageBlock (rangeCompressPass J c) a a' * passageBlock (rangeCompressPass J c) a a' =
      passageBlock (rangeCompressPass J c) a a'
    rw [passageBlock_rangeCompressPass]
    calc Jᴴ * passageBlock c a a' * J * (Jᴴ * passageBlock c a a' * J)
        = Jᴴ * (passageBlock c a a' * (J * Jᴴ) * passageBlock c a a') * J := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ.2, (hc.2.2.1 a a').1, hc.2.2.2.1 a' a a, if_pos rfl]
  · simp only [passageBlock_rangeCompressPass]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hc.2.2.2.2.2 x, hJQ, hJ.1]

/-- **Passing a vector of the range, read back from the compression**: if the compressed passage carries `x ⊗ w`
to `w ⊗ V x` and the passage keeps the range of `K`, the passage carries `x ⊗ K w` to `K w ⊗ V x`. -/
theorem passesVectorOn_of_compPass {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    (K : Matrix W Z ℂ) (hK : Kᴴ * K = 1) {Rm : Matrix (W × D) (D × W) ℂ} {P V : Matrix D D ℂ} {w : Z → ℂ}
    (hsupp : Rm * ((1 : Matrix D D ℂ) ⊗ₖ (K * Kᴴ)) = ((K * Kᴴ) ⊗ₖ (1 : Matrix D D ℂ)) * Rm)
    (h : PassesVectorOn P (compPass K Rm) w V) : PassesVectorOn P Rm (K *ᵥ w) V := by
  rw [passesVectorOn_iff] at h ⊢
  rw [← kron_colIn_right, ← kron_colOut, ← h]
  unfold compPass
  have e1 : ((1 : Matrix D D ℂ) ⊗ₖ K) = ((1 : Matrix D D ℂ) ⊗ₖ (K * Kᴴ)) * ((1 : Matrix D D ℂ) ⊗ₖ K) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, hK, Matrix.mul_one]
  calc Rm * (((1 : Matrix D D ℂ) ⊗ₖ K) * colIn w P)
      = (Rm * ((1 : Matrix D D ℂ) ⊗ₖ (K * Kᴴ))) * ((1 : Matrix D D ℂ) ⊗ₖ K) * colIn w P := by
        conv_lhs => rw [e1]
        simp only [Matrix.mul_assoc]
    _ = ((K * Kᴴ) ⊗ₖ (1 : Matrix D D ℂ)) * Rm * ((1 : Matrix D D ℂ) ⊗ₖ K) * colIn w P := by rw [hsupp]
    _ = _ := by
        rw [show (K * Kᴴ) ⊗ₖ (1 : Matrix D D ℂ) = (K ⊗ₖ (1 : Matrix D D ℂ)) * (Kᴴ ⊗ₖ (1 : Matrix D D ℂ)) by
          rw [← mul_kronecker_mul, Matrix.mul_one]]
        simp only [Matrix.mul_assoc]

/-- The compression of a passage that the cut of the range carries back from `u` is `u`. -/
theorem compPass_of_cut {J : Matrix Tw U ℂ} {Q : Matrix Tw Tw ℂ} (hJ : Jᴴ * J = 1 ∧ J * Jᴴ = Q)
    {A : Matrix (Tw × D) (D × Tw) ℂ} {u : Matrix (U × D) (D × U) ℂ}
    (hA : A * ((1 : Matrix D D ℂ) ⊗ₖ Q) = (J ⊗ₖ (1 : Matrix D D ℂ)) * u * ((1 : Matrix D D ℂ) ⊗ₖ Jᴴ)) :
    compPass J A = u := by
  unfold compPass
  have k1 : ((1 : Matrix D D ℂ) ⊗ₖ J) = ((1 : Matrix D D ℂ) ⊗ₖ Q) * ((1 : Matrix D D ℂ) ⊗ₖ J) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, ← hJ.2, Matrix.mul_assoc, hJ.1, Matrix.mul_one]
  have k2 : (Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (J ⊗ₖ (1 : Matrix D D ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hJ.1, Matrix.one_mul, Matrix.one_kronecker_one]
  have k3 : ((1 : Matrix D D ℂ) ⊗ₖ Jᴴ) * ((1 : Matrix D D ℂ) ⊗ₖ J) = 1 := by
    rw [← mul_kronecker_mul, hJ.1, Matrix.one_mul, Matrix.one_kronecker_one]
  calc (Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) * A * ((1 : Matrix D D ℂ) ⊗ₖ J)
      = (Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (A * ((1 : Matrix D D ℂ) ⊗ₖ Q)) * ((1 : Matrix D D ℂ) ⊗ₖ J) := by
        conv_lhs => rw [k1]
        simp only [Matrix.mul_assoc]
    _ = (Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) * ((J ⊗ₖ (1 : Matrix D D ℂ)) * u * ((1 : Matrix D D ℂ) ⊗ₖ Jᴴ)) *
          ((1 : Matrix D D ℂ) ⊗ₖ J) := by rw [hA]
    _ = ((Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (J ⊗ₖ (1 : Matrix D D ℂ))) * u *
          (((1 : Matrix D D ℂ) ⊗ₖ Jᴴ) * ((1 : Matrix D D ℂ) ⊗ₖ J)) := by simp only [Matrix.mul_assoc]
    _ = u := by rw [k2, k3, Matrix.one_mul, Matrix.mul_one]

end Ranges

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]

/-- **A string passes `T₂ ⊗ T̄₁` letter by letter by `(c₂ X, c̄₁ X)`.** -/
theorem stringPass_pairPass (c₂ : ∀ b : Bool, Matrix (T₂ × fineWire d b) (fineWire d b × T₂) ℂ)
    (m₁ : ∀ b : Bool, Matrix (T₁ × fineWire d b) (fineWire d b × T₁) ℂ)
    (h₂ : ∀ b a a', (passageBlock (c₂ b) a a').IsHermitian) (h₁ : ∀ b a a', (passageBlock (m₁ b) a a').IsHermitian)
    (h₂₁ : ∀ b a a', (passageBlock (successiveCarrierPassage (c₂ b) (m₁ b)) a a').IsHermitian) :
    ∀ L : List FineLetter, stringPass d (fun b => successiveCarrierPassage (c₂ b) (m₁ b)) L =
      successiveCarrierPassage (stringPass d c₂ L) (stringPass d m₁ L)
  | [] => by
      refine passage_ext (T := T₂ × T₁) (D := stringWire d []) fun a a' => ?_
      have k1 := FinePassedWire.stringPass_nil_block (Tw := T₂ × T₁)
        (fun b => successiveCarrierPassage (c₂ b) (m₁ b)) a a'
      have k2 := passageBlock_successiveCarrierPassage (stringPass d c₂ []) (stringPass d m₁ []) a a'
      rw [Fintype.sum_unique, FinePassedWire.stringPass_nil_block, FinePassedWire.stringPass_nil_block,
        one_kronecker_one] at k2
      exact k1.trans k2.symm
  | l :: L => by
      show successiveCablePassage (letterPass d (fun b => successiveCarrierPassage (c₂ b) (m₁ b)) l)
          (stringPass d (fun b => successiveCarrierPassage (c₂ b) (m₁ b)) L) =
        successiveCarrierPassage (successiveCablePassage (letterPass d c₂ l) (stringPass d c₂ L))
          (successiveCablePassage (letterPass d m₁ l) (stringPass d m₁ L))
      have e1 : letterPass d (fun b => successiveCarrierPassage (c₂ b) (m₁ b)) l =
          successiveCarrierPassage (c₂ l.1) (m₁ l.1) := by
        unfold letterPass; split_ifs
        · exact letterPassDual_eq_self (h₂₁ l.1)
        · rfl
      have e2 : letterPass d c₂ l = c₂ l.1 := by
        unfold letterPass; split_ifs
        · exact letterPassDual_eq_self (h₂ l.1)
        · rfl
      have e3 : letterPass d m₁ l = m₁ l.1 := by
        unfold letterPass; split_ifs
        · exact letterPassDual_eq_self (h₁ l.1)
        · rfl
      rw [e1, e2, e3, stringPass_pairPass c₂ m₁ h₂ h₁ h₂₁ L]
      exact cable_successive_interchange _ _ _ _

/-- The cup relation for the strings of passages with their mates. -/
theorem string_cupRel_of {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
    (hc : ∀ b, SymPlGH.Paper.StepsDualYB.IsPassage (c b)) :
    ∀ L : List FineLetter, CupRel (stringPass d c L) (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) L)
  | [] => by
      intro a b
      obtain rfl : a = b := Subsingleton.elim _ _
      rw [if_pos rfl, Fintype.sum_unique, FinePassedWire.stringPass_nil_block, FinePassedWire.stringPass_nil_block,
        Matrix.transpose_one, Matrix.one_mul]
  | l :: L => by
      show CupRel (successiveCablePassage (letterPass d c l) (stringPass d c L))
        (successiveCablePassage (letterPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) l)
          (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) L))
      rw [letterPass_of_passage c hc, letterPass_of_mate c hc]
      exact cupRel_cable (cupRel_mate (hc l.1)) (string_cupRel_of c hc L)

end Strings

section Pair

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]

theorem string_blocks_comm {Tw : Type} [Fintype Tw] [DecidableEq Tw] {Q : Matrix Tw Tw ℂ}
    {c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ} (hc : ∀ b, PassageOnRange Q (c b)) :
    ∀ (L : List FineLetter) (a b : stringWire d L),
      Q * passageBlock (stringPass d c L) a b = passageBlock (stringPass d c L) a b * Q
  | [], a, b => by rw [FinePassedWire.stringPass_nil_block, Matrix.mul_one, Matrix.one_mul]
  | l :: L, a, b => by
      rw [(string_blocks_support (d := d) hc l L a b).1, (string_blocks_support (d := d) hc l L a b).2]

/-- **The compression of a realisable passage on the range** is realisable in the compressed chart. -/
theorem rangeCompressPass_bank {k : ℕ} {w : Fin k → Bool} {p : Fin k → X.palette.PortCurrent}
    {H : Matrix (Fin k → Fin q ⊕ Fin q) T₁ ℂ} {J : Matrix T₁ T₂ ℂ} {Q : Matrix T₁ T₁ ℂ}
    (hJ : Jᴴ * J = 1 ∧ J * Jᴴ = Q) (b : Bool) {c : Matrix (T₁ × fineWire d b) (fineWire d b × T₁) ℂ}
    (hc : PassageOnRange Q c)
    (hmem : c ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) w)
      (Fin.append w (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 p) (Fin.append p 0)
      (orderedProductChart (d.F.chart b) H) (orderedProductChart H (d.F.chart b))) :
    rangeCompressPass J c ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) w)
      (Fin.append w (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 p) (Fin.append p 0)
      (orderedProductChart (d.F.chart b) (H * J)) (orderedProductChart (H * J) (d.F.chart b)) := by
  refine bank_of_table X.palette hmem ?_
  have core : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * rangeCompressPass J c *
      ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) = c := by
    unfold rangeCompressPass
    have e1 : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
        Q ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
      rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
    have e2 : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J) * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) =
        (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Q := by
      rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
    calc (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          ((Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * c *
            ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J)) *
          ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ)
        = (Q ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * c *
            ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Q) := by
          rw [← e1, ← e2]; simp only [Matrix.mul_assoc]
      _ = c := by
          refine compress_passage_ext fun a a' => ?_
          rw [passageBlock_mul_cut, passageBlock_cut_mul, (hc.2.2.1 a a').2, (hc.2.2.1 a a').1]
  rw [orderedProductChart_mul_right, orderedProductChart_mul_left, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_one]
  conv_rhs => rw [← core]
  simp only [Matrix.mul_assoc]

end Pair

section Local

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
  {k₁ k₂ : ℕ} {w₁ : Fin k₁ → Bool} {w₂ : Fin k₂ → Bool}
  {p₁ : Fin k₁ → X.palette.PortCurrent} {p₂ : Fin k₂ → X.palette.PortCurrent}
  {H₁ : Matrix (Fin k₁ → Fin q ⊕ Fin q) T₁ ℂ} {H₂ : Matrix (Fin k₂ → Fin q ⊕ Fin q) T₂ ℂ}
  (iso₁ : H₁ᴴ * H₁ = 1) (iso₂ : H₂ᴴ * H₂ = 1)
  {Q₁ : Matrix T₁ T₁ ℂ} {Q₂ : Matrix T₂ T₂ ℂ}
  (hQ₁ : Q₁ ∈ X.palette.currentCodeMapBank w₁ w₁ p₁ p₁ H₁ H₁)
  (hQ₂ : Q₂ ∈ X.palette.currentCodeMapBank w₂ w₂ p₂ p₂ H₂ H₂)
  {c₁ : ∀ b : Bool, Matrix (T₁ × fineWire d b) (fineWire d b × T₁) ℂ}
  {c₂ : ∀ b : Bool, Matrix (T₂ × fineWire d b) (fineWire d b × T₂) ℂ}
  (hc₁ : ∀ b, PassageOnRange Q₁ (c₁ b)) (hc₂ : ∀ b, PassageOnRange Q₂ (c₂ b))
  (hc₁r : ∀ b, c₁ b ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) w₁)
    (Fin.append w₁ (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 p₁) (Fin.append p₁ 0)
    (orderedProductChart (d.F.chart b) H₁) (orderedProductChart H₁ (d.F.chart b)))
  (hc₂r : ∀ b, c₂ b ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) w₂)
    (Fin.append w₂ (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 p₂) (Fin.append p₂ 0)
    (orderedProductChart (d.F.chart b) H₂) (orderedProductChart H₂ (d.F.chart b)))
  {s₁ : T₁ → ℂ} {s₂ : T₂ → ℂ} (hs₁ : Q₁ *ᵥ s₁ = s₁) (hs₂ : Q₂ *ᵥ s₂ = s₂) (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0)
  (hs₁t : ∀ b, Transparent (c₁ b) s₁) (hs₂t : ∀ b, Transparent (c₂ b) s₂)
  {f : Matrix T₂ T₁ ℂ} (hf : f ∈ X.palette.currentCodeMapBank w₁ w₂ p₁ p₂ H₁ H₂) (hf0 : f ≠ 0)
  (hfQ : Q₂ * f * Q₁ = f)

include iso₁ iso₂ hQ₁ hQ₂ hc₁ hc₂ hc₁r hc₂r hs₁ hs₂ hs₁0 hs₂0 hs₁t hs₂t hf hf0 hfQ in
/-- **The local neutral relation** (10d, Lemma 15.31 at the wire `T₂ ⊗ T̄₁` read on the ranges): for a string of
fine classes of one side and their duals, the object `(c₂ X, c̄₁ X)` passes the bent vector of `f` up to a map of
the part of grade zero. -/
theorem local_passesVectorOn (b : Bool) (δ : List Bool) (Pz : GradeZeroString d (sideString b δ)) :
    ∃ V : Matrix (stringWire d (sideString b δ)) (stringWire d (sideString b δ)) ℂ,
      PassesVectorOn Pz.P (objectPassPair (stringPass d c₂ (sideString b δ))
        (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c₁ b)) (sideString b δ))) (bentVec f) V := by
  haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  have hQ₁p := (hc₁ false).proj
  have hQ₂p := (hc₂ false).proj
  obtain ⟨hJ₁a, hJ₁b⟩ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ₁p.1 hQ₁p.2
  obtain ⟨hJ₂a, hJ₂b⟩ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ₂p.1 hQ₂p.2
  set J₁ := SymPlGH.Decision.Spaces.Pair.isoMat Q₁ with hJ₁def
  set J₂ := SymPlGH.Decision.Spaces.Pair.isoMat Q₂ with hJ₂def
  have hJ₁ : J₁ᴴ * J₁ = 1 ∧ J₁ * J₁ᴴ = Q₁ := ⟨hJ₁a, hJ₁b⟩
  have hJ₂ : J₂ᴴ * J₂ = 1 ∧ J₂ * J₂ᴴ = Q₂ := ⟨hJ₂a, hJ₂b⟩
  set u₁ : ∀ b : Bool, Matrix (_ × fineWire d b) (fineWire d b × _) ℂ := fun b => rangeCompressPass J₁ (c₁ b) with hu₁
  set u₂ : ∀ b : Bool, Matrix (_ × fineWire d b) (fineWire d b × _) ℂ := fun b => rangeCompressPass J₂ (c₂ b) with hu₂
  have pu₁ : ∀ b, SymPlGH.Paper.StepsDualYB.IsPassage (u₁ b) := fun b => rangeCompressPass_isPassage hJ₁ (hc₁ b)
  have pu₂ : ∀ b, SymPlGH.Paper.StepsDualYB.IsPassage (u₂ b) := fun b => rangeCompressPass_isPassage hJ₂ (hc₂ b)
  have bu₁ := fun b => SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (pu₁ b)
  have bu₂ := fun b => SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (pu₂ b)
  have ru₁ : ∀ b, u₁ b ∈ _ := fun b => rangeCompressPass_bank d hJ₁ b (hc₁ b) (hc₁r b)
  have ru₂ : ∀ b, u₂ b ∈ _ := fun b => rangeCompressPass_bank d hJ₂ b (hc₂ b) (hc₂r b)
  have wire₁ : (1 : Matrix _ _ ℂ) ∈ X.palette.currentCodeMapBank w₁ w₁ p₁ p₁ (H₁ * J₁) (H₁ * J₁) :=
    X.palette.currentCodeMapBank_rangeWire (by rw [hJ₁b]; exact hQ₁)
  have wire₂ : (1 : Matrix _ _ ℂ) ∈ X.palette.currentCodeMapBank w₂ w₂ p₂ p₂ (H₂ * J₂) (H₂ * J₂) :=
    X.palette.currentCodeMapBank_rangeWire (by rw [hJ₂b]; exact hQ₂)
  have isoHJ : ∀ {k : ℕ} {Tw U : Type} [Fintype Tw] [DecidableEq Tw] [Fintype U] [DecidableEq U]
      (H : Matrix (Fin k → Fin q ⊕ Fin q) Tw ℂ) (J : Matrix Tw U ℂ), Hᴴ * H = 1 → Jᴴ * J = 1 →
      (H * J)ᴴ * (H * J) = 1 := by
    intro k Tw U _ _ _ _ H J h1 h2
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ, h1, Matrix.one_mul, h2]
  have iJ₁ := isoHJ H₁ J₁ iso₁ hJ₁a
  have iJ₂ := isoHJ H₂ J₂ iso₂ hJ₂a
  have real : ∀ b, (d.F.chart b).map star = d.F.chart b := fun b => by ext x j; exact d.real b x j
  -- the pair wire `T₂ ⊗ T̄₁` on the ranges
  set cp : ∀ b : Bool, Matrix ((_ × _) × fineWire d b) (fineWire d b × (_ × _)) ℂ :=
    fun b => successiveCarrierPassage (u₂ b) (SymPlGH.Paper.StepsDualYB.mate (u₁ b)) with hcp
  have mcp : ∀ b, CheckerboardBlockProjections (cp b) := fun b =>
    (bu₂ b).successiveCarrier (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage
      (SymPlGH.Paper.StepsDualYB.mate_isPassage (pu₁ b)))
  have pcp : ∀ b, SymPlGH.Paper.StepsDualYB.IsPassage (cp b) := fun b =>
    (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries _).2
      ⟨(mcp b).hermitian, (mcp b).idempotent, (mcp b).rowSum, (mcp b).columnSum⟩
  have rmu₁ : ∀ b, SymPlGH.Paper.StepsDualYB.mate (u₁ b) ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (w₁ ∘ Fin.rev)) (Fin.append (w₁ ∘ Fin.rev) (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 (fun i => -p₁ i.rev)) (Fin.append (fun i => -p₁ i.rev) 0)
      (orderedProductChart (d.F.chart b) (reverseDualProbeChart (H₁ * J₁)))
      (orderedProductChart (reverseDualProbeChart (H₁ * J₁)) (d.F.chart b)) := fun b => by
    rw [FinePassedWire.mate_eq_opposite (bu₁ b)]
    exact X.palette.currentCodeMapBank_oppositeProbe (real b) (ru₁ b)
  have rcp : ∀ b, cp b ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (Fin.append w₂ (w₁ ∘ Fin.rev)))
      (Fin.append (Fin.append w₂ (w₁ ∘ Fin.rev)) (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 (Fin.append p₂ (fun i => -p₁ i.rev))) (Fin.append (Fin.append p₂ (fun i => -p₁ i.rev)) 0)
      (orderedProductChart (d.F.chart b) (orderedProductChart (H₂ * J₂) (reverseDualProbeChart (H₁ * J₁))))
      (orderedProductChart (orderedProductChart (H₂ * J₂) (reverseDualProbeChart (H₁ * J₁))) (d.F.chart b)) :=
    fun b => X.palette.currentCodeMapBank_successiveCarrierPassage (d.F.isometry b) iJ₂
      (reverseDualProbeChart_isometry _ iJ₁) (ru₂ b) (rmu₁ b) wire₂ (X.palette.currentCodeMapBank_dualWire wire₁)
  have rmcp : ∀ b, SymPlGH.Paper.StepsDualYB.mate (cp b) ∈ _ := fun b => by
    rw [FinePassedWire.mate_eq_opposite (mcp b)]
    exact X.palette.currentCodeMapBank_oppositeProbe (real b) (rcp b)
  have wireP := X.palette.currentCodeMapBank_parallel wire₂ (X.palette.currentCodeMapBank_dualWire wire₁)
  rw [Matrix.one_kronecker_one] at wireP
  have isoK := orderedProductChart_isometry _ _ iJ₂ (reverseDualProbeChart_isometry _ iJ₁)
  have n1 : J₁ᴴ *ᵥ s₁ ≠ 0 := by
    intro h0; apply hs₁0; rw [← hs₁, ← hJ₁b, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have n2 : J₂ᴴ *ᵥ s₂ ≠ 0 := by
    intro h0; apply hs₂0; rw [← hs₂, ← hJ₂b, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  haveI : Nonempty (Fin (SymPlGH.Decision.Spaces.Pair.isoRank Q₁)) := ⟨(Function.ne_iff.mp n1).choose⟩
  haveI : Nonempty (Fin (SymPlGH.Decision.Spaces.Pair.isoRank Q₂)) := ⟨(Function.ne_iff.mp n2).choose⟩
  -- the bent vector of the compressed map
  set fc := J₂ᴴ * f * J₁ with hfc
  have hfcr : fc ∈ X.palette.currentCodeMapBank w₁ w₂ p₁ p₂ (H₁ * J₁) (H₂ * J₂) := by
    refine bank_of_table X.palette hf ?_
    rw [hfc, conjTranspose_mul]
    calc H₂ * J₂ * (J₂ᴴ * f * J₁) * (J₁ᴴ * H₁ᴴ) = H₂ * ((J₂ * J₂ᴴ) * f * (J₁ * J₁ᴴ)) * H₁ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = H₂ * f * H₁ᴴ := by rw [hJ₂b, hJ₁b, hfQ]
  have hfeq : J₂ * fc * J₁ᴴ = f := by
    rw [hfc]
    calc J₂ * (J₂ᴴ * f * J₁) * J₁ᴴ = (J₂ * J₂ᴴ) * f * (J₁ * J₁ᴴ) := by simp only [Matrix.mul_assoc]
      _ = f := by rw [hJ₂b, hJ₁b, hfQ]
  have hfc0 : fc ≠ 0 := by
    intro h0; apply hf0; rw [← hfeq, h0, Matrix.mul_zero, Matrix.zero_mul]
  set v := bentVec fc with hvdef
  have hv0 : v ≠ 0 := by
    intro h0; apply hfc0; ext i j; exact congrFun h0 (i, j)
  have realv : vcolG v ∈ X.palette.currentCodeMapBank Fin.elim0 (Fin.append w₂ (w₁ ∘ Fin.rev)) Fin.elim0
      (Fin.append p₂ (fun i => -p₁ i.rev)) emptyPacketChart
      (orderedProductChart (H₂ * J₂) (reverseDualProbeChart (H₁ * J₁))) := by
    have cup := X.palette.currentCodeMapBank_bendIdentity (H₁ * J₁) wire₁
    rw [bentCupInclusion_eq_orderedProductChart] at cup
    have par := X.palette.currentCodeMapBank_parallel hfcr (X.palette.currentCodeMapBank_dualWire wire₁)
    have ser := X.palette.currentCodeMapBank_series
      (by convert orderedProductChart_isometry _ _ iJ₁ (reverseDualProbeChart_isometry _ iJ₁)) cup par
    have heq : vcolG v = (fc ⊗ₖ (1 : Matrix _ _ ℂ)) * coordinateCupColumn := by
      ext ⟨t₁, t₂⟩ u
      simp [hvdef, vcolG, bentVec, Matrix.mul_apply, coordinateCupColumn, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
    rw [heq]
    exact ser
  -- (15.reader) at the pair and the part of grade zero
  obtain ⟨Z, hZ0, hread⟩ := bend_readerC cp pcp b (Fin.append w₂ (w₁ ∘ Fin.rev)) (Fin.append p₂ (fun i => -p₁ i.rev))
    _ isoK wireP (rcp b) (rmcp b) hv0 realv
  have hread' : ∀ x : fineWire d b → ℂ, bendPass cp b *ᵥ (fun r => x r.1 * Z (fineZero d b) r.2) =
      fun p => ∑ γ, Z γ p.1 * (fineLabel d b γ *ᵥ x) p.2 := by
    intro x; rw [hZ0]; exact hread x
  have hPV0 := passesVectorOn_of_reader cp pcp hread' δ
  have hn := norm_sq_ne_zeroG hv0
  have hkey : ∀ s, Z (fineZero d b) s = (∑ t, star (v t) * v t)⁻¹ * bentVec (lineRankOne v) s := by
    intro s
    rw [hZ0]
    simp [lineProjG, bentVec, lineRankOne, Matrix.mul_apply, vcolG, Matrix.conjTranspose_apply]
  have hpass : PassesVectorOn Pz.P (objectPassPair (stringPass d cp (sideString b δ))
      (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (cp b)) (sideString b δ)))
      (bentVec (lineRankOne v)) Pz.P := by
    rw [Pz.eq]
    intro w x' x
    have h := hPV0 w x' x
    simp only [hkey] at h
    apply mul_left_cancel₀ (inv_ne_zero hn)
    calc (∑ t, star (v t) * v t)⁻¹ * ∑ x₀, (∑ s, objectPassPair (stringPass d cp (sideString b δ))
            (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (cp b)) (sideString b δ)) (w, x') (x₀, s) *
              bentVec (lineRankOne v) s) * gradeZeroProj d (sideString b δ) x₀ x
        = ∑ x₀, (∑ s, objectPassPair (stringPass d cp (sideString b δ))
            (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (cp b)) (sideString b δ)) (w, x') (x₀, s) *
              ((∑ t, star (v t) * v t)⁻¹ * bentVec (lineRankOne v) s)) * gradeZeroProj d (sideString b δ) x₀ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₀ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := h
      _ = _ := by ring
  -- (15.keeps) at the pair wire
  have hhcp : ∀ b a a', (passageBlock (cp b) a a')ᴴ = passageBlock (cp b) a a' := fun b => (mcp b).hermitian
  have hU := stringPass_unitary_of d cp hhcp (fun b => ⟨(pcp b).1, (pcp b).2.1⟩) (sideString b δ)
  have hrow := stringPass_rowSum_of d cp hhcp (fun b => (pcp b).2.2.2) (sideString b δ)
  have htcp : ∀ b, Transparent (cp b) (fun p => (J₂ᴴ *ᵥ s₂) p.1 * (star (J₁ᴴ *ᵥ s₁)) p.2) := fun b =>
    transparent_successiveCarrier (compressPass_transparent hJ₂ (hc₂ b) hs₂ (hs₂t b))
      (transparent_mate (bu₁ b) (compressPass_transparent hJ₁ (hc₁ b) hs₁ (hs₁t b)))
  have ht₀ : (fun p : Fin (SymPlGH.Decision.Spaces.Pair.isoRank Q₂) × Fin (SymPlGH.Decision.Spaces.Pair.isoRank Q₁) =>
      (J₂ᴴ *ᵥ s₂) p.1 * (star (J₁ᴴ *ᵥ s₁)) p.2) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp n1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp n2
    intro h0
    have := congrFun h0 (j, i)
    simp only [Pi.star_apply, Pi.zero_apply, mul_eq_zero, star_eq_zero] at this
    rcases this with h | h
    · exact hj h
    · exact hi h
  have hmem := stringPass_mem_bank d X.palette (Fin.append w₂ (w₁ ∘ Fin.rev)) (Fin.append p₂ (fun i => -p₁ i.rev))
    _ cp hhcp isoK wireP (fun b => d.F.wire b) (emptyWire_mem d) rcp (sideString b δ)
  have Ad : BankAdjointData X.palette := ⟨X.mirror, X.edge, X.left, X.right, X.conj, X.keep⟩
  have hk := keeps_of_transparent_bank d X.palette _ _ _ Ad isoK wireP (sideString b δ) (X.finite _)
    (stringPass d cp (sideString b δ)) hU hrow ht₀ (stringPass_transparent_of d cp hhcp htcp _) hmem Pz.herm Pz.idem
    Pz.actual (by rw [Pz.eq]; exact gradeZeroProj_ones d _)
  -- (15.neutral) at the pair wire
  have hneu := neutral_of_passesBent (stringPass d cp (sideString b δ))
    (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (cp b)) (sideString b δ)) hU.1
    (passesVector_wireCup_of_cupRel (string_cupRel_of cp pcp _)) Pz.herm Pz.idem hk hv0 hpass
  obtain ⟨U, -, -, hUx⟩ := hneu
  have hPV := passesVectorOn_of_neutral Pz.idem hUx
  refine ⟨U * Pz.P, ?_⟩
  -- read on the ranges
  have bm₁ : ∀ b, CheckerboardBlockProjections (SymPlGH.Paper.StepsDualYB.mate (u₁ b)) := fun b =>
    SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (SymPlGH.Paper.StepsDualYB.mate_isPassage (pu₁ b))
  have e1 : stringPass d cp (sideString b δ) = objectPassPair (stringPass d u₂ (sideString b δ))
      (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (u₁ b)) (sideString b δ)) := by
    rw [stringPass_pairPass u₂ (fun b => SymPlGH.Paper.StepsDualYB.mate (u₁ b)) (fun b => (bu₂ b).hermitian)
      (fun b => (bm₁ b).hermitian) (fun b => (mcp b).hermitian), objectPassPair_eq]
  have e2 : stringPass d u₂ (sideString b δ) = compPass J₂ (stringPass d c₂ (sideString b δ)) :=
    (compPass_of_cut hJ₂ (stringPass_cut_eq d hJ₂ c₂ hc₂ _)).symm
  have hJ₁s := isoMat_map_star hJ₁ hQ₁p.1
  have e3 : stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (u₁ b)) (sideString b δ) =
      compPass (J₁.map star) (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c₁ b)) (sideString b δ)) := by
    have ef : (fun b => SymPlGH.Paper.StepsDualYB.mate (u₁ b)) =
        fun b => rangeCompressPass (J₁.map star) (SymPlGH.Paper.StepsDualYB.mate (c₁ b)) := by
      funext b; exact mate_rangeCompressPass J₁ (c₁ b)
    rw [ef]
    exact (compPass_of_cut hJ₁s (stringPass_cut_eq d hJ₁s _ (fun b => (hc₁ b).mate) _)).symm
  rw [e1, e2, e3, objectPassPair_compPass] at hPV
  have hK := kron_isometry hJ₂a (map_star_isometry hJ₁a)
  have hsupp : objectPassPair (stringPass d c₂ (sideString b δ))
        (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c₁ b)) (sideString b δ)) *
        ((1 : Matrix _ _ ℂ) ⊗ₖ ((J₂ ⊗ₖ J₁.map star) * (J₂ ⊗ₖ J₁.map star)ᴴ)) =
      (((J₂ ⊗ₖ J₁.map star) * (J₂ ⊗ₖ J₁.map star)ᴴ) ⊗ₖ (1 : Matrix _ _ ℂ)) *
        objectPassPair (stringPass d c₂ (sideString b δ))
          (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c₁ b)) (sideString b δ)) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hJ₂b, hJ₁s.2, objectPassPair_eq,
      matrixCarrierNaturality_iff_block]
    intro a a'
    rw [passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, string_blocks_comm d hc₂, string_blocks_comm d (fun b => (hc₁ b).mate)]
  have := passesVectorOn_of_compPass _ hK hsupp hPV
  rwa [kron_mulVec_bentVec, hfeq] at this

end Local

section OnRange

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LP" => FramedCyclicPresentation.localPalette D period

/-- The chart of a string with the list adjoined. -/
abbrev listedChart (T : List Bool) : WordChart LP (G × strType q T) :=
  ((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString T)

theorem finePassOfOn_onRange {T : List Bool} {Q : Matrix (G × strType q T) (G × strType q T) ℂ}
    (W : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T Q) (b : Bool) :
    PassageOnRange Q (finePassOfOn W b) := by
  cases b
  · exact W.onRangeL
  · exact W.onRangeR

theorem finePassOfOn_seed {T : List Bool} {Q : Matrix (G × strType q T) (G × strType q T) ℂ}
    (W : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T Q) (b : Bool) :
    Transparent (finePassOfOn W b) W.seed := by
  cases b
  · exact W.seed_transparentL
  · exact W.seed_transparentR

/-- **The passages of a wire that the fine classes pass on a range are realisable in the fine palette**, at the
lifted currents. -/
theorem finePassOfOn_mem (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr) {T : List Bool}
    {Q : Matrix (G × strType q T) (G × strType q T) ℂ}
    (W : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T Q) (b : Bool) :
    finePassOfOn W b ∈ M.X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (listedChart (M := M) (sort := sort) T).side)
      (Fin.append (listedChart (M := M) (sort := sort) T).side (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((listedChart (M := M) (sort := sort) T).current i)))
      (Fin.append (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((listedChart (M := M) (sort := sort) T).current i)) 0)
      (orderedProductChart (d.F.chart b) (listedChart (M := M) (sort := sort) T).chart)
      (orderedProductChart (listedChart (M := M) (sort := sort) T).chart (d.F.chart b)) := by
  have e1 : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : WordChart LP Y), B.current = 0 →
      (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        (((listedChart (M := M) (sort := sort) T).tensor B).current i)) =
      Fin.append (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((listedChart (M := M) (sort := sort) T).current i)) 0 := by
    intro Y _ _ B hB
    show (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
      (Fin.append (listedChart (M := M) (sort := sort) T).current B.current i)) = _
    rw [hB, SymPlGH.Evaluation.Odd.Record.liftCurrent_append, SymPlGH.Evaluation.Odd.Record.liftCurrent_zero_fun]
  have e2 : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : WordChart LP Y), B.current = 0 →
      (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((B.tensor (listedChart (M := M) (sort := sort) T)).current i)) =
      Fin.append 0 (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((listedChart (M := M) (sort := sort) T).current i)) := by
    intro Y _ _ B hB
    show (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
      (Fin.append B.current (listedChart (M := M) (sort := sort) T).current i)) = _
    rw [hB, SymPlGH.Evaluation.Odd.Record.liftCurrent_append, SymPlGH.Evaluation.Odd.Record.liftCurrent_zero_fun]
  cases b
  · have h := lxfer.mem_lift W.realL
    rw [e1 (shoreFineWires M d).wordL rfl, e2 (shoreFineWires M d).wordL rfl] at h
    have h2 := M.X.palette.currentCodeMapBank_adjoint M.X.mirror M.X.edge M.X.left M.X.right M.X.conj M.X.keep h
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordL,
      WordChart.tensor_chart _ (shoreFineWires M d).wordL] at h2
    exact h2
  · have h := lxfer.mem_lift W.realR
    rw [e1 (shoreFineWires M d).wordR rfl, e2 (shoreFineWires M d).wordR rfl] at h
    have h2 := M.X.palette.currentCodeMapBank_adjoint M.X.mirror M.X.edge M.X.left M.X.right M.X.conj M.X.keep h
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordR,
      WordChart.tensor_chart _ (shoreFineWires M d).wordR] at h2
    exact h2

/-- **The local neutral relation at wires that the fine classes pass on ranges** (10d): for realisable `f` between
the ranges, `f ≠ 0`, and a string of fine classes of one side and their duals, the object `(c₂ X, c̄₁ X)` passes the
bent vector of `f` up to a map of the part of grade zero. -/
theorem local_neutral_onRange (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    {T₁ T₂ : List Bool} {Q₁ : Matrix (G × strType q T₁) (G × strType q T₁) ℂ}
    {Q₂ : Matrix (G × strType q T₂) (G × strType q T₂) ℂ}
    (W₁ : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T₁ Q₁)
    (W₂ : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T₂ Q₂)
    (f : Matrix (G × strType q T₂) (G × strType q T₁) ℂ) (hf : (shoreKindCharts M).Realisable sort T₁ T₂ f)
    (hfQ : Q₂ * f * Q₁ = f) (hf0 : f ≠ 0) (b : Bool) (δ : List Bool) (Pz : GradeZeroString d (sideString b δ)) :
    ∃ V : Matrix (stringWire d (sideString b δ)) (stringWire d (sideString b δ)) ℂ,
      PassesVectorOn Pz.P (objectPassPair (stringPass d (finePassOfOn W₂) (sideString b δ))
        (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (finePassOfOn W₁ b)) (sideString b δ)))
        (bentVec f) V := by
  have hQ₁ := lxfer.mem_lift W₁.Q_real
  have hQ₂ := lxfer.mem_lift W₂.Q_real
  have hfF := lxfer.mem_lift hf
  exact local_passesVectorOn d (listedChart (M := M) (sort := sort) T₁).iso (listedChart (M := M) (sort := sort) T₂).iso
    hQ₁ hQ₂ (finePassOfOn_onRange W₁) (finePassOfOn_onRange W₂) (finePassOfOn_mem lxfer W₁) (finePassOfOn_mem lxfer W₂)
    W₁.seed_mem W₂.seed_mem W₁.seed_ne W₂.seed_ne (finePassOfOn_seed W₁) (finePassOfOn_seed W₂) hfF hf0 hfQ b δ Pz

end OnRange

end SymPlGH.Paper.Section15Steps
