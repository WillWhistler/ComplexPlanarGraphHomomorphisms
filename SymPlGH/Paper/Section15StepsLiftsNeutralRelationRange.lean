module

public import SymPlGH.Paper.Section15StepsLiftsLocalNeutralAll

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, (10d): the local neutral relation for every string, with the map of the part of grade zero

The local neutral relation of `Section15StepsLiftsLocalNeutralAll` in the form of (15.neutral): the object
`(c₂ X, c̄₁ X)` passes the bent vector of a realisable nonzero map `f` between the ranges up to `U P_X`, with `U` a map
that commutes with the part of grade zero `P_X` (`local_neutralRelation_all`, `local_neutralRelation_onRange_all`).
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

  (hyb₁ : ProbeHalfBraid (finePass d false true) (c₁ false) (c₁ true))
  (hyb₂ : ProbeHalfBraid (finePass d false true) (c₂ false) (c₂ true))

include iso₁ iso₂ hQ₁ hQ₂ hc₁ hc₂ hc₁r hc₂r hs₁ hs₂ hs₁0 hs₂0 hs₁t hs₂t hf hf0 hfQ hyb₁ hyb₂ in
/-- **The local neutral relation for every string** (10d, Lemma 15.31 at the wire `T₂ ⊗ T̄₁` read on the ranges):
when the passages of the two sides satisfy the Yang–Baxter relation with the passage of Lemma 15.25, for every string
of fine classes of both sides and their duals, the object `(c₂ X, c̄₁ X)` passes the bent vector of `f` up to a map of
the part of grade zero. -/
theorem local_neutralRelation_all (L : List FineLetter) (Pz : GradeZeroString d L) :
    ∃ U : Matrix (stringWire d L) (stringWire d L) ℂ, U * Pz.P = Pz.P * U ∧
      PassesVectorOn Pz.P (objectPassPair (stringPass d c₂ L)
        (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c₁ b)) L)) (bentVec f) (U * Pz.P) := by
  have : Nonempty (fineWire d false) := FineCodeData.nonempty d false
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
  have : Nonempty (Fin (SymPlGH.Decision.Spaces.Pair.isoRank Q₁)) := ⟨(Function.ne_iff.mp n1).choose⟩
  have : Nonempty (Fin (SymPlGH.Decision.Spaces.Pair.isoRank Q₂)) := ⟨(Function.ne_iff.mp n2).choose⟩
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
  have ybu₁ : ProbeHalfBraid (finePass d false true) (u₁ false) (u₁ true) :=
    hyb₁.restrict J₁ hJ₁a (fun a a' => by rw [passageBlock_rangeCompressPass, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hJ₁b, ((hc₁ false).2.2.1 a a').2]) (fun a a' => by rw [passageBlock_rangeCompressPass, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hJ₁b, ((hc₁ true).2.2.1 a a').2])
  have ybu₂ : ProbeHalfBraid (finePass d false true) (u₂ false) (u₂ true) :=
    hyb₂.restrict J₂ hJ₂a (fun a a' => by rw [passageBlock_rangeCompressPass, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hJ₂b, ((hc₂ false).2.2.1 a a').2]) (fun a a' => by rw [passageBlock_rangeCompressPass, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hJ₂b, ((hc₂ true).2.2.1 a a').2])
  have ybcp : ProbeHalfBraid (finePass d false true) (cp false) (cp true) := by
    obtain ⟨-, iso, coiso, cA, cB, un⟩ := (fine_passages d).1 false true
    have hC : SymPlGH.Paper.CarriedPassage.IsLabelPassage (finePass d false true) := ⟨iso, coiso, cA, cB, un⟩
    exact ybu₂.successiveCarrier (SymPlGH.Paper.StepsDualYB.dual_yb hC (pu₁ false) (pu₁ true) ybu₁)
  have oneSide : ∀ (b : Bool) (L' : List FineLetter), (∀ l ∈ L', l.1 = b) →
      NeutralRelation (gradeZeroProj d L') (stringPass d cp L') v := by
    intro b L' hL'
    obtain ⟨δ, rfl⟩ := exists_duals_of_side b L' hL'
    have Pz' : GradeZeroString d (sideString b δ) := GradeZeroString.ofActual d _ (gradeZeroProj_actual d _)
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
    have hpass : PassesVectorOn Pz'.P (objectPassPair (stringPass d cp (sideString b δ))
        (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (cp b)) (sideString b δ)))
        (bentVec (lineRankOne v)) Pz'.P := by
      rw [Pz'.eq]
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
      (stringPass d cp (sideString b δ)) hU hrow ht₀ (stringPass_transparent_of d cp hhcp htcp _) hmem Pz'.herm Pz'.idem
      Pz'.actual (by rw [Pz'.eq]; exact gradeZeroProj_ones d _)
    -- (15.neutral) at the pair wire
    have hneu := neutral_of_passesBent (stringPass d cp (sideString b δ))
      (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (cp b)) (sideString b δ)) hU.1
      (passesVector_wireCup_of_cupRel (string_cupRel_of cp pcp _)) Pz'.herm Pz'.idem hk hv0 hpass

    rw [← Pz'.eq]
    exact hneu
  have hneu : NeutralRelation Pz.P (stringPass d cp L) v := by
    rw [Pz.eq]
    exact neutral_of_sides cp (fun b => (mcp b).hermitian) ybcp v oneSide L
  obtain ⟨U, hUP, -, hUx⟩ := hneu
  have hPV := passesVectorOn_of_neutral Pz.idem hUx
  refine ⟨U, hUP, ?_⟩
  -- read on the ranges
  have bm₁ : ∀ b, CheckerboardBlockProjections (SymPlGH.Paper.StepsDualYB.mate (u₁ b)) := fun b =>
    SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (SymPlGH.Paper.StepsDualYB.mate_isPassage (pu₁ b))
  have e1 : stringPass d cp (L) = objectPassPair (stringPass d u₂ (L))
      (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (u₁ b)) (L)) := by
    rw [stringPass_pairPass u₂ (fun b => SymPlGH.Paper.StepsDualYB.mate (u₁ b)) (fun b => (bu₂ b).hermitian)
      (fun b => (bm₁ b).hermitian) (fun b => (mcp b).hermitian), objectPassPair_eq]
  have e2 : stringPass d u₂ (L) = compPass J₂ (stringPass d c₂ (L)) :=
    (compPass_of_cut hJ₂ (stringPass_cut_eq d hJ₂ c₂ hc₂ _)).symm
  have hJ₁s := isoMat_map_star hJ₁ hQ₁p.1
  have e3 : stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (u₁ b)) (L) =
      compPass (J₁.map star) (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c₁ b)) (L)) := by
    have ef : (fun b => SymPlGH.Paper.StepsDualYB.mate (u₁ b)) =
        fun b => rangeCompressPass (J₁.map star) (SymPlGH.Paper.StepsDualYB.mate (c₁ b)) := by
      funext b; exact mate_rangeCompressPass J₁ (c₁ b)
    rw [ef]
    exact (compPass_of_cut hJ₁s (stringPass_cut_eq d hJ₁s _ (fun b => (hc₁ b).mate) _)).symm
  rw [e1, e2, e3, objectPassPair_compPass] at hPV
  have hK := kron_isometry hJ₂a (map_star_isometry hJ₁a)
  have hsupp : objectPassPair (stringPass d c₂ (L))
        (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c₁ b)) (L)) *
        ((1 : Matrix _ _ ℂ) ⊗ₖ ((J₂ ⊗ₖ J₁.map star) * (J₂ ⊗ₖ J₁.map star)ᴴ)) =
      (((J₂ ⊗ₖ J₁.map star) * (J₂ ⊗ₖ J₁.map star)ᴴ) ⊗ₖ (1 : Matrix _ _ ℂ)) *
        objectPassPair (stringPass d c₂ (L))
          (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c₁ b)) (L)) := by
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

/-- **The local neutral relation at wires that the fine classes pass on ranges, for every string** (10d): for realisable
`f` between the ranges, `f ≠ 0`, and a string of fine classes of both sides and their duals, the object `(c₂ X, c̄₁ X)`
passes the bent vector of `f` up to a map of the part of grade zero. -/
theorem local_neutralRelation_onRange_all (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    {T₁ T₂ : List Bool} {Q₁ : Matrix (G × strType q T₁) (G × strType q T₁) ℂ}
    {Q₂ : Matrix (G × strType q T₂) (G × strType q T₂) ℂ}
    (W₁ : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T₁ Q₁)
    (W₂ : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T₂ Q₂)
    (f : Matrix (G × strType q T₂) (G × strType q T₁) ℂ) (hf : (shoreKindCharts M).Realisable sort T₁ T₂ f)
    (hfQ : Q₂ * f * Q₁ = f) (hf0 : f ≠ 0) (L : List FineLetter) (Pz : GradeZeroString d L) :
    ∃ U : Matrix (stringWire d L) (stringWire d L) ℂ, U * Pz.P = Pz.P * U ∧
      PassesVectorOn Pz.P (objectPassPair (stringPass d (finePassOfOn W₂) L)
        (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (finePassOfOn W₁ b)) L))
        (bentVec f) (U * Pz.P) := by
  have hQ₁ := lxfer.mem_lift W₁.Q_real
  have hQ₂ := lxfer.mem_lift W₂.Q_real
  have hfF := lxfer.mem_lift hf
  exact local_neutralRelation_all d (listedChart (M := M) (sort := sort) T₁).iso (listedChart (M := M) (sort := sort) T₂).iso
    hQ₁ hQ₂ (finePassOfOn_onRange W₁) (finePassOfOn_onRange W₂) (finePassOfOn_mem lxfer W₁) (finePassOfOn_mem lxfer W₂)
    W₁.seed_mem W₂.seed_mem W₁.seed_ne W₂.seed_ne (finePassOfOn_seed W₁) (finePassOfOn_seed W₂) hfF hf0 hfQ
    W₁.braid W₂.braid L Pz

end OnRange


section Range

variable {X T : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- **The projection rule (150) on the range of a projection**: if the passage `c` is unitary on the range of `Q`
(`c^* c = 1 ⊗ Q`), `E ≠ 0` an idempotent below `Q`, and the map rule holds for `E` up to `U P` with `U` commuting
with `P`, then `c (1 ⊗ E) = (E ⊗ 1) c` on the range of `P`. -/
theorem projection_rule_range (c : Matrix (T × X) (X × T) ℂ) {Q : Matrix T T ℂ}
    (hc : cᴴ * c = (1 : Matrix X X ℂ) ⊗ₖ Q) {E : Matrix T T ℂ} (hE : E * E = E) (hE0 : E ≠ 0) (hQE : Q * E = E)
    {P U : Matrix X X ℂ} (hP : P * P = P) (hUP : U * P = P * U)
    (h : c * ((1 : Matrix X X ℂ) ⊗ₖ E) * (P ⊗ₖ (1 : Matrix T T ℂ)) =
      (E ⊗ₖ (1 : Matrix X X ℂ)) * c * ((U * P) ⊗ₖ (1 : Matrix T T ℂ))) :
    c * ((1 : Matrix X X ℂ) ⊗ₖ E) * (P ⊗ₖ (1 : Matrix T T ℂ)) =
      (E ⊗ₖ (1 : Matrix X X ℂ)) * c * (P ⊗ₖ (1 : Matrix T T ℂ)) := by
  set V := U * P with hVdef
  have hPV : P * V = V := by rw [hVdef, ← Matrix.mul_assoc, ← hUP, Matrix.mul_assoc, hP]
  set I1 := (1 : Matrix T T ℂ)
  set Ek := (1 : Matrix X X ℂ) ⊗ₖ E
  set eE := E ⊗ₖ (1 : Matrix X X ℂ)
  have kc : ∀ Y : Matrix X X ℂ, Ek * (Y ⊗ₖ I1) = (Y ⊗ₖ I1) * Ek := fun Y => by
    simp only [Ek, I1, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have kk : ∀ Y Z : Matrix X X ℂ, (Y ⊗ₖ I1) * (Z ⊗ₖ I1) = (Y * Z) ⊗ₖ I1 := fun Y Z => by
    simp only [I1, ← mul_kronecker_mul, Matrix.one_mul]
  have hEE : Ek * Ek = Ek := by
    simp only [Ek, ← mul_kronecker_mul, Matrix.one_mul, hE]
  have eEE : eE * eE = eE := by
    simp only [eE, ← mul_kronecker_mul, Matrix.one_mul, hE]
  have h' : c * (Ek * (P ⊗ₖ I1)) = eE * (c * (V ⊗ₖ I1)) := by
    simpa only [Matrix.mul_assoc] using h
  have h1 : c * (Ek * (P ⊗ₖ I1)) = eE * (c * ((V * V) ⊗ₖ I1)) := by
    calc c * (Ek * (P ⊗ₖ I1)) = c * (Ek * (Ek * (P ⊗ₖ I1))) := by
          rw [← Matrix.mul_assoc Ek Ek, hEE]
      _ = c * (Ek * (P ⊗ₖ I1)) * Ek := by simp only [Matrix.mul_assoc]; rw [kc P]
      _ = eE * (c * (V ⊗ₖ I1)) * Ek := by rw [h']
      _ = eE * (c * (Ek * ((P ⊗ₖ I1) * (V ⊗ₖ I1)))) := by
          rw [kk, hPV, kc V]; simp only [Matrix.mul_assoc]
      _ = eE * (c * (Ek * (P ⊗ₖ I1)) * (V ⊗ₖ I1)) := by simp only [Matrix.mul_assoc]
      _ = eE * (c * ((V * V) ⊗ₖ I1)) := by
          rw [h']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc eE eE, eEE, kk]
  have h2 : c * (Ek * (V ⊗ₖ I1)) = eE * (c * ((V * V) ⊗ₖ I1)) := by
    calc c * (Ek * (V ⊗ₖ I1)) = c * (Ek * (P ⊗ₖ I1)) * (V ⊗ₖ I1) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, kk, hPV]
      _ = eE * (c * ((V * V) ⊗ₖ I1)) := by
          rw [h']; simp only [Matrix.mul_assoc, kk]
  have h3 : c * ((P - V) ⊗ₖ E) = 0 := by
    have : (P - V) ⊗ₖ E = Ek * (P ⊗ₖ I1) - Ek * (V ⊗ₖ I1) := by
      simp only [Ek, I1, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp [sub_mul]
    rw [this, Matrix.mul_sub, h1, h2, sub_self]
  have h4 : (P - V) ⊗ₖ E = 0 := by
    have k := congrArg (fun M => cᴴ * M) h3
    simp only [← Matrix.mul_assoc, hc, Matrix.mul_zero] at k
    rwa [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQE] at k
  have hVP : V = P := by
    obtain ⟨s, s', hs⟩ : ∃ s s', E s s' ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hE0 (Matrix.ext hh)
    ext x y
    have := congrFun (congrFun h4 (x, s)) (y, s')
    simp only [Matrix.kroneckerMap_apply, Matrix.zero_apply] at this
    have := (mul_eq_zero.mp this).resolve_right hs
    rw [Matrix.sub_apply, sub_eq_zero] at this
    exact this.symm
  rw [h, hVP]

end Range

end SymPlGH.Paper.Section15Steps
