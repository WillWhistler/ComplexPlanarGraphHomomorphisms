module

public import SymPlGH.Even.Direct.CarryVariantTransport
public import SymPlGH.Even.Support.RailBraid
public import SymPlGH.Problem.Native.NativeOriginalThreeCodeBank
public import SymPlGH.Problem.Native.NativeCoarseCarryComparison
public import SymPlGH.Evaluation.Symmetric.KroneckerSingle

/-!
# The carry passes the class code through the gate of `A_R` with `g⁻¹` at both sources

See Section 14.

For the carry of a tag, with the passage `τ` of the class code (Lemma 14.24) and the passage `p` of `A_R`
(Section 14), the transport of the exchange `g⁻¹` of the class code with the host of `A_R` through the carry
is a placed exchange `T` with `F_BD (g⁻¹ ⊗ 1) = (1 ⊗ T) F_DB` (Lemma 13.11). Both passages of the
carry carry the matched vectors
`e_(J(y)) ⊗ e_y` unchanged up to exchange (`carryClassPass` fixes the diagonal, `packetAt_rightPoint`), and so does
`g⁻¹`; so `T` has the matched values of `g⁻¹` (`transport_matched`), and the cofacial rigidity at the matched rows
gives `T = g⁻¹` (`carryClassRight_cube`).

* `successiveCablePassage_mulVec_single`: a cable of two passages carrying basis vectors to basis vectors.
* `carryClassRight_cube`: the gate square of the carry for the class code and `A_R`, `g⁻¹ → g⁻¹`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {X U S : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U] [Fintype S] [DecidableEq S]

/-- **A cable of two passages carrying basis vectors to basis vectors**: if `R` carries `e_(s, x)` to `e_(x', s')`
and `L` carries `e_(u, x')` to `e_(x'', u')`, the successive cable carries `e_((u, s), x)` to `e_(x'', (u', s'))`. -/
theorem successiveCablePassage_mulVec_single (L : Matrix (X × U) (U × X) ℂ) (R : Matrix (X × S) (S × X) ℂ)
    {u u' : U} {s s' : S} {x x' x'' : X}
    (hR : R *ᵥ Pi.single (s, x) 1 = Pi.single (x', s') 1) (hL : L *ᵥ Pi.single (u, x') 1 = Pi.single (x'', u') 1) :
    successiveCablePassage L R *ᵥ Pi.single ((u, s), x) 1 = Pi.single (x'', (u', s')) 1 := by
  have eR : ∀ m t, R (m, t) (s, x) = if (m, t) = (x', s') then 1 else 0 := by
    intro m t
    have h := congrFun hR (m, t)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have eL : ∀ a v, L (a, v) (u, x') = if (a, v) = (x'', u') then 1 else 0 := by
    intro a v
    have h := congrFun hL (a, v)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  funext ⟨a, v, t⟩
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, eR, mul_ite, mul_one, mul_zero,
    Prod.mk.injEq]
  by_cases ht : t = s'
  · subst ht
    simp only [and_true]
    rw [Finset.sum_eq_single x']
    · simp only [ite_true]
      rw [eL]
      by_cases hav : a = x'' ∧ v = u'
      · obtain ⟨rfl, rfl⟩ := hav
        simp
      · simp only [Prod.mk.injEq, hav, ite_false]
    · intro m _ hm
      simp [hm]
    · simp
  · simp only [ht, and_false, ite_false, Finset.sum_const_zero]

/-- A passage beside the identity carries a basis vector to the image of its first factor beside it. -/
theorem kronecker_one_mulVec_single {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix B A ℂ) (a : A) (x : X) :
    (M ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ Pi.single (a, x) 1 = fun p => (M *ᵥ Pi.single a 1) p.1 * (if p.2 = x then 1 else 0) := by
  rw [SymPlGH.Evaluation.Symmetric.CodeGenerator.kron_mulVec_single, Matrix.one_mulVec]; simp only [Pi.single_apply]

/-- The identity beside a passage carries a basis vector to the basis vector beside the image. -/
theorem one_kronecker_mulVec_single {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix B A ℂ) (x : X) (a : A) :
    ((1 : Matrix X X ℂ) ⊗ₖ M) *ᵥ Pi.single (x, a) 1 = fun p => (if p.1 = x then 1 else 0) * (M *ᵥ Pi.single a 1) p.2 := by
  rw [SymPlGH.Evaluation.Symmetric.CodeGenerator.kron_mulVec_single, Matrix.one_mulVec]; simp only [Pi.single_apply]

end SymPlGH.CopyPartition

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
  SymPlGH.Envelope
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- **The passage of `A_R` through the carry of a tag** (Section 13). -/
def carryRightPass (tag : RightCarryLabel period phasePeriod) :=
  (C.packetAt DL.control tag).val.right.operator

include fixed finite in
set_option maxHeartbeats 720000 in
/-- **The carry passes the class code through the gate of `A_R` with `g⁻¹` at both sources**
(Lemmas 13.11 and 14.24): the passage of `A_R` through the carry of a tag and the passage
of the class code braid, with the passage `g⁻¹` of the class code through `A_R` at both ends. -/
theorem carryClassRight_cube (tag : RightCarryLabel period phasePeriod) (t : NativeSourceUnit period phasePeriod) :
    successiveCablePassage (carryRightPass D DL DR C tag) (carryClassPass D DL DR C tag) *
        ((@id (Matrix (Fin q × Fine) (Fine × Fin q) ℂ) (codeStrandR D DL DR C t .classCode)) ⊗ₖ
          (1 : Matrix Fine Fine ℂ)) =
      ((1 : Matrix Fine Fine ℂ) ⊗ₖ (@id (Matrix (Fin q × Fine) (Fine × Fin q) ℂ) (codeStrandR D DL DR C t .classCode))) *
        successiveCablePassage (carryClassPass D DL DR C tag) (carryRightPass D DL DR C tag) := by
  have : Nonempty Fine := entranceCodeType_nonempty D DL DR .classCode
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR .classCode) := entranceCodeType_nonempty D DL DR .classCode
  let U₀ := tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode
  let Q := NativeProbePlacement.identityCut U₀
  let Lc := (C.packetAt DL.control tag).val.cut
  obtain ⟨-, blocks, fix, paid, -⟩ := C.exists_originalRightNeutralCarryPassage DL.control tag
  have code : (C.originalNeutralCarryReader DL.control tag).chart = D.classCodeChart DR C :=
    D.originalNeutralCarryReader_chart_classCode DR C DL.control tag
  have lawsF : CheckerboardBlockProjections (carryClassPass D DL DR C tag) := blocks
  have fixF : ∀ j : Fine, carryClassPass D DL DR C tag *ᵥ Pi.single (j, j) 1 = Pi.single (j, j) 1 := fix
  have lawsG : CheckerboardBlockProjections (carryRightPass D DL DR C tag) := (C.packetAt DL.control tag).val.right.blocks
  have F : (Q.tensor Lc).PaidMap (Lc.tensor Q) (carryClassPass D DL DR C tag) :=
    (CodeLetterRead.ofPaid Lc (C.originalNeutralCarryReader DL.control tag) paid blocks).toPaid Lc Q rfl code.symm
  have G : (DR.control.hostPacketCut.tensor Lc).PaidMap (Lc.tensor DR.control.hostPacketCut)
      (carryRightPass D DL DR C tag) :=
    (C.packetAt DL.control tag).val.right.paid DR.control
  obtain ⟨Gg, hGg, matchG⟩ := D.exists_originalBankRightFineOwnPassage DL DR C
  let Eg := Gg.adjoint DR.control
  have hEg : Eg.exchange = codeStrandR D DL DR C t .classCode := by
    change Gg.exchangeᴴ = _
    rw [hGg]
    rfl
  have H : (Q.tensor DR.control.hostPacketCut).PaidMap (DR.control.hostPacketCut.tensor Q) Eg.exchange :=
    D.paidExchange (Q := Q) (S := DR.control.hostPacketCut) Eg
  have inverse := D.paidCodeExchange_inverseEndBraid DR.control F G H lawsF lawsG Eg.iso Eg.coiso Eg.copyLeft
    Eg.copyRight Eg.units (D.paidProbeCopy U₀ rfl) DR.control.paidHostCopy rfl rfl (finite _ _)
  have transported : ∃ Tr : Matrix (Fin q × Fine) (Fine × Fin q) ℂ,
      Nonempty ((Q.tensor DR.control.hostPacketCut).PaidMap (DR.control.hostPacketCut.tensor Q) Tr) ∧
        Trᴴ * Tr = 1 ∧ Tr * Trᴴ = 1 ∧
        successiveCablePassage (carryRightPass D DL DR C tag) (carryClassPass D DL DR C tag) *
            (Eg.exchange ⊗ₖ (1 : Matrix Fine Fine ℂ)) =
          ((1 : Matrix Fine Fine ℂ) ⊗ₖ Tr) *
            successiveCablePassage (carryClassPass D DL DR C tag) (carryRightPass D DL DR C tag) :=
    ⟨_, D.exists_paidTransportedCodeExchange_of_inverseBraid DR.control F G H lawsF lawsG Eg.iso Eg.coiso
      (probeExchange_reflection Eg.exchange Eg.iso Eg.coiso Eg.copyLeft Eg.copyRight) inverse⟩
  obtain ⟨Tr, ⟨placed⟩, iso, coiso, slide⟩ := transported
  let Xt := NativeProbeExchange.ofSlide (Q := Q) (S := DR.control.hostPacketCut) Eg DR.control lawsF lawsG slide iso
    coiso placed
  let chart1 := FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine
  have point : ∀ y, carryRightPass D DL DR C tag *ᵥ Pi.single (y, chart1.fine y) 1 =
      Pi.single (chart1.fine y, y) 1 := C.packetAt_rightPoint DL.control tag
  have gMatch : ∀ y, Eg.exchange *ᵥ Pi.single (chart1.fine y, y) 1 = Pi.single (y, chart1.fine y) 1 := by
    intro y
    have h := congrArg (fun v => Gg.exchangeᴴ *ᵥ v) (matchG y)
    simp only [Matrix.mulVec_mulVec, Gg.iso, Matrix.one_mulVec] at h
    exact h.symm
  have single_pair : ∀ (a : Fin q × Fine) (j : Fine),
      (fun p : (Fin q × Fine) × Fine => (Pi.single a (1 : ℂ) : Fin q × Fine → ℂ) p.1 * (if p.2 = j then 1 else 0)) =
        Pi.single (a, j) 1 := by
    intro a j
    funext ⟨b, k⟩
    by_cases hb : b = a <;> by_cases hk : k = j <;> simp [hb, hk]
  have tMatch : ∀ y, Tr *ᵥ Pi.single (chart1.fine y, y) 1 = Pi.single (y, chart1.fine y) 1 := by
    intro y
    have e := congrArg (fun M => M *ᵥ Pi.single ((chart1.fine y, y), chart1.fine y) 1) slide
    simp only [← Matrix.mulVec_mulVec] at e
    rw [kronecker_one_mulVec_single, gMatch, single_pair,
      successiveCablePassage_mulVec_single _ _ (fixF (chart1.fine y)) (point y),
      successiveCablePassage_mulVec_single _ _ (point y) (fixF (chart1.fine y)), one_kronecker_mulVec_single] at e
    funext w
    have ew := congrFun e (chart1.fine y, w)
    simpa [Pi.single_apply] using ew.symm
  have xMatch : ∀ y, (Xt.adjoint DR.control).exchange *ᵥ Pi.single (y, chart1.fine y) 1 =
      Pi.single (chart1.fine y, y) 1 := by
    intro y
    change Trᴴ *ᵥ _ = _
    have h := congrArg (fun v => Trᴴ *ᵥ v) (tMatch y)
    simp only [Matrix.mulVec_mulVec, iso, Matrix.one_mulVec] at h
    exact h.symm
  have onto : Function.Surjective chart1.fine := by
    intro c
    obtain ⟨y, hy⟩ := Finset.card_pos.mp ((chart1.fineCount c).symm ▸ chart1.finePositive)
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  let copyProbe := crossingProbe DR.control (C.source DL.control t)
  have eq := ((Xt.adjoint DR.control).eq_of_matchedCoarseRows Gg (entranceCodeChart_isometry D DL DR C .classCode)
    chart1.fine onto xMatch matchG copyProbe.copy copyProbe.copyScale copyProbe.copyLive copyProbe.copyRead
    DR.control.mirror DR.control.conjugate DR.control.compatible DR.control.edge DR.control.left DR.control.right
    (finite _ _)).1
  have hT : Tr = Eg.exchange := by
    have e' : Trᴴ = Gg.exchange := eq
    change Tr = Gg.exchangeᴴ
    rw [← e', Matrix.conjTranspose_conjTranspose]
  rw [← hEg]
  rw [hT] at slide
  exact slide

end SymPlGH.Record.Direct
