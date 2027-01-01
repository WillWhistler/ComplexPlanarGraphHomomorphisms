module

public import SymPlGH.Paper.Section15GradeZeroKeepsEveryWire
public import SymPlGH.Paper.Section15StepsLiftsAnchoredKeeps

@[expose] public section

/-!
# Section 15.10, (O2) and Lemma 15.43 (Q3): anchored projections at every wire that the fine classes pass

A realisable orthogonal projection on a string of fine classes that fixes a nonzero vector `x₀` which every wire that
the fine classes pass passes unchanged commutes with the passages of the letters of the string through every such
wire (the range lemma at the wire cut to the range of its projection, with the two anchors `x₀` and the seed). So such
a projection, below the part of grade zero, is a projection of (O2). The cup of a letter and its dual is such a vector.

* `keeps_cut_of_anchor_test`, `keepsEveryWire_of_anchor`: (15.keeps) for an anchored projection;
* `letterCupVec`, `letterCup_passesEveryWire`: the cup `Σ_z e_z ⊗ e_z` of `F F^∨` passes every wire that the fine
  classes pass unchanged.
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

section Generic

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

variable (d) in
/-- **The cup of a letter and its dual**, `Σ_z e_z ⊗ e_z` on `F F^∨`. -/
def letterCupVec (b : Bool) : stringWire d [(b, false), (b, true)] → ℂ :=
  fun p => if p.1 = p.2.1 then 1 else 0

theorem letterCupVec_ne (b : Bool) : letterCupVec d b ≠ 0 := by
  have : Nonempty (fineWire d b) := FineCodeData.nonempty d b
  obtain ⟨z⟩ := this
  intro h
  have e := congrFun h (z, (z, ()))
  simp only [letterCupVec, ite_true] at e
  exact one_ne_zero e

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "LP" => FramedCyclicPresentation.localPalette D period

/-- **(15.keeps) on the cut space for an anchored projection, at a wire that the fine classes pass**: the passage
of a string of fine classes through `𝒯`, cut to the range of `Q`, commutes with every realisable orthogonal projection
on the string that fixes a nonzero vector which the wire passes unchanged. -/
theorem keeps_cut_of_anchor_test (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (W : PassageTest M d Y)
    (L : List FineLetter) {Pm : Matrix (stringWire d L) (stringWire d L) ℂ} (hPh : Pmᴴ = Pm) (hPi : Pm * Pm = Pm)
    (hPr : StringRealisable M d L L Pm) {x₀ : stringWire d L → ℂ} (hx₀ : x₀ ≠ 0) (hfix : Pm *ᵥ x₀ = x₀)
    (hpu : PassesUnchanged (stringPass d (W.pass M d) L) W.Q x₀) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ Pm) *
        (stringPass d (W.pass M d) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ W.Q)) =
      (stringPass d (W.pass M d) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ W.Q)) *
        (Pm ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  obtain ⟨Mi⟩ := SymPlGH.Evaluation.Odd.Typed.exists_localComplexMirror C
  let Ad : BankAdjointData LP := ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
  have hc : ∀ b, PassageOnRange W.Q (W.pass M d b) := W.onRange
  have hQ : W.Qᴴ = W.Q ∧ W.Q * W.Q = W.Q := by
    have : Nonempty (fineWire d false) := FineCodeData.nonempty d false
    exact (hc false).proj
  have hJ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ.1 hQ.2
  set J := SymPlGH.Decision.Spaces.Pair.isoMat W.Q with hJdef
  refine keeps_cut_of_compressed d hJ (W.pass M d) hc L ?_
  set u : ∀ b : Bool, Matrix (_ × fineWire d b) (fineWire d b × _) ℂ := fun b => rangeCompressPass J (W.pass M d b)
    with hu
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a' :=
    fun b => compressPass_herm hJ (hc b)
  set Wc := W.A with hWc
  have isoH : (Wc.chart * J)ᴴ * (Wc.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wc.chartᴴ, Wc.iso, Matrix.one_mul, hJ.1]
  have wire : (1 : Matrix _ _ ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank Wc.side
      Wc.side Wc.current Wc.current
      (Wc.chart * J) (Wc.chart * J) :=
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire (by rw [hJ.2]; exact W.Q_mem Ad)
  have hfine : ∀ b : Bool, (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => d.F.shore b)
        (fun _ : Fin 1 => d.F.shore b) 0 0 (d.F.chart b)
        (d.F.chart b) :=
    fun b => SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (d.F.wire b)
  have hempty := SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (emptyWire_mem d)
  have hletter : ∀ b : Bool, u b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) Wc.side)
      (Fin.append Wc.side (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 Wc.current) (Fin.append Wc.current 0)
      (orderedProductChart (d.F.chart b) (Wc.chart * J)) (orderedProductChart (Wc.chart * J) (d.F.chart b)) := by
    intro b
    refine bank_of_table LP (W.pass_mem Ad b) ?_
    have core : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * u b *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) = W.pass M d b := by
      rw [hu]
      unfold rangeCompressPass
      have e1 : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          (Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
          W.Q ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      have e2 : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J) *
          ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) =
          (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W.Q := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      calc (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
            ((Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * W.pass M d b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J)) *
            ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ)
          = (W.Q ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * W.pass M d b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W.Q) := by
            rw [← e1, ← e2]; simp only [Matrix.mul_assoc]
        _ = W.pass M d b := by
            refine compress_passage_ext fun a a' => ?_
            rw [passageBlock_mul_cut, passageBlock_cut_mul, ((hc b).2.2.1 a a').2, ((hc b).2.2.1 a a').1]
    rw [orderedProductChart_mul_right, orderedProductChart_mul_left, conjTranspose_mul, conjTranspose_kronecker,
      conjTranspose_one, ← core]
    simp only [Matrix.mul_assoc]
    rfl
  have hseed : ∀ b, Transparent (u b) (Jᴴ *ᵥ W.seed) := fun b =>
    compressPass_transparent hJ (hc b) W.seed_mem (W.seed_transparent b)
  have ht0 : Jᴴ *ᵥ W.seed ≠ 0 := by
    intro h0
    apply W.seed_ne
    rw [← W.seed_mem, ← hJ.2, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hanc : ∀ s, stringPass d u L *ᵥ tensorVec x₀ s = tensorVec s x₀ := by
    intro s
    have hcut := stringPass_cut_eq d hJ (W.pass M d) hc L
    have hQt : W.Q *ᵥ (J *ᵥ s) = J *ᵥ s := by
      calc W.Q *ᵥ (J *ᵥ s) = (J * Jᴴ) *ᵥ (J *ᵥ s) := by rw [hJ.2]
        _ = J *ᵥ s := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hJ.1, Matrix.mul_one]
    have e1 := congrArg (· *ᵥ tensorVec x₀ (J *ᵥ s)) hcut
    simp only at e1
    have hp : stringPass d (W.pass M d) L *ᵥ tensorVec x₀ (J *ᵥ s) = tensorVec (J *ᵥ s) x₀ := hpu _ hQt
    rw [← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec, hQt, hp,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
      Matrix.mulVec_mulVec s Jᴴ J, hJ.1, Matrix.one_mulVec] at e1
    have hJJ : (Jᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hJ.1, Matrix.one_mul, Matrix.one_kronecker_one]
    calc stringPass d u L *ᵥ tensorVec x₀ s
        = (Jᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ
            ((J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ (stringPass d u L *ᵥ tensorVec x₀ s)) := by
          rw [Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
      _ = (Jᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ tensorVec (J *ᵥ s) x₀ := by rw [e1]
      _ = tensorVec s x₀ := by
          rw [kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.mulVec_mulVec, hJ.1, Matrix.one_mulVec]
  exact keeps_of_anchor_bank d LP Wc.side Wc.current (Wc.chart * J) Ad isoH wire L
    (C.finite_markedRays_of_rawType finite _) (stringPass d u L)
    (stringPass_unitary_of d u hh (fun b => compressPass_unitary hJ (hc b)) L) hx₀ hanc ht0
    (stringPass_transparent_of d u hh hseed L)
    (stringPass_mem_bank d LP Wc.side Wc.current (Wc.chart * J) u hh isoH wire hfine hempty hletter L)
    hPh hPi hPr hfix

/-- **A realisable orthogonal projection on a string that fixes a nonzero vector which every wire that the fine
classes pass passes unchanged commutes with the passages of the letters through every such wire** (15.keeps; so,
below the part of grade zero, it is a projection of (O2)). -/
theorem keepsEveryWire_of_anchor (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (L : List FineLetter) {Pm : Matrix (stringWire d L) (stringWire d L) ℂ} (hPh : Pmᴴ = Pm) (hPi : Pm * Pm = Pm)
    (hPr : StringRealisable M d L L Pm) {x₀ : stringWire d L → ℂ} (hx₀ : x₀ ≠ 0) (hfix : Pm *ᵥ x₀ = x₀)
    (hpass : PassesEveryWire M d L x₀) : KeepsEveryWire M d L Pm := by
  intro Y _ _ W
  by_cases hL : L = []
  · subst hL
    have hP : Pm = 1 := by
      ext i j
      rw [Subsingleton.elim j i, Matrix.one_apply_eq]
      have h1 := congrFun hfix i
      have hx : x₀ i ≠ 0 := by
        intro h0
        apply hx₀
        funext k
        rw [Subsingleton.elim k i, h0]
        rfl
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique] at h1
      rw [Subsingleton.elim default i] at h1
      exact (mul_eq_right₀ hx).mp h1
    rw [hP, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  · have h := keeps_cut_of_anchor_test xfer conj keep W L hPh hPi hPr hx₀ hfix (hpass W)
    rwa [stringPass_mul_returning d (W.pass M d) W.onRange hL] at h

omit [Fintype Y] in
/-- The cup of a wire and its dual passes a passage whose blocks are Hermitian orthogonal projections below `Q`
with sum `Q` over the outputs. -/
theorem cup_passes_aux [Fintype Y] {Dw : Type} [Fintype Dw] [DecidableEq Dw] {Q : Matrix Y Y ℂ}
    (c : Matrix (Y × Dw) (Dw × Y) ℂ) (hc : PassageOnRange Q c)
    (hh : ∀ a a', (passageBlock c a a')ᴴ = passageBlock c a a') (t : Y → ℂ) (ht : Q *ᵥ t = t) :
    successiveCablePassage c (successiveCablePassage (letterPassDual c)
        (Matrix.of fun (p : Y × Unit) (r : Unit × Y) => if p.1 = r.2 then (1 : ℂ) else 0)) *ᵥ
      (fun p : (Dw × (Dw × Unit)) × Y => (if p.1.1 = p.1.2.1 then (1 : ℂ) else 0) * t p.2) =
      fun r => t r.1 * (if r.2.1 = r.2.2.1 then (1 : ℂ) else 0) := by
  funext ⟨y, a1, a2, u⟩
  have e2 : ∀ b1, passageBlock (letterPassDual c) a2 b1 = passageBlock c a2 b1 := fun b1 => by
    ext y' z'
    have := congrFun (congrFun (hh a2 b1) y') z'
    simp only [Matrix.conjTranspose_apply, passageBlock] at this
    simp only [passageBlock, letterPassDual, Matrix.of_apply]
    exact this
  have e3 : passageBlock (Matrix.of fun (p : Y × Unit) (r : Unit × Y) => if p.1 = r.2 then (1 : ℂ) else 0)
      u () = 1 := by
    ext y' z'
    simp [passageBlock, Matrix.one_apply]
  have hblk : ∀ (b1 : Dw) (z : Y), successiveCablePassage c (successiveCablePassage (letterPassDual c)
      (Matrix.of fun (p : Y × Unit) (r : Unit × Y) => if p.1 = r.2 then (1 : ℂ) else 0)) (y, (a1, (a2, u)))
      ((b1, (b1, ())), z) = (passageBlock c a1 b1 * passageBlock c a2 b1) y z := fun b1 z => by
    change (passageBlock c a1 b1 * (passageBlock (letterPassDual c) a2 b1 *
      passageBlock (Matrix.of fun (p : Y × Unit) (r : Unit × Y) => if p.1 = r.2 then (1 : ℂ) else 0) u ())) y z = _
    rw [e3, Matrix.mul_one, e2]
  have key : ∀ F : (Dw × (Dw × Unit)) → ℂ, ∑ s : Dw × (Dw × Unit), (if s.1 = s.2.1 then (1 : ℂ) else 0) * F s =
      ∑ b1 : Dw, F (b1, (b1, ())) := by
    intro F
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq]
  have hm : ∀ b1, passageBlock c a1 b1 * passageBlock c a2 b1 = if a1 = a2 then passageBlock c a1 b1 else 0 :=
    fun b1 => hc.2.2.2.1 b1 a1 a2
  have hQ : ∑ b1 : Dw, (passageBlock c a1 b1 *ᵥ t) y = t y := by
    have e : (∑ x, passageBlock c a1 x) *ᵥ t = Q *ᵥ t := by rw [hc.2.2.2.2.1 a1]
    rw [ht, Matrix.sum_mulVec] at e
    have e' := congrFun e y
    simpa only [Finset.sum_apply] using e'
  calc (successiveCablePassage c (successiveCablePassage (letterPassDual c)
        (Matrix.of fun (p : Y × Unit) (r : Unit × Y) => if p.1 = r.2 then (1 : ℂ) else 0)) *ᵥ
      (fun p : (Dw × (Dw × Unit)) × Y => (if p.1.1 = p.1.2.1 then (1 : ℂ) else 0) * t p.2)) (y, (a1, (a2, u)))
      = ∑ s : Dw × (Dw × Unit), (if s.1 = s.2.1 then (1 : ℂ) else 0) * ∑ z, successiveCablePassage c
          (successiveCablePassage (letterPassDual c)
            (Matrix.of fun (p : Y × Unit) (r : Unit × Y) => if p.1 = r.2 then (1 : ℂ) else 0)) (y, (a1, (a2, u)))
            (s, z) * t z := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    _ = ∑ b1 : Dw, ∑ z, (passageBlock c a1 b1 * passageBlock c a2 b1) y z * t z := by
        rw [key]
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun z _ => ?_
        rw [hblk]
    _ = if a1 = a2 then t y else 0 := by
        by_cases h12 : a1 = a2
        · subst h12
          rw [if_pos rfl, ← hQ]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [hm, if_pos rfl]
          rfl
        · rw [if_neg h12]
          refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun z _ => ?_
          rw [hm, if_neg h12]
          simp
    _ = _ := by
        by_cases h12 : a1 = a2 <;> simp [h12]

/-- **The cup of a letter and its dual passes every wire that the fine classes pass unchanged**: the blocks of the
passage of the letter are orthogonal projections below `Q` whose sum over the outputs is `Q`, and the passage of the
dual letter has the same blocks. -/
theorem letterCup_passesEveryWire (b : Bool) : PassesEveryWire M d [(b, false), (b, true)] (letterCupVec d b) := by
  intro Y _ _ W t ht
  exact cup_passes_aux (W.pass M d b) (W.onRange b) (W.blocks_herm b) t ht

end SymPlGH.Paper.Section15Steps
