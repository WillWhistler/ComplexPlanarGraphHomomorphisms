module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeLetterMul
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterTrivialGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeParity

/-!
# The inputs at the cut in a gauge trivial on the letters

Lemma 17.29, Theorem 17.23 (one orthonormal gauge is chosen for the simultaneous orthogonal block
resolutions). A gauge of the fibre of the inputs at the cut that is the identity on the coordinates of the
letters, as the word gauge is, carries the inputs to inputs on the gauged fibre (`CutRecordCore.gauge`): the plain
palette, the opened points of the code letter and the literal code maps and passages move with the gauge; the tags,
the matrix units, the maps between letters, the components of the controlled projectors, the blocks of the cups and
caps of the letters, the readings of maps of code legs and the weights of the loop average are kept; the laws of the
matrix units at the coupon maps hold for the coupon maps conjugated by the unitaries of their words. The grading of
the fibre moves to the grading the gauge carries it to (`gauge_parMap`, `gauge_parJ`): the parity operator in the law
of the edge is conjugated with the coupon map (`shapeAt_edge_gauge_letter`), and the letters keep their grading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp)
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

section SignShapes

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (Pq : PlainPalette R line neutral evenSort reader) {g : FibreGauge R}
  {n : ℕ} (σ : Fin n → L)

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

variable {wo wi : List (Fin n)} (a c : J₀)
  (H H' HΓ : ∀ x : Fin n, ∀ a b : J₀, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
  (Ψ : Matrix (R.Idx (ofList σ wo) a c) (R.Idx (ofList σ wi) a c) ℂ)

/-- **A fibre map carrying an operator of its output to a signed operator of its input** keeps doing so in a gauge
trivial on the letters, after its conjugation by the unitaries of its words. -/
theorem shapeAt_comm_sign_gauge_letter (hL : g.LetterTrivial) (m m' : ℕ)
    (h : shapeAt Pq.fibre σ H wo m a c * Ψ = Ψ * (shapeAt Pq.fibre σ HΓ wi 0 a c * shapeAt Pq.fibre σ H' wi m' a c)) :
    shapeAt (Pq.gauge g).fibre σ H wo m a c * (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) =
      (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) *
        (shapeAt (Pq.gauge g).fibre σ HΓ wi 0 a c * shapeAt (Pq.gauge g).fibre σ H' wi m' a c) := by
  rw [shapeAt_gauge_letter Pq σ hL, shapeAt_gauge_letter Pq σ hL, shapeAt_gauge_letter Pq σ hL]
  have hUo := (g.U_unitary (ofList σ wo) a c).1
  have hUi := (g.U_unitary (ofList σ wi) a c).1
  simp only [Matrix.mul_assoc, unitary_cancel hUo, unitary_cancel hUi]
  rw [← Matrix.mul_assoc (shapeAt Pq.fibre σ H wo m a c), h]
  simp only [Matrix.mul_assoc]

/-- **A signed operator of the input acting like another after a fibre map** keeps doing so in a gauge trivial on
the letters. -/
theorem shapeAt_in_sign_gauge_letter (hL : g.LetterTrivial) (m m' : ℕ)
    (h : Ψ * (shapeAt Pq.fibre σ HΓ wi 0 a c * shapeAt Pq.fibre σ H wi m a c) = Ψ * shapeAt Pq.fibre σ H' wi m' a c) :
    (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) *
        (shapeAt (Pq.gauge g).fibre σ HΓ wi 0 a c * shapeAt (Pq.gauge g).fibre σ H wi m a c) =
      (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) * shapeAt (Pq.gauge g).fibre σ H' wi m' a c := by
  rw [shapeAt_gauge_letter Pq σ hL, shapeAt_gauge_letter Pq σ hL, shapeAt_gauge_letter Pq σ hL]
  have hUi := (g.U_unitary (ofList σ wi) a c).1
  simp only [Matrix.mul_assoc, unitary_cancel hUi]
  rw [← Matrix.mul_assoc (shapeAt Pq.fibre σ HΓ wi 0 a c), ← Matrix.mul_assoc Ψ, h]
  simp only [Matrix.mul_assoc]

end SignShapes

section LineGauge

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFibre F J₀)
  {g : FibreGauge R}

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

/-- **In a gauge trivial on the letters the transport of a letter along a line letter is that of the fibre.** -/
theorem gauge_lineAlphaF_letter (hL : g.LetterTrivial) {y z : L}
    (σ : F.homSpan (.tensor (.letter y) (.letter z)) (.tensor (.letter z) (.letter y))) {a m : J₀}
    (j : R.Idx (.letter y) a m) (x : R.Idx (.letter z) m m → ℂ) :
    (R.gauge g).lineAlphaF σ j x = R.lineAlphaF σ j x := by
  funext i
  simp only [RegularFibre.lineAlphaF]
  change ((g.U (.tensor (.letter z) (.letter y)) a m * R.J (.letter z) (.letter y) a m *
      (g.sum (.letter z) (.letter y) a m)ᴴ)ᴴ *ᵥ ((g.U (.tensor (.letter z) (.letter y)) a m * R.map σ a m *
        (g.U (.tensor (.letter y) (.letter z)) a m)ᴴ) *ᵥ ((g.U (.tensor (.letter y) (.letter z)) a m *
          R.J (.letter y) (.letter z) a m * (g.sum (.letter y) (.letter z) a m)ᴴ) *ᵥ _))) _ = _
  rw [RegularFibre.gaugeSum_letter R hL, RegularFibre.gaugeSum_letter R hL]
  simp only [conjTranspose_one, Matrix.mul_one, conjTranspose_mul, ← mulVec_mulVec, FibreGauge.U_inv_mulVec]

end LineGauge

/-- **The inputs at the cut in a gauge trivial on the letters** (Section 17): the fibre, its plain palette and the
opened points of the code letter in the gauge, and the grading the gauge carries the grading of the fibre to; every
other datum kept. -/
@[reducible] def CutRecordCore.gauge [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}
    (I : CutRecordCore T) (g : FibreGauge I.Rg) (hL : g.LetterTrivial) (par' : ∀ W a b, I.Rg.Idx W a b → ZMod 2)
    (hg : ∀ W a b, g.U W a b * gradingOp (I.par W a b) = gradingOp (par' W a b) * g.U W a b)
    (hE : ∀ a b, g.U .empty a b = 1) :
    CutRecordCore T where
  toCutPalData := I.toCutPalData
  htag := I.htag
  J₀ := I.J₀
  fJ := I.fJ
  dJ := I.dJ
  Gl := I.Gl
  gG := I.gG
  fG := I.fG
  dG := I.dG
  aG := I.aG
  D := I.D
  nD := I.nD
  tagTr := I.tagTr
  line := I.line
  neutral := I.neutral
  evenSort := I.evenSort
  reader := I.reader
  Rg := I.Rg.gauge g
  Pp := I.Pp.gauge g
  Dp := I.Dp
  C := CodeFibre.gauge I.Pp g I.C
  e := I.e
  hO := OpsLiteral.gauge I.C I.hO
  lineR := I.lineR
  hlines := I.hlines
  hLdual := I.hLdual
  Gy := I.Gy
  fGy := I.fGy
  dGy := I.dGy
  Tf := I.Tf
  M := I.M
  grOf := I.grOf
  TF := by
    have h := TagFamilies.gauge g I.Tf I.TF
    rwa [gaugeTf_letter hL] at h
  B := I.B
  nB := I.nB
  μ := I.μ
  nμ := I.nμ
  hMA := I.hMA
  hμ12 := I.hμ12
  par := par'
  hparMap f a b := gauge_parMap g I.par par' hg I.hparMap f a b
  hparJ := gauge_parJ g I.par par' hg I.hparJ
  hread := I.hread
  hparEmpty a b s := by
    have e := hg .empty a b
    rw [show I.par .empty a b = fun _ => 0 from funext (I.hparEmpty a b), SymPlGH.Algebra.SuperStar.gradingOp_zero,
      Matrix.mul_one] at e
    have e2 : gradingOp (par' .empty a b) = 1 := by
      have hU := (g.U_unitary .empty a b).2
      calc gradingOp (par' .empty a b) = gradingOp (par' .empty a b) * (g.U .empty a b * (g.U .empty a b)ᴴ) := by
            rw [hU, Matrix.mul_one]
        _ = 1 := by rw [← Matrix.mul_assoc, ← e, hU]
    exact congrFun (gradingOp_injective (e2.trans SymPlGH.Algebra.SuperStar.gradingOp_zero.symm)) s
  hqueer h := by
    obtain ⟨u, hu, hlin, v, v', hEd, hVL⟩ := I.hqueer h
    have hW : ∀ w, CutQEdgeVecLaws I.toCutPalData T I.Rg I.par I.Tf I.grOf w →
        CutQEdgeVecLaws I.toCutPalData T (I.Rg.gauge g) par' I.Tf I.grOf w :=
      fun w hw {extra} R hc hr hw₁ hw₂ hv₀ hv₁ a => by
      obtain ⟨h1, h2, h3, h5⟩ := hw R hc hr hw₁ hw₂ hv₀ hv₁ a
      refine ⟨?_, fun x => ?_, ?_, h5⟩
      · rw [par_letter_of_gauge g I.par par' hg hL]
        exact h1
      · intro hx
        rw [I.Rg.gauge_leftMul_letter hL, I.Rg.gauge_leftMul_letter hL]
        exact h2 x hx
      · rw [I.Rg.gauge_leftMul_letter hL, I.Rg.gauge_unitVec_letter hL hE]
        exact h3
    refine ⟨u, fun R hc hr hw₁ hw₂ hv₀ hv₁ a => ?_,
      fun R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ a j z => ?_, v, v',
      fun R o he he₁ he₂ hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ a c => ?_, fun o => ⟨hW _ (hVL o).1, hW _ (hVL o).2⟩⟩
    rotate_left
    · rw [gauge_lineAlphaF_letter I.Rg hL, gauge_lineAlphaF_letter I.Rg hL]
      exact hlin R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ a j z
    · rw [I.Rg.gauge_leftMulMat_letter hL, I.Rg.gauge_leftMulMat_letter hL, I.Rg.gauge_rightMulMat_letter hL,
        I.Rg.gauge_rightMulMat_letter hL, I.Rg.gauge_map, hL.U_letter, conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one, par_letter_of_gauge g I.par par' hg hL]
      exact hEd R o he he₁ he₂ hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ a c
    obtain ⟨h1, h2, h3, h4, h5, h6, h8⟩ := hu R hc hr hw₁ hw₂ hv₀ hv₁ a
    refine ⟨?_, fun w => ?_, ?_, ?_, h5, fun m => ?_, fun o hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ b v => ?_⟩
    · rw [par_letter_of_gauge g I.par par' hg hL]
      exact h1
    · intro hw
      rw [I.Rg.gauge_leftMul_letter hL, I.Rg.gauge_leftMul_letter hL]
      exact h2 w hw
    · rw [I.Rg.gauge_leftMul_letter hL, I.Rg.gauge_unitVec_letter hL hE]
      exact h3
    · rw [I.Rg.gauge_fibreStar_letter hL hE]
      exact h4
    · rw [I.Rg.gauge_leftMulMat_letter hL, I.Rg.gauge_rightMulMat_letter hL, cupKBA_gauge_letter _ I.Pp _ hL]
      exact h6 m
    · simp only [codeCompOf_gauge_letter I.C hL, I.Rg.gauge_leftMulMat_letter hL,
        I.Rg.gauge_rightMulMat_letter hL, par_letter_of_gauge g I.par par' hg hL]
      exact h8 o hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ b v
  hone := I.hone
  hsub := I.hsub
  hM := I.hM
  tagIx := I.tagIx
  htagIx := I.htagIx
  htagGrade := I.htagGrade
  hxShift := I.hxShift
  ιA := I.ιA
  hιA := I.hιA
  hιg := I.hιg
  hcupStd x := (I.hcupStd x).gauge g
  hC2 R x l m := by
    rw [capKB_gauge_letter _ I.Pp _ hL, cupKB_gauge_letter _ I.Pp _ hL]
    exact I.hC2 R x l m
  hC3 R t l m := by
    rw [cupKBA_gauge_letter _ I.Pp _ hL]
    exact I.hC3 R t l m
  Blk := I.Blk
  fBlk := I.fBlk
  dBlk := I.dBlk
  mL := I.mL
  mR := I.mR
  hmActA := ⟨I.hmActA.mulL, I.hmActA.mulR, I.hmActA.adjL, I.hmActA.adjR, I.hmActA.sumL, I.hmActA.sumR,
    I.hmActA.commLR⟩
  hmActX o := ⟨(I.hmActX o).mulL, (I.hmActX o).mulR, (I.hmActX o).adjL, (I.hmActX o).adjR,
    fun l m => by
      simp only [hL.U_letter, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      exact (I.hmActX o).sumL l m,
    fun l m => by
      simp only [hL.U_letter, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      exact (I.hmActX o).sumR l m,
    (I.hmActX o).commLR⟩
  upar := I.upar
  hmPar x hx i p q a b := by
    rw [par_letter_of_gauge g I.par par' hg hL]
    exact I.hmPar x hx i p q a b
  blkOf := I.blkOf
  hιblk := I.hιblk
  blkXv := I.blkXv
  hRQalg := I.hRQalg
  hRQA v b c := by
    rw [codeCompOf_gauge_letter I.C hL]
    exact I.hRQA v b c
  hRQX o v b c h := by
    rw [codeCompOf_gauge_letter I.C hL]
    exact I.hRQX o v b c h
  hRQXblk o v b c := by
    rw [codeCompOf_gauge_letter I.C hL]
    exact I.hRQXblk o v b c
  hRQsum x b c := by
    simp only [codeCompOf_gauge_letter I.C hL, hL.U_letter, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact I.hRQsum x b c
  hRPidem x b c := by
    simp only [hL.U_letter, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact I.hRPidem x b c
  hRQP x v b c := by
    simp only [codeCompOf_gauge_letter I.C hL, hL.U_letter, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact I.hRQP x v b c
  hScale := I.hScale
  hScaleA := I.hScaleA
  hRQsq o v b c := by
    rw [codeCompOf_gauge_letter I.C hL]
    exact I.hRQsq o v b c
  hScaleAlg := I.hScaleAlg
  hGRcopy R h t g₁ g₂ a c hne := shapeAt_prod_gauge_letter I.Pp _ a c _ hL _ _ _ _ _ _ (I.hGRcopy R h t g₁ g₂ a c hne)
  hGRcounit R h t a c hne := map_shapeAt_gauge_letter I.Pp _ a c _ _ hL _ (I.hGRcounit R h t a c hne)
  hGRroot R h t a c hne := shapeAt_map_gauge_letter I.Pp _ a c _ _ hL _ (I.hGRroot R h t a c hne)
  hTagBlk := I.hTagBlk
  hGRm := I.hGRm
  hRQm x hx v i p q b c := by
    simp only [codeCompOf_gauge_letter I.C hL]
    exact I.hRQm x hx v i p q b c
  impl := I.impl
  implDeg := I.implDeg
  hupar2 := I.hupar2
  hpvEven a i := by
    show gradingOp (par' codeLetter a a) *ᵥ (g.U codeLetter a a *ᵥ I.C.pv a i) = g.U codeLetter a a *ᵥ I.C.pv a i
    rw [hL.U_letter, one_mulVec, par_letter_of_gauge g I.par par' hg hL]
    exact I.hpvEven a i
  himplDeg := I.himplDeg
  hstrand := I.hstrand
  hswap := I.hswap
  hactX := I.hactX
  hmCopy R h i p q a c := by
    obtain ⟨h1, h2, h3⟩ := I.hmCopy R h i p q a c
    exact ⟨shapeAt_comm_gauge_letter I.Pp _ a c _ _ _ hL _ _ h1, shapeAt_comm_gauge_letter I.Pp _ a c _ _ _ hL _ _ h2,
      shapeAt_out_gauge_letter I.Pp _ a c _ _ _ hL _ _ h3⟩
  hmCounit R h i p q a c := shapeAt_in_gauge_letter I.Pp _ a c _ _ _ hL _ _ (I.hmCounit R h i p q a c)
  hmRoot R h i p q a c := shapeAt_out_gauge_letter I.Pp _ a c _ _ _ hL _ _ (I.hmRoot R h i p q a c)
  hmSplit R o h i p q a c := by
    obtain ⟨h1, h2, h3⟩ := I.hmSplit R o h i p q a c
    exact ⟨shapeAt_comm_gauge_letter I.Pp _ a c _ _ _ hL _ _ h1, shapeAt_comm_gauge_letter I.Pp _ a c _ _ _ hL _ _ h2,
      shapeAt_out_gauge_letter I.Pp _ a c _ _ _ hL _ _ h3⟩
  hmCup R o h i p q a c := by
    obtain ⟨h1, h2, h3⟩ := I.hmCup R o h i p q a c
    exact ⟨shapeAt_comm_gauge_letter I.Pp _ a c _ _ _ hL _ _ h1, shapeAt_comm_gauge_letter I.Pp _ a c _ _ _ hL _ _ h2,
      shapeAt_out_gauge_letter I.Pp _ a c _ _ _ hL _ _ h3⟩
  hmCap R o h i p q a c := by
    obtain ⟨h1, h2⟩ := I.hmCap R o h i p q a c
    exact ⟨shapeAt_in_gauge_letter I.Pp _ a c _ _ _ hL _ _ h1, shapeAt_in_gauge_letter I.Pp _ a c _ _ _ hL _ _ h2⟩
  hmEdge R o h i p q a c := by
    obtain ⟨h1, h2⟩ := I.hmEdge R o h i p q a c
    simp only [cutParPow, par_letter_of_gauge g I.par par' hg hL]
    exact ⟨shapeAt_edge_gauge_letter I.Pp _ hL a c _ _ _ _ _ _ _ h1,
      shapeAt_edge_gauge_letter I.Pp _ hL a c _ _ _ _ _ _ _ h2⟩
  hTfPar g' l m := by
    simp only [par_letter_of_gauge g I.par par' hg hL]
    exact I.hTfPar g' l m
  hmEvenField R r h i p q a c := by
    obtain ⟨h1, h2⟩ := I.hmEvenField R r h i p q a c
    simp only [cutParPow] at h1
    simp only [cutParPow, par_letter_of_gauge g I.par par' hg hL]
    exact ⟨shapeAt_comm_sign_gauge_letter I.Pp _ a c _ _ _ _ hL _ _ h1,
        shapeAt_comm_gauge_letter I.Pp _ a c _ _ _ hL _ _ h2⟩
  hmOddField R r o h i p q a c := by
    obtain ⟨h1, h2⟩ := I.hmOddField R r o h i p q a c
    simp only [cutParPow] at h1
    simp only [cutParPow, par_letter_of_gauge g I.par par' hg hL]
    exact ⟨shapeAt_comm_sign_gauge_letter I.Pp _ a c _ _ _ _ hL _ _ h1,
        shapeAt_comm_gauge_letter I.Pp _ a c _ _ _ hL _ _ h2⟩
  hmOddLeaf R r o h i p q a c := by
    have h1 := I.hmOddLeaf R r o h i p q a c
    simp only [cutParPow] at h1
    simp only [cutParPow, par_letter_of_gauge g I.par par' hg hL]
    exact shapeAt_in_sign_gauge_letter I.Pp _ a c _ _ _ _ hL _ _ h1
  hmExch R ℓ o h i p q a c := by
    obtain ⟨h1, h2⟩ := I.hmExch R ℓ o h i p q a c
    simp only [cutParPow] at h1 h2
    simp only [cutParPow, par_letter_of_gauge g I.par par' hg hL]
    exact ⟨shapeAt_comm_sign_gauge_letter I.Pp _ a c _ _ _ _ hL _ _ h1,
        shapeAt_comm_sign_gauge_letter I.Pp _ a c _ _ _ _ hL _ _ h2⟩
  hmBlock R w h i p q a c := by
    obtain ⟨h1, h2⟩ := I.hmBlock R w h i p q a c
    exact ⟨shapeAt_comm_gauge_letter I.Pp _ a c _ _ _ hL _ _ h1, shapeAt_comm_gauge_letter I.Pp _ a c _ _ _ hL _ _ h2⟩
  hmBend R x hx i p q l m := by
    rw [cupKB_gauge_letter _ I.Pp _ hL]
    exact I.hmBend R x hx i p q l m
  x₀ := I.x₀
  Mk := I.Mk
  hMk := I.hMk
  hpass m := (I.hpass m).gauge
  Y := I.Y
  y := I.y
  qw := I.qw
  hqw := I.hqw
  hdep m N hN' hN w := by
    obtain ⟨f, hf⟩ := I.hdep m N hN' hN w
    exact ⟨f, fun b => (rval_gauge I.Pp g I.C b N hN w).trans (hf b)⟩
  hwt f := (Finset.sum_congr rfl fun b _ =>
    congrArg (· * f (I.y b)) (loopWeight_gauge I.Pp g I.ω I.ω_memB I.x₀ b)).trans (I.hwt f)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
