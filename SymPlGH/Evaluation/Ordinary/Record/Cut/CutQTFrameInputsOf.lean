module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTFrameOf
public import SymPlGH.Evaluation.Ordinary.Record.QTFrameRangesA
public import SymPlGH.Evaluation.Ordinary.Record.Q.QFrameKernelsA
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The inputs of a T-frame of type Q at the cut from its alphabet data

Lemma 17.27 (the blocks of type Q).

The inputs of a T-frame of type Q at the cut (`CutQTFrameInputs`) are the alphabet with the sectors of the cup of `A`
(`tfTabA`), its cell program, the kinds `qTMA` and their closures, ranges and kernels, at alphabet data of the cut
(`CutQTAlphabetData`: the slot frames and their sectors, the transitions, the plain matrices, the strand sectors, the
first-strand sector of `A` and the strand matrices of the split at the law paths) (`cutQTFrameInputsOf`,
`cutQTFrameInputsExist_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

section Over

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R)

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2
  Notation.BF Notation.HQ Notation.GG Notation.PΦ_2 Notation.HS Notation.PEx_2 Notation.PGr_2

variable {I hμ R G} (d : CutQSplitDataG I hμ R G)

open scoped Notation.CC Notation.QSQ Notation.QSA Notation.RdF Notation.FamR Notation.QBfG_2 Notation.IdxC

variable (rdS : ∀ y, Fin ((CC).sd ^ sOf PRo y) → Fin 2)
  (εCup : ∀ a' : Fin (physTables T R).letters, Config I.D → I.J₀ → LabVal I.D (1 + 2 * Lf.period) →
    LabVal I.D (1 + 2 * Lf.period) → SecW PRo [qDualLetter PRo a', a'] [])

open scoped Notation.M0C

/-- **The alphabet data of a T-frame of type Q at the cut**: the transitions `trXL`, the slot frames `frL`, `frRL` and
their sectors `secF`, `secR`, the plain matrices `plainML`, the sectors `secV` of the strands kept by the inversion,
the first-strand sector `εA` of `A` (`hεA`, zero off `A`: `hε`) kept by the inversion (`hεj`), the reading of the
strand sectors on the typed `X` and zero elsewhere (`hrdX`, `hrd0`), `i` read on the range of the embedding (`hRI`),
and the matrix parts of the split at the law paths of the atoms with their readers on the sort letters the strand
matrices at the twists (`hphys`). -/
structure CutQTAlphabetData where
  [nzK : NeZero (closedSlots Lf.period (physTables T R) * posBound PRo (physRoleOf T R) (d := I.D))]
  trXL : Bool → I.J₀ → I.J₀ → I.Gl
  frL : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → Fin I.D → Fin I.D →
    I.J₀ → Matrix (Fin (CC).k) (Fin (CC).k) R.L.K
  frRL : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → I.Gl → I.J₀ →
    Matrix (Fin (CC).k) (Fin (CC).k) R.L.K
  plainML : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → I.J₀ →
    Matrix (Fin (CC).sd) (Fin (CC).sd) R.L.K
  secF : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → Fin I.D → Fin I.D →
    I.J₀ → Fin (CC).k × Fin (CC).k → Fin 2
  secR : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → I.Gl → I.J₀ →
    Fin (CC).k × Fin (CC).k → Fin 2
  secV : Fin (CC).sd → Fin 2
  εA : I.J₀ → I.J₀ → Fin (CC).sd → Fin 2
  hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I
  hsec : ∀ v, secV (jinv (CC).crd v) = secV v
  hεj : ∀ m l v, εA m l (jinv (CC).crd v) = εA m l v
  hrd0 : ∀ y c, ¬ QIsX PRo y → rdS y c = 0
  hrdX : ∀ b c (h : multIdx b < sOf PRo ((PRo).letter (.odd b))),
    rdS ((PRo).letter (.odd b)) c = secV (finFunctionFinEquiv.symm c ⟨multIdx b, h⟩)
  hε : ∀ y l m c, y ≠ (PRo).letter .even → (CC).εS y l m c = 0
  hεA : ∀ m l u, (CC).εS ((PRo).letter .even) m l u = εA m l (finFunctionFinEquiv.symm u ⟨0, sOf_pos PRo _⟩)
  hphys : ∀ (G' : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G')) → Fin I.D) (a : RefAtom PSig)
    (p : Path I.J₀ ((PSig).input a.1)) (q : Path I.J₀ ((PSig).output a.1)) (τ : Fin 2),
    (∀ x, a.1 = Fin.natAdd (physTables T R).signature.coupons x → IsSortT PRo x) →
    fibreLawP I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p = some q →
      qM₀TableK ((CC).Q.W₀ (CC).crd) R.L.complexEmbedding ((CutQSplitData.split d).Sq G' t) a p q τ =
        if xFlagC PRo (physRoleOf T R) a.1 = none ∧ τ = 1 then 0 else
          atomMatAtP PRo (physRoleOf T R) I.tagTr I.lineR trXL (CC).crd (twFrL (qCar PRo) secF τ frL)
            (twFrRL (qCar PRo) secR τ frRL) (fun _ _ _ => 0) plainML R.σ 0 t (p 0) a

variable {d rdS εCup} (Ad : CutQTAlphabetData d rdS)

set_option hygiene false in
local notation "TabF" => tfTabA I.tagTr I.lineR Ad.trXL (Fintype.equivFin I.J₀) (CC).crd Ad.frL Ad.frRL
  (fun τ => twFrL (qCar PRo) Ad.secF τ Ad.frL) (fun τ => twFrRL (qCar PRo) Ad.secR τ Ad.frRL) (fun _ _ _ => 0)
  Ad.plainML R.σ Ad.secV (sqrtNegOne R.f) Ad.εA

set_option hygiene false in
local notation "TabSF" => tfTabSA I.tagTr I.lineR Ad.trXL (Fintype.equivFin I.J₀) (CC).crd
  (fun τ => twFrL (qCar PRo) Ad.secF τ Ad.frL) (fun τ => twFrRL (qCar PRo) Ad.secR τ Ad.frRL) (fun _ _ _ => 0)
  Ad.plainML R.σ Ad.secV Ad.εA

set_option hygiene false in
local notation "ProgQ" => tfTabLAProgramAt PRo (physRoleOf T R) I.tagTr I.lineR Ad.trXL (Fintype.equivFin I.J₀)
  (CC).crd Ad.frL Ad.frRL (fun _ _ _ => 0) Ad.plainML R.σ (cupSecC PRo εCup)

set_option hygiene false in
local notation "TabLF" x:max => tfTabLA PRo (physRoleOf T R) I.tagTr I.lineR Ad.trXL (Fintype.equivFin I.J₀)
  (CC).crd Ad.frL Ad.frRL (fun _ _ _ => 0) Ad.plainML R.σ (cupSecC PRo εCup) x

set_option hygiene false in
local notation "ProgsF" => fun c => (progsLc PRo (physRoleOf T R) (d := I.D) (nJ := Fintype.card I.J₀) c).map
  (mapEntry (tfLfA (N := Lf.period) (T := physTables T R) (d := I.D) (nJ := Fintype.card I.J₀)) id)

set_option hygiene false in
local notation "Hσ2" => (fun x => R.L.complexEmbedding.injective (by rw [R.hσ, R.hσ, star_star]) :
  ∀ x, R.σ (R.σ x) = x)

/-- **The inputs of a T-frame of type Q at the cut from its alphabet data**: the alphabet with the sectors of the cup
of `A` (`tfTabA`), its cell program (`tfTabLAProgramAt`), the programs of the coupons read through `tfLfA`, the flags
`xFlagC`, `qCupFlag` and the kinds `qTMA` with the cup of `A` reading the table `0`; the closures under the adjoint and
the conjugate, the ranges (`qTMA_inRange`, `qTMA_widthOut`) and the kernels of the good codes (`qM₀CE_kernA`). -/
def cutQTFrameInputsOf : CutQTFrameInputs d rdS εCup :=
  haveI := Ad.nzK
  {
    m := _
    Rq := closedSlots Lf.period (physTables T R) * posBound PRo (physRoleOf T R) (d := I.D)
    Tab := TabF
    TabS := TabSF
    codeLetter := codedLetter
    tabQ := ProgQ
    adjLetter := tfAdjA
    conjLetter := tfConjA
    adjTab := adjTabLc PRo (physRoleOf T R)
    conjTab := conjTabLc PRo (physRoleOf T R)
    idL := tfIdLA
    jL := tfJLA
    progs := ProgsF
    xFlag := xFlagC PRo (physRoleOf T R)
    sw := sOf PRo
    cupFlag := qCupFlag PRo
    κ₀ := 0
    hadj := tfTabA_adj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hσ2 (sqrtNegOne_sq Ad.hRI) (conj_sqrtNegOne Ad.hRI R.σ R.hσ)
      Ad.hsec Ad.hεj
    hconj := tfTabA_conj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hσ2 (sqrtNegOne_sq Ad.hRI) (conj_sqrtNegOne Ad.hRI R.σ R.hσ)
    hadjS := tfTabSA_adj _ _ _ _ _ _ _ _ _ _ _ _ Hσ2 Ad.hsec Ad.hεj
    hconjS := tfTabSA_conj _ _ _ _ _ _ _ _ _ _ _ _ Hσ2
    hadjTab := tfTabLAProgramAt_adj _ _ _ _ _ _ _ _ _ _ _ _ _ Hσ2
    hconjTab := tfTabLAProgramAt_conj _ _ _ _ _ _ _ _ _ _ _ _ _ Hσ2
    hxk := fun c j e hj he => by
      rw [List.getElem?_map] at he
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
      exact xFlagC_kind_ne_zero PRo (physRoleOf T R) c j e' hj he'
    hck := qCupFlag_le PRo
    hcode := fun ℓ c => tfTabA_code _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ℓ c
    hprog0 := fun c e he => qTM_prog0 PRo (physRoleOf T R) _ id c e he
    htab0 := fun j κ k τ => by
      rw [tabOfProgramAt_tfTabLA_symm PRo (physRoleOf T R) I.tagTr I.lineR Ad.trXL (Fintype.equivFin I.J₀) (CC).crd
        Ad.frL Ad.frRL (fun _ _ _ => 0) Ad.plainML R.σ (cupSecC PRo εCup) j]
      exact tfTabLA_shift PRo (physRoleOf T R) I.tagTr I.lineR Ad.trXL (Fintype.equivFin I.J₀) (CC).crd Ad.frL Ad.frRL
        Ad.plainML R.σ (cupSecC PRo εCup) _ κ k τ
    hrange := fun j z a => by
      rw [tabOfProgramAt_tfTabLA_symm PRo (physRoleOf T R) I.tagTr I.lineR Ad.trXL (Fintype.equivFin I.J₀) (CC).crd
        Ad.frL Ad.frRL (fun _ _ _ => 0) Ad.plainML R.σ (cupSecC PRo εCup) j]
      exact qTMA_inRange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (fun ℓ => tfTabA_lf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ℓ) (fun ℓ τ => tfTabSA_lf _ _ _ _ _ _ _ _ _ _ _ _ ℓ τ)
        (fun κ c τL => tfTabLA_coupon _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ c τL) (physRoles_coupon_roleOf T R) (tfTabA_idL _ _
          _ _ _ _ _ _ _ _ _ _ _ _ _)
        (qCupFlag_le PRo) (qCupFlag_even PRo) a z
    hwidth := fun j z a => by
      rw [tabOfProgramAt_tfTabLA_symm PRo (physRoleOf T R) I.tagTr I.lineR Ad.trXL (Fintype.equivFin I.J₀) (CC).crd
        Ad.frL Ad.frRL (fun _ _ _ => 0) Ad.plainML R.σ (cupSecC PRo εCup) j]
      exact qTMA_widthOut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (fun ℓ => tfTabA_lf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ℓ) (fun ℓ τ => tfTabSA_lf _ _ _ _ _ _ _ _ _ _ _ _ ℓ τ)
        (fun κ c τL => tfTabLA_coupon _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ c τL) (physRoles_coupon_roleOf T R) (tfTabA_idL _ _
          _ _ _ _ _ _ _ _ _ _ _ _ _)
        (qCupFlag_le PRo) (qCupFlag_even PRo) a z
    hM₀ := fun G' a b x o hg hc hs τ y w => by
      rw [tabOfProgramAt_tfTabLA PRo (physRoleOf T R) I.tagTr I.lineR Ad.trXL (Fintype.equivFin I.J₀) (CC).crd
        Ad.frL Ad.frRL (fun _ _ _ => 0) Ad.plainML R.σ (cupSecC PRo εCup) x]
      exact qM₀CE_kernA PRo (physRoleOf T R) I.tagTr I.lineR Ad.trXL (Fintype.equivFin I.J₀) x (CC).crd Ad.frL Ad.frRL
        (fun _ _ _ => 0) Ad.plainML R.σ Ad.secF Ad.secR Ad.secV (sqrtNegOne R.f) Ad.εA εCup
        (fun t a => qM₀TableK ((CC).Q.W₀ (CC).crd) R.L.complexEmbedding ((CutQSplitData.split d).Sq G' t) a) R.σ rdS
        (CC).εS (Ad.hphys G') (physRoles_coupon_roleOf T R) Ad.hrdX Ad.hrd0 Ad.hε Ad.hεA a b o hg hc hs τ y w
    hrefl := fun _ _ _ _ _ _ => rfl }

end Over

section ExistA

/-- **The alphabet data of T-frames of type Q exist at every split, read sectors and sectors of the cups.** -/
def CutQTAlphabetDataExist : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I)
    (G : CutQGauge I hμ R)
    (d : CutQSplitDataG I hμ R G) (Rd : CutQCupSecsAt d) (Ec : CutQCupSectorsAt d),
    Nonempty (CutQTAlphabetData d Rd.rdS)

/-- **The inputs of T-frames of type Q exist** (`cutQTFrameInputsOf`) from their alphabet data. -/
theorem cutQTFrameInputsExist_of (h : CutQTAlphabetDataExist) : CutQTFrameInputsExist := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ extra R hRI G d Rd Ec
  exact (h T I hμ R hRI G d Rd Ec).map (cutQTFrameInputsOf (d := d))

end ExistA

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
