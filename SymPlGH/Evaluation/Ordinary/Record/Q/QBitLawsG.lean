module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsF

/-!
# The bit laws at the odd generator

See Lemmas 17.19 and 17.8.

The laws of the copy, the counit, the root, the split, the cup, the cap and the pure bends follow from the module
identities of the roles in the palette; those of the fields and of the exchange from the exchanges of the strand past
the lines carrying the generator to its twists; that of the edge from its fibre identities. With the bit laws of the
odd leaf and of the block these are the bit laws of all coupon maps at the odd generator (`roleBitLaws_odd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)
  (carrier : PLetter Lf.period → Prop) [DecidablePred carrier]
  (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))
  (u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)

variable (pass : ∀ y : PLetter Lf.period,
    (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.tensor (.letter qStrandL) (.letter y)))

variable {T carrier actL actR u pass}

/-- **The bit laws of the coupon maps at the odd generator** (Section 17, Clifford summands): every field of
`RoleBitLaws`, from the module identities of the roles in the palette, the exchanges of the strand past the lines
carrying the generator to its twists by `s`, the fibre identities of the edge with the twists by `φ`, the bit laws of
the odd leaf and of the block (with the elements `vB` after the lines of the block), the left and the right generator
agreeing on the strand at equal labels on the range of the reader `Pn` of the neutral fibre, which alone the counit
and the root see, and its multiplications self-adjoint. -/
theorem roleBitLaws_odd (s : LineLetter Lf.period → ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)
    (vB : List (LineLetter Lf.period) → ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)
    (φ : Bool → Bool → ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)
    (Γ : ∀ (y : PLetter Lf.period) (a b : J₀), Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
    (hcA : carrier (cutL .even)) (hcX : ∀ o, carrier (cutL (.odd o)))
    (hsL : ∀ y, carrier y → ∀ a b, (Rg.leftMulMat (actL y) (u a) b)ᴴ = Rg.leftMulMat (actL y) (u a) b)
    (hsR : ∀ y, carrier y → ∀ a b, (Rg.rightMulMat (actR y) (u b) a)ᴴ = Rg.rightMulMat (actR y) (u b) a)
    (Pn : ∀ y : PLetter Lf.period, ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
    (hcenL : ∀ a, Pn (cutL .even) a a * Rg.leftMulMat (actL (cutL .even)) (u a) a =
      Pn (cutL .even) a a * Rg.rightMulMat (actR (cutL .even)) (u a) a)
    (hcenR : ∀ a, Rg.leftMulMat (actL (cutL .even)) (u a) a * Pn (cutL .even) a a =
      Rg.rightMulMat (actR (cutL .even)) (u a) a * Pn (cutL .even) a a)
    (hco : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .counit))) (a c : J₀),
      cutRoleF T R Pp .counit h a c *
          shapeAt Pp.fibre (someL (physLetterT T R)) (fun x => Pn (someL (physLetterT T R) x))
            (cutSigIn T R .counit) 0 a c = cutRoleF T R Pp .counit h a c)
    (hro : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .root))) (a c : J₀),
      shapeAt Pp.fibre (someL (physLetterT T R)) (fun x => Pn (someL (physLetterT T R) x))
          (cutSigOut T R .root) 0 a c * cutRoleF T R Pp .root h a c = cutRoleF T R Pp .root h a c)
    (hpU : ∀ ℓ : LineLetter Lf.period, PassesU u pass (twistL actL u (s ℓ)) (cutL (.line ℓ.1 ℓ.2)))
    (hΨ : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h (a c : J₀),
      Rg.leftMulMat (actL (cutL (.odd o))) (twistL actL u (φ o false) a) c * Rg.map (edgeLetter T R o h) a c =
        Rg.map (edgeLetter T R o h) a c * (Rg.rightMulMat (actR (cutL (.odd o))) (u c) a * Γ (cutL (.odd o)) a c))
    (hΦ : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h (a c : J₀),
      Rg.rightMulMat (actR (cutL (.odd o))) (twistR actR u (φ o true) c) a * Rg.map (edgeLetter T R o h) a c =
        Rg.map (edgeLetter T R o h) a c * (Rg.leftMulMat (actL (cutL (.odd o))) (u a) c * Γ (cutL (.odd o)) a c))
    (hCopy : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) h,
      QHeadNat T actL R .copy h ∧ QTailNat T actR R .copy h ∧ QMidNatAdj T actL actR R .copy h)
    (hSplit : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QHeadNat T actL R (.split o) h ∧ QTailNat T actR R (.split o) h ∧ QMidNatAdj T actL actR R (.split o) h)
    (hCup : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QHeadNat T actL R (.cup o) h ∧ QTailNat T actR R (.cup o) h ∧ QMidNatAdj T actL actR R (.cup o) h)
    (hCap : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QMidNat T actL actR R (.cap o) h ∧ QCapFactor T actL actR R o h)
    (hEven : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) r h,
      QPassHead T actL pass R (.evenField r) h ∧ QTailNat T actR R (.evenField r) h)
    (hOdd : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) r o h,
      QPassHead T actL pass R (.oddField r o) h ∧ QTailNat T actR R (.oddField r o) h)
    (hOddLeaf : BitLawOddLeaf T Pp (oddGenL carrier actL u)
      (fun ℓ => oddGenR carrier actR (twistL actL u (s ℓ))))
    (hExch : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) ℓ o h,
      QPassHead T actL pass R (.exch ℓ o) h ∧ QPassOut T actR pass R (.exch ℓ o) h)
    (hBlockBit : BitLawBlock T Pp (oddGenL carrier actL u) (oddGenR carrier actR u)
      (fun w => oddGenL carrier actL (vB w.val)))
    (hBend : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) x, ActsOn x →
      QBendOuter T actL actR R x ∧ QBendMid T actL actR R x) :
    RoleBitLaws T Pp (oddGenL carrier actL u) (oddGenR carrier actR u)
      (fun ℓ => oddGenL carrier actL (twistL actL u (s ℓ))) (fun ℓ => oddGenR carrier actR (twistL actL u (s ℓ)))
      (fun w => oddGenL carrier actL (vB w.val)) (fun o => oddGenL carrier actL (twistL actL u (φ o false)))
      (fun o => oddGenR carrier actR (twistR actR u (φ o true))) (fun y _ _ _ a b => Γ y a b) where
  copy := bit_copy Pp hcA hcX hsL hsR (fun R h => (hCopy R h).1) (fun R h => (hCopy R h).2.1)
    (fun R h => (hCopy R h).2.2)
  counit := bit_counit Pp hcA hcX Pn hcenL hco
  root := bit_root Pp hcA hcX Pn hcenR hro
  split := bit_split Pp hcA hcX hsL hsR (fun R o h => (hSplit R o h).1) (fun R o h => (hSplit R o h).2.1)
    (fun R o h => (hSplit R o h).2.2)
  cup := bit_cup Pp hcA hcX hsL hsR (fun R o h => (hCup R o h).1) (fun R o h => (hCup R o h).2.1)
    (fun R o h => (hCup R o h).2.2)
  cap := bit_cap Pp hcA hcX hsL hsR Pn hcenL hco (fun R o h => (hCap R o h).1) (fun R o h => (hCap R o h).2)
  edge := bit_edge Pp φ Γ hcX hΨ hΦ
  evenField := bit_evenField Pp s hcA hcX hpU (fun R r h => (hEven R r h).1) (fun R r h => (hEven R r h).2)
  oddField := bit_oddField Pp s hcA hcX hpU (fun R r o h => (hOdd R r o h).1) (fun R r o h => (hOdd R r o h).2)
  oddLeaf := hOddLeaf
  exch := bit_exch Pp s hcA hcX hpU (fun R ℓ o h => (hExch R ℓ o h).1) (fun R ℓ o h => (hExch R ℓ o h).2)
  block := hBlockBit
  bend := bit_bend Pp hcA hcX hsL hsR (fun R x hx => (hBend R x hx).1) (fun R x hx => (hBend R x hx).2)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
