module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQFibre
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsG
public import SymPlGH.Evaluation.Ordinary.Record.Q.QLeafCut
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBlockCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The bit laws of the coupon maps at the odd generator of the inputs at the cut

See Lemma 17.19.

At multiplicity two the odd generator `u` of the inputs at the cut (`CutRecordInputs.qU`) acts on `A` and on the odd
letters by the actions of the palette (`qActL`, `qActR`). The module identities of the roles in the palette come with
the reading of the palette (`CutRecordCore.q_cut_palette_laws`); the multiplications by `u` and by its twists by central
elements of their own star are self-adjoint and agree on `A` at equal labels (`CutRecordCore.qOddGen_of`); the odd
leaf is the cap after the endpoint of its line (`bit_oddLeaf_of_laws`), and the block is the state of its lines
beside the strand (`bit_block_state`). With the exchanges of the strand past the lines carrying `u` to its twists by
`s` and the fibre identities of the edges with the twists by `φ`, these are the bit laws of all coupon maps at `u`
(`CutRecordInputs.roleBitLawsQ`).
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
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fBlk CutRecordCore.dBlk
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fGy CutRecordCore.dGy

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

section Roles

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The coupon of a role of even parity has a role of even parity. -/
theorem cutRole_parity (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : RoleParity k) :
    RoleParity (physRoleOf T R ((physRoles T R).coupon k)) := by
  rw [physRoles_roleOf_coupon]
  exact hk

/-- The input word of the cap of the dual of an odd letter. -/
theorem cutSigIn_cap_not (o : Bool) :
    cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)] := by
  rw [cutSigIn_cap, Bool.not_not]

end Roles

section Grades

variable {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T) {extra : Finset ℂ}
  (R : PhysRecordField P (physCover T extra))

/-- **The counit sees only the neutral fibre**: it vanishes after the readers of the grades other than the unit
(`hGRcounit`), and the readers resolve the identity. -/
theorem cutCounit_grade_one (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .counit))) (a c : I.J₀) :
    cutRoleF T R I.Pp .counit h a c *
        shapeAt I.Pp.fibre (someL (physLetterT T R))
          (fun x => tagGradeSum I.Tf I.grOf (someL (physLetterT T R) x) 1) (cutSigIn T R .counit) 0 a c =
      cutRoleF T R I.Pp .counit h a c := by
  have hs := sum_shapeAt_eq_one I.Pp (someL (physLetterT T R))
    (fun g y a b => tagGradeSum I.Tf I.grOf (someL (physLetterT T R) y) g a b) (fun y a b => sum_tagGradeSum I _ a b)
    (cutSigIn T R .counit) 0 (by rw [cutSigIn_counit]; simp) a c
  calc _ = ∑ g, cutRoleF T R I.Pp .counit h a c * shapeAt I.Pp.fibre (someL (physLetterT T R))
        (fun y a b => tagGradeSum I.Tf I.grOf (someL (physLetterT T R) y) g a b) (cutSigIn T R .counit) 0 a c := by
        rw [Finset.sum_eq_single (1 : I.Gl) (fun g _ hg => I.hGRcounit R h g a c hg) (fun h1 => absurd
          (Finset.mem_univ _) h1)]
    _ = _ := by rw [← Matrix.mul_sum, hs, Matrix.mul_one]

/-- **The root lands in the neutral fibre**: the readers of the grades other than the unit vanish on it (`hGRroot`),
and the readers resolve the identity. -/
theorem cutRoot_grade_one (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .root))) (a c : I.J₀) :
    shapeAt I.Pp.fibre (someL (physLetterT T R))
          (fun x => tagGradeSum I.Tf I.grOf (someL (physLetterT T R) x) 1) (cutSigOut T R .root) 0 a c *
        cutRoleF T R I.Pp .root h a c =
      cutRoleF T R I.Pp .root h a c := by
  have hs := sum_shapeAt_eq_one I.Pp (someL (physLetterT T R))
    (fun g y a b => tagGradeSum I.Tf I.grOf (someL (physLetterT T R) y) g a b) (fun y a b => sum_tagGradeSum I _ a b)
    (cutSigOut T R .root) 0 (by rw [cutSigOut_root]; simp) a c
  calc _ = ∑ g, shapeAt I.Pp.fibre (someL (physLetterT T R))
        (fun y a b => tagGradeSum I.Tf I.grOf (someL (physLetterT T R) y) g a b) (cutSigOut T R .root) 0 a c *
          cutRoleF T R I.Pp .root h a c := by
        rw [Finset.sum_eq_single (1 : I.Gl) (fun g _ hg => I.hGRroot R h g a c hg) (fun h1 => absurd
          (Finset.mem_univ _) h1)]
    _ = _ := by rw [← Matrix.sum_mul, hs, Matrix.one_mul]

end Grades

open scoped Notation.PD

set_option hygiene false in
local notation "uQ" => I.qU hμ

set_option hygiene false in
local notation "mR" =>
  (cutMulG I.toCutPalData T R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R) (cutSigOut_copy T R))

set_option hygiene false in
local notation "eR" =>
  (cutUnitG I.toCutPalData T R (cutRole_parity T R .root trivial) (cutSigIn_root T R) (cutSigOut_root T R))

/-- **The bit laws of the coupon maps at the odd generator of the inputs at the cut** (Section 17, Clifford summands):
every field of `RoleBitLaws` for the generator `u` of `CutRecordInputs.qU` acting on `A` and on the odd letters by the
actions of the palette, untwisted after the lines of the blocks, given the twists `s` of the lines by elements of the
unit grade, central on the neutral fibre and their own star with the exchanges of the strand past the lines carrying
`u` to them (`hpU`), and the fibre identities of the edges with the twists by `φ` (`hΨ`, `hΦ`). -/
theorem CutRecordInputs.roleBitLawsQ {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
    (hμ : I.μ = 2) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
    (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
    (Γ : ∀ (y : PLetter Lf.period) (a b : I.J₀), Matrix (I.Rg.Idx (.letter y) a b) (I.Rg.Idx (.letter y) a b) ℂ)
    (hsc : ∀ ℓ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
      I.Rg.leftMul (mulF PD) (s ℓ a) a w = I.Rg.leftMul (mulF PD) w a (s ℓ a))
    (hsg : ∀ ℓ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s ℓ a = s ℓ a)
    (hss : ∀ ℓ a, I.Rg.fibreStar (mulF PD) eR (s ℓ a) = s ℓ a)
    (hpU : ∀ ℓ : LineLetter Lf.period,
      PassesU uQ (qPass PD) (twistL (qActL PD) uQ (s ℓ)) (cutL (.line ℓ.1 ℓ.2)))
    (hΨ : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h (a c : I.J₀),
      I.Rg.leftMulMat (qActL PD (cutL (.odd o))) (twistL (qActL PD) uQ (φ o false) a) c *
          I.Rg.map (edgeLetter T R o h) a c =
        I.Rg.map (edgeLetter T R o h) a c *
          (I.Rg.rightMulMat (qActR PD (cutL (.odd o))) (uQ c) a * Γ (cutL (.odd o)) a c))
    (hΦ : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h (a c : I.J₀),
      I.Rg.rightMulMat (qActR PD (cutL (.odd o))) (twistR (qActR PD) uQ (φ o true) c) a *
          I.Rg.map (edgeLetter T R o h) a c =
        I.Rg.map (edgeLetter T R o h) a c *
          (I.Rg.leftMulMat (qActL PD (cutL (.odd o))) (uQ a) c * Γ (cutL (.odd o)) a c)) :
    RoleBitLaws T I.Pp (oddGenL (· ∈ qCarrier) (qActL PD) uQ) (oddGenR (· ∈ qCarrier) (qActR PD) uQ)
      (fun ℓ => oddGenL (· ∈ qCarrier) (qActL PD) (twistL (qActL PD) uQ (s ℓ)))
      (fun ℓ => oddGenR (· ∈ qCarrier) (qActR PD) (twistL (qActL PD) uQ (s ℓ)))
      (fun _ => oddGenL (· ∈ qCarrier) (qActL PD) uQ)
      (fun o => oddGenL (· ∈ qCarrier) (qActL PD) (twistL (qActL PD) uQ (φ o false)))
      (fun o => oddGenR (· ∈ qCarrier) (qActR PD) (twistR (qActR PD) uQ (φ o true))) (fun y _ _ _ a b => Γ y a b) := by
  obtain ⟨A⟩ := I.hread
  let _ := A.cQ; let _ := A.pQ; let _ := A.lQ; let _ := A.mQ; let _ := A.mpQ; let _ := A.mlQ; let _ := A.fd
  have hc := cutRole_parity T R .copy trivial
  have hr := cutRole_parity T R .root trivial
  have hQ := I.q_cut_palette_laws
  have hm : mulF PD = mR := hQ.mulF_eq R hc (cutSigIn_copy T R) (cutSigOut_copy T R)
  have hu := (I.qU_spec hμ).1 R hc hr (cutSigIn_copy T R) (cutSigOut_copy T R)
    (cutSigIn_root T R) (cutSigOut_root T R)
  obtain ⟨hassoc, hηL, hηR, hF⟩ := I.hstrand R hc hr (cutSigIn_copy T R) (cutSigOut_copy T R) (cutSigIn_root T R)
    (cutSigOut_root T R)
  have hug : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ uQ a = uQ a := fun a => (hu a).2.2.2.2.1
  have hG := fun (x : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
      (hx : ∀ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
        I.Rg.leftMul mR (x a) a w = I.Rg.leftMul mR w a (x a))
      (hxs : ∀ a, I.Rg.fibreStar mR eR (x a) = x a)
      (hxg : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ x a = x a) =>
    I.qOddGen_of R hc hr (cutSigIn_copy T R) (cutSigOut_copy T R) (cutSigIn_root T R) (cutSigOut_root T R)
      (fun o => cutRole_parity T R (.split o) trivial) (cutSigIn_split T R) (cutSigOut_split T R)
      (fun o => cutRole_parity T R (.cup o) trivial) (fun o => cutRole_parity T R (.cap (!o)) trivial)
      (cutSigIn_cup T R) (cutSigOut_cup T R) (cutSigIn_cap_not T R) (fun o => cutSigOut_cap T R (!o)) x hx hxs hxg
  have hG0 := hG uQ (fun a => (hu a).2.1) (fun a => (hu a).2.2.2.1) hug
  have htw : ∀ ℓ, twistL (qActL PD) uQ (s ℓ) = fun a => I.Rg.leftMul mR (s ℓ a) a (uQ a) := fun ℓ => by
    funext a
    show I.Rg.leftMul (qActL PD (cutL .even)) (s ℓ a) a (uQ a) = _
    rw [qActL_even, hm]
  have hsg' : ∀ ℓ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ twistL (qActL PD) uQ (s ℓ) a =
      twistL (qActL PD) uQ (s ℓ) a := fun ℓ a => by
    rw [htw ℓ]
    beta_reduce
    rw [← I.Rg.leftMulMat_mulVec, mulVec_mulVec,
      cutOddL_comm_grade I.toCutRecordCore R hc (cutSigIn_copy T R) (cutSigOut_copy T R) (s ℓ) (hsg ℓ) 1 a a, ←
          mulVec_mulVec,
      hug a]
  have hT := fun ℓ => hG (twistL (qActL PD) uQ (s ℓ))
    (fun a w hw => by
      rw [htw ℓ]
      exact I.Rg.twist_central mR hassoc _ (s ℓ a) (uQ a) (fun w hw => by rw [← hm]; exact hsc ℓ a w hw)
        (hu a).2.1 w hw)
    (fun a => by
      rw [htw ℓ]
      exact I.Rg.fibreStar_twist mR eR hassoc hηL hηR hF _ (s ℓ a) (uQ a) (hu a).2.1 (hsg ℓ a)
        (by rw [← hm]; exact hss ℓ a) (hu a).2.2.2.1) (hsg' ℓ)
  -- the multiplications by an element of the unit grade commute with the reader of the unit grade
  have hPL : ∀ (x : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ),
      (∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ x a = x a) → ∀ a,
      tagGradeSum I.Tf I.grOf (cutL .even) 1 a a * I.Rg.leftMulMat (qActL PD (cutL .even)) (x a) a =
        I.Rg.leftMulMat (qActL PD (cutL .even)) (x a) a * tagGradeSum I.Tf I.grOf (cutL .even) 1 a a :=
    fun x hx a => by
      rw [qActL_even, hm]
      exact cutOddL_comm_grade I.toCutRecordCore R hc (cutSigIn_copy T R) (cutSigOut_copy T R) x hx 1 a a
  have hPR : ∀ (x : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ),
      (∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ x a = x a) → ∀ a,
      tagGradeSum I.Tf I.grOf (cutL .even) 1 a a * I.Rg.rightMulMat (qActR PD (cutL .even)) (x a) a =
        I.Rg.rightMulMat (qActR PD (cutL .even)) (x a) a * tagGradeSum I.Tf I.grOf (cutL .even) 1 a a :=
    fun x hx a => by
      rw [qActR_even, hm]
      exact cutOddR_comm_grade I.toCutRecordCore R hc (cutSigIn_copy T R) (cutSigOut_copy T R) x hx 1 a a
  have hcenL : ∀ (x : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
      (_ : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ x a = x a),
      (∀ a, I.Rg.leftMulMat (qActL PD (cutL .even)) (x a) a * tagGradeSum I.Tf I.grOf (cutL .even) 1 a a =
        I.Rg.rightMulMat (qActR PD (cutL .even)) (x a) a * tagGradeSum I.Tf I.grOf (cutL .even) 1 a a) → ∀ a,
      tagGradeSum I.Tf I.grOf (cutL .even) 1 a a * I.Rg.leftMulMat (qActL PD (cutL .even)) (x a) a =
        tagGradeSum I.Tf I.grOf (cutL .even) 1 a a * I.Rg.rightMulMat (qActR PD (cutL .even)) (x a) a :=
    fun x hx hLR a => by rw [hPL x hx a, hLR a, ← hPR x hx a]
  have hcA : cutL .even ∈ (qCarrier : Finset (PLetter Lf.period)) := by
    unfold qCarrier
    exact Finset.mem_insert_self _ _
  have hcX : ∀ o, cutL (.odd o) ∈ (qCarrier : Finset (PLetter Lf.period)) := fun o => by
    unfold qCarrier
    cases o
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  exact roleBitLaws_odd I.Pp s (fun _ => uQ) φ Γ hcA hcX hG0.1 hG0.2.1
    (fun y => tagGradeSum I.Tf I.grOf y 1) (hcenL uQ hug hG0.2.2) hG0.2.2
    (fun R h a c => cutCounit_grade_one I.toCutRecordCore R h a c)
      (fun R h a c => cutRoot_grade_one I.toCutRecordCore R h a c) hpU hΨ hΦ
    hQ.roles.1 hQ.roles.2.1
    hQ.roles.2.2.1 hQ.roles.2.2.2 (fun R r h => ⟨hQ.evenPass R r h, hQ.evenTail R r h⟩)
    (fun R r o h => ⟨hQ.oddPass R r o h, hQ.oddTail R r o h⟩)
    (bit_oddLeaf_of_laws (pd := PD) (Rd := A.R) (Pp := I.Pp) (pass := qPass PD) s hcA hcX hG0.1 hG0.2.1
      (fun y => tagGradeSum I.Tf I.grOf y 1) (hcenL uQ hug hG0.2.2) hG0.2.2
      (fun R h a c => cutCounit_grade_one I.toCutRecordCore R h a c)
      (fun R h a c => cutRoot_grade_one I.toCutRecordCore R h a c)
      (fun ℓ => (hT ℓ).1) (fun ℓ => (hT ℓ).2.1) (fun ℓ => hcenL _ (hsg' ℓ) (hT ℓ).2.2) hpU
      (fun R r o h => ⟨hQ.oddPass R r o h, hQ.oddTail R r o h⟩) hQ.roles.2.2.2)
    (fun R ℓ o h => ⟨hQ.exchHead R ℓ o h, hQ.exchOut R ℓ o h⟩) (bit_block_state PD A.R T I.Pp)
    (fun R x hx => ⟨hQ.bendOuter R x hx, hQ.bendMid R x hx⟩)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
