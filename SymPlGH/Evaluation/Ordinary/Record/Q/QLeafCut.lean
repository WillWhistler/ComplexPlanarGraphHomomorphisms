module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLeafCapRead
public import SymPlGH.Evaluation.Ordinary.Record.LeafCapRoute
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLeafField
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutActX
public import SymPlGH.Evaluation.Ordinary.Record.LeafCapAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The bit law of the odd leaf at the cut

See Section 17.

At the cut the odd leaf, the odd weight, the cap and the root read with scale `1` as their readings in the ranges of
their letters (`cutReadingB_G_oddLeaf_one`, `cutReadingB_G_oddField_one`). The leaf of the line `(r, !o)` at the
reading is the cap of the odd letter `o` after the endpoint of the line on it (`Palette.leafReadX_cap`), so in the
ranges too (`cut_leaf_cap_at`). With the bit law of the odd weight, the bit laws of the cap at the generator and at its
twists, and the left and the right generator agreeing on the strand at equal labels on the range of the reader of the
neutral fibre, where the root lands, this gives the bit law of the odd leaf on every fibre
(`bit_oddLeaf_cap`; from the module laws, `bit_oddLeaf_of_laws`): the odd leaf sees the left generator of its odd
input as the right generator twisted by its line.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette stateGenH statePaletteGen PalGen)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

universe u v

namespace Ribbon

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)

open scoped Notation.PD_PW

/-- The presented odd leaf is its expanded generator (scale `1`). -/
theorem presRole_oddLeaf_one (r : Fin Lf.period) (o : Bool)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : RoleParity k)
    (e : k = .oddLeaf r o) :
    (Palette.presRoleMat (PD) (PW) P.field k).submatrix ⇑(Palette.wordTransport (PD) (PW) (k.output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) k.input).symm =
      (1 : ℂ) • Palette.expandGen (PD) (PW) (Palette.PalGen.role k hk) := by
  subst e
  exact Palette.presRole_oddLeaf (PD) (PW) P.field r o hk

/-- The presented odd weight is its expanded generator (scale `1`). -/
theorem presRole_oddField_one (r : Fin Lf.period) (o : Bool)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : RoleParity k)
    (e : k = .oddField r o) :
    (Palette.presRoleMat (PD) (PW) P.field k).submatrix ⇑(Palette.wordTransport (PD) (PW) (k.output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) k.input).symm =
      (1 : ℂ) • Palette.expandGen (PD) (PW) (Palette.PalGen.role k hk) := by
  subst e
  exact Palette.presRole_oddField (PD) (PW) P.field r o hk

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **The odd leaf of the line `(r, !o)` in the ranges is the cap of the odd letter `o` after the endpoint of the
line**, at letters equal to the line, the odd letters and `A`. -/
theorem cut_leaf_cap_at (r : Fin Lf.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r (!o) : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (hk' : RoleParity (CompiledRole.oddField r o : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (cL : CompiledLetter Lf.period) (hL : cL = .line r (!o)) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o))
    (cZ : CompiledLetter Lf.period) (hZ : cZ = .odd o) (cA : CompiledLetter Lf.period) (hA : cA = .even) :
    conjAt20 pd Rd cL _ hL cY _ hY (Palette.leafReadX Rd r (!o) hk) =
      (((ρ_ _).inv ≫ (_ ◁ unitCutAt pd Rd cA hA) ≫
          conjAt21 pd Rd cL _ hL cA _ hA cZ _ hZ (Palette.oddFieldRead Rd r o hk')) ▷ _) ≫
        conjAt20 pd Rd cZ _ hZ cY _ hY (Palette.capReadX _ _ Rd o) := by
  subst hL hY hZ hA
  change (cutIncl pd Rd _ ⊗ₘ cutIncl pd Rd _) ≫ Palette.leafReadX Rd r (!o) hk =
    (((ρ_ _).inv ≫ (_ ◁ (Palette.unitReadA _ _ Rd ≫ cutOut pd Rd .even)) ≫
      (cutIncl pd Rd _ ⊗ₘ cutIncl pd Rd .even) ≫ Palette.oddFieldRead Rd r o hk' ≫ cutOut pd Rd _) ▷ _) ≫
      (cutIncl pd Rd _ ⊗ₘ cutIncl pd Rd _) ≫ Palette.capReadX _ _ Rd o
  rw [Palette.leafReadX_cap Rd r o hk]
  simp only [Palette.endRead]
  have key : ((ρ_ _).inv ≫ (_ ◁ (Palette.unitReadA _ _ Rd ≫ cutOut pd Rd .even)) ≫
      (cutIncl pd Rd (.line r (!o)) ⊗ₘ cutIncl pd Rd .even) ≫ Palette.oddFieldRead Rd r o hk' ≫
        cutOut pd Rd (.odd o)) ≫ cutIncl pd Rd (.odd o) =
      cutIncl pd Rd (.line r (!o)) ≫ (ρ_ _).inv ≫ (_ ◁ Palette.unitReadA _ _ Rd) ≫ Palette.oddFieldRead Rd r o hk' := by
    generalize Palette.oddFieldRead Rd r o hk' = Fr
    generalize Palette.unitReadA _ _ Rd = uA
    simp only [Category.assoc, cutOut_incl', Category.comp_id, tensorHom_def']
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, cutOut_incl', Category.comp_id,
      rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.id_comp, key]

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- **The odd leaf at the cut reads as the odd leaf of the reading** in the ranges of its letters (scale `1`). -/
theorem cutReadingB_G_oddLeaf_one (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddLeaf r o)))) :
    ∃ hk' : RoleParity (CompiledRole.oddLeaf r o : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)),
      (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.oddLeaf r o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddLeaf T R r o)).hom ≫
        conjAt20 pd Rd (physLetterT T R ((physRoles T R).letter (.line r o))) _ (cutL_eq (.line r o))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.leafReadX Rd r o hk') ≫
        (wordZero (cutReadingB pd Rd) (someL (physLetterT T R)) _ (lineSigOut_oddLeaf T R r o)).inv := by
  obtain ⟨hk', e⟩ := cutOddLeaf_form_list pd Rd T R r o _ _ (lineSigIn_oddLeaf T R r o) (lineSigOut_oddLeaf T R r o) _
    (physRoles_roleOf_coupon T R (.oddLeaf r o)) h _ _
  exact ⟨hk', (cutReadingB_G_gRZ_of pd Rd T R _ h 1
    (presRole_oddLeaf_one r o _ h (physRoles_roleOf_coupon T R (.oddLeaf r o)))).trans
    ((congrArg ((1 : ℂ) • ·) e).trans (one_smul _ _))⟩

/-- **The odd weight at the cut reads as the odd weight of the reading** in the ranges of its letters (scale `1`). -/
theorem cutReadingB_G_oddField_one (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddField r o)))) :
    ∃ hk' : RoleParity (CompiledRole.oddField r o : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)),
      (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.oddField r o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddField T R r o)).hom ≫
        conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r (!o)))) _ (cutL_eq (.line r (!o)))
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.oddFieldRead Rd r o hk') ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_oddField T R r o)).inv := by
  obtain ⟨hk', e⟩ := cutOddField_form_list pd Rd T R r o _ _ (lineSigIn_oddField T R r o)
    (lineSigOut_oddField T R r o) _ (physRoles_roleOf_coupon T R (.oddField r o)) h _ _
  exact ⟨hk', (cutReadingB_G_gRZ_of pd Rd T R _ h 1
    (presRole_oddField_one r o _ h (physRoles_roleOf_coupon T R (.oddField r o)))).trans
    ((congrArg ((1 : ℂ) • ·) e).trans (one_smul _ _))⟩

variable {T}

section Laws

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)
  {carrier : PLetter Lf.period → Prop} [DecidablePred carrier]
  {actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y)}
  {actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y)}
  {u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ}

include Rd in
/-- **The bit law of the odd leaf** (Section 17, the
adjoint endpoint): from the bit law of the odd weight, the bit laws of the cap at the generator and at its twists by
the lines, and the left and the right generator agreeing on the strand at equal labels on the range of a family `Pn`
containing the image of the root. -/
theorem bit_oddLeaf_cap (s : LineLetter Lf.period → ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)
    (hcA : carrier (cutL .even))
    (Pn : ∀ y : PLetter Lf.period, ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
    (hcen : ∀ a, Rg.leftMulMat (actL (cutL .even)) (u a) a * Pn (cutL .even) a a =
      Rg.rightMulMat (actR (cutL .even)) (u a) a * Pn (cutL .even) a a)
    (hro : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .root))) (a c : J₀),
      shapeAt Pp.fibre (someL (physLetterT T R)) (fun x => Pn (someL (physLetterT T R) x))
          (cutSigOut T R .root) 0 a c * cutRoleF T R Pp .root h a c = cutRoleF T R Pp .root h a c)
    (hOddF : BitLawOddField T Pp (oddGenL carrier actL u) (oddGenR carrier actR u)
      (fun ℓ => oddGenL carrier actL (twistL actL u (s ℓ))))
    (hCapU : UnitLawCap T Pp (oddGenL carrier actL u) (oddGenR carrier actR u))
    (hCapS : ∀ ℓ, UnitLawCap T Pp (oddGenL carrier actL (twistL actL u (s ℓ)))
      (oddGenR carrier actR (twistL actL u (s ℓ)))) :
    BitLawOddLeaf T Pp (oddGenL carrier actL u) (fun ℓ => oddGenR carrier actR (twistL actL u (s ℓ))) := by
  intro extra R r o' h a c
  obtain ⟨o, rfl⟩ : ∃ o, o' = !o := ⟨!o', (Bool.not_not o').symm⟩
  have hF : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddField r o))) := by
    rw [physRoles_roleOf_coupon] at h ⊢
    exact Palette.oddLeaf_parity_field r (!o) h o
  have hκ : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap o))) := by
    rw [physRoles_roleOf_coupon]; trivial
  have hη : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; trivial
  obtain ⟨hk1, hg⟩ := cutReadingB_G_oddLeaf_one pd Rd T R r (!o) h
  obtain ⟨hk2, hFd⟩ := cutReadingB_G_oddField_one pd Rd T R r o hF
  have hcA' : carrier (someL (physLetterT T R) ((physRoles T R).letter .even)) := hcA
  have hcen' : ∀ m, Rg.leftMulMat (actL (someL (physLetterT T R) ((physRoles T R).letter .even))) (u m) m *
        Pn (someL (physLetterT T R) ((physRoles T R).letter .even)) m m =
      Rg.rightMulMat (actR (someL (physLetterT T R) ((physRoles T R).letter .even))) (u m) m *
        Pn (someL (physLetterT T R) ((physRoles T R).letter .even)) m m := hcen
  have hHr : ∀ m, oddGenR carrier actR u (someL (physLetterT T R) ((physRoles T R).letter .even)) () 0 0 m m *
        Pn (someL (physLetterT T R) ((physRoles T R).letter .even)) m m =
      oddGenL carrier actL u (someL (physLetterT T R) ((physRoles T R).letter .even)) () 0 0 m m *
        Pn (someL (physLetterT T R) ((physRoles T R).letter .even)) m m := fun m => by
    rw [oddGenR_carrier hcA' m m, oddGenL_carrier hcA' m m]
    exact (hcen' m).symm
  have hroot : ∀ b, shapeAt Pp.fibre (someL (physLetterT T R))
        (fun x a b => oddGenR carrier actR u (someL (physLetterT T R) x) () 0 0 a b) (cutSigOut T R .root) 0 b b *
          cutRoleF T R Pp .root hη b b =
        shapeAt Pp.fibre (someL (physLetterT T R))
          (fun x a b => oddGenL carrier actL u (someL (physLetterT T R) x) () 0 0 a b) (cutSigOut T R .root) 0 b b *
          cutRoleF T R Pp .root hη b b := fun b =>
    RegularFibre.root_diag Rg (someL (physLetterT T R)) Pp
      (fun x a b => oddGenR carrier actR u (someL (physLetterT T R) x) () 0 0 a b)
      (fun x a b => oddGenL carrier actL u (someL (physLetterT T R) x) () 0 0 a b)
      (fun x => Pn (someL (physLetterT T R) x)) ((physRoles T R).letter .even) (cutSigIn_root T R)
      (cutSigOut_root T R)
      hHr b b
      (cutRoleF T R Pp .root hη b b) (hro R hη b b)
  exact leaf_cap_of_read_at (cutReadingB pd Rd) (someL (physLetterT T R)) Rg Pp _ _ _ _ _ _ _ _
    (lineSigIn_oddLeaf T R r (!o)) (lineSigOut_oddLeaf T R r (!o)) (cutSigIn_cap T R o) (cutSigOut_cap T R o)
    (lineSigIn_oddField T R r o) (lineSigOut_oddField T R r o) (cutSigIn_root T R) (cutSigOut_root T R)
    (cutCoupon (pd := pd) T R (.oddLeaf r (!o)) h) (cutCoupon (pd := pd) T R (.cap o) hκ)
    (cutCoupon (pd := pd) T R (.oddField r o) hF) (cutCoupon (pd := pd) T R .root hη) _ _ _ _ hg
    (cutReadingB_G_cap_one pd Rd T R o hκ) hFd (cutReadingB_G_root_one pd Rd T R hη)
    (cut_leaf_cap_at pd Rd r o hk1 hk2 _ (cutL_eq _) _ (cutL_eq _) _ (cutL_eq _) _ (cutL_eq _))
    (fun x a b => oddGenL carrier actL u (someL (physLetterT T R) x) () 0 0 a b)
    (fun x a b => oddGenR carrier actR u (someL (physLetterT T R) x) () 0 0 a b)
    (fun x a b => oddGenL carrier actL (twistL actL u (s (r, !o))) (someL (physLetterT T R) x) () 0 0 a b)
    (fun x a b => oddGenR carrier actR (twistL actL u (s (r, !o))) (someL (physLetterT T R) x) () 0 0 a b) a c
    (hCapU R o hκ () 0 0 a c).1 (hCapS (r, !o) R o hκ () 0 0 a c).2
    (fun b => (hOddF R r o hF a b).1) (fun b => (hOddF R r o hF a b).2)
    hroot

variable (pass : ∀ y : PLetter Lf.period,
    (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.tensor (.letter qStrandL) (.letter y)))

include Rd in
/-- **The bit law of the odd leaf from the module laws** (Section 17): from the exchanges of the strand past the
lines carrying the generator to its twists, the module laws of the odd weights and of the caps, and the
multiplications by the generator and by its twists self-adjoint, the left and the right ones agreeing on the strand at
equal labels on the range of the reader `Pn` of the neutral fibre, which alone the counit and the root see. -/
theorem bit_oddLeaf_of_laws (s : LineLetter Lf.period → ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)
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
    (hsLs : ∀ (ℓ : LineLetter Lf.period) y, carrier y → ∀ a b,
      (Rg.leftMulMat (actL y) (twistL actL u (s ℓ) a) b)ᴴ = Rg.leftMulMat (actL y) (twistL actL u (s ℓ) a) b)
    (hsRs : ∀ (ℓ : LineLetter Lf.period) y, carrier y → ∀ a b,
      (Rg.rightMulMat (actR y) (twistL actL u (s ℓ) b) a)ᴴ = Rg.rightMulMat (actR y) (twistL actL u (s ℓ) b) a)
    (hcens : ∀ (ℓ : LineLetter Lf.period) a,
      Pn (cutL .even) a a * Rg.leftMulMat (actL (cutL .even)) (twistL actL u (s ℓ) a) a =
        Pn (cutL .even) a a * Rg.rightMulMat (actR (cutL .even)) (twistL actL u (s ℓ) a) a)
    (hpU : ∀ ℓ : LineLetter Lf.period, PassesU u pass (twistL actL u (s ℓ)) (cutL (.line ℓ.1 ℓ.2)))
    (hOdd : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) r o h,
      QPassHead T actL pass R (.oddField r o) h ∧ QTailNat T actR R (.oddField r o) h)
    (hCap : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QMidNat T actL actR R (.cap o) h ∧ QCapFactor T actL actR R o h) :
    BitLawOddLeaf T Pp (oddGenL carrier actL u) (fun ℓ => oddGenR carrier actR (twistL actL u (s ℓ))) :=
  bit_oddLeaf_cap pd Rd Pp s hcA Pn hcenR hro
    (bit_oddField Pp s hcA hcX hpU (fun R r o h => (hOdd R r o h).1) (fun R r o h => (hOdd R r o h).2))
    (bit_cap Pp hcA hcX hsL hsR Pn hcenL hco (fun R o h => (hCap R o h).1) (fun R o h => (hCap R o h).2))
    (fun ℓ => bit_cap Pp hcA hcX (hsLs ℓ) (hsRs ℓ) Pn (hcens ℓ) hco (fun R o h => (hCap R o h).1)
      (fun R o h => (hCap R o h).2))

end Laws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
