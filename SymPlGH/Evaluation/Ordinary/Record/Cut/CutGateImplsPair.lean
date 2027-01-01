module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGateImpls
public import SymPlGH.Evaluation.Symmetric.LabelFermionFibre

/-!
# The implementers of the gates at the cut on the fermionic fibre

See Lemmas 17.19 and 17.16. On the fermionic fibre over the pairs
`J₀` the maps at a pair of pairs `(a, c)` are read on the regular fibre at the labels `(a, false)` and `(c, s)`. A
closed scalar acts on a label and on its partner `ℓ ⊗ f` by the same scalar (`evL_flipLabel`), so the evaluations of
the closed scalars at the two labels of a pair agree (`evLAdd_flipLabel`, `evRLine_flipLabel`, `evLLine_flipLabel`).
The implementers of the gates on the pairs are those at the cut at the representatives (`GateImpls.pairRestrict`,
`pairGateImpls`), and the implementer of every gate at the labels `(a, false)` and `(c, s)` is the implementer on the
pairs at `(a, c)`, whatever `s` (`pairGateImpls_at`). The implementers on the pairs are homogeneous of their degree
when those at the cut are (`pairGateImpls_himplDeg`).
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
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette StateMatrixUnits PointsOrth)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

section Pairs

variable {Blk : Type} {B : ℕ} {J₀ : Type}

/-- **The implementers of the gates on the pairs**: those at the labels `(a, false)` and `(c, false)`. -/
def GateImpls.pairRestrict {N : ℕ} (I : GateImpls Blk B N (J₀ × Bool)) : GateImpls Blk B N J₀ where
  edgeΨ o a c := I.edgeΨ o (a, false) (c, false)
  edgeΦ o a c := I.edgeΦ o (a, false) (c, false)
  exchL ℓ o a c := I.exchL ℓ o (a, false) (c, false)
  exchR ℓ o a c := I.exchR ℓ o (a, false) (c, false)
  evenFieldL r a c := I.evenFieldL r (a, false) (c, false)
  evenFieldR r a c := I.evenFieldR r (a, false) (c, false)
  oddFieldL r o a c := I.oddFieldL r o (a, false) (c, false)
  oddFieldR r o a c := I.oddFieldR r o (a, false) (c, false)
  oddLeaf r o a c := I.oddLeaf r o (a, false) (c, false)

/-- The position of a gate at the labels `(a, false)` and `(c, s)` from its position at the pairs `(a, c)`. -/
def gateKeyLift {N : ℕ} (s : Bool) : GateKey N J₀ → GateKey N (J₀ × Bool)
  | .inl (o, a, c) => .inl (o, (a, false), (c, s))
  | .inr (.inl (o, a, c)) => .inr (.inl (o, (a, false), (c, s)))
  | .inr (.inr (.inl (ℓ, o, a, c))) => .inr (.inr (.inl (ℓ, o, (a, false), (c, s))))
  | .inr (.inr (.inr (.inl (ℓ, o, a, c)))) => .inr (.inr (.inr (.inl (ℓ, o, (a, false), (c, s)))))
  | .inr (.inr (.inr (.inr (.inl (r, a, c))))) => .inr (.inr (.inr (.inr (.inl (r, (a, false), (c, s))))))
  | .inr (.inr (.inr (.inr (.inr (.inl (r, a, c)))))) =>
    .inr (.inr (.inr (.inr (.inr (.inl (r, (a, false), (c, s)))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, o, a, c))))))) =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, o, (a, false), (c, s))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, o, a, c)))))))) =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, o, (a, false), (c, s)))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r, o, a, c)))))))) =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r, o, (a, false), (c, s)))))))))

/-- The implementer on the pairs at a position is the implementer at the representatives. -/
theorem GateImpls.pairRestrict_at {N : ℕ} (I : GateImpls Blk B N (J₀ × Bool)) (k : GateKey N J₀) :
    I.pairRestrict.at k = I.at (gateKeyLift false k) := by
  rcases k with ⟨o, a, c⟩ | ⟨o, a, c⟩ | ⟨ℓ, o, a, c⟩ | ⟨ℓ, o, a, c⟩ | ⟨r, a, c⟩ | ⟨r, a, c⟩ | ⟨r, o, a, c⟩ |
    ⟨r, o, a, c⟩ | ⟨r, o, a, c⟩ <;> rfl

end Pairs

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
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {k : ℕ} {u : Fin k → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {cc : Blk × Fin B × Fin B → Fin k → ℂ} {D : Fin k → Blk × Fin B × Fin B → ℂ}
  (horth : PointsOrth Rd u) (hMD : ∀ t w, ∑ m, cc t m * D m w = if t = w then 1 else 0)
  (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0)
  (hf : StateMatrixUnits _ _ Rd fun i p q => coordPt u (cc (i, p, q)))
  {x : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan (.letter (some CompiledLetter.even))
      (.letter (some CompiledLetter.even))}
  {c₀ : ℂ} (hc : c₀ ≠ 0) (hx : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w (.letter (some CompiledLetter.even)),
    a ≫ Rd.G x = c₀ • (a ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u)) (hB : 0 < B)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

include Mv in
/-- **A closed scalar acts on the partner of a label by the scalar by which it acts on the label.** -/
theorem evL_flipLabel (ℓ : J₀ × Bool) (κ : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ _) :
    Palette.evL _ Pl (flipLabel ℓ) κ = Palette.evL _ Pl ℓ κ := by
  refine Pl.coeff_eq _ ?_
  have e : (λ_ (Pl.obj (flipLabel ℓ))).inv ≫ (κ ▷ Pl.obj (flipLabel ℓ)) ≫ (λ_ (Pl.obj (flipLabel ℓ))).hom =
      (Mv.w ℓ).inv ≫ (((λ_ (Pl.obj ℓ)).inv ≫ (κ ▷ Pl.obj ℓ) ≫ (λ_ (Pl.obj ℓ)).hom) ▷ fo) ≫ (Mv.w ℓ).hom := by
    have h1 : (κ ▷ Pl.obj (flipLabel ℓ)) =
        (_ ◁ (Mv.w ℓ).inv) ≫ (κ ▷ (Pl.obj ℓ ⊗ fo)) ≫ (_ ◁ (Mv.w ℓ).hom) := by
      rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
    have hc : (λ_ (Pl.obj ℓ ⊗ fo)).inv ≫ (κ ▷ (Pl.obj ℓ ⊗ fo)) ≫ (λ_ (Pl.obj ℓ ⊗ fo)).hom =
        ((λ_ (Pl.obj ℓ)).inv ≫ (κ ▷ Pl.obj ℓ) ≫ (λ_ (Pl.obj ℓ)).hom) ▷ fo := by
      monoidal
    rw [h1]
    simp only [Category.assoc]
    rw [leftUnitor_naturality, ← leftUnitor_inv_naturality_assoc, reassoc_of% hc]
  rw [e, Palette.evL_spec, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]

include Mv in
/-- The additive left evaluation does not depend on the exponent of the label. -/
theorem evLAdd_flipLabel (ℓ : J₀ × Bool) : Palette.evLAdd _ Pl (flipLabel ℓ) = Palette.evLAdd _ Pl ℓ :=
  AddMonoidHom.ext (evL_flipLabel Mv ℓ)

include Mv in
/-- The right line evaluation does not depend on the exponent of the label. -/
theorem evRLine_flipLabel (r : Fin Lf.period) (dd : Bool) (ℓ : J₀ × Bool) :
    Palette.evRLine Rd Pl r dd (flipLabel ℓ) = Palette.evRLine Rd Pl r dd ℓ := by
  unfold Palette.evRLine
  rw [evLAdd_flipLabel Mv ℓ]

/-- The implementer of a field line depends on the evaluation only. -/
theorem lineImpl_congr {ev ev' : (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ _) →+ ℂ} (h : ev = ev')
    (hcomp : ∀ κ κ', ev (κ ≫ κ') = ev κ * ev κ') (hid : ev (𝟙 _) = 1)
    (hadj : ∀ κ, ev ((DaggerKaroubi.monoidalDagger d).adjoint κ) = star (ev κ))
    (hcomp' : ∀ κ κ', ev' (κ ≫ κ') = ev' κ * ev' κ') (hid' : ev' (𝟙 _) = 1)
    (hadj' : ∀ κ, ev' ((DaggerKaroubi.monoidalDagger d).adjoint κ) = star (ev' κ)) (r : Fin Lf.period)
    (dd o : Bool) :
    Palette.lineImpl horth hMD hDM hf hc hx ev hcomp hid hadj hB r dd o =
      Palette.lineImpl horth hMD hDM hf hc hx ev' hcomp' hid' hadj' hB r dd o := by
  subst h
  rfl

variable (edgeΨ edgeΦ : Bool → J₀ → J₀ → UnitImpl Blk B)

variable (Pl) in
/-- **The implementers of the gates on the pairs at the cut**, from given implementers of the edge on the pairs. -/
def pairGateImpls : GateImpls Blk B Lf.period J₀ :=
  (cutGateImpls Rd horth hMD hDM hf hc hx hB Pl (fun o a c => edgeΨ o a.1 c.1)
    (fun o a c => edgeΦ o a.1 c.1)).pairRestrict

include Mv in
/-- **The implementer of a gate at the labels `(a, false)` and `(c, s)` is the implementer on the pairs at
`(a, c)`.** -/
theorem pairGateImpls_at (s : Bool) (k : GateKey Lf.period J₀) :
    (cutGateImpls Rd horth hMD hDM hf hc hx hB Pl (fun o a c => edgeΨ o a.1 c.1)
      (fun o a c => edgeΦ o a.1 c.1)).at (gateKeyLift s k) =
      (pairGateImpls Rd horth hMD hDM hf hc hx hB Pl edgeΨ edgeΦ).at k := by
  rw [pairGateImpls, GateImpls.pairRestrict_at]
  cases s
  · rfl
  rcases k with ⟨o, a, c⟩ | ⟨o, a, c⟩ | ⟨ℓ, o, a, c⟩ | ⟨ℓ, o, a, c⟩ | ⟨r, a, c⟩ | ⟨r, a, c⟩ | ⟨r, o, a, c⟩ |
    ⟨r, o, a, c⟩ | ⟨r, o, a, c⟩
  · rfl
  · rfl
  · rfl
  · exact lineImpl_congr Rd horth hMD hDM hf hc hx hB (evRLine_flipLabel Rd Mv ℓ.1 ℓ.2 (c, false))
      (Palette.evRLine_comp Rd Pl ℓ.1 ℓ.2 _) (Palette.evRLine_id Rd Pl ℓ.1 ℓ.2 _)
      (Palette.evRLine_adjoint Rd Pl ℓ.1 ℓ.2 _) (Palette.evRLine_comp Rd Pl ℓ.1 ℓ.2 _)
      (Palette.evRLine_id Rd Pl ℓ.1 ℓ.2 _) (Palette.evRLine_adjoint Rd Pl ℓ.1 ℓ.2 _) ℓ.1 ℓ.2 false
  all_goals rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
