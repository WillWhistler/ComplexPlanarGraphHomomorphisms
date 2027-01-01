module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsD
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutActA

/-!
# The edge of an odd letter at the cut does not depend on the record field

See Lemma 17.27.

A map between words of one letter is read as a map of the letter between the right unitors (`letterMap`); maps given
by heterogeneously equal matrices at equal letters are the same map of the letter (`letterMap_val_heq`). The coupon map
of a role over a record field is the coupon map of the role in the palette (`cutCoupon_val`), so the edge of an odd
letter is the same at every record field (`edgeLetter_val_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Matrix

/-! ## Maps of a word of one letter -/

/-- The unitors conjugate heterogeneously equal maps of letters that are equal. -/
theorem unitor_conj_heq {L : Type} {F : Alphabet L} {l l' : L} (hl : l = l')
    (M : Mat F.dim (.tensor (.letter l) .empty) (.tensor (.letter l) .empty))
    (M' : Mat F.dim (.tensor (.letter l') .empty) (.tensor (.letter l') .empty))
    (hc : HEq M M') :
    HEq ((ofEquiv (Equiv.prodUnique (Index F.dim (.letter l)) Unit) :
        Mat F.dim (.tensor (.letter l) .empty) (.letter l)) *
          (M * (ofEquiv
            (Equiv.prodUnique (Index F.dim (.letter l)) Unit))ᴴ))
      ((ofEquiv (Equiv.prodUnique (Index F.dim (.letter l')) Unit) :
        Mat F.dim (.tensor (.letter l') .empty) (.letter l')) *
          (M' * (ofEquiv
            (Equiv.prodUnique (Index F.dim (.letter l')) Unit))ᴴ)) := by
  subst hl
  cases hc
  rfl

/-- **Maps of words of one letter given by heterogeneously equal matrices are the same map of the letter.** -/
theorem letterMap_val_heq {L : Type} {F : Alphabet L} {n n' : ℕ} (σ : Fin n → L)
    (σ' : Fin n' → L) (w₁ w₂ : List (Fin n)) (x : Fin n) (h₁ : w₁ = [x]) (h₂ : w₂ = [x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (w₁' w₂' : List (Fin n')) (x' : Fin n') (h₁' : w₁' = [x']) (h₂' : w₂' = [x'])
    (c' : F.homSpan (ofList σ' w₁') (ofList σ' w₂'))
    (hx : σ x = σ' x') (hc : HEq c.1 c'.1) :
    HEq (RegularFibre.letterMap σ w₁ w₂ x h₁ h₂ c).1 (RegularFibre.letterMap σ' w₁' w₂' x' h₁' h₂' c').1 := by
  subst h₁ h₂ h₁' h₂'
  obtain ⟨M, hM⟩ : ∃ M : Mat F.dim (.tensor (.letter (σ x)) .empty)
      (.tensor (.letter (σ x)) .empty), c.1 = M := ⟨c.1, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : Mat F.dim (.tensor (.letter (σ' x')) .empty)
      (.tensor (.letter (σ' x')) .empty), c'.1 = M' := ⟨c'.1, rfl⟩
  change HEq ((oneRead (F := F) σ x).1 * (c.1 * (RegularFibre.unitRInv (F := F) (.letter (σ x))).1))
    ((oneRead (F := F) σ' x').1 * (c'.1 * (RegularFibre.unitRInv (F := F) (.letter (σ' x'))).1))
  rw [hM, hM'] at hc
  rw [hM, hM']
  exact unitor_conj_heq hx M M' hc

namespace Ribbon

open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-! ## The edge is the same at every record field -/

/-- **The edge of an odd letter at the cut does not depend on the record field.** -/
theorem edgeLetter_val_eq {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    {extra extra' : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (R' : PhysRecordField P (physCover T extra')) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.edge o))))
    (h' : RoleParity (physRoleOf T R' ((physRoles T R').coupon (.edge o)))) :
    edgeLetter (pd := pd) T R o h = edgeLetter (pd := pd) T R' o h' := by
  refine Subtype.ext (eq_of_heq (letterMap_val_heq _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl ?_))
  exact heq_of_eq ((cutCoupon_val (pd := pd) T R (.edge o) h).trans
    (cutCoupon_val (pd := pd) T R' (.edge o) h').symm)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
