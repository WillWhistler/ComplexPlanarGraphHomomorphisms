module

public import SymPlGH.Paper.Section14PlusDiscMirrorBank
public import SymPlGH.Paper.Section14PlusLocalMatrixBank

/-!
# Finitely many local matrices at a bound on the ports (Lemma 14.36, the shapes of Rule 1)

The local tensors in their ports of the discs of `D⁺` (Lemma 14.50), read in the signature with mirrors, have local
matrices in finitely many lines: at a bound `N` on the lengths of the input and output words, one finite family of
local matrices contains, up to a scalar, the local matrix of the value of every expression at every right offset and
every labelling.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦𝐌" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **The local matrices at bounded ports lie in finitely many lines** (the shapes of Rule 1, in the proof of Lemma
14.36): when the coupons of the typed datum of the expansion are zero or bank members, at a finite raw type of the
cyclic presentation and a bound `N` on the lengths of the input and output words, there is one finite family of local
matrices such that the local matrix of the value, read with mirrors, of every expression of the datum of the expansion
at every right offset and labelling, at the label and the twist `1`, is a scalar multiple of a member of the family. -/
theorem plusRuleShapes_finite (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) (N : ℕ) :
    ∃ (nb : ℕ) (brep : Fin nb → (plusML X R ex).LMat),
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
        (e : Expr (plusRD X R ex).signature u v)
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) ((plusRD X R ex).toMirrors e)),
        u.length ≤ N → v.length ≤ N →
          ∃ (i : Fin nb) (c : (routeLetters X).K.K),
            (plusMLs X R ex).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
              (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X R ex).toMirrors e) μ 1 1) = c • brep i := by
  obtain ⟨nb, brep, hb⟩ := plusLMatBankL X R ex Cp finite hcoupon N
  refine ⟨nb, brep, fun ρ u v e μ hu hv => ?_⟩
  obtain ⟨μ₀, rfl⟩ := Expr.labelsMap_surjective (G := (plusTDatum X R ex).Perms) (readers := 𝐫𝐝)
    (plusRD X R ex).embedIdx (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx e μ
  obtain ⟨i, c, h⟩ := hb ρ e μ₀ hu hv
  refine ⟨i, c, Eq.trans (congrArg (plusMLs X R ex).lmatM ?_) h⟩
  unfold LiftedLetters.typedVal
  rw [routeUnitL_toMirrors]

end SymPlGH.Paper.Section14Record
