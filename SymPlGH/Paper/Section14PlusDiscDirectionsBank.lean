module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsBank
public import SymPlGH.Paper.Section14StepsPrintedDirections
public import SymPlGH.Paper.Section14MovingNamesOp

/-!
# Lemma 14.56 at the expansion

When the coupons of the typed datum of the expansion `D⁺` are zero or bank members, at a finite raw type of the cyclic
presentation, the probe rows at the lifts of the typed datum of the expansion, at the coupon matrices of its untyped
datum, its twists and its lines, at the input words of length at most `N`, lie in one finite bank
(`plusProbeRowBankL`). So the values of the discs of the expansion at the stations, as vectors of the multiplicity
spaces `𝓜` of their ports, at fronts of line letters, span finitely many one-dimensional spaces, for ports of bounded
length (`lemma_14_56_expansion`, **Lemma 14.56**).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The coupon count of the typed datum of the expansion. -/
local notation "𝐧𝐓" =>
  Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-- **The probe rows at the lifts of the expansion lie in one finite bank** (Lemmas 13.25, 14.24, 14.37): when the coupons of the typed datum of the expansion are zero or bank members, at a finite raw type of
the cyclic presentation, the probe rows at the lifts of the typed datum of the expansion, at the coupon matrices of its
untyped datum, its twists and its lines, at the input words of length at most `N`, lie in one finite bank. -/
theorem plusProbeRowBankL (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) (N : ℕ) :
    (𝐓𝐋𝐔).ProbeRowBankL (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex) N :=
  typedRouteAt_twistedProbeRowBankL X R 𝐧𝐓 (plusTypedWords X R ex) (plusTypedTable X R ex)
    (plusCore X R ex).table_algebraic (plusTypedTable X R ex) (plusCore X R ex) (plusTypedCouponsOf X R ex)
    (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex) Cp finite hcoupon (plusMLs X R ex)
    (A := plusTwist X R ex)
    (embMat_typedTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
      (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
      (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R) 𝐧𝐓 (plusTypedWords X R ex)
      (plusTypedTable X R ex) (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun t i j => rangeSection_spec _ (routeTwistMem X t i j)))
    (plusTwist_laws X R ex) (𝐫𝐝) (𝐡𝐫) N

/-- **Lemma 14.56 (finitely many directions) at the expansion**: when the coupons of the typed datum of the expansion
are zero or bank members, at a finite raw type of the cyclic presentation, the values `val_Δ(z, ω)` of all discs of
the expansion, at all labels, all right offsets and all stations, as vectors of the multiplicity spaces `𝓜` of their
ports at fronts of line letters, span finitely many one-dimensional spaces, for ports of length at most `N`. -/
theorem lemma_14_56_expansion (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) (N : ℕ) :
    (projectiveRay (routeLetters X).K.K '' discVecs (𝐓𝐋𝐔) (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusMLs X R ex) N).Finite :=
  discVecs_finite_of_bank _ _ _ _ _ _ _ (plusMLs X R ex) (plusTwist_laws X R ex) N
    (plusProbeRowBankL X R ex Cp finite hcoupon N)

/-- **The vectors of the values of the discs of the expansion read in the signature with mirrors**, for discs of the
untyped signature read there (`toMirrors`) and ports of length at most `N`: the value `val_Δ(z, ω)` at the coupon
matrices with mirrors, in the multiplicity spaces `𝓜` of its port at a front of line letters and the station `c`. -/
def plusDiscVecsToMirrors (N : ℕ) : Set (plusML X R ex).PRow :=
  {x | ∃ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (u v : List (Fin (plusRD X R ex).letters))
      (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature (plusCore X R ex) 𝐟 𝐜) u v)
      (μ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E), u.length ≤ N ∧
    ∃ (sv : SelWord (plusTDatum X R ex)) (ev : sv.letters = (𝐓𝐋𝐔).word v (leftLift (𝐓𝐋𝐔).σ v ρ)),
      (∀ y ∈ sv, (plusML X R ex).isLine y.1) ∧
      ∃ c : Fin (plusML X R ex).blocks, x = (plusMLs X R ex).mrow
        ((SymPlGH.Paper.StepsDiscs.discVal (𝐓𝐋𝐔) (plusTD_laws X R ex) (routeMatM (plusCore X R ex) 𝐟 𝐜)
          (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ ((plusRD X R ex).toMirrors E)
          (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) (plusRD X R ex).embedIdx
            (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx E μ)).submatrix
          (Equiv.prodCongr (Equiv.refl _) ((𝐓𝐋𝐔).wordEquiv v (leftLift (𝐓𝐋𝐔).σ v ρ)))
          (Equiv.prodCongr (Equiv.refl _) ((𝐓𝐋𝐔).wordEquiv u (leftLift (𝐓𝐋𝐔).σ u ρ)))) sv ev c}

/-- **The values of the discs read in the signature with mirrors are values of the discs** of the untyped signature
(the coupons are kept with their words and matrices, `routeUnitL_toMirrors`). -/
theorem plusDiscVecsToMirrors_subset (N : ℕ) :
    plusDiscVecsToMirrors X R ex N ⊆ discVecs (𝐓𝐋𝐔) (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusMLs X R ex) N := by
  rintro x ⟨ρ, u, v, E, μ, hu, sv, ev, hl, c, rfl⟩
  refine ⟨ρ, u, v, E, μ, hu, sv, ev, hl, c, ?_⟩
  unfold SymPlGH.Paper.StepsDiscs.discVal
  rw [routeUnitL_toMirrors]

/-- **Lemma 14.56 at the expansion, in the signature with mirrors**: the values of the discs of the untyped signature
read with the coupon matrices with mirrors span finitely many one-dimensional spaces, for ports of bounded length. -/
theorem lemma_14_56_expansion_toMirrors (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) (N : ℕ) :
    (projectiveRay (routeLetters X).K.K '' plusDiscVecsToMirrors X R ex N).Finite :=
  (lemma_14_56_expansion X R ex Cp finite hcoupon N).subset
    (Set.image_mono (plusDiscVecsToMirrors_subset X R ex N))

end SymPlGH.Paper.Section14Record
