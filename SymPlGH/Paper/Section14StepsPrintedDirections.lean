module

public import SymPlGH.Paper.Section14StepsDirections
public import SymPlGH.Even.Direct.Route.RouteTwistBankL
public import SymPlGH.Even.Direct.Route.RouteTDCouponsAt

/-!
# Lemma 14.56 at the printed datum

The values of the discs at the stations, as vectors of the multiplicity spaces `𝓜` of their ports, lie on the lines
of any bank of the probe rows at the lifts (`discVecs_finite_of_bank`). At the datum `ŵhm` of the typed names of the
route, of finite type, the coupons are those of the route, the twisted resolutions are read with the twists of the
route (the copy reorders of the regular range), and the probe rows at the lifts lie in one finite bank
(`routeTD_twistedProbeRowBankL`). So the values of all discs, at all labels, right offsets and stations, span finitely
many one-dimensional spaces, for ports of bounded length (`lemma_14_56_printed`, **Lemma 14.56**).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsDirections

open Matrix SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.StepsDiscs
  SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

section Bank

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (M : MoritaLines R laws) {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The values of the discs lie on the lines of a bank of the probe rows at the lifts**: at twists with their laws,
the vectors of the values of the discs at the stations, for ports of length at most `N`, span finitely many
one-dimensional spaces when the probe rows at the lifts at the input words of length at most `N` lie in a finite
bank. -/
theorem discVecs_finite_of_bank {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act) (N : ℕ)
    (hbank : T.ProbeRowBankL mat A readers hreaders ML N) :
    (projectiveRay L.K '' discVecs T laws mat A readers hreaders M ML N).Finite := by
  obtain ⟨nb, brep, -, -, -, -, -, hbank⟩ := hbank
  refine ((Set.finite_range fun r => projectiveRay L.K (brep r)).insert ⊥).subset ?_
  rintro _ ⟨x, ⟨ρ, u, v, D, μ, hu, sv, ev, hl, c, rfl⟩, rfl⟩
  have h := hbank ρ D μ hu 1 1 sv ev hl c
  rw [mul_one, T.typedVal_one hA] at h
  rcases h with h0 | ⟨a, r, ha, hx⟩
  · exact Or.inl ((projectiveRay_eq_bot_iff L.K _).mpr h0)
  · exact Or.inr ⟨r, ((congrArg (projectiveRay L.K) hx).trans (projectiveRay_smul_nonzero L.K a ha _)).symm⟩

end Bank

section Printed

open SymPlGH.Record.Direct SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.TwoSorted SymPlGH.CopyPartition FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **Lemma 14.56 (finitely many directions)**, at the datum `ŵhm` of the typed names of the route: let `ŵhm` have
finite type (a finite raw type of the cyclic presentation). The values `val_Δ(z, ω)` of all discs of the route (the
lifted letters of the route, its coupons and its twists), at all labels, all right offsets and all stations, as vectors
of the multiplicity spaces `𝓜` of their ports, span finitely many one-dimensional spaces, for ports of bounded
length. -/
theorem lemma_14_56_printed (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    {M : MoritaLines ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (routeTD_laws X R)}
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (readers : Fin (2 * (routeKeyData X R).names.length) → ℕ)
    (hreaders : ∀ l a, ((routeTD X R).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount
        ((routeLifted (routeTD X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
          (tablePerm D DL DR C X.fixed X.finite)).lo l a) = readers a) (N : ℕ) :
    (projectiveRay (routeLetters X).K.K '' discVecs
      (routeLifted (routeTD X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (tablePerm D DL DR C X.fixed X.finite)) (routeTD_laws X R)
      (routeMat (routeDatumAt X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (routeTwist X R) readers hreaders M ML N).Finite :=
  discVecs_finite_of_bank _ _ _ _ _ _ _ ML (routeTwist_laws X R) N
    (routeTD_twistedProbeRowBankL X R Cp finite (routeTD_couponsMem X R) ML readers hreaders N)

end Printed

end SymPlGH.Paper.StepsDirections
