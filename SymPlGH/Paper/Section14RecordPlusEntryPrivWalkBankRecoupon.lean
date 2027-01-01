module

public import SymPlGH.Paper.Section14RecordPlusEntryProbeDatum
public import SymPlGH.Even.Direct.Route.RouteTwistBankL

/-!
# The bank of the probe rows at the lifts moves to the datum with its coupons replaced

Lifted letters of a record datum are lifted letters of the datum with its coupons replaced
(`LiftedLetters.recoupon`): they read only the letters, never the coupons. The probe rows at the lifts read the letters,
the passages, the explicit matrices of the untyped coupons, the twists, the readers and the lines, none of which reads
the coupons of the datum, so a bank of the probe rows at the lifts of one datum is a bank of the other
(`LiftedLetters.probeRowBankL_recoupon_iff`); the twist laws do not read the coupons either (`TwistLaws.recoupon`).

At a typed datum of the route with any coupons, the full alphabet with the twists has finite type when the coupons are
zero or bank members (`typedRouteAt_twRays_finite`, as at the route). So the probe rows at the lifts of a typed datum of
the route, at the matrices of an untyped datum whose typed coupons are those of another table on the same coupon words,
lie in one finite bank when the coupons of the other table are zero or bank members
(`typedRouteAt_twistedProbeRowBankL`; Section 14.10, 'The table'; Lemma 14.43).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {c' : (k : Fin R.coupons) →
    Matrix (WordIdx R.letterDim (R.couponOut k)) (WordIdx R.letterDim (R.couponIn k)) L.K}

namespace LiftedLetters

variable (c') in
/-- **Lifted letters in the datum with its coupons replaced**: the same lifts, dimensions and typed letters. -/
def recoupon (T : LiftedLetters R n H) : LiftedLetters (R.recoupon c') n H where
  σ := T.σ
  dim := T.dim
  lo := T.lo
  dim_lo := T.dim_lo

set_option smartUnfolding false in
/-- **The probe rows at the lifts do not read the coupons of the datum**: a bank of the probe rows at the lifts of the
datum with its coupons replaced is a bank of those of the datum, and conversely. -/
theorem probeRowBankL_recoupon_iff (T : LiftedLetters R n H) {laws : R.Laws} {M : MoritaLines R laws}
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {S : CouponSignature n}
    (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (N : ℕ) :
    (T.recoupon c').ProbeRowBankL (laws := RecordDatum.laws_recoupon laws) mat A readers hreaders
      (ML.recoupon (c' := c')) N ↔ T.ProbeRowBankL mat A readers hreaders ML N :=
  Iff.rfl

end LiftedLetters

/-- **The twist laws do not read the coupons of the datum.** -/
theorem TwistLaws.recoupon {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
    (hA : TwistLaws R A act) : TwistLaws (R.recoupon c') A act :=
  ⟨hA.one, hA.mul, hA.adj_mul, hA.slotAction, hA.mul_hom, hA.unit_fix⟩

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The permutations of the lifts of the letters. -/
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
/-- The copy reorders of the frame of the route, read in `ℂ`. -/
local notation "𝐀̂" => copyReorder (routeCodes X) (routeSort X)
  (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))

section Typed

variable (cpn : ℕ) (words : Fin cpn → Word × Word) (table : Fin cpn → List ℕ → List ℕ → (routeLetters X).K.K)
  (alg : ∀ x, IsAlgebraic ℚ ((routeLetters X).K.complexEmbedding x))

/-- **The full alphabet of a typed datum of the route with its twists has finite type** when its coupons are zero or
bank members, at a finite raw type of the cyclic presentation, the
copy reorders of the frame being bank members at the frame chart. -/
theorem typedRouteAt_twRays_finite
    (hf : ∀ z ∈ (typedRouteAt X R cpn words table alg).complexData.entries,
      (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : (typedRouteAt X R cpn words table alg).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
      (typedCodePl X R cpn words table alg) (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)) :
    ∀ X' Y' : ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).TWord,
      (projectiveRay ℂ '' Set.range (((typedRouteAt X R cpn words table alg).twFullAlphabet 𝐟 𝐜 𝐀̂).read' :
        SymPlGH.Decision.Spaces.Diagram (((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).TwGen
          (Equiv.Perm (ClassVariant D DL DR C))) X' Y' → _)).Finite := by
  obtain ⟨rootL, rootR, rootW, readL, readR, readW⟩ := D.exists_originalBankRootCoefficients DL DR C X.fixed
  exact (typedRouteAt X R cpn words table alg).twFullAlphabet_rays_finite hf
    (fun X' Y' => typedPaletteFiniteType_coefficientExtend Cp finite (routeLetters X).ι (routeLetters X).ι_emb X' Y')
    (typedCodePl X R cpn words table alg)
    (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb) (routeTD_dim_pos X R)
    (fun s => ExchangeFamily.localMul_mem
      (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)) period
      (routeLetters X).ι (routeLetters X).ι_emb X.M X.edge X.left X.right X.conjK X.keep s)
    (fun s t => ExchangeFamily.localCross_mem
      (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)) period
      (routeLetters X).ι (routeLetters X).ι_emb s t)
    (fun s => ExchangeFamily.localUnit_mem
      (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)) period
      (routeLetters X).ι (routeLetters X).ι_emb s
      (localCodeUnit_mem D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s))
    (fun a s => typedRouteAt_name_passMem X R cpn words table alg (nameOf a) (orientOf a) s)
    ((typedRouteAt X R cpn words table alg).memCoaction_of_names (typedCodePl X R cpn words table alg)
      (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (fun i o => routeName_coactionMem X R (routeLetters X).ι (routeLetters X).ι_emb rootW readW rootL readL rootR
        readR (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).1
        (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem i.isLt))
        (typedLift (ClassVariant D DL DR C)
          (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).2) o))
    hcoupon
    (fun t => copyReorder_frameMem (routeCodes X) (routeSort X)
      (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))
      (fun c => ExchangeFamily.localPlacement (entranceExchangeFamily D DL DR C X.ex X.opposite X.fixes X.probes)
        period (routeLetters X).ι (routeLetters X).ι_emb c)
      (fun s t => ExchangeFamily.localCross_mem (entranceExchangeFamily D DL DR C X.ex X.opposite X.fixes X.probes)
        period (routeLetters X).ι (routeLetters X).ι_emb s t) t)

/-- **The probe rows at the lifts of a typed datum of the route lie in one finite bank at the matrices of an untyped
datum whose typed coupons are those of another table**: when the typed datum with the other table has the typed coupons of the untyped datum and its coupons are zero
or bank members, at a finite raw type of the cyclic presentation, at the twists read in `ℂ` as the copy reorders of the
frame, the probe rows at the lifts at the input words of length at most `N` lie in one finite bank. -/
theorem typedRouteAt_twistedProbeRowBankL (table' : Fin cpn → List ℕ → List ℕ → (routeLetters X).K.K)
    (C₀ : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding (routeKeyData X R).names
      (routeTable X R).alphabet.dim) (H' : TypedCouponsOf (typedRouteAt X R cpn words table' alg) 𝐬 C₀)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (hf' : ∀ z ∈ (typedRouteAt X R cpn words table' alg).complexData.entries,
      (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : (typedRouteAt X R cpn words table' alg).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
      (typedCodePl X R cpn words table' alg) (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb))
    {laws : ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Laws}
    {M : MoritaLines ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜) laws} {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize)
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Reg
      ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Reg (routeLetters X).K.K}
    (hA : ∀ t, (A t).map (routeLetters X).K.complexEmbedding =
      (typedRouteAt X R cpn words table alg).resolution.ιᴴ *
        @id (Matrix ((typedRouteAt X R cpn words table alg).family.Tup (typedRouteAt X R cpn words table alg).sort)
          ((typedRouteAt X R cpn words table alg).family.Tup (typedRouteAt X R cpn words table alg).sort) ℂ) (𝐀̂ t) *
        (typedRouteAt X R cpn words table alg).resolution.ι)
    {act : Equiv.Perm (ClassVariant D DL DR C) → ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Perms →
      ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Perms}
    (hTw : TwistLaws ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜) A act)
    (readers : Fin (2 * (routeKeyData X R).names.length) → ℕ)
    (hreaders : ∀ l a, ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).readerCount
      ((routeLifted (typedRouteAt X R cpn words table alg) 𝐟 𝐜 𝐬).lo l a) = readers a) (N : ℕ) :
    (routeLifted (typedRouteAt X R cpn words table alg) 𝐟 𝐜 𝐬).ProbeRowBankL (routeMat C₀ 𝐟 𝐜) A readers hreaders
      ML N := by
  have B := routeTwisted_probeRowBankL (typedRouteAt X R cpn words table' alg) 𝐬
    (RecordDatum.laws_recoupon (R := (typedRouteAt X R cpn words table alg).datum 𝐟 𝐜) (c' := fun k => ((typedRouteAt X R cpn words table' alg).datum 𝐟 𝐜).coupon k) laws)
    (ML.recoupon (R := (typedRouteAt X R cpn words table alg).datum 𝐟 𝐜) (c' := fun k => ((typedRouteAt X R cpn words table' alg).datum 𝐟 𝐜).coupon k)) C₀
    (tablePerm_dual D DL DR C X.fixed X.finite) hf₀ hf' (RingHom.id _) (fun _ => rfl) H'.lift H'.retype
    (Â := 𝐀̂) (fun t => copyReorder_range (routeCodes X) (routeSort X)
      (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)) (routeResolution X) t)
    (typedRouteAt_twRays_finite X R cpn words table' alg hf' Cp finite hcoupon) hA
    (hTw.recoupon (R := (typedRouteAt X R cpn words table alg).datum 𝐟 𝐜) (c' := fun k => ((typedRouteAt X R cpn words table' alg).datum 𝐟 𝐜).coupon k)) readers hreaders N
  exact ((routeLifted (typedRouteAt X R cpn words table alg) 𝐟 𝐜 𝐬).probeRowBankL_recoupon_iff
    (R := (typedRouteAt X R cpn words table alg).datum 𝐟 𝐜) (c' := fun k => ((typedRouteAt X R cpn words table' alg).datum 𝐟 𝐜).coupon k) ML (routeMat C₀ 𝐟 𝐜) A readers
    hreaders N).mp B

end Typed

end SymPlGH.Paper.Section14Record
