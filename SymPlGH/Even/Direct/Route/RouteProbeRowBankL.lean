module

public import SymPlGH.Even.Direct.Route.RouteProbeRowBank
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBankLFull
public import SymPlGH.Evaluation.Odd.Record.TwistFiniteType

/-!
# The bank of the probe rows at the lifts of the even datum from the full frame

Lemma 14.37, the finiteness paragraph of Section 13 and Lemma 14.37, read in the labelled frame of Section 13.

The tensors of the even datum are the compressions of their full readings on the whole frame, every full generator
rooted, all but the unit two-sided, the frame product absorbing the regular projection on its left factor
(`EvenDatumCore.fullRead_gen`, `fullRead_rooted`, `fullRead_twoSided`, `fullRead_mulAbsorb`). So for any lifted letters
of the even datum the probe rows at the lifts at bounded input words lie in one finite bank when the full alphabet has
finite type and the values at the unit are realised at the lifts (`EvenDatumCore.probeRowBankL_of_fullFiniteType`).
At the datum of the typed names of the route the full alphabet has finite type when its coupons are zero or bank
members (`routeTD_fullAlphabet_rays_finite`), which gives the bank at the lifts there (`routeTD_probeRowBankL`).

The values at the lifts with twisted resolutions `(1 ⊗ A_t)^* Π_g (1 ⊗ A_t)` are diagrams of the datum's generators and
the twists, not of the datum's generators alone (`realisedAs_routeTwistedUnitL`). On the whole frame the twists are
read by the copy reorders, and the full alphabet with the twists has finite type (`twFullAlphabet_rays_finite`). So the
probe rows at the lifts of the twisted values lie in one finite bank (`EvenDatumCore.probeRowBankL_of_twFullFiniteType`,
and at the lifted letters of the route `routeTwisted_probeRowBankL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.CopyPartition FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The probe rows at the lifts of the even datum with twisted values lie in one finite bank at every bound of the
input words** (Section 13 and Lemma 14.37):
when the full alphabet of the datum's generators and the twists `A_t = ιᴴ Â_t ι` has finite type
(`twFullAlphabet_rays_finite`), the twists `Â_t` commute with the regular projection, and the values at the unit are
realised in the family of the datum's generators and the twists in the coordinates of the untyped words at their
lifts. -/
theorem probeRowBankL_of_twFullFiniteType (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {Tw : Type} {Â : Tw → Matrix (C.family.Tup C.sort) (C.family.Tup C.sort) ℂ}
    (hÂ : ∀ t, Â t * (C.resolution.ι * C.resolution.ιᴴ) = C.resolution.ι * C.resolution.ιᴴ * Â t)
    {tw : Tw → Matrix (Fin C.rank) (Fin C.rank) ℂ} (htw : ∀ t, tw t = C.resolution.ιᴴ * Â t * C.resolution.ι)
    (hFT : ∀ X Y : (C.datum f conj).TWord, (projectiveRay ℂ '' Set.range
      ((C.twFullAlphabet f conj Â).read' : Diagram ((C.datum f conj).TwGen Tw) X Y → _)).Finite)
    {laws : (C.datum f conj).Laws} {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] [Fintype H] (T : LiftedLetters (C.datum f conj) n H)
    {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    {A : H → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K} {act : H → (C.datum f conj).Perms →
      (C.datum f conj).Perms} {readers : Fin n → ℕ}
    {hreaders : ∀ l a, (C.datum f conj).readerCount (T.lo l a) = readers a} (hA : TwistLaws (C.datum f conj) A act)
    (hreal : ∀ (ρ : H) {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers e),
      ((C.datum f conj).twFamily tw).RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (T.unitL laws mat A readers hreaders ρ e ℓ))
    (N : ℕ) : T.ProbeRowBankL mat A readers hreaders ML N :=
  T.exists_probeRowBankL_of_familyCompression ML ((C.datum f conj).twFamily tw) ((C.datum f conj).twEmbeds tw)
    (C.fullDim f conj) (C.fullKappa f conj) (C.fullKappa_iso f conj) C.fullKappa_letters (C.twFullRead f conj Â) hFT
    (C.twFullRead_gen hf htw) (C.twFullRead_rooted hÂ) (C.twFullRead_twoSided hÂ) C.fullRead_mulAbsorb hA hreal N

end EvenDatumCore

section RouteTwisted

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)

/-- **The twisted values at the unit of the route are diagrams of the datum's generators and the twists** (Section 13
and Lemma 14.37): at every right lift, the value at the unit of every untyped expression of the route over a datum of
the typed names, with the twisted resolutions `(1 ⊗ A_t)^* Π_g (1 ⊗ A_t)`, the readers of the typed letters, the
untyped coupons through the typed coupons at their right lifts and the retypings of the tensor rule. -/
theorem realisedAs_routeTwistedUnitL (laws : (C.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (φ : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φ x) = e x)
    (hlift : ∀ (k : Fin C₀.coupons) (ρ : Equiv.Perm V), ∃ c : Fin C.coupons,
      C.couponWords c = (typedWord s ((C₀.couponWords k).1.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).1.map (canonLetter names)))⁻¹ * ρ),
        typedWord s ((C₀.couponWords k).2.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).2.map (canonLetter names)))⁻¹ * ρ)) ∧
      C.couponTable c = C₀.couponTable k)
    (hret : ∀ (j : Fin (2 * names.length)) (l l' : Equiv.Perm V), ∃ c : Fin C.coupons,
      C.couponWords c = ([typedLetter s (untypedLetter j) l], [typedLetter s (untypedLetter j) l']) ∧
      C.couponTable c = fun o i => if o = i then 1 else 0)
    {tw : Equiv.Perm V → Matrix (Fin (C.datum f conj).rdim) (Fin (C.datum f conj).rdim) ℂ}
    {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
    (hA : ∀ t, (A t).map L.complexEmbedding = tw t)
    (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
    (ρ : Equiv.Perm V) {u v : List (Fin (2 * names.length))}
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C₀ f conj) u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E) :
    ((C.datum f conj).twFamily tw).RealisedAs ((routeLifted C f conj s).eF u (leftLift (routeLifted C f conj s).σ u ρ))
      ((routeLifted C f conj s).eF v (leftLift (routeLifted C f conj s).σ v ρ))
      ((routeLifted C f conj s).unitL laws (routeMat C₀ f conj) A readers hreaders ρ E ℓ) :=
  RecordDatum.GenFamily.realisedAs_liftUnit ((C.datum f conj).twFamily tw) ((C.datum f conj).twEmbeds tw)
    (routeLifted C f conj s) laws (routeMat C₀ f conj)
    (fun ρ' k => (routeLifted_signature C s C₀ mate hf₀ hf φ hφ hlift ρ' k).toFamily
      ((C.datum f conj).twEmbeds tw))
    (twistedResolution (C.datum f conj) A) (fun t g => RecordDatum.realisedAs_twistedResolution laws hA t g) readers
    ((routeLifted C f conj s).liftedReader readers hreaders)
    (fun l a i => ((routeLifted C f conj s).realisedAs_liftedReader readers hreaders l a i).toFamily
      ((C.datum f conj).twEmbeds tw))
    (fun a l l' => (routeLifted_retype C s hf φ hφ hret a l l').toFamily ((C.datum f conj).twEmbeds tw))
    ρ E ℓ

/-- **The probe row bank at the lifts of the route with twisted values** (Section 13 and Lemma 14.37): over a datum of
the typed names, at the lifted letters of the route, the untyped signature, the twists `A_t` read in `ℂ` as `ιᴴ Â_t ι`
with `Â_t` commuting with the regular projection, when the full alphabet with the twists has finite type
(`twFullAlphabet_rays_finite`), the probe rows at the lifts at the input words of length at most `N` lie in one finite
bank. -/
theorem routeTwisted_probeRowBankL (laws : (C.datum f conj).Laws) {M : MoritaLines (C.datum f conj) laws}
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (C₀ : EvenDatumCore K' e names dimOf)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (φ : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φ x) = e x)
    (hlift : ∀ (k : Fin C₀.coupons) (ρ : Equiv.Perm V), ∃ c : Fin C.coupons,
      C.couponWords c = (typedWord s ((C₀.couponWords k).1.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).1.map (canonLetter names)))⁻¹ * ρ),
        typedWord s ((C₀.couponWords k).2.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).2.map (canonLetter names)))⁻¹ * ρ)) ∧
      C.couponTable c = C₀.couponTable k)
    (hret : ∀ (j : Fin (2 * names.length)) (l l' : Equiv.Perm V), ∃ c : Fin C.coupons,
      C.couponWords c = ([typedLetter s (untypedLetter j) l], [typedLetter s (untypedLetter j) l']) ∧
      C.couponTable c = fun o i => if o = i then 1 else 0)
    {Â : Equiv.Perm V → Matrix (C.family.Tup C.sort) (C.family.Tup C.sort) ℂ}
    (hÂ : ∀ t, Â t * (C.resolution.ι * C.resolution.ιᴴ) = C.resolution.ι * C.resolution.ιᴴ * Â t)
    (hFT : ∀ X Y : (C.datum f conj).TWord, (projectiveRay ℂ '' Set.range
      ((C.twFullAlphabet f conj Â).read' : Diagram ((C.datum f conj).TwGen (Equiv.Perm V)) X Y → _)).Finite)
    {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
    (hA : ∀ t, (A t).map L.complexEmbedding = C.resolution.ιᴴ * Â t * C.resolution.ι)
    {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms} (hTw : TwistLaws (C.datum f conj) A act)
    (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a) (N : ℕ) :
    (routeLifted C f conj s).ProbeRowBankL (routeMat C₀ f conj) A readers hreaders ML N :=
  C.probeRowBankL_of_twFullFiniteType hf hÂ (tw := fun t => C.resolution.ιᴴ * Â t * C.resolution.ι) (fun _ => rfl)
    hFT ML (routeLifted C f conj s) hTw
    (fun ρ _ _ E ℓ => realisedAs_routeTwistedUnitL C s laws C₀ mate hf₀ hf φ hφ hlift hret hA readers hreaders ρ E ℓ)
    N

end RouteTwisted

end SymPlGH.Record.Direct
