module

public import SymPlGH.Paper.Section14PlusLocalMatrixBank
public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeMatrix

/-!
# The values at the unit of the expansion lie on finitely many rays (Lemmas 14.23, 14.24 and 14.37)

At every pair of words and every right lift, the values at the unit of the labelled expressions over the lifted letters
lie on finitely many rays, when the generators of a family are the compressions of the readings of a full alphabet of
finite type and the values at the unit are realised in the family (`LiftedLetters.unitLRays_of_familyCompression`),
and in particular at the typed datum of the expansion `D⁺` (`plusUnitLRays`). This is the finiteness behind the
local matrices of Lemma 14.36 (Rule 1), read before the local matrix is taken.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}

/-- **The values at the unit lie on finitely many rays** at every pair of words and every right lift. -/
def UnitLRays (laws : R.Laws) (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) :
    Prop :=
  ∀ (u v : List (Fin n)) (ρ : H), (projectiveRay L.K '' {W | ∃ (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
    W = T.unitL laws mat A readers hreaders ρ e ℓ}).Finite

variable {laws : R.Laws} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The values at the unit lie on finitely many rays, from a full alphabet of finite type of a family** (Lemmas
14.23, 14.24 and 14.37): the values at the unit are the values at the label and the twist `1` read back on the
untyped words, and those are realised on the typed words, where the realised matrices lie on finitely many rays. -/
theorem unitLRays_of_familyCompression [Fintype H] (G : R.GenFamily) (df : Option (Fin R.letters) → ℕ)
    (κl : ∀ a, Matrix (Fin (df a)) (Fin (R.tensorsR.dim a)) ℂ) (iso : ∀ a, (κl a)ᴴ * κl a = 1)
    (readf : ∀ {X Y : R.TWord}, G.Gen X Y → Word.Mat df X Y)
    (hFT : ∀ X Y : R.TWord, (projectiveRay ℂ '' Set.range
      ((readAlphabet G.Gen df readf).read' : Diagram G.Gen X Y → _)).Finite)
    (gen : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      G.read g = (wordCompression R.tensorsR.dim df κl Y)ᴴ * readf g * wordCompression R.tensorsR.dim df κl X)
    (rooted : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      projW R.tensorsR.dim df κl Y * readf g * projW R.tensorsR.dim df κl X = projW R.tensorsR.dim df κl Y * readf g)
    (twoSided : ∀ {X Y : R.TWord} (g : G.Gen X Y), G.two g →
      projW R.tensorsR.dim df κl Y * readf g = readf g * projW R.tensorsR.dim df κl X)
    (hA : TwistLaws R A act)
    (hreal : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      G.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (T.unitL laws mat A readers hreaders ρ e ℓ)) :
    UnitLRays T laws mat A readers hreaders := by
  classical
  intro u v ρ
  let Ψ : Matrix (R.Reg × WordIdx R.letterDim (T.word v (leftLift T.σ v ρ)))
      (R.Reg × WordIdx R.letterDim (T.word u (leftLift T.σ u ρ))) L.K →ₗ[L.K]
      Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K :=
    { toFun := fun W => W.submatrix (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ))).symm
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u (leftLift T.σ u ρ))).symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (rays_finite_map _ (G.realised_rays_finite_of_compression df κl iso readf hFT gen rooted twoSided
    (T.word u (leftLift T.σ u ρ)) (T.word v (leftLift T.σ v ρ))) Ψ).subset ?_
  rintro _ ⟨_, ⟨e, ℓ, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, T.realisedAs_typedVal_oneIn G hA ρ e ℓ (hreal ρ e ℓ), rfl⟩, ?_⟩
  congr 1
  rw [T.typedVal_one hA]
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp [Ψ]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

/-! ## The even datum with twisted values and the route -/

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record.LiftedLetters SymPlGH.Even.Record SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.CopyPartition FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The values at the unit of the even datum with twisted values lie on finitely many rays** (Section 13 and
Lemmas 14.23, 14.24 and 14.37): when the full alphabet of the datum's generators and the twists `A_t = ιᴴ Â_t ι` has
finite type, the twists `Â_t` commute with the regular projection, and the values at the unit are realised in the family
of the datum's generators and the twists in the coordinates of the untyped words at their lifts. -/
theorem unitLRays_of_twFullFiniteType (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {Tw : Type} {Â : Tw → Matrix (C.family.Tup C.sort) (C.family.Tup C.sort) ℂ}
    (hÂ : ∀ t, Â t * (C.resolution.ι * C.resolution.ιᴴ) = C.resolution.ι * C.resolution.ιᴴ * Â t)
    {tw : Tw → Matrix (Fin C.rank) (Fin C.rank) ℂ} (htw : ∀ t, tw t = C.resolution.ιᴴ * Â t * C.resolution.ι)
    (hFT : ∀ X Y : (C.datum f conj).TWord, (projectiveRay ℂ '' Set.range
      ((C.twFullAlphabet f conj Â).read' : Diagram ((C.datum f conj).TwGen Tw) X Y → _)).Finite)
    {laws : (C.datum f conj).Laws} {n : ℕ} {H : Type} [Group H] [Fintype H] (T : LiftedLetters (C.datum f conj) n H)
    {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    {A : H → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K} {act : H → (C.datum f conj).Perms →
      (C.datum f conj).Perms} {readers : Fin n → ℕ}
    {hreaders : ∀ l a, (C.datum f conj).readerCount (T.lo l a) = readers a} (hA : TwistLaws (C.datum f conj) A act)
    (hreal : ∀ (ρ : H) {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers e),
      ((C.datum f conj).twFamily tw).RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (T.unitL laws mat A readers hreaders ρ e ℓ))
    : UnitLRays T laws mat A readers hreaders :=
  T.unitLRays_of_familyCompression ((C.datum f conj).twFamily tw) (C.fullDim f conj) (C.fullKappa f conj)
    (C.fullKappa_iso f conj) (C.twFullRead f conj Â) hFT (C.twFullRead_gen hf htw) (C.twFullRead_rooted hÂ)
    (C.twFullRead_twoSided hÂ) hA hreal

end EvenDatumCore

section RouteTwisted

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)

/-- **The values at the unit of the route with twisted values lie on finitely many rays** (Section 13 and Lemmas
14.23, 14.24 and 14.37): over a datum of the typed names, at the lifted letters of the route, the untyped signature, the
twists `A_t` read in `ℂ` as `ιᴴ Â_t ι` with `Â_t` commuting with the regular projection, when the full alphabet with
the twists has finite type. -/
theorem routeTwisted_unitLRays (laws : (C.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf)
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
    (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a) :
    UnitLRays (routeLifted C f conj s) laws (routeMat C₀ f conj) A readers hreaders :=
  C.unitLRays_of_twFullFiniteType hf hÂ (tw := fun t => C.resolution.ιᴴ * Â t * C.resolution.ι) (fun _ => rfl)
    hFT (routeLifted C f conj s) hTw
    (fun ρ _ _ E ℓ => realisedAs_routeTwistedUnitL C s laws C₀ mate hf₀ hf φ hφ hlift hret hA readers hreaders ρ E ℓ)

end RouteTwisted

end SymPlGH.Record.Direct

/-! ## The typed datum of the route and the expansion -/

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
  SymPlGH.TwoSorted.MarkedRectangularOperator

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

/-- **The values at the unit of a typed datum of the route lie on finitely many rays** at the matrices of an untyped
datum whose typed coupons are those of the typed datum (Lemmas 14.23, 14.24 and 14.37): when its coupons are zero or
bank members, at a finite raw type of the cyclic presentation, at the twists read in `ℂ` as the copy reorders of the
frame. -/
theorem typedRouteAt_twistedUnitLRays
    (C₀ : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding (routeKeyData X R).names
      (routeTable X R).alphabet.dim) (H' : TypedCouponsOf (typedRouteAt X R cpn words table alg) 𝐬 C₀)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (hf : ∀ z ∈ (typedRouteAt X R cpn words table alg).complexData.entries,
      (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : (typedRouteAt X R cpn words table alg).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
      (typedCodePl X R cpn words table alg) (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb))
    (laws : ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Laws)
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
      ((routeLifted (typedRouteAt X R cpn words table alg) 𝐟 𝐜 𝐬).lo l a) = readers a) :
    LiftedLetters.UnitLRays (routeLifted (typedRouteAt X R cpn words table alg) 𝐟 𝐜 𝐬) laws (routeMat C₀ 𝐟 𝐜) A readers hreaders :=
  routeTwisted_unitLRays (typedRouteAt X R cpn words table alg) 𝐬 laws C₀
    (tablePerm_dual D DL DR C X.fixed X.finite) hf₀ hf (RingHom.id _) (fun _ => rfl) H'.lift H'.retype
    (Â := 𝐀̂) (fun t => copyReorder_range (routeCodes X) (routeSort X)
      (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)) (routeResolution X) t)
    (typedRouteAt_twRays_finite X R cpn words table alg hf Cp finite hcoupon) hA hTw readers hreaders

end Typed

section Plus

set_option backward.isDefEq.respectTransparency false

variable (ex : List PlusKey)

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

/-- **The values at the unit of the expansion lie on finitely many rays** (Lemmas 14.23, 14.24 and 14.37 at `D⁺`):
when the coupons of the typed datum of the expansion are zero or bank members, at a finite raw type of the cyclic
presentation, the values at the unit of the typed datum of the expansion, at the coupon matrices of its untyped datum
and its twists, lie on finitely many rays at every pair of words and every right lift. -/
theorem plusUnitLRays (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) :
    LiftedLetters.UnitLRays (𝐓𝐋𝐔) (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) :=
  typedRouteAt_twistedUnitLRays X R 𝐧𝐓 (plusTypedWords X R ex) (plusTypedTable X R ex)
    (plusCore X R ex).table_algebraic (plusCore X R ex) (plusTypedCouponsOf X R ex)
    (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex) Cp finite hcoupon (plusTD_laws X R ex)
    (A := plusTwist X R ex)
    (embMat_typedTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
      (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
      (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R) 𝐧𝐓 (plusTypedWords X R ex)
      (plusTypedTable X R ex) (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun t i j => rangeSection_spec _ (routeTwistMem X t i j)))
    (plusTwist_laws X R ex) (𝐫𝐝) (𝐡𝐫)

end Plus

end SymPlGH.Paper.Section14Record
