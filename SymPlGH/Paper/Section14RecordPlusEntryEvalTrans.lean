module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalCross

/-!
# The transports of the expansion `D⁺` are natural at the typed datum (Section 14.10)

The transports of `D⁺` are the transports of the route inside the datum of `D⁺` (`plusTrCoupon`): the transport of a bank
current `m` through an old letter `x` reads the letter transport of the table. At the typed datum of `D⁺`, at every
right lift, it has the gate data of the transport at every code (`plusTD_transportGateData`), so it is natural for every
code (`plusTD_codeNatural_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite

/-- **The words of a typed transport of `D⁺`**: at the right lift `ρ` the bank current `m` passes the old letter `x`
from `[x, m]`, the letter at `(s x)⁻¹ ρ` and the current at `s x (s x)⁻¹ ρ`, to `[m', x]`, both at `(s x)⁻¹ ρ`. -/
theorem plusTD_transport_words (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ)
    (hm : m ∈ (routeLetters X).bankLetterList) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num
      (.inl (plusOldIdxD X R ex ((routeCouponsAt X R).transIdx x m), ρ))) =
      ([typedLetter 𝐬 x ((𝐬 x)⁻¹ * ρ), typedLetter 𝐬 (m, false) (𝐬 x * ((𝐬 x)⁻¹ * ρ))],
        [typedLetter 𝐬 (routeTr (routeKeyData X R) x m, false) ((𝐬 x)⁻¹ * ρ), typedLetter 𝐬 x ((𝐬 x)⁻¹ * ρ)]) := by
  have hxn : x.1 ∈ 𝐍 := routeNames_old X R _ hx
  have hmn : m ∈ 𝐍 := routeNames_old X R _ (routeBankLetter_old X R hm)
  have hN := routeCur_closed X R m hm x
  have hNn : routeTr (routeKeyData X R) x m ∈ 𝐍 := routeNames_old X R _ (routeBankLetter_old X R hN)
  have hcx : canonLetter 𝐍 x = x := canonLetter_of_mem X R hxn
  have hcm : canonName 𝐍 m = m := canonName_of_mem hmn
  have hcm' : canonLetter 𝐍 (m, false) = (m, false) := canonLetter_of_mem X R (y := (m, false)) hmn
  have hcN : canonLetter 𝐍 (routeTr (routeKeyData X R) x m, false) = (routeTr (routeKeyData X R) x m, false) :=
    canonLetter_of_mem X R (y := (_, false)) hNn
  have hsm : 𝐬 (m, false) = 1 := (routeLetters X).tablePerm_bankLetter X.fixed X.finite hm
  have hsN : 𝐬 (routeTr (routeKeyData X R) x m, false) = 1 := (routeLetters X).tablePerm_bankLetter X.fixed X.finite hN
  have htr : (routeKeyData X R).tr x m = routeTr (routeKeyData X R) x m := by
    unfold routeTr
    rw [hcx, hcm]
  rw [((plusTypedCouponsOf X R ex).num_spec _).1]
  simp only [typedCouponWords, plusTrCoupon_words, RouteKeyData.words, hcx, hcm, htr, List.map_cons, List.map_nil, hcm',
    hcN, LiftedCodes.walk, typedWord, hsm, hsN, one_mul, mul_one]

/-- **The typed transports of `D⁺` have their gate data at every code**. -/
theorem plusTD_transportGateData (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ)
    (hm : m ∈ (routeLetters X).bankLetterList) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (t : VariantCode D DL DR C) :
    (plusTD X R ex).TransportGateData t (typedLetter 𝐬 x ((𝐬 x)⁻¹ * ρ))
      (typedLetter 𝐬 (m, false) (𝐬 x * ((𝐬 x)⁻¹ * ρ)))
      (typedLetter 𝐬 (routeTr (routeKeyData X R) x m, false) ((𝐬 x)⁻¹ * ρ))
      ((plusTD X R ex).couponTable ((plusTypedCouponsOf X R ex).num
        (.inl (plusOldIdxD X R ex ((routeCouponsAt X R).transIdx x m), ρ)))) := by
  have hmo := routeBankLetter_old X R hm
  have hto := routeBankLetter_old X R ((routeLetters X).letterTr_mem_bankLetterList x hm)
  have htr : routeTr (routeKeyData X R) x m = (routeLetters X).letterTr x m := by
    have h := (routeTrW X R [x] (fun a ha => by rw [List.mem_singleton.mp ha]; exact hx) m hm).1
    simpa only [trW] using h
  rw [htr]
  exact (routeLetters X).typedDatum_transportGateData X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left
    X.right X.conjK X.keep X.finite (fun n => 𝐬 (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍))
    (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍 c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍 c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬 (fun _ => rfl)
    (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite) (routeLabelledName_identified X R) x
    (routeNames_old X R _ hx) hx (routeTable_dim_old X R hx) m hm (routeNames_old X R _ hmo)
    (routeTable_dim_old X R hmo) (routeNames_old X R _ hto) (routeTable_dim_old X R hto)
    ((𝐬 x)⁻¹ * ρ) _
    (fun n' b'' b a _ _ _ ha => by
      rw [((plusTypedCouponsOf X R ex).num_spec _).2]
      show (routeLetters X).K.complexEmbedding ((plusCore X R ex).couponTable
        (plusOldIdxD X R ex ((routeCouponsAt X R).transIdx x m)) [n', b''] [b, a]) = _
      have h0 := EvenDatumCore'.oldIdx_table (routeDatumAt X R) (plusKeysAt X R ex)
        (plusWords (routeTable X R) (routeKeyData X R)) (plusTable (routeTable X R) (routeKeyData X R))
        ((routeCouponsAt X R).transIdx x m)
      exact (congrArg (fun F => (routeLetters X).K.complexEmbedding (F [n', b''] [b, a])) h0).trans
        (congrArg (routeLetters X).K.complexEmbedding (routeTransport_table X R x hx m hm n' b'' b a ha))) t

/-- **The typed transports of `D⁺` are natural for every code**: the transport of a bank
current through an old letter at every right lift. -/
theorem plusTD_codeNatural_transport (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ)
    (hm : m ∈ (routeLetters X).bankLetterList) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num
      (.inl (plusOldIdxD X R ex ((routeCouponsAt X R).transIdx x m), ρ))) :=
  EvenDatumCore.codeNatural_transport _ (plusTD_transport_words X R ex x hx m hm ρ)
    (plusTD_transportGateData X R ex x hx m hm ρ)

end SymPlGH.Paper.Section14Record
