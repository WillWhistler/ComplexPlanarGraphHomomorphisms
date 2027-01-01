module

public import SymPlGH.Even.Direct.Typed.TypedWordKeeps
public import SymPlGH.Even.Direct.Route.RouteTransportCode

/-!
# The typed word nodes of the route keep the selected parts off the summed letters

Lemma 14.34 (the reader squares; the bounded ends of a transport), Lemmas 14.36 and 14.37 and Section 12;
Lemma 14.24.

At the datum of the typed names of the route:

* the passages of the dual rails have gate data at every letter and every code (`routeTD_rotSwapGateData`): through
  an old letter by its gate squares, through a letter numbering no key with zero strand blocks;
* the typed passages of the dual rails keep the selected parts off the summed letters (`routeTD_typedSelRot`), from
  the code form of the reader squares at the rails (`routeTD_rail_letterCode`), and so do all the carrying coupons
  (`routeTD_typedCouponSelS`);
* through every letter a current of a bank is transported into a current of the same bank, read by the same code, so
  the transported currents of the states have the readers of the currents (`routeTD_currentCounts`);
* the typed transport reads at the bank currents and the typed entries of the table of the route keep the selected
  parts off the summed letters (`routeTD_keepsSelS_typedImage_trRead`, `routeTD_keepsSelS_typedImage_routeCoreTable`),
  the transports keeping them away from their new current (`routeTD_transport_skip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-! ## The rail letters of the route -/

/-- The rail letters of the route are letters of its names (Lemma 14.34). -/
theorem routeRailNames (a : Letter) (ha : a ∈ (routeKeyData X R).railLetters) : a.1 ∈ (routeKeyData X R).names := by
  rcases (mem_routeRailLetters X R).mp ha with h | h
  · rw [h]
    exact (routeStrand_names X R false).1
  · rw [h]
    exact (routeStrand_names X R true).1

/-- The dual orientation of a rail letter of the route is a rail letter (Lemma 14.34). -/
theorem routeRailDual (a : Letter) (ha : a ∈ (routeKeyData X R).railLetters) :
    (a.1, !a.2) ∈ (routeKeyData X R).railLetters :=
  (mem_routeRailLetters X R).mpr ((mem_routeRailLetters X R (a := a)).mp ha)

/-- The letters of the strands are rail letters in both orientations (Lemma 14.34). -/
theorem routeStrand_rail (sh o : Bool) : ((routeTable X R).L.strand sh, o) ∈ (routeKeyData X R).railLetters :=
  (mem_routeRailLetters X R).mpr (by cases sh <;> simp [PhysicalLabels.strand])

/-! ## The gate data of the passages of the dual rails -/

/-- **The passage of the dual rail through an old letter has gate data at every code**
(Lemma 14.24): `EvenTableLetters.routeRail_swapGateData` at the canonical letter. -/
theorem routeTD_swapGateData_old (sh : Bool) (z : Letter)
    (hz : (canonLetter (routeKeyData X R).names z).1 ∈ (routeLetters X).oldLetters)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (t : VariantCode D DL DR C) :
    (routeTD X R).SwapGateData t
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ)
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))
      ((routeDatumAt X R).couponTable (routeRotIdx X R sh z)) := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R sh
  have hzn : (canonLetter (routeKeyData X R).names z).1 ∈ (routeKeyData X R).names :=
    canonName_mem (routeNames_pos X R) z.1
  have h := (routeLetters X).routeRail_swapGateData X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right
    X.conjK X.keep X.finite (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite) (fun _ => rfl)
    (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite) (routeLabelledName_identified X R) sh
    ((routeTable X R).L.strand sh) hAn (fun w => by rw [tablePerm_of_not_old X hAold false]; rfl)
    (routeLabelledName_railIdentified X R _ hAn sh (Or.inl rfl)) ((routeTable X R).dim_strand sh) (routeDatumAt X R)
    (routeRotIdx X R sh) (routeTable X R) (fun b => congrFun fit.pass b) (canonLetter (routeKeyData X R).names z)
    hzn hz (routeTable_dim_old X R hz) (fun o i => routeRotTable X R sh _ hzn o i) ρ t
  have hcz : routeRotIdx X R sh (canonLetter (routeKeyData X R).names z) = routeRotIdx X R sh z := by
    unfold routeRotIdx
    congr 2
    exact canonLetter_idem (routeNames_pos X R) z
  have hl : railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names
      (canonLetter (routeKeyData X R).names z) ρ =
      railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ := by
    simp only [railLineLift, canonLetter_idem (routeNames_pos X R)]
  rw [canonLetter_idem (routeNames_pos X R), hl, hcz] at h
  exact h

/-- **The passage of the dual rail through a letter numbering no key has gate data at every code**
(Section 14 and Lemma 14.24): with zero strand blocks, its table being zero (`routeRot_zero`), and
the passage blocks of the letter. -/
theorem routeTD_swapGateData_not_old (sh : Bool) (z : Letter)
    (hz : (canonLetter (routeKeyData X R).names z).1 ∉ (routeLetters X).oldLetters)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (t : VariantCode D DL DR C) :
    (routeTD X R).SwapGateData t
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ)
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))
      ((routeDatumAt X R).couponTable (routeRotIdx X R sh z)) := by
  have hzn : (canonLetter (routeKeyData X R).names z).1 ∈ (routeKeyData X R).names :=
    canonName_mem (routeNames_pos X R) z.1
  have hcz : routeRotIdx X R sh (canonLetter (routeKeyData X R).names z) = routeRotIdx X R sh z := by
    unfold routeRotIdx
    congr 2
    exact canonLetter_idem (routeNames_pos X R) z
  have hG : ∀ o i, (routeDatumAt X R).couponTable (routeRotIdx X R sh z) o i = 0 := fun o i => by
    rw [← hcz]
    exact routeRot_zero X R sh _ hzn hz o i
  refine ⟨(routeLetters X).Ts.size (LocalCode.forget t), q, (routeLetters X).Ts.eZ (LocalCode.forget t),
    fun _ => (routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      (canonLetter (routeKeyData X R).names z)
      (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))), z,
    fun _ _ _ _ _ => 0,
    fun _ l c i j => if h : l < (routeLetters X).Ts.size (LocalCode.forget t) ∧
        c < (routeLetters X).Ts.size (LocalCode.forget t) ∧
        i < (routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
          (canonLetter (routeKeyData X R).names z)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))) ∧
        j < (routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
          (canonLetter (routeKeyData X R).names z)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))) then
      passageBlock (((routeTD X R).letterCarrier ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
          (canonLetter (routeKeyData X R).names z)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))).pass t)
        (((routeLetters X).Ts.eZ (LocalCode.forget t)).symm ⟨l, h.1⟩)
        (((routeLetters X).Ts.eZ (LocalCode.forget t)).symm ⟨c, h.2.1⟩) ⟨i, h.2.2.1⟩ ⟨j, h.2.2.2⟩
    else 0,
    (routeLetters X).localPassage sh (LocalCode.relabel
      (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ) t),
    (routeLetters X).localPassage sh (LocalCode.relabel ρ t), rfl, routeTD_dim_rail X R sh ρ,
    routeTD_dim_rail X R sh _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y x k l i j _ _
    simp
  · have u := (routeLetters X).localPassage_unitary sh (LocalCode.relabel
      (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ) t)
    rw [LocalCode.forget_relabel] at u
    exact u
  · have u := (routeLetters X).localPassage_unitary sh (LocalCode.relabel ρ t)
    rw [LocalCode.forget_relabel] at u
    exact u
  · intro l c i j
    simp only [Fin.is_lt, and_self, dite_true, Fin.eta]
    exact congrArg (fun F => F i j) (congrArg₂ (passageBlock (((routeTD X R).letterCarrier ((routeTD X R).lo
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))).pass t))
      (Equiv.symm_apply_apply ((routeLetters X).Ts.eZ (LocalCode.forget t)) l).symm
      (Equiv.symm_apply_apply ((routeLetters X).Ts.eZ (LocalCode.forget t)) c).symm)
  · intro t' l f y
    exact routeTD_railCarrier_block X R sh _ t t' l f y
  · intro l' t' f y
    exact routeTD_railCarrier_block X R sh ρ t l' t' f y
  · intro m a' a i
    rw [hG, map_zero]

/-- **The passages of the dual rails of the route have gate data at every letter and every code** (Lemma 14.24): the
hypothesis `data` of `typedSelRot` at the route. -/
theorem routeTD_rotSwapGateData (sh : Bool) (z : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (t : VariantCode D DL DR C) :
    (routeTD X R).SwapGateData t
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ)
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))
      ((routeDatumAt X R).couponTable (routeRotIdx X R sh z)) := by
  by_cases hz : (canonLetter (routeKeyData X R).names z).1 ∈ (routeLetters X).oldLetters
  · exact routeTD_swapGateData_old X R sh z hz ρ t
  · exact routeTD_swapGateData_not_old X R sh z hz ρ t

/-! ## The typed passages of the dual rails -/

/-- **The typed passages of the dual rails of the route keep the selected parts off the summed
letters** (Lemmas 14.24, 14.34, 14.36 and 14.37): the clause `selRot` of `typedCouponSelS` at the
datum of the typed names, from the code
form of the reader squares at the rails (`routeTD_rail_letterCode`) and the gate data of the passages
(`routeTD_rotSwapGateData`). -/
theorem routeTD_typedSelRot {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
    (hpos : ∀ a, 0 < ((routeTD X R).datum f conj).readerCount a) (laws : ((routeTD X R).datum f conj).Laws)
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hc : ∀ x, (routeLetters X).K.complexEmbedding (conj x) = starRingEnd ℂ ((routeLetters X).K.complexEmbedding x))
 :
    ∀ (k₀ : Fin (routeDatumAt X R).coupons) (sh : Bool) (z : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)),
      (routeCouponsAt X R).idxKey k₀ = CouponKey.rot sh z →
        CouponSelSAt laws (typedSm (routeKeyData X R) (ClassVariant D DL DR C))
          (typedCouponOut (routeTD X R) f conj hpos)
          ((routeTD X R).tableCoupon f conj ((routeTypedCouponsOf X R).num (.inl (k₀, ρ)))) :=
  typedSelRot (routeTD X R) f conj (routeCouponsAt X R) (routeTypedCouponsOf X R) hpos laws hfT hc
    (fun a => ((routeDatumAt X R).datum f conj).readerCount a)
    (routeTD_readerCount_lifted X R f conj (tablePerm D DL DR C X.fixed X.finite)) (routeRotIdx X R)
    (route_rot_in X R) (route_rot_out X R) (fun _ _ => (routeCouponsAt X R).idxKey_idx _ _)
    (fun sh => (routeStrand_names X R sh).1) (fun sh => tablePerm_of_not_old X (routeStrand_names X R sh).2 true)
    (fun sh => routeStrand_rail X R sh true) (routeTD_rotSwapGateData X R) (routeTD_rail_letterCode X R)

/-- **The carrying coupons of the typed datum of the route keep the selected parts off the summed letters**
(Lemmas 14.34, 14.36 and 14.37): the typed passages of the dual rails by `routeTD_typedSelRot`, and the
typed COPY coupons and the genuine cups and caps of the rail letters as in `typedCouponSelS`. -/
theorem routeTD_typedCouponSelS {f : ℂ → (routeLetters X).K.K}
    {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
    (hpos : ∀ a, 0 < ((routeTD X R).datum f conj).readerCount a) (laws : ((routeTD X R).datum f conj).Laws)
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hc : ∀ x, (routeLetters X).K.complexEmbedding (conj x) = starRingEnd ℂ ((routeLetters X).K.complexEmbedding x))
 :
    CouponSelS laws (typedSm (routeKeyData X R) (ClassVariant D DL DR C)) (typedCouponOut (routeTD X R) f conj hpos)
      (typedCarries (routeTD X R) f conj (routeCouponsAt X R) (routeTypedCouponsOf X R)) :=
  typedCouponSelS (routeTD X R) f conj (routeCouponsAt X R) (routeTypedCouponsOf X R) hpos laws (routeRailNames X R)
    (routeRailDual X R) (routeTD_typedSelRot X R hpos laws hfT hc)

/-! ## The currents of the states -/

/-- The current of a bank, as a letter of the names, has permutation one. -/
theorem routeBank_canonPerm (m : ℕ) (hm : m ∈ (routeLetters X).bankLetterList) :
    tablePerm D DL DR C X.fixed X.finite (canonLetter (routeKeyData X R).names (m, false)) = 1 := by
  rw [show canonLetter (routeKeyData X R).names (m, false) = (m, false) from
    Prod.ext (canonName_of_mem (routeNames_old X R _ (routeBankLetter_old X R hm))) rfl]
  exact (routeLetters X).tablePerm_bankLetter X.fixed X.finite hm

/-- **A current of a bank is transported into a current of the same bank, read by the same code** (Section 14), through
every letter. -/
theorem routeNameSort_routeTr (x : Letter) {m : ℕ} (hm : m ∈ (routeLetters X).bankLetterList) :
    routeNameSort X (routeTr (routeKeyData X R) x m) = routeNameSort X m := by
  obtain ⟨sh, A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hm
  have hms : m ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) sh :=
    ⟨A, hA⟩
  have htm : routeTr (routeKeyData X R) x m ∈
      EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) sh := by
    unfold routeTr
    rw [canonName_of_mem (routeNames_old X R _ (routeBankLetter_old X R hm))]
    exact (routeLetters X).letterTr_mem sh _ _ hms
  rw [routeNameSort_bank X sh htm, routeNameSort_bank X sh hms]

/-- **The transported currents of the states have the readers of the currents** (Lemmas 14.34 and 14.32): at the bank
currents of the route, the clause `CurrentCounts` of the transport folds. -/
theorem routeTD_currentCounts (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)
    {m₀ : ℕ} (hm₀ : m₀ ∈ (routeLetters X).bankLetterList) :
    CurrentCounts (R := (routeTD X R).datum f conj)
      (stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀)
      (stateTr (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀) := by
  intro x N
  have hmb : stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N ∈ (routeLetters X).bankLetterList :=
    cur_stateCur (cur := (· ∈ (routeLetters X).bankLetterList)) hm₀ N
  have hNb := routeCur_closed X R _ hmb x
  have hc₁ : canonLetter (routeKeyData X R).names
      (routeTr (routeKeyData X R) x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N), false) =
      (routeTr (routeKeyData X R) x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N), false) :=
    Prod.ext (canonName_of_mem (routeNames_old X R _ (routeBankLetter_old X R hNb))) rfl
  have hc₂ : canonLetter (routeKeyData X R).names (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N, false) =
      (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N, false) :=
    Prod.ext (canonName_of_mem (routeNames_old X R _ (routeBankLetter_old X R hmb))) rfl
  unfold stateCl stateTr
  rw [stateCur_typedName (cur := (· ∈ (routeLetters X).bankLetterList)) hNb, stateLift_typedName, hc₁, hc₂]
  exact routeTD_readerCount_congr X R f conj (routeNames_old X R _ (routeBankLetter_old X R hNb))
    (routeNames_old X R _ (routeBankLetter_old X R hmb)) (routeNameSort_routeTr X R x hmb) _ _

/-! ## The typed transport reads and the typed entries of the table -/

/-- **The typed entries of the table of the route keep the selected parts off the summed letters**
(Lemmas 14.24, 14.34 and 14.37): `keepsSelS_typedImage_routeCoreTable` at the datum of the typed names, with the
carrying coupons by `routeTD_typedCouponSelS`, the currents the bank currents, and the transports keeping the
selected parts away from their new current (`routeTD_transport_skip`). -/
theorem routeTD_keepsSelS_typedImage_routeCoreTable {f : ℂ → (routeLetters X).K.K}
    {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hc : ∀ x, (routeLetters X).K.complexEmbedding (conj x) = starRingEnd ℂ ((routeLetters X).K.complexEmbedding x))
    (laws : ((routeTD X R).datum f conj).Laws)
    {I : (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).CouponImage
      (routeMat (routeDatumAt X R) f conj)}
    (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) (routeTypedCouponsOf X R))
    (hpos : ∀ a, 0 < ((routeTD X R).datum f conj).readerCount a)
    (hk : CouponFlowS (typedSm (routeKeyData X R) (ClassVariant D DL DR C)) (typedCouponOut (routeTD X R) f conj hpos))
    (line : Fin ((routeDatumAt X R).datum f conj).letters → Bool) (ℓ₀ : Fin ((routeDatumAt X R).datum f conj).letters)
    (lab : IslandShape → ℕ) {m₀ : ℕ} (hm₀ : m₀ ∈ (routeLetters X).bankLetterList)
    (chartAt : ℕ → (u v : Word) →
      Option (OExpr ((routeDatumAt X R).datum f conj).signature (u.map (routeDatumAt X R).lo)
        (v.map (routeDatumAt X R).lo)))
    (hchart : ∀ l u v, chartAt l u v = none)
    (stripAt : Bool → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr ((routeDatumAt X R).datum f conj).signature
        (u.map (routeDatumAt X R).lo) (v.map (routeDatumAt X R).lo)))
    (hstrip : ∀ sh u v, stripAt sh u v = none) (rail : Letter → Bool) (transportLabel : ℕ)
    (coreOf : ℕ → Option CoreKind)
    (htrans : ∀ (u v : Word)
      (e : OExpr ((routeDatumAt X R).datum f conj).signature (u.map (routeDatumAt X R).lo)
        (v.map (routeDatumAt X R).lo)),
      (routeCouponsAt X R).routeTable f conj (routeNames_nodup X R) rail transportLabel stripAt transportLabel u v =
        some e →
      ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW (routeTr (routeKeyData X R)) Y N, false) :: Y ∧
        N ∈ (routeLetters X).bankLetterList ∧ HEq e ((routeCouponsAt X R).trRead f conj Y N))
    (l : ℕ) (us vs : Word)
    (e₀ : OExpr ((routeDatumAt X R).datum f conj).signature (us.map (routeDatumAt X R).lo)
      (vs.map (routeDatumAt X R).lo))
    (he : (routeCouponsAt X R).routeCoreTable f conj (routeNames_nodup X R) chartAt
      (slAtOf (routeDatumAt X R) f conj (routeNames_nodup X R) (routeTable X R) (routeRotIdx X R) (route_rot_in X R)
        (route_rot_out X R) line ℓ₀)
      (dlAtOf (routeDatumAt X R) f conj (routeTable X R) (routeRotIdx X R) (route_rot_in X R) (route_rot_out X R))
      ((routeCouponsAt X R).clAtOf f conj lab) rail transportLabel stripAt coreOf l us vs = some e₀)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).σ e₀) :
    KeepsSelS laws (typedSm (routeKeyData X R) (ClassVariant D DL DR C)) (typedCouponOut (routeTD X R) f conj hpos)
      (LiftedLetters.typedImage I ρ e₀ h) :=
  keepsSelS_typedImage_routeCoreTable (routeTD X R) f conj (routeCouponsAt X R) (routeTypedCouponsOf X R) hI hpos
    (routeTD_typedCouponSelS X R hpos laws hfT hc) hk (routeNames_nodup X R) (route_rot_in X R) (route_rot_out X R)
    (fun _ _ => (routeCouponsAt X R).idxKey_idx _ _) line ℓ₀ lab (fun sh => (routeStrand_names X R sh).1)
    (routeStrand_rail X R) (cur := (· ∈ (routeLetters X).bankLetterList)) (routeBank_canonPerm X R)
    (fun x m hm => routeCur_closed X R m hm x) hm₀ (routeTD_currentCounts X R f conj hm₀)
    (routeTD_transport_skip X R hfT hc laws) chartAt hchart stripAt hstrip rail transportLabel coreOf htrans l us vs
    e₀ he ρ h

end Route

end SymPlGH.Record.Direct
