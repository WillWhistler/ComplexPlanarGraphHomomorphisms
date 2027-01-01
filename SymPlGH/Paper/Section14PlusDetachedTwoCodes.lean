module

public import SymPlGH.Paper.Section14PlusDiscKeyedCodes
public import SymPlGH.Paper.Section14PlusRotOneCodes
public import SymPlGH.Paper.Section14PlusDiscKindKeys
public import SymPlGH.Paper.Section14PlusRootLabFacts
public import SymPlGH.Paper.Section14RecordPlusEntryIslandEqForced
public import SymPlGH.Paper.Section14DiscRoot
public import SymPlGH.Paper.Section14PlusPartialSim
public import SymPlGH.Paper.Section14PlusNaturalNames

/-!
# The label of the equality tensor of two legs on `Inv` (Section 14.10, Lemma 14.47)

At a tuple of `Inv` of the closed text of the expansion, the label of every variable is the code of a permitted list of
its occurrence (`plusLab_permitted`). The equality tensor of two legs of the colour wire of a side is natural at every
lift (`kitEqTwo_liftNatural`), so its coupon has the zero term at every label but `1`
(`kit_liftTerm_eq_zero_of_liftNatural`): its only permitted list is `1`. Hence every local tensor of that coupon in
`D⁺` carries the code of `1` (`detTwo_codes_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The compressed expansion of the datum. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The code of the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))

set_option maxHeartbeats 4000000 in
/-- **Every local tensor of the equality tensor of two legs carries the code of `1` on `Inv`**: at a tuple `zT` of
`Inv` of the closed text of the expansion, the code of `zT` at a variable of `D⁺` that is a local tensor of the coupon
of the equality tensor of two legs of a side decodes to `1`. -/
theorem detTwo_codes_inv {r : Record} (t : PlusClosedText X Cp r) (words : List GroupWordNode)
    (zT : plusTextTupleOf t.hE) (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT) :
    ∀ (v : ℕ) (k : Fin (plusRD X (routeTyping X) (concExtra X)).signature.coupons) (s : Bool),
      (plusVarLeaves (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r))[v]? = some (.occ k) →
      (concreteCat X).eqTwo s = some k →
      ∃ c, (List.ofFn (plusCodes (𝐰) t.hE zT))[v]? = some c ∧ Expr.decodePerm (𝐜𝐨𝐝𝐞) c = some 1 := by
  intro v k s hleaf hk
  obtain ⟨hm, hc⟩ := coordCoupon_of_leaf (𝐗) (𝐰) _ t.hE v k hleaf
  set j : Fin t.ps.length := ⟨v, hm⟩ with hj
  have hperm : (𝐓𝐋𝐔).liftKindAt 1 t.E (CExpr.selectOf (𝐗) (𝐰) t.hE j) = .perm := by
    have h1 := getElem?_liftVarKinds_selectOf (𝐓𝐋𝐔) (𝐗) (𝐰) t.hE 1 j
    have h2 : (CExpr.liftVarKinds (𝐓𝐋𝐔) (𝐗) (𝐰) (runText X Cp r) 1)[(j : ℕ)]? = some .perm := by
      rw [liftVarKinds_getElem?_eq_perm_iff, varKinds_eq_map_plusVarLeaves, List.getElem?_map]
      rw [show (plusVarLeaves (runText X Cp r))[(j : ℕ)]? = some (.occ k) from hleaf]
      rfl
    rw [h1] at h2
    exact Option.some.inj h2
  set f := Fintype.equivFin ((𝐓𝐋𝐔).OccVar t.E (CExpr.selectOf (𝐗) (𝐰) t.hE)) ⟨j, hperm⟩ with hfdef
  have hf : (𝐓𝐋𝐔).occIdx t.E (CExpr.selectOf (𝐗) (𝐰) t.hE) f = j := by
    unfold LiftedLetters.occIdx
    rw [hfdef, Equiv.symm_apply_apply]
  have hmem := mem_couponLifts_occIdx (𝐓𝐋𝐔) (𝐗) (𝐰) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) (𝐰))
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (𝐗) (𝐰) g hg) t.hE f
  rw [hf, CExpr.selectOf_apply] at hmem
  have hmem2 := mem_couponLifts_of_coordCoupon (𝐓𝐋𝐔).σ 1 t.E _ k hc
  have hu := Expr.couponLifts_unique (𝐓𝐋𝐔).σ 1 t.E _ hmem _ hmem2 (by simp [hj, List.get_eq_getElem])
  simp only [Prod.mk.injEq] at hu
  have hkf : occCoupon (𝐓𝐋𝐔) (𝐗) (𝐰) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) t.hE f = k := hu.2.1
  obtain ⟨cz, hcz⟩ := plusLab_isSome (𝐰) t.hE words hz
  obtain ⟨g, hg, hcg⟩ := plusLab_permitted (𝐰) t.hE words hz hcz f
  have hg1 : g = 1 := by
    by_contra hne
    unfold occPermitted LiftedLetters.permitted at hg
    rw [hkf] at hg
    obtain ⟨c0, -, hnz⟩ := hg
    apply hnz
    unfold twX twTerm
    have h0 := kit_liftTerm_eq_zero_of_liftNatural X (routeBlocks X) (routeBanks X)
      (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
      ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a) (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a))
      (kitEqTwo_liftNatural X (routeBlocks X) (routeBanks X) s hk)
      ((𝐓𝐋𝐔).nodeClassAt (plusML X (routeTyping X) (concExtra X)) t.E
        (CExpr.selectOf (𝐗) (𝐰) t.hE ((𝐓𝐋𝐔).occIdx t.E (CExpr.selectOf (𝐗) (𝐰) t.hE) f) : ℕ)).lift g hne
    erw [h0]
    convert Matrix.zero_mul _
    ext p q
    simp only [atUnit, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ rfl
  rw [hf, hg1] at hcg
  refine ⟨𝐜𝐨𝐝𝐞 1, ?_, Expr.decodePerm_code _ _⟩
  rw [plusCodes_of_lab hcz, List.getElem?_ofFn]
  simp only [hm, dite_true]
  exact congrArg some hcg

end SymPlGH.Paper.Section14Record
