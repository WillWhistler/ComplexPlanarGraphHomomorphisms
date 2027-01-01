module

public import SymPlGH.Paper.Section14PlusWrapStageTabC
public import SymPlGH.Paper.Section14PlusWrapCrossCupLift
public import SymPlGH.Paper.Section14PlusWrapCrossConsChoose
public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusDirCanon
public import SymPlGH.Paper.Section14PlusKeyPortBound
public import SymPlGH.Paper.Section14PlusTablePairCode

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
variable (words : List GroupWordNode)

/-- The discs of the keys. -/
local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
/-- The (plusRunStations' X H.concrete (plusSeamCands X)) of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

open SymPlGH.Evaluation.Odd.Record

/-- The coordinates of the readers of the duals of the letters of a band in the read cup of the cup `(Q, b)` at `p'`. -/
local notation "𝐂𝐨" => fun m => offAt tT.E p' + (3 * (2 * (portWordAt (runWs X Cp r) (Q, b)).length - 1 -
  ((Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).off + m)) + 2 +
  (1 + Expr.arity (wordCup (plusLo X (routeTyping X) (concExtra X)) (letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
    (plusLo X (routeTyping X) (concExtra X))
    ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K))) (portWordAt (runWs X Cp r) (Q, b)))))

/-- Front variables carrying the readers of the duals in the read cup at the right letters. -/
local notation "𝐟𝐯" => List.replicate ((portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (Yn, (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev)).length +
    (d.front (plusKinds (concreteCat X) r.program)).length) 0 ++
  (List.range (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (Yn, (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev)).length).map fun k =>
    (𝐂𝐨) ((portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (Yn, (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev)).length - 1 - k)

attribute [local irreducible] routeKeyData plusCore plusTD

set_option maxHeartbeats 16000000 in
/-- The effect of a crossing at the right-hand readers of its key.
The selected word comes with the front variables that witness the readers. -/
theorem plusWrap_crossBandTabSelC (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    {U : Type} [Fintype U] [DecidableEq U] (upd : U → PlusWrapRawR X → U)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (hep : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {p Yw : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Yw chi d)
    (hsh : PlusCrossChiShape (concreteCat X) r.program p chi Yw)
    (hne : Yw ≠ []) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o)) :
    ∀ z, plusFoldDom X H.concrete words x z →
      ∃ tR : TSel (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a),
        tR.letters = Yw.map (fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y)) ∧
        (plusWrapBandTabP X H.concrete Cp₀ finite hcoupon ep e₀ upd).run ((x, t), List.ofFn z) =
          WrapEffect.ofList (plusWrapOuter X) (plusWrapReadB X) upd (plusWrapSel X Yw tR) ∧
        plusTextNamedOf X (fun r tT zT => ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r Yw d Yn o fv ∧
          tR = frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
            (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
              (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
          (plusFoldText X H.concrete x) z := by
  obtain ⟨hw, hYn, ho, -⟩ := plusWrap_keyWord X H h ht hk hne hkey
  have hold := plusWrapEntry_node_old X H h ht hkey
  have hside := plusWrap_keySide X H h ht hk hne hkey
  obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X H.concrete h
  set tT : PlusClosedText X Cp r := ⟨E, ps, hE⟩ with htT
  have hT : plusFoldText X H.concrete x = some ⟨r, tT⟩ := plusFoldText_eq X H.concrete h hE
  obtain ⟨p', Q, b, ρc, Wc, O, lab, hp', hleaf, hD, hρ⟩ := plusWrapCrossCupLift X H h ht hk hsh hne hkey hT
  have hgD : (ep.run x).getD t e₀ = plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) := plusWrapEntry_getD X H ep e₀ hep ht
  have hkD : (plusWrapKeyDP X).run ((t, (ep.run x).getD t e₀), x) = (Yn, o) := by
    rw [hgD]
    simp only [plusWrapKeyDP, Program.comp_run, optionGetD_run, plusWrapKeyP_run]
    rw [show (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o) from hkey]
    rfl
  have hsd : (plusWrapSideOP X H.concrete).run ((t, (ep.run x).getD t e₀), x) =
      (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev := by
    rw [hgD]
    exact hside
  have hlift : ((ep.run x).getD t e₀).2.1 =
      leftLift (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ
        (((portWordAt (runWs X Cp r) (Q, b) ++ WordNode.dualWord (portWordAt (runWs X Cp r) (Q, b))).map
          (plusLo X (routeTyping X) (concExtra X))).drop
          (2 * (portWordAt (runWs X Cp r) (Q, b)).length -
            (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).off)) ρc := by
    rw [hgD]
    exact hρ
  rw [nNodes_rd] at hYn
  have hY : ((plusWrapKeyDP X).run ((t, (ep.run x).getD t e₀), x)).1 <
      (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).nNodes := by
    rw [hkD, nNodes_rd]; exact hYn
  have ho' : (((plusWrapKeyDP X).run ((t, (ep.run x).getD t e₀), x)).2.1,
      ((plusWrapKeyDP X).run ((t, (ep.run x).getD t e₀), x)).2.2) ∈
      (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).path
        ((plusWrapKeyDP X).run ((t, (ep.run x).getD t e₀), x)).1 := by
    rw [hkD]; exact ho
  have hold' : ∀ l ∈ (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r).word
      ((plusWrapKeyDP X).run ((t, (ep.run x).getD t e₀), x)).1, l.1 ∈ (concreteCat X).oldNames := by
    rw [hkD]; exact hold
  dsimp only [plusFoldArity, plusFoldDom]
  generalize hgo : plusFoldText X H.concrete x = ot
  rw [hT] at hgo
  subst hgo
  intro z hz
  have hpos := plusPosAt_of_inv X tT words hz
  subst hw
  rcases Bool.eq_false_or_eq_true (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev with hrev | hrev
  · rw [hrev] at hsd
    refine ⟨frontOfNums ((portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Yn, (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev)).map
        fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
      (fun m => plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) z ((𝐂𝐨) m)), frontOfNums_letters _ _, ?_,
      (𝐟𝐯), ?_, ?_⟩
    · refine plusWrapBandTabP_run_true X H.concrete Cp₀ finite hcoupon ep e₀ upd h tT words hpos hz t hY ho' hsd
        (by rw [hkD, hrev]) hold' (𝐂𝐨) (fun j hj => ?_) (fun j hj => ?_)
      · rw [hlift]
        exact plusBandAny_kind_true X H.concrete h tT hp' ho hleaf ρc hD j hj
      · rw [hkD]
        exact plusBandAny_hcar_true X H.concrete h tT hp' ho hleaf hrev j hj
    · intro i hi
      obtain ⟨n, hn, e1, e2⟩ := plusBandAny_hcar_true X H.concrete h tT hp' ho hleaf hrev
        ((portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (Yn, (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev)).length - 1 - i) (by omega)
      rw [show (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (Yn, (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev)).length - 1 -
        ((portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (Yn, (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev)).length - 1 - i) = i by omega] at e1
      refine ⟨n, hn, (plusWrapBand_fv_getD (𝐂𝐨) _ _ i hi).trans e1, ?_⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hrev)]
      exact e2
    · refine plusFrontOfNums_congr _ _ _ (fun m hm' => ?_)
      rw [List.length_map] at hm'
      funext a
      show _ = plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) z ((𝐟𝐯).getD _ 0) a
      rw [plusWrapBand_fv_getD (𝐂𝐨) _ _ m hm']
  · rw [hrev] at hsd
    refine ⟨frontOfNums ((portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Yn, (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev)).map
        fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
      (fun m => plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) z ((𝐂𝐨) m)), frontOfNums_letters _ _, ?_,
      (𝐟𝐯), ?_, ?_⟩
    · refine plusWrapBandTabP_run_false X H.concrete Cp₀ finite hcoupon ep e₀ upd h tT words hpos hz t hY ho' hsd
        (by rw [hkD, hrev]) hold' (𝐂𝐨) (fun j hj => ?_) (fun j hj => ?_)
      · rw [hlift]
        exact plusBandAny_kind X H.concrete h tT hp' ho hleaf ρc hD j hj
      · rw [hkD]
        exact plusBandAny_hcar_false X H.concrete h tT hp' ho hleaf hrev j hj
    · intro i hi
      obtain ⟨n, hn, e1, e2⟩ := plusBandAny_hcar_false X H.concrete h tT hp' ho hleaf hrev i hi
      refine ⟨n, hn, (plusWrapBand_fv_getD (𝐂𝐨) _ _ i hi).trans e1, ?_⟩
      rw [ite_eq_right_iff.mpr (fun h' => absurd (h'.symm.trans hrev) (by decide))]
      exact e2
    · refine plusFrontOfNums_congr _ _ _ (fun m hm' => ?_)
      rw [List.length_map] at hm'
      funext a
      show _ = plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) z ((𝐟𝐯).getD _ 0) a
      rw [plusWrapBand_fv_getD (𝐂𝐨) _ _ m hm']


local notation "𝐃𝐂" => plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1))
local notation "𝐋𝐂" => plusCrossLetterMapTR X (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm

set_option maxHeartbeats 8000000 in
/-- The crossing table at the canonical directions, with its right-end witnesses. -/
theorem plusWrap_consTabSelC (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (hep : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {p Yw : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Yw chi d)
    (hsh : PlusCrossChiShape (concreteCat X) r.program p chi Yw)
    (hne : Yw ≠ []) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o)) :
    ∀ z, plusFoldDom X H.concrete words x z →
      ∃ tR : TSel (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a),
        tR.letters = Yw.map (fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y)) ∧
        (plusWrapConsTabP X H.concrete Cp₀ finite hcoupon ep e₀ (𝐃𝐂) (𝐋𝐂)).run ((x,t), List.ofFn z) =
          WrapEffect.ofList (plusWrapOuter X) (plusWrapReadB X) (plusWrapConsUpd X (𝐃𝐂) (𝐋𝐂))
            (plusWrapSel X Yw tR) ∧
        plusTextNamedOf X (fun r tT zT => ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r Yw d Yn o fv ∧
          tR = frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
            (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
              (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
          (plusFoldText X H.concrete x) z := by
  exact plusWrap_crossBandTabSelC X H Cp₀ finite hcoupon ep words e₀ (plusWrapConsUpd X (𝐃𝐂) (𝐋𝐂))
    h ht hep hk hsh hne hkey


end SymPlGH.Paper.Section14Record
