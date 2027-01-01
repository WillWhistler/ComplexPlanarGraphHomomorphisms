module

public import SymPlGH.Paper.Section14PlusWrapFamilyBandHst
public import SymPlGH.Paper.Section14PlusWrapCrossBandLeftNumsAt

/-!
# Lemma 14.36: the right lifts and the stations of the wrapped discs of the crossing wraps at the closed text

At every entry of a crossing wrap `.wrap p Y χ d` by a string `Y` with a key `(Y_n, o)`, the image of the station of
the entry under the inverse of the matching of `Y_n` (along the node) or under the matching (along its dual) is the
right lift and the station of the wrapped disc at the numbers of front variables `fv` carrying at the right letters the
turns of the letters of the occurrence `o` (`plusWrapCross_hstF`, `plusWrapCross_hstT`), as soon as the read cup of the
cup of the key stands in the closed expression at the lift of the entry (`PlusWrapCrossCupLift`): the crossing `χ`
stands on the left letters, the right letters and their matchings are those of a band. Where moreover the numbers of
the right letters at the data of the root are those of the closed text (`PlusWrapCrossRightTrans`), the lift and the
station of the wrapped disc at the front numbers of the root with seams are those of the entry
(`plusWrapCross_hls`), and with the reads and the laws of the gate the facts of the gate hold at the stations `𝐜𝐅`,
`𝐜𝐓` of the fold (`plusWrapCross_hgfF`, `plusWrapCross_hgfT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)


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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐂" => concreteCat X
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x
local notation "𝐰𝐜𝐓" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐓𝐬𝐓" => turnLetters (𝐗) (runWs X Cp r) (letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))) plusTabTurns (runText X Cp r) 0 0
local notation "𝐁𝐨" => Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o
local notation "𝐭𝐰𝐬" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r

variable (words : List GroupWordNode) (s₁ : Fin (𝐓𝐃).slotWidth)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D)
/-- The matchings of the nodes of the strings of an input. -/
local notation "𝐌𝐭" x:max => plusMAt X H.concrete Cp₀ finite hcoupon words x (plusFoldText X H.concrete x)
/-- The station of the wrapped disc along the node of the key: the inverse matching at the offset `π_{Y_n} ρ`. -/
local notation "𝐜𝐅" x:max t:max ht:max Yn:max o:max z:max =>
  ((𝐌𝐭 x).m Yn (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
    ((plusWrapOffP X H.concrete).run (𝐈 x t ht))).symm ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2
/-- The station of the wrapped disc along the dual of the node of the key: the matching at the offset `ρ`. -/
local notation "𝐜𝐓" x:max t:max ht:max Yn:max o:max z:max =>
  (𝐌𝐭 x).m Yn (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
    ((plusWrapRhoP X).run (𝐈 x t ht)) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2

/-- **The read cup of the cup of the key of a crossing wrap stands in the closed expression at the lift of the
entry** (the lift of the station of the entry is the lift of the read cup moved past the duals of the letters of the
port of the cup before the occurrence of the key): at every entry of a crossing wrap `.wrap p Y χ d` by a nonempty
string (`PlusCrossChiShape`) with a key `(Y_n, o)`, the
occurrence `o` stands in the port of a cup `(Q, b)` of the compressed text at a position `p'`, whose read cup stands
in the closed expression of the closed text of the input at a lift `ρc`, and the lift of the station of the entry is
`ρc` moved past the duals of the letters of the port before the occurrence. -/
def PlusWrapCrossCupLift : Prop :=
  ∀ {x : Input D} {r : Record} {root : ℕ} (_h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {p Yw : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝔻}
    (_hk : ((𝐋' x)[t]).1 = .wrap p Yw chi d) (_hs : PlusCrossChiShape (𝐂) r.program p chi Yw) (_hne : Yw ≠ [])
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (_hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    {tT : PlusClosedText X Cp r} (_hT : plusFoldText X H.concrete x = some ⟨r, tT⟩),
    ∃ (p' : List Step) (Q : ℕ) (b : Bool) (ρc : Equiv.Perm (ClassVariant D DL DR C))
      (Wc : List (Fin (𝐔).letters)) (O : ℕ)
      (lab : plusTextTupleOf tT.hE → Expr.Labels 𝐏 (𝐫𝐝) (readCup (𝐥) (𝐜𝐮) (portWordAt (runWs X Cp r) (Q, b)))),
      compressedSub (runText X Cp r) p' = some (.cup (Q, b)) ∧
      (Record.occOf (𝐂) (𝐊) r o).leaf = compressedBase (runText X Cp r) p' 0 ∧
      DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (portWordAt (runWs X Cp r) (Q, b))) lab 1 tT.E
        (plusRootLab (runWs X Cp r) tT.hE (plusRouteHid X r tT)) p' Wc O ρc ∧
      ((𝐋' x)[t]).2.2.1 = leftLift (𝐓𝐋𝐔).σ (((portWordAt (runWs X Cp r) (Q, b) ++
          WordNode.dualWord (portWordAt (runWs X Cp r) (Q, b))).map (𝐥)).drop
        (2 * (portWordAt (runWs X Cp r) (Q, b)).length - (Record.occOf (𝐂) (𝐊) r o).off)) ρc


/-- The readers of the duals of the letters of a band in the read cup of the cup `(Q, b)` at `p'`, in the closed
expression of the closed text `tT`, for the occurrence `o`. -/
local notation "𝐂𝐟" => fun m => offAt tT.E p' + (3 * (2 * (portWordAt (runWs X Cp r) (Q, b)).length - 1 -
  ((Record.occOf (𝐂) (𝐊) r o).off + m)) + 2 +
  (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) (portWordAt (runWs X Cp r) (Q, b)))))
/-- Front variables carrying those readers at the right letters. -/
local notation "𝐟𝐯" => List.replicate ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).length +
    (d.front (plusKinds (𝐂) r.program)).length) 0 ++
  (List.range (portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).length).map fun k =>
    (𝐂𝐟) ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).length - 1 - k)

set_option maxHeartbeats 64000000 in
/-- **The right lift and the station of the wrapped disc of a crossing wrap along the node, at the closed text**
(as `plusWrapBand_hstF`, with the station `𝐜𝐅` of the inverse matching): at every entry of a crossing wrap by a
nonempty string with a key read along its node, at the front variables carrying at the right letters the readers
of the duals in the read cup of the cup of the key, when the read cup of the cup of the key stands at the lift of the
entry (`PlusWrapCrossCupLift`). -/
theorem plusWrapCross_hstF (hcl : PlusWrapCrossCupLift X H) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (Yw : List Letter)
        (d : 𝔻), ((𝐋' x)[t]).1 = .wrap p Yw chi d → PlusCrossChiShape (𝐂) r.program p chi Yw → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r Yw d Yn o fv ∧
        𝐜𝐅 x t ht Yn o z =
          (bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1,
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X))
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 ((𝐋' x)[t]).2.2.2))
        (plusFoldText X H.concrete x) z := by
  intro x r root h t ht p chi Yw d hk hsh hne Yn o hkey hs
  obtain ⟨hw, hYn, ho, -⟩ := plusWrap_keyWord X H h ht hk hne hkey
  have hrev : (Record.occOf (𝐂) (𝐊) r o).rev = false := (plusWrap_keySide X H h ht hk hne hkey).symm.trans hs
  have hold := plusWrapEntry_node_old X H h ht hkey
  rw [nNodes_rd] at hYn
  obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X H.concrete h
  set tT : PlusClosedText X Cp r := ⟨E, ps, hE⟩ with htT
  have hT : plusFoldText X H.concrete x = some ⟨r, tT⟩ := plusFoldText_eq X H.concrete h hE
  obtain ⟨p', Q, b, ρc, Wc, O, lab, hp', hleaf, hD, hρ⟩ := hcl h ht hk hsh hne hkey hT
  intro z hz
  revert z
  dsimp only [plusFoldArity, plusFoldDom]
  generalize hgo : plusFoldText X H.concrete x = ot
  rw [hT] at hgo
  subst hgo
  intro z hz
  show ∃ fv : List ℕ, _ ∧ _
  have hpos := plusPosAt_of_inv X tT words hz
  have hm := Subgroup.mem_map_of_mem (listHom (concHτ X).act (concHτ X).mul)
    (plusWrapOcc_mem X H Cp₀ finite hcoupon words h tT hz Yn o)
  have hg : ((plusWrapAoOf X Cp₀ finite hcoupon Yn o (some ⟨r, tT⟩) z :
      plusGL X (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
        (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)) : Equiv.Perm _) =
      listHom (concHτ X).act (concHτ X).mul (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (runWs X Cp r) tT.hE z))) := by
    simp only [plusWrapAoOf]
    split_ifs with h0
    · rfl
    · exact absurd hm h0
  subst hw
  refine ⟨𝐟𝐯, fun i hi => ?_, ?_⟩
  · obtain ⟨n, hn, e1, e2⟩ := plusBandAny_hcar_false X H.concrete h tT hp' ho hleaf hrev i hi
    refine ⟨n, hn, (plusWrapBand_fv_getD (𝐂𝐟) _ _ i hi).trans e1, ?_⟩
    rw [hrev]
    exact e2
  · have hst := plusBandAny_station_false X H.concrete Cp₀ finite hcoupon h tT words hpos hz hp' hYn ho hleaf hrev
      hold _ hg ρc ((plusWrapOffP X H.concrete).run (𝐈 x t ht)) ((𝐋' x)[t]).2.2.2 hD
      (plusMAt X H.concrete Cp₀ finite hcoupon words x (some ⟨r, tT⟩))
    rw [← hρ] at hst
    have hnum : frontOfNums ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).map
        fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
        (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) (𝐟𝐯) z
          ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).length +
            (d.front (plusKinds (concreteCat X) r.program)).length +
            ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).length - 1 - m))) =
        frontOfNums ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).map
          fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
          (fun m => plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) z ((𝐂𝐟) m)) := by
      refine plusFrontOfNums_congr _ _ _ (fun m hm' => ?_)
      rw [List.length_map] at hm'
      funext a
      show plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) z ((𝐟𝐯).getD _ 0) a = _
      rw [plusWrapBand_fv_getD (𝐂𝐟) _ _ m hm']
    rw [hnum]
    exact hst

set_option maxHeartbeats 64000000 in
/-- **The right lift and the station of the wrapped disc of a crossing wrap along the dual of the node, at the closed
text** (as `plusWrapBand_hstT`, with the station `𝐜𝐓` of the matching). -/
theorem plusWrapCross_hstT (hcl : PlusWrapCrossCupLift X H) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (Yw : List Letter)
        (d : 𝔻), ((𝐋' x)[t]).1 = .wrap p Yw chi d → PlusCrossChiShape (𝐂) r.program p chi Yw → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r Yw d Yn o fv ∧
        𝐜𝐓 x t ht Yn o z =
          (bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1,
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X))
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 ((𝐋' x)[t]).2.2.2))
        (plusFoldText X H.concrete x) z := by
  intro x r root h t ht p chi Yw d hk hsh hne Yn o hkey hs
  obtain ⟨hw, hYn, ho, -⟩ := plusWrap_keyWord X H h ht hk hne hkey
  have hrev : (Record.occOf (𝐂) (𝐊) r o).rev = true := (plusWrap_keySide X H h ht hk hne hkey).symm.trans hs
  have hold := plusWrapEntry_node_old X H h ht hkey
  rw [nNodes_rd] at hYn
  obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X H.concrete h
  set tT : PlusClosedText X Cp r := ⟨E, ps, hE⟩ with htT
  have hT : plusFoldText X H.concrete x = some ⟨r, tT⟩ := plusFoldText_eq X H.concrete h hE
  obtain ⟨p', Q, b, ρc, Wc, O, lab, hp', hleaf, hD, hρ⟩ := hcl h ht hk hsh hne hkey hT
  intro z hz
  revert z
  dsimp only [plusFoldArity, plusFoldDom]
  generalize hgo : plusFoldText X H.concrete x = ot
  rw [hT] at hgo
  subst hgo
  intro z hz
  show ∃ fv : List ℕ, _ ∧ _
  have hpos := plusPosAt_of_inv X tT words hz
  have hm := Subgroup.mem_map_of_mem (listHom (concHτ X).act (concHτ X).mul)
    (plusWrapOcc_mem X H Cp₀ finite hcoupon words h tT hz Yn o)
  have hg : ((plusWrapAoOf X Cp₀ finite hcoupon Yn o (some ⟨r, tT⟩) z :
      plusGL X (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
        (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)) : Equiv.Perm _) =
      listHom (concHτ X).act (concHτ X).mul (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (runWs X Cp r) tT.hE z))) := by
    simp only [plusWrapAoOf]
    split_ifs with h0
    · rfl
    · exact absurd hm h0
  subst hw
  refine ⟨𝐟𝐯, fun i hi => ?_, ?_⟩
  · obtain ⟨n, hn, e1, e2⟩ := plusBandAny_hcar_true X H.concrete h tT hp' ho hleaf hrev
      ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).length - 1 - i) (by omega)
    rw [show (portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).length - 1 -
      ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).length - 1 - i) = i by omega] at e1
    refine ⟨n, hn, (plusWrapBand_fv_getD (𝐂𝐟) _ _ i hi).trans e1, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hrev)]
    exact e2
  · have hst := plusBandAny_station_true X H.concrete Cp₀ finite hcoupon h tT words hpos hz hp' hYn ho hleaf hrev
      hold _ hg ρc ((plusWrapRhoP X).run (𝐈 x t ht)) ((𝐋' x)[t]).2.2.2 hD
      (plusMAt X H.concrete Cp₀ finite hcoupon words x (some ⟨r, tT⟩))
    rw [← hρ] at hst
    have hnum : frontOfNums ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).map
        fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
        (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) (𝐟𝐯) z
          ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).length +
            (d.front (plusKinds (concreteCat X) r.program)).length +
            ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).length - 1 - m))) =
        frontOfNums ((portWordAt (Record.tws (𝐂) (𝐊) r) (Yn, (Record.occOf (𝐂) (𝐊) r o).rev)).map
          fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
          (fun m => plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) z ((𝐂𝐟) m)) := by
      refine plusFrontOfNums_congr _ _ _ (fun m hm' => ?_)
      rw [List.length_map] at hm'
      funext a
      show plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) z ((𝐟𝐯).getD _ 0) a = _
      rw [plusWrapBand_fv_getD (𝐂𝐟) _ _ m hm']
    rw [hnum]
    exact hst

/-- **The numbers of the right letters of a crossing wrap at the data of the root are those of the closed text**: at
every entry of a crossing wrap `.wrap p Y χ d` (`PlusCrossChiShape`) with a key `(Y_n, o)`, at a tuple `zT` of `Inv`
naming `ℓT` and a tuple `zD` of the data of the root naming `relabel ℓT`, when the front variables `fv` of the key carry
at the right letters the turns of the letters of the occurrence of its node (`PlusWrapRightCarriers`), the numbers of
the right letters at the front numbers of the root with seams are the numbers `plusFrontVarNums` at `fv`. -/
def PlusWrapCrossRightTrans : Prop :=
  ∀ {x : Input D} {r : Record} {root : ℕ} (_h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {p Yw : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝔻}
    (_hk : ((𝐋' x)[t]).1 = .wrap p Yw chi d) (_hs : PlusCrossChiShape (𝐂) r.program p chi Yw)
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (_hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    {tT : PlusClosedText X Cp r} (_hT : plusFoldText X H.concrete x = some ⟨r, tT⟩) (zT : plusTextTupleOf tT.hE)
    (_hzT : plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words zT)
    {fv : List ℕ} (_hcar : PlusWrapRightCarriers X (Cp := Cp) r Yw d Yn o fv)
    (ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃)) (_hl : plusLab (runWs X Cp r) tT.hE zT = some ℓT)
    (zD : (rd x r tT).tD.Tuple)
    (_hzD : plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT)),
    frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
        (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
          (Yw.length + (d.front (plusKinds (𝐂) r.program)).length + (Yw.length - 1 - m))) =
      frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
        (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
          (Yw.length + (d.front (plusKinds (𝐂) r.program)).length + (Yw.length - 1 - m)))

set_option maxHeartbeats 64000000 in
/-- **The right lift and the station of the wrapped disc of a crossing wrap at the front numbers of the root with
seams, from the same equation at the closed text** (the fact `hls` of `crossBandLeftFacts_seam` at the station `cl`
of the wrapped disc on the side `side`): from the equation at the front numbers of the closed text at front variables
carrying the turns of the letters of the occurrence at the right letters (`hst`), and the transport of the numbers of
the right letters (`PlusWrapCrossRightTrans`). -/
theorem plusWrapCross_hls (htr : PlusWrapCrossRightTrans X H words s₁) (side : Bool)
    (cl : (x : Input D) → (t : ℕ) → t < (𝐋' x).length → ℕ → List (ℕ × ℕ) × ℕ →
      (Fin (plusFoldArity X H.concrete x) → Fin (𝐓𝐃).slotWidth) →
        Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (hst : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (Yw : List Letter)
        (d : 𝔻), ((𝐋' x)[t]).1 = .wrap p Yw chi d → PlusCrossChiShape (𝐂) r.program p chi Yw → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = side → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r Yw d Yn o fv ∧
        cl x t ht Yn o z =
          (bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1,
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X))
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 ((𝐋' x)[t]).2.2.2))
        (plusFoldText X H.concrete x) z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (Yw : List Letter)
        (d : 𝔻), ((𝐋' x)[t]).1 = .wrap p Yw chi d → PlusCrossChiShape (𝐂) r.program p chi Yw → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = side → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
          bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
              ((𝐋' x)[t]).2.2.1 = (cl x t ht Yn o z).1 ∧
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X))
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
              ((𝐋' x)[t]).2.2.1 ((𝐋' x)[t]).2.2.2 = (cl x t ht Yn o z).2)
        (plusFoldText X H.concrete x) z := by
  intro x r root h t ht p chi Yw d hk hsh hne Yn o hen hs z hz
  refine plusTextNamedOf_mono_dom X words _ _ (plusFoldText X H.concrete x) z hz (fun r' tT hx zT hzT hG => ?_)
    (hst x r root h t ht p chi Yw d hk hsh hne Yn o hen hs z hz)
  obtain rfl := plusFoldText_record X H h hx
  obtain ⟨fv, hfv, heq⟩ := hG
  intro ℓT hl zD hzD _
  rw [htr h ht hk hsh hen hx zT hzT hfv ℓT hl zD hzD, heq]
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 64000000 in
/-- **The facts of the gate of a crossing wrap by a string at the station 𝐜𝐅 of the fold** (the hypothesis `hgf` of
`plusWrapCrossBandSlotsAt_seam` at the entries of the side `false`): at every entry of a crossing wrap
`.wrap p (x₀ :: Xs) χ d` (`PlusCrossChiShape`) with a key `(Y_n, o)` read along its node, when the read cup of the cup of the
key stands at the lift of the entry (`PlusWrapCrossCupLift`) and the numbers of the right letters at the data of the
root are those of the closed text (`PlusWrapCrossRightTrans`), the reads and the laws of the gate (`hrf`) give the
facts of the gate `CrossBandGateFacts` at the station 𝐜𝐅. -/
theorem plusWrapCross_hgfF (hcl : PlusWrapCrossCupLift X H) (htr : PlusWrapCrossRightTrans X H words s₁)
    (hrf : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (d : 𝔻)
        (x₀ : Letter) (Xs : List Letter),
      ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi d → PlusCrossChiShape (𝐂) r.program p chi (x₀ :: Xs) →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        CrossBandReadFacts X (plusSeamFrZ X (Cp := Cp)) (r₀ := r) (rd x r tT).tD ((𝐋' x)[t]) p chi d x₀ Xs zD)
        (plusFoldText X H.concrete x) z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (d : 𝔻)
        (x₀ : Letter) (Xs : List Letter),
      ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi d → PlusCrossChiShape (𝐂) r.program p chi (x₀ :: Xs) →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        CrossBandGateFacts X (plusSeamFrZ X (Cp := Cp)) (r₀ := r) (rd x r tT).tD ((𝐋' x)[t]) p chi d x₀ Xs zD
          (𝐜𝐅 x t ht Yn o z).1 (𝐜𝐅 x t ht Yn o z).2)
        (plusFoldText X H.concrete x) z := by
  intro x r root h t ht p chi d x₀ Xs hk hsh Yn o hkey hs z hz
  exact crossBandGateFacts_seam X H s₁ h ht hk hsh (𝐜𝐅 x t ht Yn o z) z
    (hrf x r root h t ht p chi d x₀ Xs hk hsh Yn o hkey hs z hz)
    (plusWrapCross_hls X H words s₁ htr false (fun x t ht Yn o z => 𝐜𝐅 x t ht Yn o z)
      (plusWrapCross_hstF X H Cp₀ finite hcoupon words hcl) x r root h t ht p chi (x₀ :: Xs) d hk hsh
      (List.cons_ne_nil _ _) Yn o hkey hs z hz)

set_option maxHeartbeats 64000000 in
/-- **The facts of the gate of a crossing wrap by a string at the station 𝐜𝐓 of the fold** (the hypothesis `hgf` of
`plusWrapCrossBandSlotsAt_seam` at the entries of the side `true`): at every entry of a crossing wrap
`.wrap p (x₀ :: Xs) χ d` (`PlusCrossChiShape`) with a key `(Y_n, o)` read along the dual of its node, when the read cup of the cup of the
key stands at the lift of the entry (`PlusWrapCrossCupLift`) and the numbers of the right letters at the data of the
root are those of the closed text (`PlusWrapCrossRightTrans`), the reads and the laws of the gate (`hrf`) give the
facts of the gate `CrossBandGateFacts` at the station 𝐜𝐓. -/
theorem plusWrapCross_hgfT (hcl : PlusWrapCrossCupLift X H) (htr : PlusWrapCrossRightTrans X H words s₁)
    (hrf : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (d : 𝔻)
        (x₀ : Letter) (Xs : List Letter),
      ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi d → PlusCrossChiShape (𝐂) r.program p chi (x₀ :: Xs) →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        CrossBandReadFacts X (plusSeamFrZ X (Cp := Cp)) (r₀ := r) (rd x r tT).tD ((𝐋' x)[t]) p chi d x₀ Xs zD)
        (plusFoldText X H.concrete x) z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (d : 𝔻)
        (x₀ : Letter) (Xs : List Letter),
      ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi d → PlusCrossChiShape (𝐂) r.program p chi (x₀ :: Xs) →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        CrossBandGateFacts X (plusSeamFrZ X (Cp := Cp)) (r₀ := r) (rd x r tT).tD ((𝐋' x)[t]) p chi d x₀ Xs zD
          (𝐜𝐓 x t ht Yn o z).1 (𝐜𝐓 x t ht Yn o z).2)
        (plusFoldText X H.concrete x) z := by
  intro x r root h t ht p chi d x₀ Xs hk hsh Yn o hkey hs z hz
  exact crossBandGateFacts_seam X H s₁ h ht hk hsh (𝐜𝐓 x t ht Yn o z) z
    (hrf x r root h t ht p chi d x₀ Xs hk hsh Yn o hkey hs z hz)
    (plusWrapCross_hls X H words s₁ htr true (fun x t ht Yn o z => 𝐜𝐓 x t ht Yn o z)
      (plusWrapCross_hstT X H Cp₀ finite hcoupon words hcl) x r root h t ht p chi (x₀ :: Xs) d hk hsh
      (List.cons_ne_nil _ _) Yn o hkey hs z hz)

end SymPlGH.Paper.Section14Record
