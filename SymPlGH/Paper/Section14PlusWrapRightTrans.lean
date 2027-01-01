module

public import SymPlGH.Paper.Section14PlusWrapRightNum
public import SymPlGH.Paper.Section14PlusWrapStageBand

/-!
# The numbers of the right letters of a band, from the closed text to the data of the root (Lemma 14.36)

At an input with an outcome of the run, at an entry of the list at the root with seams whose disc is the wrap of `d` by
a band `Yw`, with the own occurrence `o` of the node `Yn` of its key: when the letter of `D⁺` at the cup of the letter
`i` of the band (`wlP`) is the letter of `Yn` at `o` in the order of the occurrence (`PlusWrapCupLetterOwn`), a turn
of that letter is a turn of the letter printed by `wlP`, and the number of the right end of the letter at the data of
the root is the number of the expansion at the coordinate of that turn (`plusWrapRightNum_carrier`, from
`plusWrapRightNum_T`). So, where the front variables `fv` of the key in the closed text carry at the right letters the
turns of the letters of the occurrence, the numbers of the right letters agree (`plusWrap_htransR`), and the right lifts
and the stations of the wrapped disc along the node and its dual at the front numbers of the root with seams follow
from the same equations at the closed text (`plusWrap_liftF_of_textR`, `plusWrap_liftT_of_textR`).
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
  (dflt : (r : Record) → (t : PlusClosedText X Cp r) →
    (s : Fin (plusLayout (le_refl _) (𝐗) (runWs X Cp r) t.hE words).starts) →
      Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (𝐗) (runWs X Cp r) t.hE words).code s)))
  (wlP : Program (Input D × (List Step × ℕ)) (ℕ × ℕ)
    (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB)) (prodBitEncoding NB NB))

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- **The letter of `D⁺` at the cup of a letter of a band is the letter of the node of its key at its occurrence**, in
the order of the occurrence (the premise on `wlP`): at the letter `j` of the node `Yn` at the occurrence `o` of the key
of an entry of a wrap by a band, the letter printed by `wlP` at the position of the entry and the letter `j` of the
band, or `|Yw| - 1 - j` where the occurrence is reversed. -/
def PlusWrapCupLetterOwn : Prop :=
  ∀ {x : Input D} {r : Record} {root : ℕ} (_h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {Yw : List Letter} {d : 𝔻}
    (_hk : ((𝐋' x)[t]).1 = .wrap [] Yw (.ident Yw) d) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (_hen : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    {j : ℕ} (_hj : j < Yw.length),
    wlP.run (x, (((𝐋' x)[t]).2.1, if (𝐁𝐨).rev then Yw.length - 1 - j else j)) = blockLetter (𝐭𝐰𝐬) Yn (𝐁𝐨) j

include dflt in
set_option maxHeartbeats 64000000 in
/-- **The number of the right end of a letter of a band at the data of the root is the number of the expansion at a
turn of the letter of the occurrence of the key** (Lemma 14.36, Lemma 14.47): under the premises on `wlP`, at a tuple
`zT` of `Inv` naming `ℓT` and a tuple `zD` of the data of the root naming `relabel ℓT`, at every turn index `mC` carried
by the letter of the node `Yn` at its occurrence `o` at the letter `i` of the band in the order of the occurrence, the
front number `plusSeamFrZ` at the right end `|Yw| + |vd| + (|Yw| - 1 - i)` of the letter is the number of the expansion
at the turn coordinate of `mC`. -/
theorem plusWrapRightNum_carrier (htlW : PlusWrapCupLetterP X H wlP) (hown : PlusWrapCupLetterOwn X H wlP)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {Yw : List Letter} {d : 𝔻} (hk : ((𝐋' x)[t]).1 = .wrap [] Yw (.ident Yw) d)
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hen : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩) (zT : plusTextTupleOf tT.hE)
    (hzT : plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words zT)
    (ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃)) (hl : plusLab (runWs X Cp r) tT.hE zT = some ℓT)
    (zD : (rd x r tT).tD.Tuple) (hzD : plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT))
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd} {pd : List ℕ}
    (he : CExpr.expandVars (𝐗) (runWs X Cp r) (flatten (𝐂) r.program (d.term (plusKinds (𝐂) r.program))) =
      some (⟨[], vd, ed⟩, pd))
    {i : ℕ} (hi : i < Yw.length) {mC : ℕ} (hmC : mC < (𝐰𝐜𝐓).length)
    (hcar : (blockLetter (𝐭𝐰𝐬) Yn (𝐁𝐨) (if (𝐁𝐨).rev then Yw.length - 1 - i else i), mC) ∈ 𝐓𝐬𝐓) :
    plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD (Yw.length + vd.length + (Yw.length - 1 - i)) =
      plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) zT ((𝐰𝐜𝐓)[mC]) := by
  have hj : (if (𝐁𝐨).rev then Yw.length - 1 - i else i) < Yw.length := by split_ifs <;> omega
  have hlet := hown h ht hk hen hj
  have hii : (if (𝐁𝐨).rev then Yw.length - 1 - (if (𝐁𝐨).rev then Yw.length - 1 - i else i)
      else (if (𝐁𝐨).rev then Yw.length - 1 - i else i)) = i := by
    split_ifs <;> omega
  rw [hii] at hlet
  rw [← hlet] at hcar
  have hrel := plusRootRunOf_rel X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) words
    (fun _ _ t _ root _ tD hroot _ => keyedPair_root (plusSeamCands X) root t tD hroot)
    (fun _ _ t _ _ h tD hroot _ => kindBlocks_one_root H h t tD hroot s₁) hT zT ℓT hzT hl
  funext c
  exact plusWrapRightNum_T X H words s₁ dflt wlP htlW h tT zT hzT zD (hzD.trans hrel.symm) ht hk
    (plusWrapEntry_string_old X H h ht hk) he hi hmC hcar c

/-- **The front variables of a key in the closed text carry at the right letters the turns of the letters of the
occurrence of the node of the key**, in the order of the occurrence (WRM2's `hcar`, at the right letters). -/
def PlusWrapRightCarriers (r : Record) (Yw : List Letter) (d : 𝔻) (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ) (fv : List ℕ) :
    Prop :=
  ∀ i < Yw.length, ∃ mC, ∃ hmC : mC < (𝐰𝐜𝐓).length,
    fv.getD (Yw.length + (d.front (plusKinds (𝐂) r.program)).length + (Yw.length - 1 - i)) 0 = (𝐰𝐜𝐓)[mC] ∧
    (blockLetter (𝐭𝐰𝐬) Yn (𝐁𝐨) (if (𝐁𝐨).rev then Yw.length - 1 - i else i), mC) ∈ 𝐓𝐬𝐓

include dflt in
set_option maxHeartbeats 64000000 in
/-- **The numbers of the right letters of a band at the data of the root are those of the closed text** (the transport
`htrans` of `plusWrap_liftF_of_text`, with its carriers): under the premises on `wlP`, at a tuple `zT` of `Inv` naming
`ℓT` and a tuple `zD` of the data of the root naming `relabel ℓT`, when the front variables `fv` of the key carry at the
right letters the turns of the letters of the occurrence of its node, the numbers of the right letters at the front
numbers of the root with seams are the numbers `plusFrontVarNums` at `fv`. -/
theorem plusWrap_htransR (htlW : PlusWrapCupLetterP X H wlP) (hown : PlusWrapCupLetterOwn X H wlP) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (Yw : List Letter) (d : 𝔻),
      ((𝐋' x)[t]).1 = .wrap [] Yw (.ident Yw) d →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      ∀ (tT : PlusClosedText X Cp r), plusFoldText X H.concrete x = some ⟨r, tT⟩ →
      ∀ (zT : plusTextTupleOf tT.hE), plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words zT →
      ∀ (fv : List ℕ), PlusWrapRightCarriers X (Cp := Cp) r Yw d Yn o fv →
      ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃), plusLab (runWs X Cp r) tT.hE zT = some ℓT →
      ∀ zD : (rd x r tT).tD.Tuple, plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
      ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ),
      CExpr.expandVars (𝐗) (runWs X Cp r) (flatten (𝐂) r.program (d.term (plusKinds (𝐂) r.program))) =
        some (⟨[], vd, ed⟩, pd) →
      frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
          (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
            (Yw.length + vd.length + (Yw.length - 1 - m))) =
        frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
          (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
            (Yw.length + (d.front (plusKinds (𝐂) r.program)).length + (Yw.length - 1 - m))) := by
  intro x r root h t ht Yw d hk Yn o hen tT hT zT hzT fv hcar ℓT hl zD hzD vd ed pd he
  refine frontOfNums_congr _ (fun m hm => ?_)
  rw [List.length_map] at hm
  obtain ⟨mC, hmC, hfv, hc⟩ := hcar m hm
  rw [plusWrapRightNum_carrier X H words s₁ dflt wlP htlW hown h ht hk hen hT zT hzT ℓT hl zD hzD he hm hmC hc]
  funext c
  show _ = plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) zT (fv.getD _ 0) c
  rw [hfv]

/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

/-- A fact on the tuples of the closed text of an input follows from another where the tuples lie in `Inv`, at a
tuple of the domain. -/
theorem plusTextNamedOf_mono_dom (P Q : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (z : Fin (plusTextArity X o) → Fin (𝐓𝐃).slotWidth),
      plusTextDom X words o z →
      (∀ r t, o = some ⟨r, t⟩ → ∀ zT, plusInv (le_refl _) (𝐗) (runWs X Cp r) t.hE words zT → P r t zT → Q r t zT) →
      plusTextNamedOf X P o z → plusTextNamedOf X Q o z
  | none, _, _, _, h => h
  | some ⟨r, t⟩, z, hd, hPQ, h => hPQ r t rfl z hd h

include dflt in
set_option maxHeartbeats 64000000 in
/-- **The right lift and the station of the wrapped disc of a band at the front numbers of the root with seams, from
the same equation at the closed text** (the facts `hliftF` and `hliftT` of `plusWrap_hbandF_seam` and
`plusWrap_hbandT_seam`, with the station `cl` of the wrapped disc along the node or its dual, on the side `side`): from
the equation at the front numbers of the closed text at front variables carrying the turns of the letters of the
occurrence at the right letters, and the transport `plusWrap_htransR`. -/
theorem plusWrap_lift_of_textR (htlW : PlusWrapCupLetterP X H wlP) (hown : PlusWrapCupLetterOwn X H wlP)
    (side : Bool)
    (cl : (x : Input D) → (t : ℕ) → t < (𝐋' x).length → ℕ → List (ℕ × ℕ) × ℕ →
      (Fin (plusFoldArity X H.concrete x) → Fin (𝐓𝐃).slotWidth) →
        Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (hst : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (Yw : List Letter) (d : 𝔻),
      ((𝐋' x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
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
      ∀ t (ht : t < (𝐋' x).length) (Yw : List Letter) (d : 𝔻),
      ((𝐋' x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = side → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        ∀ (vd : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters))
          (ed : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] vd) (pd : List ℕ)
          (lab : (rd x r tT).tD.Tuple → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms
            (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (plusBandX X (routeTyping X) (concExtra X) Yw ed))
          (W : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)) (oq : ℕ),
          CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
              (flatten (concreteCat X) r.program (d.term (plusKinds (concreteCat X) r.program))) =
            some (⟨[], vd, ed⟩, pd) →
          DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Yw ed) lab 1 (rd x r tT).tD.E
              (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD))
              ((𝐋' x)[t]).2.1 W oq (leftLift (𝐓𝐋𝐔).σ W 1) →
          bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
                (Yw.length + vd.length + (Yw.length - 1 - m))))
              ((𝐋' x)[t]).2.2.1 = (cl x t ht Yn o z).1 ∧
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X))
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
                (Yw.length + vd.length + (Yw.length - 1 - m))))
              ((𝐋' x)[t]).2.2.1 ((𝐋' x)[t]).2.2.2 = (cl x t ht Yn o z).2)
        (plusFoldText X H.concrete x) z := by
  intro x r root h t ht Yw d hk hne Yn o hen hs z hz
  refine plusTextNamedOf_mono_dom X words _ _ (plusFoldText X H.concrete x) z hz (fun r' tT hx zT hzT hG => ?_)
    (hst x r root h t ht Yw d hk hne Yn o hen hs z hz)
  obtain rfl := plusFoldText_record X H h hx
  obtain ⟨fv, hfv, heq⟩ := hG
  intro ℓT hl zD hzD _ vd ed pd lab W oq he _
  rw [plusWrap_htransR X H words s₁ dflt wlP htlW hown x r' root h t ht Yw d hk Yn o hen tT hx zT hzT fv hfv ℓT hl
    zD hzD vd ed pd he, heq]
  exact ⟨rfl, rfl⟩

end SymPlGH.Paper.Section14Record
