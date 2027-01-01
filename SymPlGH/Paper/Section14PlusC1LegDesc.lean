module

public import SymPlGH.Paper.Section14PlusC1NumQ1
public import SymPlGH.Paper.Section14PlusC1CapReach
public import SymPlGH.Paper.Section14PlusHidTurnIdx
public import SymPlGH.Paper.Section14PlusHidTurnWitOnName
public import SymPlGH.Paper.Section14PlusColourCoords
public import SymPlGH.Paper.Section14PlusExpReaders
public import SymPlGH.Paper.Section14PlusC1TurnIdx

/-!
# The data of the legs of an entry of Rule 1 read off its label (proof of Lemma 14.36, Lemma 14.47)

The entries of the legs of an entry of Rule 1 follow those of its hidden turns, one per leg in leg order, at the letters
`ℓf m` of `T` printed for the legs `m`. A leg is read at the first leg with the same coordinate (`c1LegRep`); with the
places of the entries of these legs and the sorts of the variables at their starts (`c1LegKs`, the sorts
`c1StartSort`) and the turn indices carried by their letters (`c1LegTurnF`), the facts of the legs read by
`c1NumOfQ_desc` hold at every leg whose letter is a letter of a cap of `T` at a node of the program off the colour,
carrying a turn index of `T` at which the coordinate of the leg is witnessed (`c1Leg_hQ`); the coordinate is then a
turn coordinate of the disc, so a reader off its variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The typed datum. -/
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The defaults of the starts of the layout. -/
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))
/-- The slot width. -/
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The number of the label codes. -/
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The matchings of the steps of the chains of the expansion in the disc. -/
local notation "𝐒𝐢𝐦" => LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1

/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a


/-- The text of the pairs of chains. -/
local notation "𝐏𝐂" => PairChainOK (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1
/-- The turn coordinates of the closed text of the disc. -/
local notation "𝐰𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃)

/-- **The sort of the variable of `T` at a place**: the sort of its reader where it is a reader, `s₀` elsewhere. -/
def c1StartSort {r : Record} (t : PlusClosedText X Cp r) (s₀ : (𝐓𝐃).sorts) (v : ℕ) : (𝐓𝐃).sorts :=
  match ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD v 0) .unit with
  | .reader b => (𝐓𝐃).letterSort b
  | _ => s₀

theorem c1StartSort_spec {r : Record} (t : PlusClosedText X Cp r) (s₀ : (𝐓𝐃).sorts) (v : ℕ) :
    ∀ b', ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD v 0) .unit = .reader b' →
      (𝐓𝐃).letterSort b' = c1StartSort X t s₀ v := by
  intro b' hb
  unfold c1StartSort
  rw [hb]

/-- **The leg read at a coordinate**: the first leg of `legPos` whose coordinate in `fv` is `j`. -/
def c1LegRep (fv legPos : List ℕ) (j : ℕ) : ℕ := (legPos.find? fun m => fv.getD m 0 == j).getD 0

theorem c1LegRep_spec (fv legPos : List ℕ) {m : ℕ} (hm : m ∈ legPos) :
    c1LegRep fv legPos (fv.getD m 0) ∈ legPos ∧ fv.getD (c1LegRep fv legPos (fv.getD m 0)) 0 = fv.getD m 0 := by
  have hs : (legPos.find? fun m' => fv.getD m' 0 == fv.getD m 0).isSome :=
    List.find?_isSome.mpr ⟨m, hm, by simp⟩
  obtain ⟨m₀, hm₀⟩ := Option.isSome_iff_exists.mp hs
  have h1 := List.mem_of_find?_eq_some hm₀
  have h2 := List.find?_some hm₀
  unfold c1LegRep
  rw [hm₀, Option.getD_some]
  exact ⟨h1, by simpa using h2⟩

variable (ℓf : ℕ → ℕ × ℕ)

/-- **The places of the entries of the legs and the sorts at their starts**, in leg order: the leg at the position `m`
is read at the entry of the leg `c1LegRep` of its coordinate, at the place `nb + legPos.idxOf` of that leg, after the
`nb` entries of the hidden turns. -/
def c1LegKs {r : Record} (t : PlusClosedText X Cp r) (s₀ : (𝐓𝐃).sorts) (x : Input D) (nb : ℕ) (fv legPos : List ℕ) :
    List (ℕ × (𝐓𝐃).sorts) :=
  legPos.map fun m => (nb + legPos.idxOf (c1LegRep fv legPos (fv.getD m 0)),
    c1StartSort X t s₀ ((c1Q1DescP X S).run (x, ℓf (c1LegRep fv legPos (fv.getD m 0)))).2)

/-- **The turn index of `T` at the coordinate of a leg**: the turn index carried by the letter of the leg read there. -/
def c1LegTurnF (x : Input D) (fv legPos : List ℕ) (j : ℕ) : ℕ :=
  (c1TiP X S).run (x, ℓf (c1LegRep fv legPos j))

set_option maxHeartbeats 32000000 in
/-- **The facts of the legs of an entry of Rule 1 read by the numbers of the front** (the premise `hQ` of
`c1NumOfQ_desc`): when the entries `q1` are the `nb` entries of the hidden turns followed by the entries of the letters
`ℓf m` of the legs, and at every leg the letter is a letter of a cap of `T` at a node of the program off the colour
carrying the turn index printed by `c1TiP`, at which the coordinate of the leg is witnessed, the facts of
`c1NumOfQ_desc` hold at every leg with the places and sorts `c1LegKs` and the turn indices `c1LegTurnF`. -/
theorem c1Leg_hQ {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (Z : plusTextTupleOf t.hE → Prop) (lm : ℕ × ℕ → ℕ × ℕ)
    (fv legPos : List ℕ) (base q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ))
    (hq1 : q1 = base ++ legPos.map fun m => (c1Q1DescP X S).run (x, ℓf m)) (s₀ : (𝐓𝐃).sorts)
    (hleg : ∀ m ∈ legPos,
      (∃ (w : ℕ) (b : Bool) (a : Letter), ((ℓf m).1, CExpr.cap (w, b)) ∈ leavesFrom (𝐜𝐭) 0 ∧
        w < (𝐂).n0 r.program ∧ (portWordAt (𝐰) (w, b))[(ℓf m).2]? = some a ∧ (𝐂).isColour a = false) ∧
      (c1TiP X S).run (x, ℓf m) < (𝐰𝐜).length ∧ (ℓf m, (c1TiP X S).run (x, ℓf m)) ∈ (𝐓𝐬) ∧
      PlusTurnWitOnN X t tD Z lm (fv.getD m 0) ((c1TiP X S).run (x, ℓf m))) :
    ∀ m ∈ legPos, fv.getD m 0 ∉ tD.ps ∧ (∃ y, (𝐓𝐋𝐔).kindAt 1 tD.E (fv.getD m 0) = .reader y) ∧
      ∃ (ℓ : ℕ × ℕ) (w : ℕ) (b : Bool) (a : Letter) (e₀ : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature),
        q1[((c1LegKs X S ℓf t s₀ x base.length fv legPos).getD (legPos.idxOf m) (0, s₀)).1]? =
          some ((c1Q1DescP X S).run (x, ℓ)) ∧
        (ℓ.1, e₀) ∈ leavesFrom (𝐜𝐭) 0 ∧ (e₀ = .cup (w, b) ∨ e₀ = .cap (w, b)) ∧ w < (𝐂).n0 r.program ∧
        (portWordAt (𝐰) (w, b))[ℓ.2]? = some a ∧ (𝐂).isColour a = false ∧
        c1LegTurnF X S ℓf x fv legPos (fv.getD m 0) < (𝐰𝐜).length ∧
        (ℓ, c1LegTurnF X S ℓf x fv legPos (fv.getD m 0)) ∈ (𝐓𝐬) ∧
        (∀ b', ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD ((c1Q1DescP X S).run (x, ℓ)).2 0) .unit = .reader b' →
          (𝐓𝐃).letterSort b' = ((c1LegKs X S ℓf t s₀ x base.length fv legPos).getD (legPos.idxOf m) (0, s₀)).2) ∧
        PlusTurnWitOnN X t tD Z lm (fv.getD m 0) (c1LegTurnF X S ℓf x fv legPos (fv.getD m 0)) := by
  intro m hm
  obtain ⟨hm₀, hfv₀⟩ := c1LegRep_spec fv legPos hm
  have hi : legPos.idxOf m < legPos.length := List.idxOf_lt_length_iff.mpr hm
  have hks : (c1LegKs X S ℓf t s₀ x base.length fv legPos).getD (legPos.idxOf m) (0, s₀) =
      (base.length + legPos.idxOf (c1LegRep fv legPos (fv.getD m 0)),
        c1StartSort X t s₀ ((c1Q1DescP X S).run (x, ℓf (c1LegRep fv legPos (fv.getD m 0)))).2) := by
    unfold c1LegKs
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_idxOf]
  have hf : c1LegTurnF X S ℓf x fv legPos (fv.getD m 0) = (c1TiP X S).run (x, ℓf (c1LegRep fv legPos (fv.getD m 0))) :=
    rfl
  rw [hks, hf]
  generalize c1LegRep fv legPos (fv.getD m 0) = m₀ at hm₀ hfv₀ ⊢
  have hi₀ : legPos.idxOf m₀ < legPos.length := List.idxOf_lt_length_iff.mpr hm₀
  have hq : q1[base.length + legPos.idxOf m₀]? = some ((c1Q1DescP X S).run (x, ℓf m₀)) := by
    rw [hq1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_eq_getElem hi₀, List.getElem_idxOf]
    rfl
  obtain ⟨⟨w, b, a, hcap, hwn, ha, hcol⟩, hmTl, hcarT, hW⟩ := hleg m₀ hm₀
  rw [hfv₀] at hW
  obtain ⟨mD, hmD, hwD, -⟩ := hW
  have hj : fv.getD m 0 ∈ 𝐰𝐜𝐃 := hwD ▸ List.getElem_mem hmD
  have hps : fv.getD m 0 ∉ tD.ps := by
    intro hp
    refine disjoint_vars_wordCoords (runWs X Cp r) (fun J hJ _ _ h' p hp => ?_) (𝐜𝐃) tD.hE _ hp hj
    exact readSlots_lt _ p (by rwa [plusWp_eq_readSlots X (routeTyping X) (concExtra X) _ J hJ h'] at hp)
  have hrd : ∃ y, (𝐓𝐋𝐔).kindAt 1 tD.E (fv.getD m 0) = .reader y :=
    (kindAt_reader_iff (𝐓𝐋𝐔) 1 tD.E _).mpr
      (plusWordCoords_sub_readSlots X (routeTyping X) (concExtra X) (runWs X Cp r) (𝐜𝐃) tD.hE _ hj)
  obtain ⟨-, -, -, hW'⟩ := hleg m₀ hm₀
  rw [hfv₀] at hW'
  exact ⟨hps, hrd, ℓf m₀, w, b, a, .cap (w, b), hq, hcap, Or.inr rfl, hwn, ha, hcol, hmTl, hcarT,
    c1StartSort_spec X t s₀ _, hW'⟩

end SymPlGH.Paper.Section14Record
