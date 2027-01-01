module

public import SymPlGH.Paper.Section14PlusCrossReadsLetter
public import SymPlGH.Paper.Section14PlusCrossKeptShapes
public import SymPlGH.Paper.Section14PlusWrapBandSlotsInput
public import SymPlGH.Paper.Section14PlusWrapCrossKindDrops
public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyRd
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowOracle
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14PlusDetachedEqDup
public import SymPlGH.Paper.Section14CompositeNodesValid

/-!
# The readers of the read layers of a crossing wrap read the front numbers (Lemma 14.36, crossing wraps; Lemma 14.47)

At a key of the list of the fold of a closed disc whose disc is a crossing wrap `.wrap p Y χ da` by a string `Y` of old
letters, with one label per run and every turn letter off the colour wires linked to a variable, with the names of the
runs of the text (`plusHidOn`) and the front numbers `frZ` of the key at its front variables, at every disc standing at
the position of the key, at a tuple of `Inv`:

* the readers of the nested read cups of `Y` read, at the letter `k`, the number `ns k` of the right end of the letter
  `k`, the front number at the place `|Y| + |vd| + (|Y| - 1 - k)` (`CupLayerReads`);
* with the readers of the colour letters replaced by identities, the readers of the read cups and read caps of the
  crossings `χ` read the numbers of their positions of `Y` in the order `crossReadsPat` (`CrossLayerReads`);

(`plusCrossCupReads_of_disc`, `plusCrossChiReads_of_disc_rd`). The letter `k` of `Y` runs from its cup into every read
cup and read cap of `χ` and out to its right end with no move (Lemma 14.42: the crossings respect the numbered parts),
so with one label per run every reader of the letter has the name of its run at the front variable of its right end
(Lemma 14.47).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.WalkTransport
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The discs of the keys. -/
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
    (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))



/-! ## The leaves of the crossings for the kept readers -/

local notation "𝐂" => concreteCat X
local notation "𝐏𝐜" => colF (concreteCat X)

theorem readLettersOf_eq_readLetters {n : ℕ} {S : CouponSignature n} : ∀ {u v : List (Fin n)} (e : Expr S u v),
    readLettersOf e = Expr.readLetters e
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by simp only [readLettersOf, Expr.readLetters, readLettersOf_eq_readLetters f,
      readLettersOf_eq_readLetters g]
  | _, _, .tensor f g => by simp only [readLettersOf, Expr.readLetters, readLettersOf_eq_readLetters f,
      readLettersOf_eq_readLetters g]

variable (wsr : WordProgram)

local notation "𝐊𝐋" => KeptLeaves (S := (𝐔).signature) ((𝐂).plusProgram wsr) (𝐥𝐨) (𝐏𝐜) (𝐗)

theorem keptLeaves_comp' (f g : CExpr (𝐔).signature) : 𝐊𝐋 (.comp f g) ↔ 𝐊𝐋 f ∧ 𝐊𝐋 g := Iff.rfl
theorem keptLeaves_tensor' (f g : CExpr (𝐔).signature) : 𝐊𝐋 (.tensor f g) ↔ 𝐊𝐋 f ∧ 𝐊𝐋 g := Iff.rfl
theorem keptLeaves_identity' (w : ℕ × Bool) : 𝐊𝐋 (.identity w) ↔ True := Iff.rfl

theorem keptLeaves_idPorts : ∀ ps : List (ℕ × Bool), 𝐊𝐋 ((𝐂).idPorts wsr ps)
  | [] => trivial
  | [_] => trivial
  | _ :: p' :: ps => ⟨trivial, keptLeaves_idPorts (p' :: ps)⟩

/-- The cup and the cap of the port of a colour letter read colour letters only. -/
theorem keptLeaves_colourPort (s c : Bool) :
    𝐊𝐋 (.cup ((𝐂).colourPort wsr s c)) ∧ 𝐊𝐋 (.cap ((𝐂).colourPort wsr s c)) := by
  have hw : portWordAt ((𝐂).plusProgram wsr) ((𝐂).colourPort wsr s c) = [(𝐂).colourLetter s c] := by
    simp [PlusCatalogue.colourPort, portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) wsr _
      ((𝐂).colourLetter_mem s c)]
  have hall : ∀ a ∈ portWordAt ((𝐂).plusProgram wsr) ((𝐂).colourPort wsr s c) ++
      WordNode.dualWord (portWordAt ((𝐂).plusProgram wsr) ((𝐂).colourPort wsr s c)), (𝐏𝐜) (𝐥𝐨 a) = true := by
    rw [hw]
    intro a ha
    simp only [WordNode.dualWord, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact colF_colourLetter (Cat := concreteCat X) s c
    · rw [Section14Composite.flip_colourLetter]
      exact colF_colourLetter (Cat := concreteCat X) s (!c)
  exact ⟨Or.inr hall, Or.inr hall⟩

/-- **A crossing table reads its colour only.** -/
theorem keptLeaves_crossProgram (s c : Bool) {qp : ℕ × Bool} (hq : qp.1 < (𝐂).n1 wsr) :
    𝐊𝐋 ((𝐂).crossProgram wsr s c qp) := by
  intro e he a ha
  rw [readLettersOf_eq_readLetters] at ha
  have he' : plusTableT X (routeTyping X) (concExtra X) (𝐂).crossLabel
      (portWordAt ((𝐂).plusProgram wsr) ((𝐂).catAddr wsr qp.1 qp.2 s c true, false))
      (portWordAt ((𝐂).plusProgram wsr) ((𝐂).catAddr wsr qp.1 qp.2 s c false, false)) = some e := he
  have hr := plusTableT_readLetters X (routeTyping X) (concExtra X) _ _ _ he'
  erw [hr] at ha
  have hw : portWordAt ((𝐂).plusProgram wsr) ((𝐂).catAddr wsr qp.1 qp.2 s c false, false) =
      (𝐂).colourLetter s c :: ((𝐂).plusProgram wsr).word ((𝐂).portNode wsr qp.1 qp.2) := by
    simp [portWordAt, (𝐂).word_catAddr wsr qp.1 hq qp.2 s c false]
  split_ifs at ha
  · rw [hw] at ha
    simp only [List.headD_cons, List.mem_singleton] at ha
    subst ha
    exact colF_colourLetter (Cat := concreteCat X) s c
  · simp at ha

/-- The cup and the cap of a port whose letters are all kept. -/
theorem keptLeaves_cupCap_of {qp : ℕ × Bool}
    (h : (portWordAt ((𝐂).plusProgram wsr) qp ++ WordNode.dualWord (portWordAt ((𝐂).plusProgram wsr) qp)).all
      (fun a => !(𝐏𝐜) (𝐥𝐨 a)) = true) : 𝐊𝐋 (.cup qp) ∧ 𝐊𝐋 (.cap qp) :=
  ⟨Or.inl h, Or.inl h⟩

variable {wsr} {qp : ℕ × Bool} (hq : qp.1 < (𝐂).n1 wsr)
  (hnc : (portWordAt ((𝐂).plusProgram wsr) qp ++ WordNode.dualWord (portWordAt ((𝐂).plusProgram wsr) qp)).all
      (fun a => !(𝐏𝐜) (𝐥𝐨 a)) = true)

include hq hnc in
theorem keptLeaves_crossRight_one (s c : Bool) : 𝐊𝐋 ((𝐂).crossRight wsr s c [qp]) := by
  have h1 := keptLeaves_cupCap_of (X := X) wsr hnc
  have h2 := keptLeaves_crossProgram (X := X) wsr s c (qp := (qp.1, !qp.2)) hq
  exact ⟨⟨⟨⟨h1.1, trivial, trivial⟩, ⟨trivial, h2, trivial⟩, trivial, trivial, h1.2⟩, trivial⟩, trivial, trivial⟩

set_option maxHeartbeats 4000000 in
include hq in
theorem keptLeaves_crossDualExpr (s : Bool) : 𝐊𝐋 (Section14Composite.crossDualExpr (𝐂) wsr s [qp]) := by
  have h1 := keptLeaves_colourPort (X := X) wsr s false
  have h2 := keptLeaves_crossProgram (X := X) wsr s false hq
  exact ⟨⟨trivial, trivial, h1.1⟩, ⟨trivial, ⟨⟨trivial, h2⟩, trivial, trivial⟩, trivial⟩, h1.2, trivial, trivial⟩

set_option maxHeartbeats 4000000 in
include hq hnc in
theorem keptLeaves_chiTerm (s : Bool) :
    𝐊𝐋 (Section14Composite.flatten (𝐂) wsr (Section14Composite.chiTerm (𝐂) wsr s [qp])) :=
  ⟨⟨keptLeaves_idPorts (X := X) wsr _, keptLeaves_crossRight_one X hq hnc s false⟩,
    ⟨keptLeaves_idPorts (X := X) wsr _, keptLeaves_crossRight_one X hq hnc s false, keptLeaves_idPorts (X := X) wsr _⟩,
    keptLeaves_crossDualExpr X hq s, keptLeaves_idPorts (X := X) wsr _⟩

set_option maxHeartbeats 4000000 in
include hq hnc in
theorem keptLeaves_sideChi (side : Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))) :
    𝐊𝐋 (Section14Composite.flatten (𝐂) wsr (Section14Composite.sideChi (𝐂) wsr qp side)) := by
  cases side with
  | none => exact keptLeaves_idPorts (X := X) wsr _
  | some sp =>
      exact ⟨⟨keptLeaves_idPorts (X := X) wsr _, keptLeaves_crossRight_one X hq hnc sp.side false⟩,
        keptLeaves_crossDualExpr X hq sp.side, keptLeaves_idPorts (X := X) wsr _⟩

set_option maxHeartbeats 4000000 in
include hq hnc in
theorem keptLeaves_rotChi (oR oL : Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))) :
    𝐊𝐋 (Section14Composite.flatten (𝐂) wsr (Section14Composite.rotChi (𝐂) wsr oR oL qp)) :=
  ⟨⟨keptLeaves_idPorts (X := X) wsr _, keptLeaves_sideChi X hq hnc oL⟩,
    keptLeaves_sideChi X hq hnc oR, keptLeaves_idPorts (X := X) wsr _⟩

omit hq hnc in
/-- The nested cups of a string of old letters keep all their readers. -/
theorem keptLeaves_cupPorts : ∀ (Y : Word), (∀ a ∈ Y, a ∈ (𝐂).letters ∧ dualLetter a ∈ (𝐂).letters) →
    (∀ a ∈ Y, a.1 ∈ (𝐂).oldNames) →
    𝐊𝐋 ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr Y))
  | [], _, _ => trivial
  | [y], hY, hold => keptLeaves_cupCap_of (X := X) wsr (nc_leaf y (hY y (by simp)) (hold y (by simp))) |>.1
  | y :: y' :: Y, hY, hold =>
      ⟨(keptLeaves_cupCap_of (X := X) wsr (nc_leaf y (hY y (by simp)) (hold y (by simp)))).1, trivial,
        keptLeaves_cupPorts (y' :: Y) (fun a ha => hY a (List.mem_cons_of_mem _ ha))
          (fun a ha => hold a (List.mem_cons_of_mem _ ha)), trivial⟩
where
  nc_leaf (y : Letter) (hy : y ∈ (𝐂).letters ∧ dualLetter y ∈ (𝐂).letters) (ho : y.1 ∈ (𝐂).oldNames) :
      (portWordAt ((𝐂).plusProgram wsr) ((𝐂).leafAddr wsr y, false) ++
        WordNode.dualWord (portWordAt ((𝐂).plusProgram wsr) ((𝐂).leafAddr wsr y, false))).all
        (fun a => !(𝐏𝐜) (𝐥𝐨 a)) = true := by
    have hw : portWordAt ((𝐂).plusProgram wsr) ((𝐂).leafAddr wsr y, false) = [y] := by
      simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) wsr y hy.1]
    rw [hw]
    have h1 := plus_colF_old X hy.1 ho
    have h2 := plus_colF_old X hy.2 (by simpa [dualLetter] using ho)
    simp [WordNode.dualWord, h1]
    simpa [dualLetter] using h2

end SymPlGH.Paper.Section14Record
