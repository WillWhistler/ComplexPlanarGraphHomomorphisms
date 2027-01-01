module

public import SymPlGH.Paper.Section14PlusC1HcodeEntry
public import SymPlGH.Paper.Section14PlusC1EntryFacts
public import SymPlGH.Paper.Section14PlusC1SeamSide

/-!
# The names at the listed turns and the numbers of the front of an entry of Rule 1, at the table of `D⁺` (Lemma 14.36)

At an input with an outcome whose text closes, at an entry `.local p (some l) b` of the list at the root with seams
whose key with names is `key` (at most `M` names), the names read off the label of the fold at the key at the listed
turns are the names of the closed text of the data of the root (`plusC1_hnm_entry`), and the numbers of the front at
the legs are read off the label (`plusC1_hnum_entry`), on the domain, when they are at every closed disc of the root with
seams with one start, at the tuples of `Inv` of the expansion carried by the bridge read through the keys: the clauses
of the names and of the numbers of the facts of the programs of Rule 1 at the entry (Lemma 14.50, the premise `hprog`
of `plusC1D_entry_some`).
-/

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
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (isA : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) Bool
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) SymPlGH.Record.Direct.CompileProg.BB)
  (c1KeyP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) (PlusPairKey X)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) (pairKeyB X))

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥) {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r')
variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
variable (s₁ : Fin 𝐝)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep isA c1KeyP).run x)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- The entry at `t`. -/
local notation "𝐋𝐭" x:max t:max ht:max => (plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht
/-- The index of the label key of the entry at `t`. -/
local notation "𝐤𝐭" x:max t:max => ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + t
/-- The closed text of the data of the root. -/
local notation "𝐭𝐃" x:max r:max tT:max => (rd x r tT).tD
/-- A tuple of the table of an input carried to the closed text of the data of the root. -/
local notation "𝐳𝐃" hT:max z:max => plusFoldTupleD X H.concrete rd hT z
/-- The keys of the expansion of a record. -/
local notation "𝐤𝐓" r:max => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r
/-- The keys of the disc of the root with seams. -/
local notation "𝐤𝐃" r:max root:max => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root
/-- The key with names of an entry from the variables of its local tensor. -/
local notation "𝐤𝐞𝐲" x:max r:max root:max tT:max p:max atoms:max ti:max rest:max =>
  c1KeyT X atoms ti ((entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) p).map
    (c1VarIdxT (𝐤𝐓 r) (𝐤𝐃 r root) (PlusClosedText.ps tT).length) ++ rest)

/-- The letters of the expansion. -/
local notation "𝐥𝐨" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The arrangement items of a body. -/
local notation "𝐚" r:max b:max => arrBodyItems (concreteCat X) (Record.program r) 𝐥𝐨 b
/-- The bridge read through the keys at a closed disc of the root. -/
local notation "𝐁𝐫" r:max root:max tT:max tD:max => plusRunBridge' (plusSeamCands X)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
  (fun _ => plusFillTuple (PlusDiscText.hE tD) (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)

set_option maxHeartbeats 200000000 in
/-- **The names read off the label of the key of an entry of Rule 1 at its listed turns are the names of the closed text
of the data of the root** (Lemma 14.50, the clause of the names in the premise `hprog` of `plusC1D_entry_some`), on the
domain, when they are at every closed disc of the root with seams with one start, at the tuples of `Inv` of the
expansion carried by the bridge read through the keys. -/
theorem plusC1_hnm_entry
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : ℕ)
    (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (key : PlusPairKey X) (hkey : ((plusNkP X ep isA c1KeyP).run x).getD t ([], []) = key)
    (hMl : key.2.length ≤ M) (nameF : Fin r' → ℕ → Fin (textLabelCount 𝐓𝐃)) (wc js : List ℕ)
    (hN : ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
      ∀ zT : plusTextTupleOf tT.hE,
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT → ∀ m ∈ js,
          nameF (plusPairLab X r tT.hE words hKp hM h12 (hidR X (plusHidR X x₀) r tT) key zT) (wc.getD m 0) =
            plusTextHidOf (runWs X Cp r) tD.hE ((𝐁𝐫 r root tT tD).tuple zT) (wc.getD m 0)) :
    ∀ z, plusFoldDom X H.concrete words x z → ∀ m ∈ js,
      (fun l m => nameF l (wc.getD m 0)) (𝐋𝐌 x (𝐤𝐭 x t) z) m =
        plusHidOn X r (𝐭𝐃 x r tT) (𝐳𝐃 hT z) (wc.getD m 0) := by
  intro z hz m hm
  show nameF (𝐋𝐌 x (𝐤𝐭 x t) z) (wc.getD m 0) = _
  rw [plusLabMapH_eq_plusPairLab X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK _ _ hT t
    (by rw [hkey]; exact hMl) z, hkey]
  obtain ⟨tD, hroot, hone, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
    (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI))
    (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) h tT
  have hzT := (plusFoldDom_seam X H.concrete words hT z).mp hz
  have key' : ∀ R : PlusRootRead X r tT, R = plusRootReadRun X (plusSeamCands X)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
      (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
      (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
      (fun _ _ => textLabelCode 𝐓𝐃 1) →
      nameF (plusPairLab X r tT.hE words hKp hM h12 (hidR X (plusHidR X x₀) r tT) key
          (plusFoldTupleT X H.concrete hT z)) (wc.getD m 0) =
        plusHidOn X r R.tD (R.B.tuple (plusFoldTupleT X H.concrete hT z)) (wc.getD m 0) := by
    rintro R rfl
    exact hN tD hroot hone _ hzT m hm
  exact key' _ hrd

set_option maxHeartbeats 200000000 in
/-- **The numbers of the front at the legs of an entry of Rule 1 are read off the label of its key** (Lemma 14.50, the
clause of the numbers in the premise `hprog` of `plusC1D_entry_some`), on the domain, when they are at every closed
disc of the root with seams with one start, at the tuples of `Inv` of the expansion carried by the bridge read through
the keys, at the front variables of the key. -/
theorem plusC1_hnum_entry
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (key : PlusPairKey X) (hkey : ((plusNkP X ep isA c1KeyP).run x).getD t ([], []) = key)
    (hMl : key.2.length ≤ M) (numOf : Fin r' → ℕ → ∀ a, Fin ((plusRD X (routeTyping X) (concExtra X)).readerCount a))
    (hN : ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
      ∀ zT : plusTextTupleOf tT.hE,
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT →
        ∀ m ∈ c1LegPosE (𝐚 r b) [[]],
          (fun a => plusPresNum (runWs X Cp r) tD.hE (plusTextHidOf (runWs X Cp r) tD.hE) ((𝐁𝐫 r root tT tD).tuple zT)
            ((plusKeyFrontVars X r tD.E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) (𝐋𝐭 x t ht).2.1).getD m 0) a) =
            numOf (plusPairLab X r tT.hE words hKp hM h12 (hidR X (plusHidR X x₀) r tT) key zT) m) :
    ∀ z, plusFoldDom X H.concrete words x z → ∀ m ∈ c1LegPosE (𝐚 r b) [[]],
      plusSeamFrZ X (Cp := Cp) r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z) m = numOf (𝐋𝐌 x (𝐤𝐭 x t) z) m := by
  intro z hz m hm
  rw [plusLabMapH_eq_plusPairLab X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK _ _ hT t
    (by rw [hkey]; exact hMl) z, hkey]
  obtain ⟨tD, hroot, hone, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
    (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI))
    (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) h tT
  have hzT := (plusFoldDom_seam X H.concrete words hT z).mp hz
  have key' : ∀ R : PlusRootRead X r tT, R = plusRootReadRun X (plusSeamCands X)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
      (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
      (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
      (fun _ _ => textLabelCode 𝐓𝐃 1) →
      plusSeamFrZ X (Cp := Cp) r R.tD (𝐋𝐭 x t ht) (R.B.tuple (plusFoldTupleT X H.concrete hT z)) m =
        numOf (plusPairLab X r tT.hE words hKp hM h12 (hidR X (plusHidR X x₀) r tT) key
          (plusFoldTupleT X H.concrete hT z)) m := by
    rintro R rfl
    exact hN tD hroot hone _ hzT m hm
  exact key' _ hrd

end SymPlGH.Paper.Section14Record
