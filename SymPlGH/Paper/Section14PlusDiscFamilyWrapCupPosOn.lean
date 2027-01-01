module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPos
public import SymPlGH.Paper.Section14PlusClosedTextOn

/-!
# The turn coordinates of a wrap by one letter at its position, at a closed text

As `Section14PlusDiscFamilyWrapCupPos`, at a closed text `t : ClosedTextOn X ws c` (over the program of the record for
the wrap): `plusTurnSlot_of_get_on`, `plusWrap1_cup_positions_on`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit

section Concrete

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

local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => ws
local notation "𝐜𝐭" => c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
    (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐰𝐜" => wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (𝐜𝐭)
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
local notation "𝐇𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)

/-- The bound, first-index and carrier hypotheses for one reader, given its location. -/
theorem plusTurnSlot_of_get_on {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c)
    {m j : ℕ} {a : ℕ × ℕ} (hj : (𝐰𝐜)[m]? = some j) (ha : (a, m) ∈ (𝐓𝐬)) :
    ∃ hm : m < (𝐰𝐜).length, (𝐰𝐜)[m] = j ∧ (𝐰𝐜).idxOf (𝐰𝐜)[m] = m ∧
      m < nTurns (𝐗) (𝐰) (𝐜𝐮) (𝐜𝐭) ∧ (∀ b, (b, m) ∈ (𝐓𝐬) → b = a) := by
  obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.mp hj
  have hn : (𝐰𝐜).Nodup := nodup_wordCoords (𝐗) (𝐰) (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup (𝐗) _ (𝐰) g) (𝐜𝐭) t.hE
  refine ⟨hm, he, hn.idxOf_getElem m hm, hm, ?_⟩
  intro b hb
  rw [(turnLetters_carriers (𝐜𝐭) 0 0 t.hE).1] at ha hb
  exact cupPos_carrier_unique ha hb

set_option maxHeartbeats 2000000 in
/-- The two turn coordinates in a one-letter wrap at its actual position in the text.
They are consecutive in the list of turns and are carried by the same leaf letter. -/
theorem plusWrap1_cup_positions_on {r : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r.program)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {x : Letter}
    (hk : k.1 = .wrap [] [x] (.ident [x]) da) (hx : x ∈ (concreteCat X).letters)
    (hp : compressedSub (𝐜𝐭) k.2.1 = some (plusKeyFlat X r k)) :
    ∃ m : ℕ, (𝐰𝐜)[m]? = some (offAt t.E k.2.1 + 13) ∧ (𝐰𝐜)[m+1]? = some (offAt t.E k.2.1 + 16) ∧
      ((compressedBase (𝐜𝐭) k.2.1 0 + 1, 0), m) ∈ (𝐓𝐬) ∧
      ((compressedBase (𝐜𝐭) k.2.1 0 + 1, 0), m+1) ∈ (𝐓𝐬) := by
  unfold plusKeyFlat at hp
  rw [hk] at hp
  have hw : portWordAt (𝐰) ((concreteCat X).leafAddr r.program x, false) = [x] := by
    rw [hws]
    simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r.program x hx]
  let C := concreteCat X
  let W := r.program
  let i : Letter → CExpr (plusRD X (routeTyping X) (concExtra X)).signature :=
    fun y => .identity (C.leafAddr W y, false)
  change compressedSub (𝐜𝐭) k.2.1 = some
    (.comp (.tensor (.identity (C.emptyAddr W, false)) (.cup (C.leafAddr W x, false)))
      (.comp (.tensor (i x) (i (dualLetter x)))
        (.tensor (i x) (.tensor (flatten C W (da.term (plusKinds C W))) (i (dualLetter x)))))) at hp
  exact ⟨_, compressedSub_cup_pair (X := 𝐗) (𝐇𝐝) plusTabTurns hw hp t.hE⟩

end Concrete

end SymPlGH.Paper.Section14Record
