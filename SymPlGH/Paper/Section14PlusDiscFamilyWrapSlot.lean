module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeys
public import SymPlGH.Paper.Section14PlusKeyFacts
public import SymPlGH.Paper.Section14PlusColourCoords

/-!
# The slot at a wrap front (Lemma 14.36)

The rightmost letter of a one-letter wrap is the dual, at the lift past that dual.
At a turn of the text the number prescribed for this letter is the hidden name itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record LiftedLetters
open SymPlGH.Record.Direct
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured SymPlGH.Paper.StepsDirections
open PlanarCounting.Statement (ExactFieldPresentation)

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

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐋" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐀" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)

variable (r : Record) (t : PlusClosedText X Cp r)

set_option maxHeartbeats 4000000

/-- The reader at any selected letter of a front is at its left lift past the suffix. -/
theorem plusWrapSlot_reader (ρ : Equiv.Perm 𝐕) (ls : List (Fin (𝐔).letters)) (a : Fin (𝐔).letters)
    (rs : List (Fin (𝐔).letters)) (fv : List ℕ)
    (hfront : PlusFrontVarsKinds X r t ρ (ls ++ a :: rs) fv) :
    fv.getD ls.length 0 < Expr.arity t.E ∧
    (𝐓𝐋𝐔).kindAt 1 t.E (fv.getD ls.length 0) =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] (leftLift (𝐓𝐋𝐔).σ rs ρ)) a) := by
  rw [plusFrontVarsKinds_iff] at hfront
  have h := ((frontKinds_append _ _ _).mp hfront).2
  rw [FrontKinds] at h
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero] using And.intro h.1 h.2.1

/-- The turn coordinates of the closed text avoid the variable coordinates. -/
theorem plusWrapSlot_off_vars {j : ℕ} (hj : j ∈ 𝐰𝐜) : j ∉ t.ps := by
  intro hp
  refine disjoint_vars_wordCoords (runWs X Cp r) (fun J hJ _ _ h' p hp => ?_) (runText X Cp r) t.hE j hp hj
  exact readSlots_lt _ p (by rwa [plusWp_eq_readSlots X (routeTyping X) (concExtra X) (runWs X Cp r) J hJ h'] at hp)

local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X))
    (runWs X Cp r) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words).code s))

/-- At any hidden reader the prescribed number is the name, since that name fits in the reader. -/
theorem plusWrapSlot_hidden (words : List GroupWordNode) (dflt : 𝐃𝐟)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X))
      (runWs X Cp r) t.hE words z) (a : Fin (𝐔).letters) (l : Equiv.Perm 𝐕)
    {j : ℕ} (hj : j < Expr.arity t.E) (hn : j ∉ t.ps)
    (hk : (𝐓𝐋𝐔).kindAt 1 t.E j = .reader ((𝐓𝐋𝐔).lo l a)) :
    (plusPresNum (runWs X Cp r) t.hE (plusRouteHid X r t) z j a).val = (plusRouteHid X r t z j).val := by
  obtain ⟨_, _, hs⟩ := plusRouteHid_named X r t dflt j hj hn _ hk
  obtain ⟨i, hi, _⟩ := hs z hz
  have hlt : (plusRouteHid X r t z j).val < (𝐔).readerCount a := by
    rw [hi, ← plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) l a]
    exact i.isLt
  unfold plusPresNum
  rw [plusRootPres_hidden (plusRouteHid X r t) z (by rwa [exists_get_iff_mem]) hk]
  simp only [Option.map_some, Option.getD_some, decSlot, hlt, dite_true]

local notation "𝐢" => [x].length + (d.front (𝐊 r)).length
local notation "𝐚" => (𝐋) (dualLetter x)
local notation "𝐀𝐝" => (𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐚] ρ) 𝐚

variable (ρ : Equiv.Perm 𝐕) {u : Word} {χ : Term Letter 𝐀} (x : Letter) (d : Disc Letter 𝐀)
  (fv : List ℕ)
  (hfront : PlusFrontVarsKinds X r t ρ (((Disc.wrap u [x] χ d).front (𝐊 r)).map
    (plusX X (routeTyping X) (concExtra X)).letterOf) fv)

include hfront in
/-- The last front position of the wrap is the dual at its lift. -/
theorem plusWrapSlot_front :
    fv.getD (𝐢) 0 < Expr.arity t.E ∧ (𝐓𝐋𝐔).kindAt 1 t.E (fv.getD (𝐢) 0) = .reader (𝐀𝐝) := by
  let ls := ([x] ++ d.front (𝐊 r)).map (𝐋)
  have hls : ls.length = 𝐢 := by simp only [ls, List.length_map, List.length_append]
  have h : PlusFrontVarsKinds X r t ρ (ls ++ [𝐚]) fv := by
    rw [Disc.front, ← List.append_assoc, List.map_append] at hfront
    exact hfront
  have hr := plusWrapSlot_reader X r t ρ ls (𝐚) [] fv h
  rw [hls, leftLift_nil] at hr
  exact hr

variable {m : ℕ} (hm : m < (𝐰𝐜).length) (hcoord : fv.getD (𝐢) 0 = (𝐰𝐜)[m])

include hfront hm hcoord in
/-- The typed reader of a turn at the right edge of a one-letter wrap. -/
theorem plusWrapSlot_kind :
    (𝐓𝐋𝐔).kindAt 1 t.E (𝐰𝐜)[m] = .reader (𝐀𝐝) := by
  rw [← hcoord]
  exact (plusWrapSlot_front X r t ρ x d fv hfront).2

include hfront hm hcoord in
/-- The slot in the one-letter rule is the hidden name at that turn. -/
theorem plusWrapSlot_val (words : List GroupWordNode) (dflt : 𝐃𝐟)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X))
      (runWs X Cp r) t.hE words z) :
    (plusFrontVarNums X r t (plusRouteHid X r t) fv z (𝐢) (𝐚)).val =
      (plusRouteHid X r t z (𝐰𝐜)[m]).val := by
  unfold plusFrontVarNums
  rw [hcoord]
  obtain ⟨hj, hk⟩ := plusWrapSlot_front X r t ρ x d fv hfront
  rw [hcoord] at hj hk
  exact plusWrapSlot_hidden X r t words dflt hz _ _ hj
    (plusWrapSlot_off_vars X r t (List.getElem_mem _)) hk


end SymPlGH.Paper.Section14Record
