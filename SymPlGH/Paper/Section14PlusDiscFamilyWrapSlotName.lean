module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapSlot
public import SymPlGH.Paper.Section14PlusCupNameIdentity
public import SymPlGH.Paper.Section14PlusGateChains
public import SymPlGH.Paper.Section14PlusOneStartLabel
public import SymPlGH.Paper.Section14PlusHidValue

/-!
# The name at a turn of a labelled occurrence (Lemma 14.36)

An arc from a start to the occurrence gives the chain required at its turn.
Share steps collapse because a single turn has a unique carrier.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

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

local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => runWs X Cp r
local notation "𝐜𝐭" => runText X Cp r
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
local notation "𝐯𝐬" => varLetters (𝐜𝐭) 0 0
local notation "𝐜𝐡" => LetterChainOK (𝐰) (plusPasses (𝐰)) (𝐜𝐭)
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))

set_option maxHeartbeats 8000000

/-- Decoding a prescribed number at any turn returns its hidden name. -/
theorem plusWrapSlot_at_turn (r : Record) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (dflt : 𝐃𝐟)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    (a : Fin (𝐔).letters) (l : Equiv.Perm (ClassVariant D DL DR C))
    {m : ℕ} (hm : m < (𝐰𝐜).length)
    (hk : (𝐓𝐋𝐔).kindAt 1 t.E (𝐰𝐜)[m] = .reader ((𝐓𝐋𝐔).lo l a)) :
    (plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (𝐰𝐜)[m] a).val =
      (plusRouteHid X r t z (𝐰𝐜)[m]).val :=
  plusWrapSlot_hidden X r t words dflt hz a l
    (readSlots_lt _ _ (plusWordCoords_sub_readSlots X _ _ _ _ t.hE _ (List.getElem_mem hm)))
    (plusWrapSlot_off_vars X r t (List.getElem_mem hm)) hk

/-- A share step of this text stays at its unique carrier, so it can be erased. -/
theorem plusWrapSlot_unshare (r : Record) (t : PlusClosedText X Cp r)
    {e x₀ : ℕ × ℕ} {s₀ : List (Option FlowStep × Bool)}
    (he : LetterChainS (fun _ => true) (𝐗) (𝐰) (𝐜𝐮) (plusPasses (𝐰)) plusTabTurns (𝐜𝐭) e s₀ x₀) :
    ∃ s, (𝐜𝐡) e s x₀ := by
  induction s₀ generalizing e with
  | nil => exact ⟨[], he⟩
  | cons b s ih =>
    rcases b with ⟨_|st, d⟩
    · obtain ⟨y, ⟨k, he', hy, _⟩, h⟩ := he
      obtain rfl := plusOneStart_carrier X t.hE he' hy
      exact ih h
    · cases d
      · obtain ⟨y, hj, h⟩ := he
        obtain ⟨u, hu⟩ := ih h
        exact ⟨(st, false) :: u, y, hj, hu⟩
      · obtain ⟨y, hj, h⟩ := he
        obtain ⟨u, hu⟩ := ih h
        exact ⟨(st, true) :: u, y, hj, hu⟩

/-- A turn at a labelled leaf has the actual occurrence name. -/
theorem plusWrapSlot_name {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (dflt : 𝐃𝐟)
    (xz : ((𝐃).sortFrame (le_refl _) Finset.univ).Slot)
    (hO : PlusOneStart X (𝐰) (𝐜𝐭)) {m : ℕ} (hm : m < (𝐰𝐜).length)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y)
    (hcar : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, m) ∈ (𝐓𝐬))
    {z : PlusTextTuple X r t}
    (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z) :
    ∃ a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters,
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 (runText X Cp r) 0 (blockLetter (runWs X Cp r) Y (Record.occOf 𝐂 𝐊 r xo) 0) a' ∧
      ∃ h' : (plusHiddenName (runWs X Cp r) t.hE (plusDiscTurns (runWs X Cp r) t.hE) z (𝐰𝐜)[m]).val <
          (plusTDatum X (routeTyping X) (concExtra X)).slots
            ((plusTDatum X (routeTyping X) (concExtra X)).letterSort a'),
        listHom (concHτ X).act (concHτ X).mul
            ((𝐃𝐠).aOcc (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
              (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
                (List.ofFn (plusCodes (runWs X Cp r) t.hE z))) Y xo.1 xo.2)
            (plusNu X r t.hE words dflt (plusStS X r t.hE words xz) Y z) =
          ⟨(plusTDatum X (routeTyping X) (concExtra X)).letterSort a',
            ⟨(plusHiddenName (runWs X Cp r) t.hE (plusDiscTurns (runWs X Cp r) t.hE) z (𝐰𝐜)[m]).val, h'⟩⟩ := by
  obtain ⟨x0, hx0⟩ : ∃ x0, ((𝐃𝐠).path Y).head? = some x0 := by
    cases eq : (𝐃𝐠).path Y with
    | nil => exact absurd hxo (by simp [eq])
    | cons a l => exact ⟨a, rfl⟩
  obtain ⟨x₀, _, hv, s, hs, _⟩ :=
    leaf_name_seed X S h (List.ofFn (plusCodes (𝐰) t.hE z)) hY hlab hx0 hxo
  obtain ⟨e, s₀, he, hend⟩ := hO.2 x₀ _ hv
  obtain ⟨s', hs'⟩ := plusWrapSlot_unshare X r t he
  have hx := letterChainOK_cat (𝐰) (plusPasses (𝐰)) (𝐜𝐭) s' s _ _ _ hs' hs
  have hex : ∃ (p : ℕ × List (FlowStep × Bool)) (y₀ y₁ : ℕ × ℕ),
      (y₀, p.1) ∈ (𝐯𝐬) ∧ (𝐜𝐡) y₀ p.2 y₁ ∧ (y₁, m) ∈ (𝐓𝐬) :=
    ⟨(_, s), x₀, _, hv, hs, hcar⟩
  have hp : plusChainAt X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭) m = some (Classical.choose hex) := by
    unfold plusChainAt
    rw [dite_eq_left hex]
  have hnd : (𝐰𝐜).Nodup := nodup_wordCoords (𝐗) (𝐰) (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup (𝐗) _ (𝐰) g) (𝐜𝐭) t.hE
  have hd : 0 < textLabelCount (𝐃) := Nat.zero_lt_of_lt (textLabelCode (𝐃) 1).isLt
  refine plusHiddenName_eq_aOcc_nu X S h t.hE words dflt xz
    (concTablesPassC (Option.isSome_iff_exists.mpr ⟨_, t.hE⟩)) hd hm
    (hnd.idxOf_getElem m hm) hm hp hY hlab hx0 hxo
    (fun _ hc => plusOneStart_carrier X t.hE hc hcar) hO.1 hz hx ?_
  intro d₁ d₂ h₁ h₂ h₃ h₄ h₅ h₆
  rw [hend d₁ d₂ h₁ h₂ h₃ h₄ h₅ h₆]
  exact ⟨rfl, rfl, rfl⟩


end SymPlGH.Paper.Section14Record
