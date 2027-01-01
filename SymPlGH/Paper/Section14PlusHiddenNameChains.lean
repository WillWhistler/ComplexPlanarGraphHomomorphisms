module

public import SymPlGH.Paper.Section14DiscHiddenTurns
public import SymPlGH.Paper.Section14RecordPlusEntryPubWalkDegree

/-!
# The name of the run at a turn of the root along any chain from its reader (Lemma 14.55 (b), Lemma 14.23)

At a turn coordinate of the closed expression of the text, the name of the run (`plusHiddenName` of the turns of the
chains, `plusDiscTurns`) is the slot of the variable of the text at the reader of the chain of the coordinate, moved
along that chain (`plusHiddenName_eq_chainAt`). The tables of the text pass (crossings `Y a → a' Y`), so the crossings
continue letters of their sources (`plusTables_hcl`) and the letters meet at most two darts; two chains of letters
between two letters reached from a letter of at most one dart carry one move (`plusChainTransport_eq_of_base`, by
`pubChainTransport_eq`). So when the carrier of the coordinate is reached from such a letter (a letter of an occurrence,
or the first letter of the target of a table), the name of the run is the slot of the variable moved along any chain
from its reader to the carrier (`plusHiddenName_eq_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X R ex) (plusWp X R ex ws) c
/-- The move along a chain of letters of the text at a text tuple. -/
local notation "𝐂𝐓" => chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
  (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c
/-- The darts of the chains of letters of the text. -/
local notation "𝐨𝐤" => chainDartOK (fun _ => true) (plusX X R ex) ws (𝐜𝐮) (plusPasses ws) plusTabTurns c
/-- The moves of the darts of the chains of letters of the text at a text tuple. -/
local notation "𝐝𝐰" => chainDartW (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
  (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

/-- **The crossings of a text whose tables pass continue letters of their sources**: at a table `Y a → a' Y`, a
travelling letter `j ≥ 1` of the target continues the letter `j - 1 < |Y a|` of the source. -/
theorem plusTables_hcl (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c) :
    ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      plusPasses ws l s t j → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length := by
  intro o l s t j hm hj hp
  obtain ⟨Y, a, a', hs, ht, -, -⟩ := hpass o l s t hm
  have hlen : (portWordAt ws s).length = (portWordAt ws t).length := by
    rw [hs, ht]
    simp
  rw [hp.2]
  omega

/-- **Two chains of letters between two letters carry one move when the second is reached from a letter of at most
one dart** (Lemma 14.47, Lemma 14.23): at a text whose tables pass, two chains from `x₀` to `x₁`, where `x₁` is
reached from a letter `e` meeting at most one dart to other letters, have the same move at every text tuple. -/
theorem plusChainTransport_eq_of_base (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c) (y : List (Fin 𝐝))
    {e : ℕ × ℕ}
    (hbase : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 y) d₁ d₂)
    {x₀ x₁ : ℕ × ℕ} {s₀ : List (FlowStep × Bool)} (hx : LetterChainOK ws (plusPasses ws) c e s₀ x₁)
    {s s' : List (FlowStep × Bool)} (hs : LetterChainOK ws (plusPasses ws) c x₀ s x₁)
    (hs' : LetterChainOK ws (plusPasses ws) c x₀ s' x₁) :
    𝐂𝐓 y s = 𝐂𝐓 y s' := by
  have h := pubChainTransport_eq (plusTables_hcl hpass) hbase hx (letterChainOK_rev (plusPasses ws) c s x₀ x₁ hs)
    (letterChainOK_rev (plusPasses ws) c s' x₀ x₁ hs')
  rw [chainTransport_rev, chainTransport_rev] at h
  exact inv_injective h

set_option maxHeartbeats 4000000 in
/-- **The name of the run at a turn coordinate is the slot of the variable of its chain moved along the chain**
(Lemma 14.55 (b)): at the turn coordinate `(wordCoords …)[m]`, first at its place, with a chain `p` from the reader
of the variable `p.1` to a letter `x₁` carrying it, the name at every tuple is the slot of the variable at the codes of
the tuple moved along `p.2`. -/
theorem plusHiddenName_eq_chainAt (hd : 0 < 𝐝) {m : ℕ} (hm : m < (𝐰𝐜).length) (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m)
    (hmT : m < nTurns (plusX X R ex) ws (𝐜𝐮) c) {p : ℕ × List (FlowStep × Bool)}
    (hp : plusChainAt X R ex ws c m = some p) (z : 𝒵) :
    plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m] =
      ⟨𝐂𝐓 (List.ofFn (plusCodes ws hE z)) p.2 (slotVal (List.ofFn (plusCodes ws hE z)) p.1) % 𝐝,
        Nat.mod_lt _ hd⟩ := by
  refine plusHiddenName_eq _ z hm hfirst ?_
  unfold plusDiscTurns
  rw [dite_eq_left_of_eq_true (eq_true hd), List.getElem?_map, List.getElem?_range hmT]
  simp only [Option.map_some, hp]

set_option maxHeartbeats 4000000 in
/-- **The name of the run at a turn coordinate along any chain from its reader** (Lemma 14.55 (b), Lemma 14.23): at a
turn coordinate `(wordCoords …)[m]`, first at its place, with a chain, there are the reader `x₀` of a variable `v` and
a carrier `x₁` of the coordinate, joined by a chain, such that for every chain `s` from `x₀` to `x₁`, when `x₁` is
reached from a letter `e` of at most one dart, the name at every tuple is the slot of `v` at the codes of the tuple
moved along `s`. -/
theorem plusHiddenName_eq_chain (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c) (hd : 0 < 𝐝) {m : ℕ}
    (hm : m < (𝐰𝐜).length) (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m) (hmT : m < nTurns (plusX X R ex) ws (𝐜𝐮) c)
    {p : ℕ × List (FlowStep × Bool)} (hp : plusChainAt X R ex ws c m = some p) :
    ∃ x₀ x₁ : ℕ × ℕ, (x₀, p.1) ∈ varLetters c 0 0 ∧ LetterChainOK ws (plusPasses ws) c x₀ p.2 x₁ ∧
      (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 ∧
      ∀ (s : List (FlowStep × Bool)), LetterChainOK ws (plusPasses ws) c x₀ s x₁ →
        ∀ (e : ℕ × ℕ) (s₀ : List (FlowStep × Bool)), LetterChainOK ws (plusPasses ws) c e s₀ x₁ →
          ∀ z : 𝒵, (∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
              Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (List.ofFn (plusCodes ws hE z))) d₁ d₂) →
            plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m] =
              ⟨𝐂𝐓 (List.ofFn (plusCodes ws hE z)) s (slotVal (List.ofFn (plusCodes ws hE z)) p.1) % 𝐝,
                Nat.mod_lt _ hd⟩ := by
  obtain ⟨x₀, x₁, hv, hch, ht⟩ := plusChainAt_spec hp
  refine ⟨x₀, x₁, hv, hch, ht, fun s hs e s₀ he z hbase => ?_⟩
  rw [plusHiddenName_eq_chainAt hd hm hfirst hmT hp z,
    plusChainTransport_eq_of_base hpass _ hbase he hch hs]

end SymPlGH.Paper.Section14Record
