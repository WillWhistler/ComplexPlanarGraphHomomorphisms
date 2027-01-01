module

public import SymPlGH.Paper.Section14PlusHidSearch
public import SymPlGH.Paper.Section14PlusHiddenNameChains
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubCarriers
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubBranch
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubTurnsIn
public import SymPlGH.Paper.Section14PlusOneStart

/-!
# The name of the run at a turn coordinate along the chain of the search (Lemma 14.55 (b), Lemmas 14.23, 14.47)

The name of the run at a turn coordinate of the root (`plusHiddenName` of the turns of the chains, `plusDiscTurns`) is
the slot of a variable of the text moved along a chain of letters from its reader to a letter carrying the coordinate.
The carrier of a coordinate is unique (`plusCarrier_unique`). When every run has one start, a reader of a variable
of the text (two readers joined to carriers of one coordinate are one letter, and the run through a
reader has an end meeting at most one dart), the variable and the move along the chain do not depend on the chain
(`plusChainTransport_eq_of_end`). So the name at a coordinate is read along the chain found by the search
(`plusHidVal`, `plusHidVal_eq`), when the search finds a chain wherever there is one.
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

/-! ## One move along the chains from a letter of at most one dart -/

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {ρ : H} {c : CExpr R₀.signature} {y : List (Fin d)}

/-- **Two chains of letters from a letter reached from an end of the run carry one move**: when the letter `e` meets at
most one dart to other letters, two chains between two letters, the first reached from `e` by a chain with share steps,
have the same move. -/
theorem chainTransport_eq_of_end
    (hcl : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      plusPasses ws l s t j → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length)
    {e : ℕ × ℕ}
    (hend : ∀ d₁ d₂ : ChainDart, chainDartOK (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c d₁ →
      chainDartOK (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c d₂ → d₁.1 = e → d₂.1 = e →
      d₁.2.2 ≠ e → d₂.2.2 ≠ e → d₁ = d₂)
    {x z : ℕ × ℕ} {s₀ : List (Option FlowStep × Bool)}
    (hx : LetterChainS (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c e s₀ x)
    {s s' : List (FlowStep × Bool)} (hs : LetterChainOK ws (plusPasses ws) c x s z)
    (hs' : LetterChainOK ws (plusPasses ws) c x s' z) :
    chainTransport T code act inProgram outP X ws ρ c y s = chainTransport T code act inProgram outP X ws ρ c y s' := by
  rw [← chainTransportS_embed, ← chainTransportS_embed]
  exact chainTransportS_eq (sm := fun _ => true) (letterCup := letterCup) (tabTurns := tabTurns) hcl e
    (fun v _ _ => pubDegree hcl v)
    (fun d₁ d₂ h₁ h₂ h₃ h₄ h₅ h₆ => by rw [hend d₁ d₂ h₁ h₂ h₃ h₄ h₅ h₆]; exact ⟨rfl, rfl, rfl⟩) hx
    (letterChainS_embed (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c s x z hs)
    (letterChainS_embed (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c s' x z hs')

end Generic

/-! ## At the expansion -/

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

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
/-- The letters carrying the turn coordinates. -/
local notation "𝐓𝐋" => turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0

variable {X R ex}
variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

include hE in
/-- **The carrier of a turn coordinate is unique**: the coordinates are numbered leaf by leaf and every leaf carries
each of its coordinates by one letter. -/
theorem plusCarrier_unique {x x' : ℕ × ℕ} {k : ℕ} (h : (x, k) ∈ 𝐓𝐋) (h' : (x', k) ∈ 𝐓𝐋) : x = x' := by
  obtain ⟨p, e, tbE, he, h1, h2⟩ := turnsIn_carrier_leaf (U := fun _ => True) c 0 0
    (plusTurnsIn X R ex ws (𝐜𝐮) (fun _ => True) c 0 0 hE) x x' k h h' trivial trivial
  obtain ⟨hc1, hc2⟩ := leaf_not_comp c 0 _ he
  refine leafTurnsInj_of e hc1 hc2 (fun l s t _ q q' hq hq' _ => ?_) tbE p x x' k h1 h2
  simp only [plusTabTurns, List.mem_singleton] at hq hq'
  rw [hq, hq']

variable (ws c) in
/-- **The carrier of a turn coordinate**: the first letter carrying it. -/
def plusHidCarrier (m : ℕ) : Option (ℕ × ℕ) := ((𝐓𝐋).find? fun e => e.2 == m).map Prod.fst

theorem plusHidCarrier_spec {m : ℕ} {x : ℕ × ℕ} (h : plusHidCarrier ws c m = some x) : (x, m) ∈ 𝐓𝐋 := by
  unfold plusHidCarrier at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some he
  have he2 : e.2 = m := by simpa using List.find?_some he
  rw [← he2]
  exact hm

theorem plusHidCarrier_isSome {m : ℕ} {x : ℕ × ℕ} (h : (x, m) ∈ 𝐓𝐋) : (plusHidCarrier ws c m).isSome := by
  unfold plusHidCarrier
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨(x, m), h, by simp⟩

variable (ws c) in
/-- **The name of the run at the turn coordinate `m` along the chain of the search**: the slot of the variable of the
chain moved along it, `0` without a carrier or a chain. -/
def plusHidTurn (fuel : ℕ) (y : List (Fin 𝐝)) (hd : 0 < 𝐝) (m : ℕ) : Fin 𝐝 :=
  match plusHidCarrier ws c m with
  | none => ⟨0, hd⟩
  | some x₁ =>
      match hidWalk ws c fuel x₁ with
      | none => ⟨0, hd⟩
      | some (v, steps) => ⟨𝐂𝐓 y (steps.map StartStep.flow) (slotVal y v) % 𝐝, Nat.mod_lt _ hd⟩

variable (ws c) in
/-- **The name of the run at the turn coordinate of index `m` along the chains of the search**: the name along the
chain of the search at a turn index, the code of `1` at the other indices. -/
def plusHidVal (fuel : ℕ) (y : List (Fin 𝐝)) (m : ℕ) : Fin 𝐝 :=
  if hd : 0 < 𝐝 then
    if m < nTurns (plusX X R ex) ws (𝐜𝐮) c then plusHidTurn ws c fuel y hd m else 𝐜𝐨𝐝𝐞 1
  else 𝐜𝐨𝐝𝐞 1

theorem plusChainAt_none {m : ℕ} (h : plusChainAt X R ex ws c m = none) {x₀ x₁ : ℕ × ℕ} {v : ℕ}
    {s : List (FlowStep × Bool)} (hv : (x₀, v) ∈ varLetters c 0 0) (hs : LetterChainOK ws (plusPasses ws) c x₀ s x₁)
    (ht : (x₁, m) ∈ 𝐓𝐋) : False := by
  unfold plusChainAt at h
  rw [dif_pos ⟨(v, s), x₀, x₁, hv, hs, ht⟩] at h
  cases h

include hE in
/-- **The name of the run at a turn index is read along the chain of the search** (Lemma 14.55 (b), Lemmas 14.23
and 14.47): when every run has one start and the search finds a chain to every letter joined to a reader of a
variable, the turn of the chains at every index and every tuple is the name along the chain of the search. -/
theorem plusHidVal_eq_of (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c)
    (hone₁ : ∀ (x₀ x₀' x₁ x₁' : ℕ × ℕ) (v v' m : ℕ) (s s' : List (FlowStep × Bool)), (x₀, v) ∈ varLetters c 0 0 →
      (x₀', v') ∈ varLetters c 0 0 → LetterChainOK ws (plusPasses ws) c x₀ s x₁ →
      LetterChainOK ws (plusPasses ws) c x₀' s' x₁' → (x₁, m) ∈ 𝐓𝐋 → (x₁', m) ∈ 𝐓𝐋 → x₀ = x₀')
    (hone₂ : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters c 0 0 → ∃ (e : ℕ × ℕ) (s₀ : List (Option FlowStep × Bool)),
      LetterChainS (fun _ => true) (plusX X R ex) ws (𝐜𝐮) (plusPasses ws) plusTabTurns c e s₀ x₀ ∧
      ∀ d₁ d₂ : ChainDart, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e → d₁ = d₂) {fuel : ℕ}
    (hcomp : ∀ (x₀ x₁ : ℕ × ℕ) (v : ℕ) (s : List (FlowStep × Bool)), (x₀, v) ∈ varLetters c 0 0 →
      LetterChainOK ws (plusPasses ws) c x₀ s x₁ → (hidWalk ws c fuel x₁).isSome)
    (z : 𝒵) (m : ℕ) :
    plusHidVal ws c fuel (List.ofFn (plusCodes ws hE z)) m = ((plusDiscTurns ws hE z)[m]?).getD (𝐜𝐨𝐝𝐞 1) := by
  unfold plusHidVal plusDiscTurns
  by_cases hd : 0 < 𝐝
  swap
  · rw [dif_neg hd, dif_neg hd]; rfl
  rw [dif_pos hd, dif_pos hd]
  by_cases hm : m < nTurns (plusX X R ex) ws (𝐜𝐮) c
  swap
  · rw [if_neg hm, List.getElem?_eq_none (by simpa using (not_lt.mp hm))]
    rfl
  rw [if_pos hm, List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.getD_some]
  set y := List.ofFn (plusCodes ws hE z)
  unfold plusHidTurn
  cases hp : plusChainAt X R ex ws c m with
  | none =>
      simp only
      cases hx : plusHidCarrier ws c m with
      | none => rfl
      | some x₁ =>
          simp only
          cases hw : hidWalk ws c fuel x₁ with
          | none => rfl
          | some w =>
              obtain ⟨v, steps⟩ := w
              obtain ⟨x₀, hv, hs⟩ := hidWalk_sound ws hw
              exact (plusChainAt_none hp hv hs (plusHidCarrier_spec hx)).elim
  | some p =>
      simp only
      obtain ⟨x₀', x₁', hv', hch', ht'⟩ := plusChainAt_spec hp
      obtain ⟨x₁, hx⟩ := Option.isSome_iff_exists.mp (plusHidCarrier_isSome (ws := ws) (c := c) ht')
      have hx₁ := plusHidCarrier_spec hx
      have e₁ : x₁' = x₁ := plusCarrier_unique (hE := hE) ht' hx₁
      rw [e₁] at hch'
      obtain ⟨⟨v, steps⟩, hw⟩ := Option.isSome_iff_exists.mp (hcomp x₀' x₁ p.1 p.2 hv' hch')
      obtain ⟨x₀, hv, hs⟩ := hidWalk_sound ws hw
      simp only [hx, hw]
      have e₀ : x₀ = x₀' := hone₁ x₀ x₀' x₁ x₁ v p.1 m _ _ hv hv' hs hch' hx₁ hx₁
      subst e₀
      have ev : v = p.1 := varLetters_unique c 0 0 hv hv'
      subst ev
      obtain ⟨e, s₀, he, hend⟩ := hone₂ x₀ _ hv
      have := chainTransport_eq_of_end (T := 𝐓𝐋𝐔) (code := 𝐜𝐨𝐝𝐞) (act := plusAct X R ex)
        (inProgram := inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outP := outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (ρ := 1)
        (y := List.ofFn (plusCodes ws hE z)) (plusTables_hcl hpass) hend he hs hch'
      exact Fin.ext (by simp only [this])

include hE in
/-- **The turn of the chains at a turn index is the name of the run at the turn coordinate of that index**: the turn
coordinates are distinct. -/
theorem plusDiscTurns_getD_eq (z : 𝒵) {m : ℕ} (hm : m < (𝐰𝐜).length) :
    ((plusDiscTurns ws hE z)[m]?).getD (𝐜𝐨𝐝𝐞 1) = plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m] := by
  have hnd : (𝐰𝐜).Nodup := nodup_wordCoords (plusX X R ex) ws (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup (plusX X R ex) _ ws g) c hE
  unfold plusHiddenName
  rw [hnd.idxOf_getElem]

end Plus

section Route

open SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) ws hE) j) → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X)) (plusWp X (routeTyping X) (concExtra X) ws) c
/-- The move along a chain of letters of the text at a text tuple. -/
local notation "𝐂𝐓" => chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X (routeTyping X) (concExtra X)) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws)
  (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws) (plusX X (routeTyping X) (concExtra X)) ws 1 c
/-- The darts of the chains of letters of the text. -/
local notation "𝐨𝐤" => chainDartOK (fun _ => true) (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) (plusPasses ws) plusTabTurns c
/-- The letters carrying the turn coordinates. -/
local notation "𝐓𝐋" => turnLetters (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) plusTabTurns c 0 0

variable {X}
variable {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
  {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  {hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (⟨[], [], E⟩, ps)}

include hE in
/-- **The name of the run at a turn index is read along the chain of the search** (Lemma 14.55 (b), Lemmas 14.23
and 14.47): when every run has one start (`PlusOneStart`) and the search finds a chain to every letter joined to a
reader of a variable, the turn of the chains at every index and every tuple is the name along the chain of the
search. -/
theorem plusHidVal_eq (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws c)
    (hone : PlusOneStart X ws c) {fuel : ℕ}
    (hcomp : ∀ (x₀ x₁ : ℕ × ℕ) (v : ℕ) (s : List (FlowStep × Bool)), (x₀, v) ∈ varLetters c 0 0 →
      LetterChainOK ws (plusPasses ws) c x₀ s x₁ → (hidWalk ws c fuel x₁).isSome)
    (z : 𝒵) (m : ℕ) :
    plusHidVal ws c fuel (List.ofFn (plusCodes ws hE z)) m = ((plusDiscTurns ws hE z)[m]?).getD (𝐜𝐨𝐝𝐞 1) :=
  plusHidVal_eq_of (hE := hE) hpass hone.1 hone.2 hcomp z m

end Route

end SymPlGH.Paper.Section14Record
