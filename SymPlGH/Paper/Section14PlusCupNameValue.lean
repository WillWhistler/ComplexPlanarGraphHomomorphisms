module

public import SymPlGH.Paper.Section14PlusHiddenNameChains

/-!
# The name of the run at a turn of the root along a chain of known move (Lemma 14.47, at the text)

When every letter of the text is reached from the reader of at most one variable (one start per run) and the carrier
`x₁` of a turn coordinate is reached from a letter of at most one dart, the name of the run at the coordinate is the
slot of the variable of the start moved along any chain from its reader to `x₁` (`plusHiddenName_eq_chain`). So a
chain from a reader to `x₁` whose move follows a bijection `Φ` of the global slots from a typed letter `a` of the reader
to a typed letter `a'` of `x₁` gives the name: the slot of `a'` that `Φ` takes the slot of the variable to
(`plusHiddenName_of_pairChain`). This is the form in which the names of Lemma 14.47 (the bijections `a_o`, `b` and of
the leaves) give the names at the turns of the text.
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


set_option maxHeartbeats 4000000 in
/-- **The name of the run at a turn coordinate along a chain of known move** (Lemma 14.47, at the text): at the turn
coordinate `(wordCoords …)[m]`, first at its place, with a chain, carried by the letter `x₁` alone, when every letter is
reached, at the letters carrying one turn coordinate, from the reader of at most one variable (`hone`, the first part of
`PlusOneStart`) and `x₁` is reached from a letter of at most one dart at the
tuple `z`: a chain from the reader `x₀'` of a variable `v'` to `x₁` whose move follows `Φ` from a typed letter `a` to a
typed letter `a'` takes the slot of `v'` at the codes of `z` to the slot of `a'` named by the name of the run. -/
theorem plusHiddenName_of_pairChain (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c) (hd : 0 < 𝐝) {m : ℕ}
    (hm : m < (𝐰𝐜).length) (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m) (hmT : m < nTurns (plusX X R ex) ws (𝐜𝐮) c)
    {p : ℕ × List (FlowStep × Bool)} (hp : plusChainAt X R ex ws c m = some p) {x₁ : ℕ × ℕ}
    (hcar : ∀ x, (x, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 → x = x₁)
    (hone : ∀ (x₀ x₀' x₁ x₁' : ℕ × ℕ) (v v' m : ℕ) (s s' : List (FlowStep × Bool)),
      (x₀, v) ∈ varLetters c 0 0 → (x₀', v') ∈ varLetters c 0 0 →
      LetterChainOK ws (plusPasses ws) c x₀ s x₁ → LetterChainOK ws (plusPasses ws) c x₀' s' x₁' →
      (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 →
      (x₁', m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 → x₀ = x₀')
    {x₀' : ℕ × ℕ} {v' : ℕ} (hv' : (x₀', v') ∈ varLetters c 0 0) (z : 𝒵)
    {Φ : Equiv.Perm (Σ s, Fin ((plusTDatum X R ex).slots s))}
    (hpc : PairChainOK (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws (plusPasses ws) 1 c (List.ofFn (plusCodes ws hE z)) x₀' x₁ Φ)
    {e : ℕ × ℕ} {s₀ : List (FlowStep × Bool)} (he : LetterChainOK ws (plusPasses ws) c e s₀ x₁)
    (hbase : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (List.ofFn (plusCodes ws hE z))) d₁ d₂) :
    ∃ a a' : Fin (plusTDatum X R ex).letters,
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0 x₀' a ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0 x₁ a' ∧
      ∀ hn : slotVal (List.ofFn (plusCodes ws hE z)) v' < (plusTDatum X R ex).slots ((plusTDatum X R ex).letterSort a),
        ∃ h' : (plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m]).val <
            (plusTDatum X R ex).slots ((plusTDatum X R ex).letterSort a'),
          Φ ⟨(plusTDatum X R ex).letterSort a, ⟨slotVal (List.ofFn (plusCodes ws hE z)) v', hn⟩⟩ =
            ⟨(plusTDatum X R ex).letterSort a', ⟨(plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m]).val, h'⟩⟩ := by
  have key := plusHiddenName_eq_chain (hE := hE) hpass hd hm hfirst hmT hp
  rcases key with ⟨x₀, y₁, hv, hch, ht, hnm⟩
  have e₁ : y₁ = x₁ := hcar y₁ ht
  obtain ⟨s, hs, a, a', ha, ha', -, hf⟩ := hpc
  have hs₁ : LetterChainOK ws (plusPasses ws) c x₀' s y₁ := e₁ ▸ hs
  have he₁ : LetterChainOK ws (plusPasses ws) c e s₀ y₁ := e₁ ▸ he
  have hx : x₀ = x₀' := hone x₀ x₀' y₁ y₁ p.1 v' m p.2 s hv hv' hch hs₁ ht ht
  have hvv : p.1 = v' := varLetters_unique c 0 0 hv (hx ▸ hv')
  subst hvv
  have hs₂ : LetterChainOK ws (plusPasses ws) c x₀ s y₁ := hx ▸ hs₁
  have hname := hnm s hs₂ e s₀ he₁ z hbase
  refine ⟨a, a', ha, ha', fun hn => ?_⟩
  rw [hname]
  obtain ⟨hn', hΦ⟩ := hf _ hn
  have hlt : 𝐂𝐓 (List.ofFn (plusCodes ws hE z)) s (slotVal (List.ofFn (plusCodes ws hE z)) p.1) < 𝐝 :=
    lt_of_lt_of_le hn' (le_trans ((plusTDatum X R ex).slots_le_slotWidth _)
      (by unfold textLabelCount; omega))
  simp only [Fin.val_mk, Nat.mod_eq_of_lt hlt]
  exact ⟨hn', hΦ⟩

end SymPlGH.Paper.Section14Record
