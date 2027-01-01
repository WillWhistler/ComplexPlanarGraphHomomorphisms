module

public import SymPlGH.Paper.Section14DiscHiddenNames
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsCarrier
public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Paper.Section14DiscChainWords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubTurnsIn
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKindsLifts
public import SymPlGH.Paper.Section14MovingNamesClause

/-!
# The turns of the root of an expansion named by the runs through them (Lemma 14.55 (b), Lemmas 14.23 and 14.47)

* `kinds_nodeReadLetters`: **the kind at the lifts of every turn coordinate is the reader of the read letter of its word
  node at the lift of its reader** (`nodeReadLetters`), when the turn coordinates of every word node are the reader
  slots of its expansion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The kinds of the turn coordinates -/

section Kinds

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)

/-- **The kind at the lifts of every turn coordinate is the reader of the read letter of its word node** at the lift of
its reader, when the turn coordinates of every word node are the reader slots of its expansion. -/
theorem kinds_nodeReadLetters
    (hwp : ∀ J : CExpr R₀.signature, IsWordNode J → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws J = some (E, ps) → wp J = readSlots E.2.2) :
    ∀ (c : CExpr R₀.signature) (ρ : H) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
        List.Forall₂ (fun p b => (T.liftKinds ρ E.2.2).getD p .unit = .reader b)
          (wordCoords ws X wp c) (nodeReadLetters T X ws ρ c)
  | .table l s t, ρ, E, ps, hE => by
      show List.Forall₂ _ (wp (.table l s t)) (nodeReadLetters.nodeReadAt T X ws ρ (.table l s t))
      unfold nodeReadLetters.nodeReadAt
      rw [hE, hwp (.table l s t) trivial hE]
      exact forall₂_liftKinds_readLetters T ρ E.2.2
  | .identity q, ρ, E, ps, hE => by
      show List.Forall₂ _ (wp (.identity q)) (nodeReadLetters.nodeReadAt T X ws ρ (.identity q))
      unfold nodeReadLetters.nodeReadAt
      rw [hE, hwp (.identity q) trivial hE]
      exact forall₂_liftKinds_readLetters T ρ E.2.2
  | .cup q, ρ, E, ps, hE => by
      show List.Forall₂ _ (wp (.cup q)) (nodeReadLetters.nodeReadAt T X ws ρ (.cup q))
      unfold nodeReadLetters.nodeReadAt
      rw [hE, hwp (.cup q) trivial hE]
      exact forall₂_liftKinds_readLetters T ρ E.2.2
  | .cap q, ρ, E, ps, hE => by
      show List.Forall₂ _ (wp (.cap q)) (nodeReadLetters.nodeReadAt T X ws ρ (.cap q))
      unfold nodeReadLetters.nodeReadAt
      rw [hE, hwp (.cap q) trivial hE]
      exact forall₂_liftKinds_readLetters T ρ E.2.2
  | .occ _, _, _, _, _ => List.Forall₂.nil
  | .read _, _, _, _, _ => List.Forall₂.nil
  | .select _, _, _, _, _ => List.Forall₂.nil
  | .comp f g, ρ, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf v' w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have ihf := kinds_nodeReadLetters hwp f ρ hf
        have ihg := kinds_nodeReadLetters hwp g ρ hg
        simp only [wordCoords, nodeReadLetters]
        refine List.rel_append ?_ ?_
        · rw [List.forall₂_map_left_iff]
          refine ihf.imp fun p sd h => ?_
          have hp : p < (T.liftKinds ρ e).length := lt_of_getD_reader h
          change (LabShape.perm :: (T.liftKinds ρ e ++ T.liftKinds ρ (castSource rfl e'))).getD (p + 1) .unit = _
          rw [List.getD_cons_succ, List.getD_append _ _ _ _ hp]
          exact h
        · rw [List.forall₂_map_left_iff]
          refine ihg.imp fun p sd h => ?_
          change (LabShape.perm :: (T.liftKinds ρ e ++ T.liftKinds ρ (castSource rfl e'))).getD
            (p + (1 + arityC ws X f)) .unit = _
          rw [arityC_eq ws hf, show p + (1 + Expr.arity e) = (Expr.arity e + p) + 1 by omega,
            List.getD_cons_succ, List.getD_append_right _ _ _ _ (by rw [T.length_liftKinds]; omega),
            T.length_liftKinds, Nat.add_sub_cancel_left, liftKinds_castSource T rfl e' ρ]
          exact h
      · exact absurd hE (by simp)
  | .tensor f g, ρ, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have hv : outLettersC X ws g = v' := (outLettersC_spec X ws g hg).symm
        have hρ : (EvenProg.outPC T X ws g)⁻¹ * ρ = leftLift T.σ v' ρ := by
          unfold EvenProg.outPC leftLift
          rw [hv]
        have ihf := kinds_nodeReadLetters hwp f ((EvenProg.outPC T X ws g)⁻¹ * ρ) hf
        have ihg := kinds_nodeReadLetters hwp g ρ hg
        rw [hρ] at ihf
        show List.Forall₂ _ ((wordCoords ws X wp f).map (· + 1) ++ (wordCoords ws X wp g).map (· + (1 + arityC ws X f)))
          (nodeReadLetters T X ws ((EvenProg.outPC T X ws g)⁻¹ * ρ) f ++ nodeReadLetters T X ws ρ g)
        rw [hρ]
        refine List.rel_append ?_ ?_
        · rw [List.forall₂_map_left_iff]
          refine ihf.imp fun p sd h => ?_
          have hp : p < (T.liftKinds (leftLift T.σ v' ρ) e).length := lt_of_getD_reader h
          change (LabShape.perm :: (T.liftKinds (leftLift T.σ v' ρ) e ++ T.liftKinds ρ e')).getD (p + 1) .unit = _
          rw [List.getD_cons_succ, List.getD_append _ _ _ _ hp]
          exact h
        · rw [List.forall₂_map_left_iff]
          refine ihg.imp fun p sd h => ?_
          change (LabShape.perm :: (T.liftKinds (leftLift T.σ v' ρ) e ++ T.liftKinds ρ e')).getD
            (p + (1 + arityC ws X f)) .unit = _
          rw [arityC_eq ws hf, show p + (1 + Expr.arity e) = (Expr.arity e + p) + 1 by omega,
            List.getD_cons_succ, List.getD_append_right _ _ _ _ (by rw [T.length_liftKinds]; omega),
            T.length_liftKinds, Nat.add_sub_cancel_left]
          exact h
      · exact absurd hE (by simp)

end Kinds

/-! ## The turns of the root of `D⁺` named by the runs through them -/

section Plus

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

attribute [local instance] Classical.propDecidable

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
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
/-- The twists of the occurrences of the text. -/
local notation "𝐎𝐓" => plusOccTwist (plusX X R ex) ws hE
/-- The sort permutations of the twists of the occurrences. -/
local notation "𝐏𝐈" => fun g => plusPi X R ex (plusOccTwist (plusX X R ex) ws hE g)
/-- The permitted lists of the occurrences. -/
local notation "𝐆𝐆" => occPermitted (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE
  (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X R ex) (plusWp X R ex ws) c
/-- The read letters of the word nodes at the lifts of their readers. -/
local notation "𝐫𝐥" => nodeReadLetters (𝐓𝐋𝐔) (plusX X R ex) ws 1 c

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

variable (X R ex ws c) in
/-- **The chain of a turn coordinate**: a chain of letters from the letter of the reader of a variable of the text to a
letter carrying the coordinate, with the variable, when there is one. -/
def plusChainAt (m : ℕ) : Option (ℕ × List (FlowStep × Bool)) :=
  if h : ∃ (p : ℕ × List (FlowStep × Bool)) (x₀ x₁ : ℕ × ℕ), (x₀, p.1) ∈ varLetters c 0 0 ∧
      LetterChainOK ws (plusPasses ws) c x₀ p.2 x₁ ∧
        (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 then
    some (Classical.choose h)
  else none

/-- The chain of a turn coordinate joins the letter of the reader of its variable to a letter carrying the
coordinate. -/
theorem plusChainAt_spec {m : ℕ} {p : ℕ × List (FlowStep × Bool)} (h : plusChainAt X R ex ws c m = some p) :
    ∃ x₀ x₁ : ℕ × ℕ, (x₀, p.1) ∈ varLetters c 0 0 ∧ LetterChainOK ws (plusPasses ws) c x₀ p.2 x₁ ∧
      (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 := by
  unfold plusChainAt at h
  split_ifs at h with h'
  cases h
  exact Classical.choose_spec h'

variable (ws hE) in
/-- **The turns of the root named by the runs through them** (Lemma 14.55 (b), Lemmas 14.23 and 14.47): at a turn
coordinate with a chain from a reader of a variable of the text, the slot of the variable moved along the chain; the
code `0` at the other turn coordinates. -/
def plusDiscTurns (z : 𝒵) : List (Fin 𝐝) :=
  if hd : 0 < 𝐝 then
    (List.range (nTurns (plusX X R ex) ws (𝐜𝐮) c)).map fun m =>
      match plusChainAt X R ex ws c m with
      | some p => ⟨chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
          (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c (List.ofFn (plusCodes ws hE z)) p.2
          (slotVal (List.ofFn (plusCodes ws hE z)) p.1) % 𝐝, Nat.mod_lt _ hd⟩
      | none => ⟨0, hd⟩
  else []

/-- **The read letter at a turn slot of a leaf of the expansion is a typed letter of the letter carrying the slot**:
a read cup reads its output, a read cap its input, an entry of the table the first letter of its output. -/
theorem plusLeafEntry_read :
    ∀ e ∈ leafInfo (outP := outPC (𝐓𝐋𝐔) (plusX X R ex) ws) 1 c 0, ∀ (x : ℕ × ℕ) (i : ℕ)
      (b : Fin (plusTDatum X R ex).letters), LeafTurn (R₀ := plusRD X R ex) ws plusTabTurns e.1 e.2.1 x i →
      (nodeReadLetters (𝐓𝐋𝐔) (plusX X R ex) ws e.2.2 e.2.1)[i]? = some b →
        LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0
          x b := by
  have hmate' : ∀ y, (𝐓𝐋𝐔).σ ((plusX X R ex).letterOf (dualLetter y)) = ((𝐓𝐋𝐔).σ ((plusX X R ex).letterOf y))⁻¹ :=
    fun y => plusWord_hmate X R ex y
  rintro ⟨o, J, ρo⟩ he x i b hlt hb
  have hlt' := hlt
  rcases hlt' with ⟨q, hq, -, -⟩ | ⟨q, hq, -, -⟩ | ⟨l, s, t, p, hq, -, -, -⟩
  · simp only at hq
    subst hq
    refine leafEntry_carrier_cup (𝐓𝐋𝐔) (plusX X R ex) ws plusTabTurns (fun e he => ?_) he hlt hb
    have he' : readCup (plusX X R ex).letterOf (𝐜𝐮) (portWordAt ws q) = e := Option.some.inj he
    subst he'
    exact ⟨readsInRunAt_readCup (𝐓𝐋𝐔) _ _ (readSlots_letterCupOf _ _) _,
      readLetters_readCup _ (readSlots_letterCupOf _ _) _⟩
  · simp only at hq
    subst hq
    refine leafEntry_carrier_cap (𝐓𝐋𝐔) (plusX X R ex) ws plusTabTurns (fun e he => ?_) he hlt hb
    have he' : wordCapAt (plusX X R ex).letterOf (letterCapOf (R := plusRD X R ex) (plusLo X R ex)
        ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K))) (fun _ => false) (portWordAt ws q) = e :=
      Option.some.inj he
    subst he'
    have hw := wordPerm_dualWord_append (T := 𝐓𝐋𝐔) hmate' (portWordAt ws q)
    refine ⟨readsInRunAt_wordCapAt (𝐓𝐋𝐔) _ _ (readSlots_letterCapOf _ _) _ _ hw, ?_, hw⟩
    unfold wordCapAt
    split_ifs
    · refine ⟨0, ?_⟩
      rw [List.take_zero]
      exact readLetters_eq_nil_of_readSlots (readSlots_wordCap_of (readSlots_letterCapOf _ _) _)
    · refine ⟨((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map (plusX X R ex).letterOf).length, ?_⟩
      exact (readLetters_readCap _ (readSlots_letterCapOf _ _) _).trans List.take_length.symm
  · simp only at hq
    subst hq
    refine leafEntry_carrier_table (𝐓𝐋𝐔) (plusX X R ex) ws plusTabTurns (fun e he => ?_) (fun p hp => ?_) he hlt hb
    · change plusTableT X R ex l (portWordAt ws s) (portWordAt ws t) = some e at he
      have h1 := plusTableT_readLetters X R ex _ _ _ he
      simp only [(plusTableT_cases X R ex he).1, ↓reduceIte] at h1
      refine ⟨readsInRunAt_plusTableT X R ex (𝐓𝐋𝐔) he, 1, h1.trans ?_⟩
      obtain ⟨-, hc | ⟨-, ht⟩⟩ := plusTableT_cases X R ex he
      · obtain ⟨s', Y, -, hv, -⟩ := crossTable_shape X R ex hc
        rw [hv]
        rfl
      · unfold transTable at ht
        obtain ⟨Y, N, -, hv, -⟩ := transportTableAt_shape _ _ _ _ _ _ _ ht
        rw [hv]
        rfl
    · have hp' : p = (0, 0) := by simpa [plusTabTurns] using hp
      rw [hp']

/-- **The codes read from the turns of the chains name the runs** (Lemma 14.55 (b), Lemmas 14.23 and 14.47), the tables
of the expansion being crossings of letters of permutation one and its leaves other than the occurrences untwisted: on
`Inv`, at every turn coordinate with a chain, the global slot of its turn is the image of the global slot of the
variable of the chain under the value of the free word of the chain at the leaves of the root, and at every other turn
coordinate the turn is the slot `0` of the reader of its kind (`PlusHiddenNamed`). -/
theorem plusHiddenNamed_chains (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c)
    (hleafU : ∀ c' : CExpr (plusRD X R ex).signature, SymPlGH.Evaluation.Odd.Record.IsLeafC c' → (∀ k, c' ≠ .occ k) →
      ∀ {E' : Σ u v, OExpr (plusRD X R ex).signature u v} {ps' : List ℕ},
        CExpr.expandVars (plusX X R ex) ws c' = some (E', ps') → wordPerm (𝐓𝐋𝐔).σ E'.1 = wordPerm (𝐓𝐋𝐔).σ E'.2.1) :
    PlusHiddenNamed ws hE words dflt (plusHiddenName ws hE (plusDiscTurns ws hE)) := by
  -- the kinds of the turn coordinates
  have hwp : ∀ J : CExpr (plusRD X R ex).signature, IsWordNode J →
      ∀ {E' : Σ u v, OExpr (plusRD X R ex).signature u v} {ps' : List ℕ},
        CExpr.expandVars (plusX X R ex) ws J = some (E', ps') → plusWp X R ex ws J = readSlots E'.2.2 :=
    fun J hJ _ _ h => turnCoords_eq_readSlots (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) J hJ h
  have hkinds := kinds_nodeReadLetters (𝐓𝐋𝐔) (plusX X R ex) ws (plusWp X R ex ws) hwp c 1 hE
  have hlenK : (𝐫𝐥).length = (𝐰𝐜).length := hkinds.length_eq.symm
  have hb : ∀ m (hm : m < (𝐰𝐜).length),
      (𝐓𝐋𝐔).kindAt 1 E (𝐰𝐜)[m] = .reader ((𝐫𝐥)[m]'(hlenK ▸ hm)) := fun m hm =>
    (List.forall₂_iff_get.mp hkinds).2 m hm (hlenK ▸ hm)
  have hdpos : ∀ m, m < (𝐰𝐜).length → 0 < 𝐝 := fun m hm =>
    lt_of_lt_of_le (plusTD_readerCount_posT X R ex _) (readerCount_le_textLabelCount _ ((𝐫𝐥)[m]'(hlenK ▸ hm)))
  -- the typed letters at the letters carrying the turns
  have hfit := length_nodeReadLetters_of_expands (𝐓𝐋𝐔) (X := plusX X R ex) (ws := ws) (letterCup := 𝐜𝐮)
    (fun w => rfl) (readSlots_letterCupOf _ _) c (Option.isSome_iff_exists.mpr ⟨_, hE⟩) 1
  have hT := plusTurnsIn X R ex ws (𝐜𝐮) (fun _ => True) c 0 0 hE
  have hturnE : ∀ (x₁ : ℕ × ℕ) (m : ℕ) (hm : m < (𝐰𝐜).length),
      (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 →
        LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0
          x₁ ((𝐫𝐥)[m]'(hlenK ▸ hm)) := by
    intro x₁ m hm hxm
    obtain ⟨-, e, he, i, hdi, hl⟩ := nodeReadLetters_at_turnsIn (𝐓𝐋𝐔) (plusX X R ex) ws (𝐜𝐮) plusTabTurns
      (fun _ => True) 1 c 0 0 hfit hT x₁ m hxm trivial
    rw [Nat.sub_zero, List.getElem?_eq_getElem (hlenK ▸ hm)] at hdi
    exact plusLeafEntry_read e he x₁ i _ hl hdi.symm
  -- the kinds of the variables
  have hvarK : ∀ (x₀ : ℕ × ℕ) (v : ℕ) (a : Fin (plusTDatum X R ex).letters), (x₀, v) ∈ varLetters c 0 0 →
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0
        x₀ a →
      ∃ xs, v < ps.length ∧ (𝐓𝐋𝐔).kindAt 1 E (ps.getD v 0) = .reader xs ∧
        (plusTDatum X R ex).letterSort a = (plusTDatum X R ex).letterSort xs := by
    intro x₀ v a hx ha
    obtain ⟨a', l, h1, h2, h3⟩ := leafEntry_varLifts (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws c 1 0 0 x₀ v a hx ha
    simp only [Nat.sub_zero] at h1 h2
    have hv : v < (CExpr.varKinds c).length := (List.getElem?_eq_some_iff.mp h1).1
    have hlen : (List.range (CExpr.varKinds c).length).length = (CExpr.varKinds c).length := List.length_range
    have hps : (List.range (CExpr.varKinds c).length).Pairwise (· < ·) := List.pairwise_lt_range
    have hk := coordKind_getD (𝐓𝐋𝐔) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) a' c _ hps (v, 0) (by rw [hlen]; exact hv) h1
    have hst : varStart (𝐓𝐋𝐔) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) a' c (v, 0) = (l, a') := by
      simp only [varStart, h1, h2]
    rw [hst] at hk
    have hk' := coordKind_liftKind (𝐓𝐋𝐔) (plusX X R ex) ws hE a' hps hlen hv hk
    refine ⟨_, ?_, hk', by rw [h3]⟩
    rw [← CExpr.length_varKinds (plusX X R ex) ws c hE]
    exact hv
  -- the free words of the chains
  have key : ∀ m, ∃ W : FreeGroup ℕ, ∀ p, plusChainAt X R ex ws c m = some p →
      ∃ x₀ x₁ : ℕ × ℕ, (x₀, p.1) ∈ varLetters c 0 0 ∧ (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 ∧
        ∀ (y : List (Fin 𝐝)) (a a' : Fin (plusTDatum X R ex).letters),
          LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0
            x₀ a →
          LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0
            x₁ a' →
          Follows (chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
              (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c y p.2)
            (FreeGroup.lift (leafSlot (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusX X R ex) ws c (plusTau X R ex) y) W) a a' := by
    intro m
    cases hc : plusChainAt X R ex ws c m with
    | none => exact ⟨1, fun p hp => by cases hp⟩
    | some p =>
        obtain ⟨x₀, x₁, h1, h2, h3⟩ := plusChainAt_spec hc
        obtain ⟨W, hW⟩ := plusChainTransport_word X R ex (𝐜𝐨𝐝𝐞) hpass hleafU ⟨_, _, hE⟩ p.2 x₀ x₁ h2
        refine ⟨W, fun p' hp' => ?_⟩
        cases hp'
        exact ⟨x₀, x₁, h1, h3, hW⟩
  choose Wm hWm using key
  -- the turn at a turn coordinate
  have hτm : ∀ z m (hm : m < (𝐰𝐜).length), (plusDiscTurns ws hE z)[m]? =
      some (match plusChainAt X R ex ws c m with
        | some p => ⟨chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
            (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c (List.ofFn (plusCodes ws hE z)) p.2
            (slotVal (List.ofFn (plusCodes ws hE z)) p.1) % 𝐝, Nat.mod_lt _ (hdpos m hm)⟩
        | none => ⟨0, hdpos m hm⟩) := by
    intro z m hm
    unfold plusDiscTurns
    rw [dite_eq_left_of_eq_true (eq_true (hdpos m hm)), List.getElem?_map, List.getElem?_range hm, Option.map_some]
  refine plusHiddenNamed_of_turnValues (plusDiscTurns ws hE)
    (fun m => ((plusChainAt X R ex ws c m).map Prod.fst).getD 0) Wm (fun _ => none)
    (fun m => (plusChainAt X R ex ws c m).isSome) (fun z hz => ⟨?_, fun m hm => ?_⟩) ?_
  · -- one turn per turn coordinate
    unfold plusDiscTurns
    split_ifs with hd
    · simp [nTurns]
    · rcases Nat.eq_zero_or_pos (𝐰𝐜).length with h0 | h0
      · simp [h0]
      · exact absurd (hdpos 0 h0) hd
  · have hbm := hb m hm
    cases hc : plusChainAt X R ex ws c m with
    | none =>
        refine ⟨⟨0, hdpos m hm⟩, _, ⟨0, plusTD_readerCount_posT X R ex _⟩, ?_, hbm, rfl, (fun e he => by cases he),
          (fun _ hok => by simp [hc] at hok)⟩
        rw [hτm z m hm, hc]
    | some p =>
        obtain ⟨x₀, x₁, h1, h3, hF⟩ := hWm m p hc
        obtain ⟨a, ha⟩ := leafEntry_of_varLettersX (𝐓𝐋𝐔) (plusX X R ex) ws c h1
        have ha' := hturnE x₁ m hm h3
        obtain ⟨xs, hv, hk, hsa⟩ := hvarK x₀ p.1 a h1 ha
        obtain ⟨r, hr⟩ := textStarts_liftLeaf (𝐓𝐋𝐔) (plusX X R ex) ws hE (𝐜𝐨𝐝𝐞) (le_refl _) Finset.univ
          (plusTau X R ex) (𝐎𝐓) (𝐏𝐈) (fun g y => plusPi_spec X R ex _ y)
          (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐆𝐆) (fun _ => Finset.mem_univ _) words
          dflt (plusInv (le_refl _) (plusX X R ex) ws hE words) (plusCodes ws hE) (fun z hz => plusCodes_names hz)
          (fun z hz => hz) p.1 hv xs hk
        obtain ⟨is, hy, -⟩ := hr z hz
        have hf := (hF (List.ofFn (plusCodes ws hE z)) a _ ha ha').congr_sort hsa rfl
        have his : (is : ℕ) < (plusTDatum X R ex).slots ((plusTDatum X R ex).letterSort xs) :=
          ((plusTDatum X R ex).readerCount_eq_slots xs) ▸ is.isLt
        obtain ⟨hlt, e⟩ := hf is his
        have hlt' : chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
            (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c (List.ofFn (plusCodes ws hE z)) p.2 is <
              (plusTDatum X R ex).readerCount ((𝐫𝐥)[m]'(hlenK ▸ hm)) :=
          hlt.trans_eq ((plusTDatum X R ex).readerCount_eq_slots _).symm
        have hsv : slotVal (List.ofFn (plusCodes ws hE z)) p.1 = is := by
          unfold slotVal
          rw [hy]
          rfl
        refine ⟨⟨chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
            (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c (List.ofFn (plusCodes ws hE z)) p.2
            (slotVal (List.ofFn (plusCodes ws hE z)) p.1) % 𝐝, Nat.mod_lt _ (hdpos m hm)⟩, _, ⟨_, hlt'⟩, ?_, hbm, ?_,
          (fun e' he' => by cases he'), fun _ _ => ⟨xs, is, ?_, ?_, ?_⟩⟩
        · rw [hτm z m hm, hc]
        · simp only [hsv]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le hlt' (readerCount_le_textLabelCount _ _))
        · simpa [hc] using hk
        · simpa [hc] using hy
        · rw [(plusTDatum X R ex).readerSlot_eq_cast, (plusTDatum X R ex).readerSlot_eq_cast]
          exact e.symm
  · -- the turn coordinates without a chain carry the slot `0`
    intro m hm _ hok
    have hc : plusChainAt X R ex ws c m = none := by
      simpa using hok
    refine ⟨(1, .inr ⟨(plusTDatum X R ex).letterSort ((𝐫𝐥)[m]'(hlenK ▸ hm)),
      (plusTDatum X R ex).readerSlot _ ⟨0, plusTD_readerCount_posT X R ex _⟩⟩), fun z hz t x i ht hx hti => ?_⟩
    rw [hτm z m hm, hc, Option.some.injEq] at ht
    have hxb : x = (𝐫𝐥)[m]'(hlenK ▸ hm) := LabShape.reader.inj (hx.symm.trans (hb m hm))
    subst hxb
    subst ht
    have hi : i = ⟨0, plusTD_readerCount_posT X R ex _⟩ := Fin.ext hti.symm
    subst hi
    rw [map_one]
    rfl

end Plus

/-! ## At the typing of the route -/

section Concrete

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion at the typing of the route. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

/-- **The tables of an expression of the expansion at the typing of the route are crossings `Y a → a' Y` of a word
with letters of permutation one**: a read crossing `Y c → c Y` of the forward colour of a side, or a transport
`Y N → N' Y` of a bank current. -/
theorem concTablesPassC {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (hE : (CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c).isSome) :
    TablesPassC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws c := by
  intro o l s t hl
  have hx := leaf_expands _ _ _ 0 hE _ hl
  obtain ⟨⟨E', ps'⟩, hx'⟩ := Option.isSome_iff_exists.mp hx
  simp only [CExpr.expandVars, Option.map_eq_some_iff] at hx'
  obtain ⟨e', he', -⟩ := hx'
  obtain ⟨-, hc | ⟨-, ht⟩⟩ := plusTableT_cases X (routeTyping X) (concExtra X) he'
  · obtain ⟨sc, Y, hu, hv, -⟩ := crossTable_shape X (routeTyping X) (concExtra X) hc
    exact ⟨Y, _, _, hu, hv, plusSigma_colour X (routeTyping X) (concExtra X) sc false,
      plusSigma_colour X (routeTyping X) (concExtra X) sc false⟩
  · obtain ⟨Y, N, hu, hv, hg, -⟩ := transportTableAt_guard _ _ _ _ _ _ _ ht
    have hN : N ∈ (routeLetters X).bankLetterList := by
      have h0 := RouteKeyData.isCurrent_of_transportRail (hg.2 Y [] (List.append_nil Y).symm)
      rw [routeKeyData_isCurrent] at h0
      exact of_decide_eq_true h0
    exact ⟨Y, _, _, hu, hv, plusSigma_bank X hN, plusSigma_bank X (routeTrW_bank X Y hN)⟩

variable {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
  {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  {hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (⟨[], [], E⟩, ps)}
  {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words).starts) →
    Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words).code s))}

/-- **The codes read from the turns of the chains name the runs at the typing of the route** (Lemma 14.55 (b), Lemmas
14.23 and 14.47): the tables are crossings of letters of permutation one (`concTablesPassC`) and the leaves other than
the occurrences are untwisted (`wordPerm_leaf_eq`). -/
theorem plusHiddenNamed_route :
    PlusHiddenNamed ws hE words dflt (plusHiddenName ws hE (plusDiscTurns ws hE)) :=
  plusHiddenNamed_chains (concTablesPassC (Option.isSome_iff_exists.mpr ⟨_, hE⟩))
    (wordPerm_leaf_eq (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws
      (fun l u v e' he => plusTableT_untwistedT X (routeTyping X) (concExtra X) l u v e' he)
      (plusWord_hmate X (routeTyping X) (concExtra X)))

/-! ## The discs of the family of `D⁺` at the typing of the route -/

section Family

open SymPlGH.Paper.Section14Composite

/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a

variable (Cat : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

set_option maxHeartbeats 2000000 in
/-- **Every disc of the family of Lemma 14.43 is decorated** (Lemma 14.55): for a record with the properties of
Lemma 14.43 at the disc `Δ` of its root, whose term expands to `E`, every disc `δ` of the family at its position `p`
expands to the subexpression of `E` at `p`, with the restriction of the labelling of the root, at the right lift
`leftLift σ W 1` of its exterior word, and this restriction, read in the signature with mirrors, is decorated; the
labelling of the root carries at the readers off the variables of the text the names of the runs through them, the
turns of the chains of letters from the readers of the variables (`plusDiscTurns`, `plusHiddenNamed_route`). -/
theorem plusFamily_decorated {K : RecordKit} {m : ℕ} {r : Record} {root D' B : ℕ}
    {Δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hCL : Record.CompositeLemma Cat K m r root D' B Δ)
    {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (Cat.plusProgram r.program)
      (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) = some (⟨[], [], E⟩, ps))
    (words : List GroupWordNode)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (Cat.plusProgram r.program) hE
        words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (Cat.plusProgram r.program) hE words).code s)))
    {δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {p : List Step} (hδ : (δ, p) ∈ Δ.family) :
    ∃ (u v : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters))
      (e' : OExpr (plusRD X (routeTyping X) (concExtra X)).signature u v) (ps' : List ℕ)
      (W : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)) (o : ℕ)
      (lab' : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
        (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (Cat.plusProgram r.program) hE) j) →
          Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) →
          Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) e'),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (Cat.plusProgram r.program)
        (flatten Cat r.program (δ.term (plusKinds Cat r.program))) = some (⟨u, v, e'⟩, ps') ∧
      DiscAt (𝐓𝐋𝐔).σ e' lab' 1 E
        (plusRootLab (Cat.plusProgram r.program) hE
          (plusHiddenName (Cat.plusProgram r.program) hE (plusDiscTurns (Cat.plusProgram r.program) hE)))
        p W o (leftLift (𝐓𝐋𝐔).σ W 1) ∧
      PlusDecorated (Cat.plusProgram r.program) hE words dflt (leftLift (𝐓𝐋𝐔).σ W 1)
        ((plusRD X (routeTyping X) (concExtra X)).toMirrors e')
        (fun z => (plusRD X (routeTyping X) (concExtra X)).labelsToMirrors e' (lab' z)) :=
  plusFamily_decorated_of_named Cat hCL hE words dflt _ plusHiddenNamed_route hδ

end Family

end Concrete

end SymPlGH.Paper.Section14Record
