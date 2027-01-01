module

public import SymPlGH.Paper.Section14DiscHiddenTurns
public import SymPlGH.Paper.Section14PlusC3RootRouteDom

/-!
# The turns of the root of an expansion read readers, on the route domain (Lemma 14.55 (b))

At a tuple of a closed text whose codes lie in the route domain (`PlusRouteDomAt`), the turn of the chain of a turn
coordinate is a reader of the letter of the kind of the coordinate: the code of the variable of the chain decodes to a
reader of its letter, and the transport along the chain keeps readers (`plusDiscTurns_lt_of_routeDom`). So the hidden
name of the root at a turn coordinate is a reader of its letter (`plusHiddenName_lt_of_routeDom`,
`plusHiddenName_lt_route_rd`), as on `Inv` (`plusHiddenNamed_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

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

set_option maxHeartbeats 4000000 in
/-- **The turn of a turn coordinate is a reader of its letter, on the route domain** (Lemma 14.55 (b)): the tables of
the expansion being crossings of letters of permutation one and its leaves other than the occurrences untwisted, at a
tuple whose codes lie in the route domain, the turn at a turn coordinate whose kind is the reader of `a` is below the
number of the readers of `a`. -/
theorem plusDiscTurns_lt_of_routeDom (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c)
    (hleafU : ∀ c' : CExpr (plusRD X R ex).signature, SymPlGH.Evaluation.Odd.Record.IsLeafC c' → (∀ k, c' ≠ .occ k) →
      ∀ {E' : Σ u v, OExpr (plusRD X R ex).signature u v} {ps' : List ℕ},
        CExpr.expandVars (plusX X R ex) ws c' = some (E', ps') → wordPerm (𝐓𝐋𝐔).σ E'.1 = wordPerm (𝐓𝐋𝐔).σ E'.2.1)
    {z : 𝒵} (hz : PlusRouteDomAt ws hE z) {m : ℕ} (hm : m < (𝐰𝐜).length) {a : Fin (plusTDatum X R ex).letters}
    (ha : (𝐓𝐋𝐔).kindAt 1 E (𝐰𝐜)[m] = .reader a) :
    ∃ t : Fin 𝐝, (plusDiscTurns ws hE z)[m]? = some t ∧ t.val < (plusTDatum X R ex).readerCount a := by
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
  -- the kinds of the variables, with their untyped letters
  have hvarK : ∀ (x₀ : ℕ × ℕ) (v : ℕ) (a : Fin (plusTDatum X R ex).letters), (x₀, v) ∈ varLetters c 0 0 →
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0
        x₀ a →
      ∃ (a' : Fin (plusRD X R ex).letters) (l : Equiv.Perm (ClassVariant D DL DR C)),
        (CExpr.varKinds c)[v]? = some (some a') ∧ v < ps.length ∧
        (𝐓𝐋𝐔).kindAt 1 E (ps.getD v 0) = .reader ((𝐓𝐋𝐔).lo l a') ∧
        (plusTDatum X R ex).letterSort a = (plusTDatum X R ex).letterSort ((𝐓𝐋𝐔).lo l a') := by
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
    refine ⟨a', l, h1, ?_, hk', by rw [h3]⟩
    rw [← CExpr.length_varKinds (plusX X R ex) ws c hE]
    exact hv
  have hτm : (plusDiscTurns ws hE z)[m]? =
      some (match plusChainAt X R ex ws c m with
        | some p => ⟨chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
            (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c (List.ofFn (plusCodes ws hE z)) p.2
            (slotVal (List.ofFn (plusCodes ws hE z)) p.1) % 𝐝, Nat.mod_lt _ (hdpos m hm)⟩
        | none => ⟨0, hdpos m hm⟩) := by
    unfold plusDiscTurns
    rw [dite_eq_left_of_eq_true (eq_true (hdpos m hm)), List.getElem?_map, List.getElem?_range hm, Option.map_some]
    rfl
  have hxa : a = (𝐫𝐥)[m]'(hlenK ▸ hm) := LabShape.reader.inj (ha.symm.trans (hb m hm))
  subst hxa
  refine ⟨_, hτm, ?_⟩
  cases hc : plusChainAt X R ex ws c m with
  | none =>
      exact plusTD_readerCount_posT X R ex _
  | some p =>
      obtain ⟨x₀, x₁, h1, h2, h3⟩ := plusChainAt_spec hc
      obtain ⟨W, hW⟩ := plusChainTransport_word X R ex (𝐜𝐨𝐝𝐞) hpass hleafU ⟨_, _, hE⟩ p.2 x₀ x₁ h2
      obtain ⟨a₀, ha₀⟩ := leafEntry_of_varLettersX (𝐓𝐋𝐔) (plusX X R ex) ws c h1
      have ha' := hturnE x₁ m hm h3
      obtain ⟨a', l, hka, hv, -, hsa⟩ := hvarK x₀ p.1 a₀ h1 ha₀
      -- the code of the variable of the chain decodes to a reader of its letter
      have hlenY : (List.ofFn (plusCodes ws hE z)).length = ps.length := by simp
      have hvY : p.1 < (List.ofFn (plusCodes ws hE z)).length := by rw [hlenY]; exact hv
      have hdec := hz.2.1 p.1 (some a') ((List.ofFn (plusCodes ws hE z))[p.1]'hvY) hka
        (List.getElem?_eq_getElem hvY)
      have hsv : slotVal (List.ofFn (plusCodes ws hE z)) p.1 = ((List.ofFn (plusCodes ws hE z))[p.1]'hvY).val := by
        unfold slotVal
        rw [List.getElem?_eq_getElem hvY]
        rfl
      have hrc : (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo l a') = (plusRD X R ex).readerCount a' :=
        (𝐡𝐫) l a'
      let is : Fin ((plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo l a')) :=
        ⟨((List.ofFn (plusCodes ws hE z))[p.1]'hvY).val, hrc ▸ hdec⟩
      have hf := (hW (List.ofFn (plusCodes ws hE z)) a₀ _ ha₀ ha').congr_sort hsa rfl
      have his : (is : ℕ) < (plusTDatum X R ex).slots ((plusTDatum X R ex).letterSort ((𝐓𝐋𝐔).lo l a')) :=
        ((plusTDatum X R ex).readerCount_eq_slots _) ▸ is.isLt
      obtain ⟨hlt, -⟩ := hf is his
      have hlt' : chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
          (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c (List.ofFn (plusCodes ws hE z)) p.2 is <
            (plusTDatum X R ex).readerCount ((𝐫𝐥)[m]'(hlenK ▸ hm)) :=
        hlt.trans_eq ((plusTDatum X R ex).readerCount_eq_slots _).symm
      show chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
          (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c (List.ofFn (plusCodes ws hE z)) p.2
          (slotVal (List.ofFn (plusCodes ws hE z)) p.1) % 𝐝 < _
      rw [hsv, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt' (readerCount_le_textLabelCount _ _))]
      exact hlt'

set_option maxHeartbeats 4000000 in
/-- **The hidden name at a turn coordinate is a reader of its letter, on the route domain** (Lemma 14.55 (b)). -/
theorem plusHiddenName_lt_of_routeDom (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c)
    (hleafU : ∀ c' : CExpr (plusRD X R ex).signature, SymPlGH.Evaluation.Odd.Record.IsLeafC c' → (∀ k, c' ≠ .occ k) →
      ∀ {E' : Σ u v, OExpr (plusRD X R ex).signature u v} {ps' : List ℕ},
        CExpr.expandVars (plusX X R ex) ws c' = some (E', ps') → wordPerm (𝐓𝐋𝐔).σ E'.1 = wordPerm (𝐓𝐋𝐔).σ E'.2.1)
    {z : 𝒵} (hz : PlusRouteDomAt ws hE z) {j : ℕ} (hj : j ∈ 𝐰𝐜) {a : Fin (plusTDatum X R ex).letters}
    (ha : (𝐓𝐋𝐔).kindAt 1 E j = .reader a) :
    (plusHiddenName ws hE (plusDiscTurns ws hE) z j).val < (plusTDatum X R ex).readerCount a := by
  have hm : (𝐰𝐜).idxOf j < (𝐰𝐜).length := List.idxOf_lt_length_of_mem hj
  have hget : (𝐰𝐜)[(𝐰𝐜).idxOf j] = j := List.getElem_idxOf hm
  obtain ⟨t, ht, hlt⟩ := plusDiscTurns_lt_of_routeDom hpass hleafU hz hm (by rw [hget]; exact ha)
  unfold plusHiddenName
  rw [ht]
  exact hlt

end Plus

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

set_option maxHeartbeats 4000000 in
/-- **The hidden name of the root at a turn coordinate is a reader of its letter, on the route domain**, the tables of
the expansion at the typing of the route being crossings of letters of permutation one and its leaves other than the
occurrences untwisted (as `plusHiddenNamed_route` on `Inv`). -/
theorem plusHiddenName_lt_route_rd {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    {hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (⟨[], [], E⟩, ps)}
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) ws hE) j) →
        Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth} (hz : PlusRouteDomAt ws hE z) {j : ℕ}
    (hj : j ∈ wordCoords ws (plusX X (routeTyping X) (concExtra X))
      (plusWp X (routeTyping X) (concExtra X) ws) c)
    {a : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters} (ha : (𝐓𝐋𝐔).kindAt 1 E j = .reader a) :
    (plusHiddenName ws hE (plusDiscTurns ws hE) z j).val < (plusTDatum X (routeTyping X) (concExtra X)).readerCount a :=
  plusHiddenName_lt_of_routeDom (concTablesPassC (Option.isSome_iff_exists.mpr ⟨_, hE⟩))
    (wordPerm_leaf_eq (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws
      (fun l u v e' he => plusTableT_untwistedT X (routeTyping X) (concExtra X) l u v e' he)
      (plusWord_hmate X (routeTyping X) (concExtra X))) hz hj ha

end Concrete

end SymPlGH.Paper.Section14Record
