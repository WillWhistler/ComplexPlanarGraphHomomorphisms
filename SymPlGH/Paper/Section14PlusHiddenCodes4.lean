module

public import SymPlGH.Paper.Section14PlusReaderCodes4

/-!
# The hidden names and the prescribed numbers respect the operation (Lemma 14.54, proof of Lemma 14.36)

The four hidden names of a turn are compatible when the four reader codes of every variable are compatible and every
word of the lists preserves compatibility (`plusHiddenName_readerCodes4`); so the prescribed numbers of every reader
respect the operation, the readers not selected included (`plusPresNum_readerCodes4`).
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
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X R ex) (plusWp X R ex ws) c
/-- The read letters of the word nodes at the lifts of their readers. -/
local notation "𝐫𝐥" => nodeReadLetters (𝐓𝐋𝐔) (plusX X R ex) ws 1 c

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

local notation "𝐃" => plusTDatum X R ex
local notation "𝐲" z => List.ofFn (plusCodes ws hE z)
local notation "𝐠" z => FreeGroup.lift
  (leafSlot (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusX X R ex) ws c (plusTau X R ex) (𝐲 z))

variable {op : Fin (𝐃).slotWidth → Fin (𝐃).slotWidth → Fin (𝐃).slotWidth → Fin (𝐃).slotWidth}
  {z₁ z₂ z₃ z : 𝒵}
  (hop : ∀ i, op i i i = i)
  (hvar : ∀ (v : Fin ps.length) (a : Fin (𝐃).letters), (𝐓𝐋𝐔).kindAt 1 E (ps.get v) = .reader a →
    ReaderCodes4 (𝐃) op a (plusCodes ws hE z₁ v).val (plusCodes ws hE z₂ v).val
      (plusCodes ws hE z₃ v).val (plusCodes ws hE z v).val)
  (hW : ∀ (W : FreeGroup ℕ) s (i₁ i₂ i₃ i : Fin ((𝐃).slots s)),
    (𝐃).globalSlot ⟨s,i⟩ = op ((𝐃).globalSlot ⟨s,i₁⟩) ((𝐃).globalSlot ⟨s,i₂⟩) ((𝐃).globalSlot ⟨s,i₃⟩) →
    (𝐃).globalSlot ((𝐠 z) W ⟨s,i⟩) = op ((𝐃).globalSlot ((𝐠 z₁) W ⟨s,i₁⟩))
      ((𝐃).globalSlot ((𝐠 z₂) W ⟨s,i₂⟩)) ((𝐃).globalSlot ((𝐠 z₃) W ⟨s,i₃⟩)))
  (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c)
    (hleafU : ∀ c' : CExpr (plusRD X R ex).signature, SymPlGH.Evaluation.Odd.Record.IsLeafC c' → (∀ k, c' ≠ .occ k) →
      ∀ {E' : Σ u v, OExpr (plusRD X R ex).signature u v} {ps' : List ℕ},
        CExpr.expandVars (plusX X R ex) ws c' = some (E', ps') → wordPerm (𝐓𝐋𝐔).σ E'.1 = wordPerm (𝐓𝐋𝐔).σ E'.2.1)

include hop hvar hW hpass hleafU

set_option maxHeartbeats 4000000 in
/-- The four hidden names of a turn are compatible when the four reader codes of each
variable are compatible and every word in the lists preserves compatibility. -/
theorem plusHiddenName_readerCodes4 {m : ℕ} (hm : m < (𝐰𝐜).length)
    (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m) {a : Fin (𝐃).letters}
    (ha : (𝐓𝐋𝐔).kindAt 1 E (𝐰𝐜)[m] = .reader a) :
    ReaderCodes4 (𝐃) op a
      (plusHiddenName ws hE (plusDiscTurns ws hE) z₁ (𝐰𝐜)[m]).val
      (plusHiddenName ws hE (plusDiscTurns ws hE) z₂ (𝐰𝐜)[m]).val
      (plusHiddenName ws hE (plusDiscTurns ws hE) z₃ (𝐰𝐜)[m]).val
      (plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m]).val := by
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
  have hτm : ∀ z m (hm : m < (𝐰𝐜).length), (plusDiscTurns ws hE z)[m]? =
      some (match plusChainAt X R ex ws c m with
        | some p => ⟨chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
            (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c (List.ofFn (plusCodes ws hE z)) p.2
            (slotVal (List.ofFn (plusCodes ws hE z)) p.1) % 𝐝, Nat.mod_lt _ (hdpos m hm)⟩
        | none => ⟨0, hdpos m hm⟩) := by
    intro z m hm
    unfold plusDiscTurns
    rw [dite_eq_left_of_eq_true (eq_true (hdpos m hm)), List.getElem?_map, List.getElem?_range hm, Option.map_some]
    rfl
  have hxa : a = (𝐫𝐥)[m]'(hlenK ▸ hm) := LabShape.reader.inj (ha.symm.trans (hb m hm))
  subst hxa
  have hval (u : 𝒵) : (plusHiddenName ws hE (plusDiscTurns ws hE) u (𝐰𝐜)[m]).val =
      match plusChainAt X R ex ws c m with
        | some p => chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
            (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c (𝐲 u) p.2 (slotVal (𝐲 u) p.1) % 𝐝
        | none => 0 := by
    rw [plusHiddenName_eq (plusDiscTurns ws hE) u hm hfirst (hτm u m hm)]
    cases plusChainAt X R ex ws c m <;> rfl
  rw [hval, hval, hval, hval]
  cases hc : plusChainAt X R ex ws c m with
  | none =>
    let i : Fin ((𝐃).readerCount ((𝐫𝐥)[m]'(hlenK ▸ hm))) := ⟨0, plusTD_readerCount_posT X R ex _⟩
    exact ⟨i, i, i, i, rfl, rfl, rfl, rfl, (hop _).symm⟩
  | some p =>
    obtain ⟨x₀, x₁, h₁, h₂, h₃⟩ := plusChainAt_spec hc
    obtain ⟨W, hF⟩ := plusChainTransport_word X R ex (𝐜𝐨𝐝𝐞) hpass hleafU ⟨_, _, hE⟩ p.2 x₀ x₁ h₂
    obtain ⟨a₀, ha₀⟩ := leafEntry_of_varLettersX (𝐓𝐋𝐔) (plusX X R ex) ws c h₁
    have ha' := hturnE x₁ m hm h₃
    obtain ⟨xs, hv, hk, hsa⟩ := hvarK x₀ p.1 a₀ h₁ ha₀
    rw [List.getD_eq_getElem _ _ hv] at hk
    have hr := hvar ⟨p.1, hv⟩ xs hk
    have hslot (u : 𝒵) : (plusCodes ws hE u ⟨p.1, hv⟩).val = slotVal (𝐲 u) p.1 := by
      simp [slotVal, hv]
    rw [hslot, hslot, hslot, hslot] at hr
    have hf (u : 𝒵) := (hF (𝐲 u) a₀ _ ha₀ ha').congr_sort hsa rfl
    exact hr.push (hf z₁) (hf z₂) (hf z₃) (hf z) (hW W)



set_option maxHeartbeats 4000000 in
/-- The prescribed numbers of every reader respect the operation, including the
unselected readers supplied by the names of turns. -/
theorem plusPresNum_readerCodes4 (j : ℕ) (hj : j < Expr.arity E) (a : Fin (plusRD X R ex).letters)
    (l : Equiv.Perm (ClassVariant D DL DR C)) (hk : (𝐓𝐋𝐔).kindAt 1 E j = .reader ((𝐓𝐋𝐔).lo l a)) :
    ReaderCodes4 (𝐃) op ((𝐓𝐋𝐔).lo l a)
      (plusPresNum ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z₁ j a).val
      (plusPresNum ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z₂ j a).val
      (plusPresNum ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z₃ j a).val
      (plusPresNum ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z j a).val := by
  let hid := plusHiddenName ws hE (plusDiscTurns ws hE)
  have hex : ∃ y : 𝒵 → Fin 𝐝, (∀ u, plusRootPres ws hE hid u j = some (y u)) ∧
      ReaderCodes4 (𝐃) op ((𝐓𝐋𝐔).lo l a) (y z₁).val (y z₂).val (y z₃).val (y z).val := by
    by_cases hjps : j ∈ ps
    · obtain ⟨v, rfl⟩ := List.mem_iff_get.mp hjps
      exact ⟨fun u => plusCodes ws hE u v, fun u => plusRootPres_sel hid u v, hvar v _ hk⟩
    refine ⟨fun u => hid u j, fun u => plusRootPres_hidden hid u (by rwa [exists_get_iff_mem]) hk, ?_⟩
    have hjw : j ∈ 𝐰𝐜 := by
      rcases plusExpansion_cover X R ex ws c 1 hE j hj with (h | h) | h
      · exact absurd h hjps
      · exact h
      · rw [(𝐓𝐋𝐔).kindAt_eq_perm_of_freeCoord 1 E j h] at hk
        cases hk
    have hm : (𝐰𝐜).idxOf j < (𝐰𝐜).length := List.idxOf_lt_length_iff.mpr hjw
    have hmj : (𝐰𝐜)[(𝐰𝐜).idxOf j] = j := List.getElem_idxOf hm
    have hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[(𝐰𝐜).idxOf j] = (𝐰𝐜).idxOf j := by rw [hmj]
    have ht := plusHiddenName_readerCodes4 hop hvar hW hpass hleafU hm hfirst (a := (𝐓𝐋𝐔).lo l a) (by rw [hmj]; exact hk)
    rw [hmj] at ht
    exact ht
  obtain ⟨y, hy, i₁, i₂, i₃, i, h₁, h₂, h₃, h, hi⟩ := hex
  have he (u : 𝒵) (k : Fin ((𝐃).readerCount ((𝐓𝐋𝐔).lo l a))) (hu : (y u).val = k.val) :
      (plusPresNum ws hE hid u j a).val = k.val := by
    have hlt : (y u).val < (plusRD X R ex).readerCount a := by
      rw [hu, ← (𝐡𝐫) l a]
      exact k.isLt
    unfold plusPresNum
    rw [hy]
    simp only [Option.map_some, Option.getD_some, decSlot, hlt, dite_true]
    exact hu
  exact ⟨i₁, i₂, i₃, i, he _ _ h₁, he _ _ h₂, he _ _ h₃, he _ _ h, hi⟩

end Plus


end SymPlGH.Paper.Section14Record
