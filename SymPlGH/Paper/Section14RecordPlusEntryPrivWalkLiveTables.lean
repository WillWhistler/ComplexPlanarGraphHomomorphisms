module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCaps
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootStrands
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables
public import SymPlGH.Paper.Section14RecordPlusEntryLiveLetters
public import SymPlGH.Paper.Section14RecordPlusEvalTable

/-!
# The caps, the crossings and the transport tables of the private expression (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

The private expression of `D⁺` is read over the expansion with the rails of the route and an evaluation table: the
table of `D⁺` at the transport label and an island table elsewhere. Its caps read their slots or have summed letters
only (`capsReadSm_datumExpansionAt`): the cap of a rail word is the genuine cap, and the rails of the route are the
colour letters, the summed letters of `D⁺` (`plusSm_of_routeRail`, `privCapsReadSm`). A table at the transport label
is a table of `D⁺`: it passes its travelling letters, carries its slot at its new current (`privTablePassL_tr`) and
passes its letters unsummed or summed alike (`privCrossMask_tr`). A leaf of an island core passes the letters of its
target from the letters after them in its source; elsewhere nothing is passed (`privPasses`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Caps on rail words -/

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} (sm : Fin R.letters → Bool) (lo : Letter → Fin R.letters)
  (hd : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  (tbl : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (ws : WordProgram)

/-- **The caps of an expansion with unread rail caps read their slots or have summed letters only**, when the rail
letters are summed. -/
theorem capsReadSm_datumExpansionAt (hrail : ∀ a, rail a = true → sm (lo a) = true) :
    ∀ c : CExpr R.signature, CapsReadSm sm (datumExpansionAt lo hd rail tbl) ws (letterCupOf lo hd) c
  | .occ _ => trivial
  | .read _ => trivial
  | .select _ => trivial
  | .identity _ => trivial
  | .cup _ => trivial
  | .table _ _ _ => trivial
  | .cap q => fun hne => by
      cases hw : railWord rail (portWordAt ws q) with
      | true => exact Or.inr fun a ha => hrail a (rail_of_railWord hw a ha)
      | false =>
          refine Or.inl ?_
          have hcap : (datumExpansionAt lo hd rail tbl).cap (portWordAt ws q) =
              some (readCap lo (letterCapOf (R := R) lo hd) (portWordAt ws q)) := by
            show some (wordCapAt _ _ rail _) = _
            rw [wordCapAt_of_not_railWord hw]
          have hl : ∀ a, readSlots (letterCapOf (R := R) lo hd a) = [] := fun a => by
            unfold letterCapOf
            simp [readSlots_castSource, readSlots_castTarget, readSlots]
          rw [turnCoords_cap_of (letterCup := letterCupOf lo hd) hcap]
          intro h0
          have := congrArg List.length ((readSlots_readCap_of hl (portWordAt ws q)).symm.trans h0)
          simp only [List.length_map, length_readsSlots, List.length_append, List.length_nil] at this
          exact hne (List.eq_nil_of_length_eq_zero (by omega))
  | .comp f g => ⟨capsReadSm_datumExpansionAt hrail f, capsReadSm_datumExpansionAt hrail g⟩
  | .tensor f g => ⟨capsReadSm_datumExpansionAt hrail f, capsReadSm_datumExpansionAt hrail g⟩

end Generic

section Private

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey) (rail : Letter → Bool)
  (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
    X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐦𝐚𝐭𝐞" => tablePerm_dual D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusEvalTableT X R ex isl)
set_option hygiene false in
local notation "𝐋𝐍" => RouteLiftNat (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)


/-- **The rails of the route are summed letters of `D⁺`**: a rail is a colour letter. -/
theorem plusSm_of_routeRail (a : Letter) (h : routeRail X a = true) : plusSm X R ex (plusLo X R ex a) = true := by
  unfold plusSm
  refine decide_eq_true ?_
  rw [routeRail_eq X R, decide_eq_true_iff] at h
  obtain ⟨n, o⟩ := a
  rcases h with h | h
  · exact ⟨false, o, by simp only [colourAt, colourLetter, PhysicalLabels.strand]; rw [← h]; rfl⟩
  · exact ⟨true, o, by simp only [colourAt, colourLetter, PhysicalLabels.strand]; rw [← h]; rfl⟩

/-- **The caps of the private expression read their slots or have summed letters only.** -/
theorem privCapsReadSm (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex))
      (v.map (plusLo X R ex)))) (ws : WordProgram) (c : CExpr (plusRD X R ex).signature) :
    CapsReadSm (plusSm X R ex) (datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟)
      (conj := 𝐜)) (routeRail X) tbl) ws (𝐜𝐮) c :=
  capsReadSm_datumExpansionAt _ _ _ _ _ ws (fun a h => plusSm_of_routeRail X R ex a h) c

/-- **The letters passed by a table of the private expression**: the travelling letters of a table at the transport
label, as in `D⁺`; at a leaf of an island core (a label of the class `leafL`) every letter of its target, continuing
the letter after it in its source `[Aᵛ] Z [A]`; nothing elsewhere. -/
def privPasses (leafL : ℕ → Bool) (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) (j : ℕ) : Prop :=
  (l = plusTrLabel X R ∧ plusPasses ws l s t j) ∨
    (leafL l = true ∧ j < (portWordAt ws t).length ∧ tableCont ws s (portWordAt ws s).length j = j + 1)

variable {X R ex rail isl}
variable (ws : WordProgram)

theorem privTable_tr (u v : Word) :
    (𝐗).table (plusTrLabel X R) u v = (plusX X R ex).table (plusTrLabel X R) u v :=
  plusEvalTableT_tr X R ex isl u v

/-- **A table of the private expression at the transport label passes its travelling letters and carries its slot at
its new current** (`TablePassL`), as a table of `D⁺`. -/
theorem privTablePassL_tr (leafL stripL : ℕ → Bool) (hleafTr : leafL (plusTrLabel X R) = false) {d : ℕ}
    {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusLo X R ex)) ((portWordAt ws t).map (plusLo X R
        ex))}
    (he : (𝐗).table (plusTrLabel X R) (portWordAt ws s) (portWordAt ws t) = some e) :
    TablePassL (𝐗) ws (𝐜𝐮) (privTabC X R ex rail (plusEvalTableT X R ex isl) leafL stripL ws (d := d))
      (privTabF X R ex rail (plusEvalTableT X R ex isl) ws) (privPasses X R leafL ws) plusTabTurns (plusTrLabel X R) s
          t := by
  have hT := privTable_tr (X := X) (R := R) (ex := ex) (rail := rail) (isl := isl)
  have he' : (plusX X R ex).table (plusTrLabel X R) (portWordAt ws s) (portWordAt ws t) = some e := by
    rw [← hT]; exact he
  intro ρ τ σ hσ hτ hC
  have hn : nTurns (𝐗) ws (𝐜𝐮) (.table (plusTrLabel X R) s t) =
      nTurns (plusX X R ex) ws (𝐜𝐮) (.table (plusTrLabel X R) s t) := by
    simp only [nTurns, wordCoords, turnCoords, he, he']
    rfl
  have hC' : plusTabC X R ex ws (plusTrLabel X R) s t ρ τ σ := by
    have hC1 := hC.1
    unfold plusTabC
    rw [he] at hC1
    rw [he']
    exact hC1
  have hF : privTabF X R ex rail (plusEvalTableT X R ex isl) ws (plusTrLabel X R) s t ρ τ σ =
      plusTabF X R ex ws (plusTrLabel X R) s t ρ τ σ := by
    simp only [privTabF, plusTabF, LiftedLetters.liftTabF, he, he']
    rfl
  have H := plusTablePassL X R ex ws (𝐜𝐮) he' ρ τ σ hσ (hτ.trans hn) hC'
  rw [hF, hn]
  refine ⟨fun j hj hp => ?_, H.2⟩
  rcases hp with hp | hp
  · exact H.1 j hj hp.2
  · rw [hleafTr] at hp
    exact absurd hp.1 Bool.false_ne_true

/-- **A table of the private expression at the transport label passes its letters unsummed or summed alike.** -/
theorem privCrossMask_tr (leafL : ℕ → Bool) (hleafTr : leafL (plusTrLabel X R) = false) {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusLo X R ex)) ((portWordAt ws t).map (plusLo X R
        ex))}
    (he : (𝐗).table (plusTrLabel X R) (portWordAt ws s) (portWordAt ws t) = some e) :
    CrossMask (plusSm X R ex) (𝐗) ws (privPasses X R leafL ws) (.table (plusTrLabel X R) s t) := by
  have he' : (plusX X R ex).table (plusTrLabel X R) (portWordAt ws s) (portWordAt ws t) = some e := by
    rw [← privTable_tr (X := X) (R := R) (ex := ex) (rail := rail) (isl := isl)]; exact he
  have hE : CExpr.expandVars (plusX X R ex) ws (.table (plusTrLabel X R) s t) = some (⟨_, _, e⟩, []) := by
    simp only [CExpr.expandVars, he']
    rfl
  have H := plusCrossMask X R ex ws (.table (plusTrLabel X R) s t) hE
  intro j hj hp
  rcases hp with hp | hp
  · exact H j hj hp.2
  · rw [hleafTr] at hp
    exact absurd hp.1 Bool.false_ne_true

/-- **A table of the private expression off the transport label and off the leaves passes nothing.** -/
theorem privCrossMask_ne (leafL : ℕ → Bool) {l : ℕ} (hl : l ≠ plusTrLabel X R) (hlf : leafL l = false)
    (s t : ℕ × Bool) : CrossMask (plusSm X R ex) (𝐗) ws (privPasses X R leafL ws) (.table l s t) := by
  intro _ _ hp
  rcases hp with hp | hp
  · exact absurd hp.1 hl
  · rw [hlf] at hp
    exact absurd hp.1 Bool.false_ne_true

/-- **The tables of the private expression pass their letters unsummed or summed alike**, when its leaf tables do. -/
theorem privCrossMask (leafL : ℕ → Bool) (hleafTr : leafL (plusTrLabel X R) = false)
    (hleaf : ∀ (l : ℕ) (s t : ℕ × Bool)
      (e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusLo X R ex)) ((portWordAt ws t).map (plusLo X R
          ex))),
      leafL l = true → (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e →
      CrossMask (plusSm X R ex) (𝐗) ws (privPasses X R leafL ws) (.table l s t)) :
    ∀ (c : CExpr (plusRD X R ex).signature) {E : Σ u v, OExpr (plusRD X R ex).signature u v}
    {ps : List ℕ}, CExpr.expandVars (𝐗) ws c = some (E, ps) →
      CrossMask (plusSm X R ex) (𝐗) ws (privPasses X R leafL ws) c
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .table l s t, _, _, h => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      by_cases hl : l = plusTrLabel X R
      · subst hl
        exact privCrossMask_tr ws leafL hleafTr he
      · cases hlf : leafL l with
        | false => exact privCrossMask_ne ws leafL hl hlf s t
        | true => exact hleaf l s t e hlf he
  | .comp f g, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨privCrossMask leafL hleafTr hleaf f hf, privCrossMask leafL hleafTr hleaf g hg⟩
  | .tensor f g, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨privCrossMask leafL hleafTr hleaf f hf, privCrossMask leafL hleafTr hleaf g hg⟩

end Private

end SymPlGH.Paper.Section14Record
