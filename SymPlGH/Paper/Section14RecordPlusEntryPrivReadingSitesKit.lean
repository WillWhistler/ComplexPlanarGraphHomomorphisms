module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSitesSlots
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootStrands

/-!
# The table clause of the private expression from its three conditions (Section 14.10; proof of Lemma 14.23)

The table clause of the private expression (`privTabC`) holds at slots that name the labels of an untwisted entry at
the lift (the clause `SlotsSome` at the table), lie on the diagonal of a leaf against the reads of its decoder, and lie
on the diagonal of the read cup of a strip (`privTabC_of_three`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey) (rail : Letter → Bool)
  (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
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
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail tbl
set_option hygiene false in
local notation "𝐋𝐍" => RouteLiftNat (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)


variable {X R ex rail tbl}

/-- **The table clause of the private expression from its three conditions**: the labels named at the slots, the
diagonal of a leaf at the positions of its input, the diagonal of the read cup of a strip. -/
theorem privTabC_of_three (leafL stripL : ℕ → Bool) (ws : WordProgram) {d : ℕ} (ρ : Equiv.Perm 𝐕) (l : ℕ)
    (s t : ℕ × Bool) (τ : List (Fin d)) (σ : TSel (fun a => (plusRD X R ex).readerCount a))
    (hc : SlotsSome (𝐓𝐋𝐔) (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) (𝐗) ws (𝐜𝐮)
      (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) ρ (.table l s t) τ)
    (hleaf : leafL l = true → ∀ j < (portWordAt ws t).length, ∀ i < 4, slotVal τ (4 * j + i) = σ.pos (j + 1))
    (hstrip : stripL l = true → ∀ k < (RouteCoupons.farWordOf (portWordAt ws t)).length,
      slotVal τ k = slotVal τ (2 * (RouteCoupons.farWordOf (portWordAt ws t)).length - 1 - k)) :
    privTabC X R ex rail tbl leafL stripL ws l s t ρ τ σ := by
  refine ⟨?_, fun hl _ j hj _ _ i hi => hleaf hl j hj i hi, hstrip⟩
  simp only [SlotsSome] at hc
  split
  · rename_i e he
    rw [he] at hc
    simp only at hc
    by_cases hU : Expr.Untwisted (𝐓𝐋𝐔).σ e
    · simp only [hU, dite_true] at hc ⊢
      exact hc
    · simp [hU]
  · trivial

variable (hU : ∀ l us vs e, tbl l us vs = some e → Expr.Untwisted (𝐓𝐋𝐔).σ e)
  (hFo : ∀ l us vs e, tbl l us vs = some e → ForcedRBy (𝐋𝐍) e)

include hU hFo in
/-- **At a labelling of the private expression consistent at a right lift whose turn slots are the turn tuple, its
tables name their labels at their slots.** -/
theorem privSlotsSome {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d) (hr : ∀ a, (plusRD X R ex).readerCount a ≤ d)
    (ws : WordProgram) (c : CExpr (plusRD X R ex).signature) {E : Σ u v, OExpr (plusRD X R ex).signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (𝐗) ws c = some (E, ps)) (ρ : Equiv.Perm 𝐕)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) E.2.2) (t : List (Fin d))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) ρ E.2.2 ℓ)
    (hw : Agrees code hr E.2.2 ℓ (wordCoords ws (𝐗) (turnCoords (𝐗) (𝐜𝐮) ws) c) t) :
    SlotsSome (𝐓𝐋𝐔) (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) (𝐗) ws (𝐜𝐮)
      (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) ρ c t :=
  slotsSome_of_cons (𝐓𝐋𝐔) (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) (𝐗) ws (𝐜𝐮)
    (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g)
    code hr (plusTD_readerCount_le X R ex hr) (fun _ => rfl) hU (privXF hFo)
    (fun c _ _ hE => outPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws c hE) c hE ρ ℓ t hc hw

include hU hFo in
/-- **The slots of an island core of the private expression ask the private table clause** at the reading `(y, t)`
read at the private root: the turn tuple is read from an oracle fitting the turn coordinates under the strip
condition (`hfit`), the root has a consistent labelling at the root lift agreeing with the turn tuple
(`privRoot_hdef`), the site is reached along the flow, the sources of its strips are the enlarged leg, and the slots of
its leaves carry the reads of their decoders (`LeafEqs`, `leafSlot_eq`). -/
theorem islandSlots_privSite [(plusTDatum X R ex).PrincipalReaders] {d : ℕ}
    (code : (plusTDatum X R ex).Perms ↪ Fin d) (hr : ∀ a, (plusRD X R ex).readerCount a ≤ d)
    (hrT : ∀ a, (plusTDatum X R ex).readerCount a ≤ d)
    (leafL stripL : ℕ → Bool) (ws : WordProgram) (c : CExpr (plusRD X R ex).signature)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ} (hE : CExpr.expandVars (𝐗) ws c = some (E, ps))
    (A : SelAlg (plusTDatum X R ex)) (O : ℕ → A.Sel) (Q' : CExpr (plusRD X R ex).signature → A.Sel → Prop)
    (hfit : OracleFits (turnCoords (𝐗) (𝐜𝐮) ws) A O
      (fun g σ => StripPairW (S := (plusRD X R ex).signature) ws stripL g (A.den σ) ∧ Q' g σ) c 0)
    (y : List (Fin d)) (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) E.2.2)
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) 1 E.2.2 ℓ)
    (hw : Agrees code hr E.2.2 ℓ (wordCoords ws (𝐗) (turnCoords (𝐗) (𝐜𝐮) ws) c) (oracleTurns hrT A O c 0))
    {inProgram : CExpr (plusRD X R ex).signature → Equiv.Perm 𝐕} {act' : Equiv.Perm 𝐕 → (plusTDatum X R ex).Perms →
      (plusTDatum X R ex).Perms}
    {couponOutL : Equiv.Perm 𝐕 → Fin (plusRD X R ex).signature.coupons → (plusTDatum X R ex).Perms →
      TSel (fun a => (plusRD X R ex).readerCount a) → TSel (fun a => (plusRD X R ex).readerCount a)}
    {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin d) → TSel (fun a => (plusRD X R ex).readerCount a) →
      TSel (fun a => (plusRD X R ex).readerCount a)}
    {carries : Fin (plusRD X R ex).signature.coupons → Bool} {yF : List (Fin d)}
    {e : CExpr (plusRD X R ex).signature} {vb tb oe : ℕ} {ρ : Equiv.Perm 𝐕}
    {σ : TSel (fun a => (plusRD X R ex).readerCount a)}
    (hsub : SubFlow (𝐓𝐋𝐔) (𝐡𝐫𝐝) code act' inProgram (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) couponOutL tabF carries yF
      (oracleTurns hrT A O c 0) e vb tb oe ρ σ c 0 0 0 1 [])
    (h3 : TablesAtV (𝐗) ws (𝐜𝐮) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws)
      (fun _ _ _ l s _ => stripL l = true → (portWordAt ws s).length = 3) ρ e vb tb)
    (hL : TablesAtV (𝐗) ws (𝐜𝐮) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) (fun _ vb tb l s t' => LeafCondAt (X := 𝐗) (ws := ws)
      (letterCup := 𝐜𝐮) (leafL := leafL) (y := y) (t := oracleTurns hrT A O c 0) vb tb l s t') ρ e vb tb) :
    IslandSlots (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) (privTabC X R ex rail tbl leafL stripL ws) leafL y
      (oracleTurns hrT A O c 0) ρ e vb tb := by
  set τ := oracleTurns hrT A O c 0 with hτ
  have hlen : τ.length = nTurns (𝐗) ws (𝐜𝐮) c := by
    rw [hτ, length_oracleTurns hrT c 0 hfit]; exact (nTurns_eq_turnLen c).symm
  have hτ0 : (τ.drop 0).take (nTurns (𝐗) ws (𝐜𝐮) c) = τ := by rw [List.drop_zero, ← hlen, List.take_length]
  -- the labels named at the slots
  have hS0 := privSlotsSome hU hFo code hr ws c hE 1 ℓ τ hc hw
  rw [← hτ0] at hS0
  have h1 := tablesAtV_of_slotsSome τ ρ e vb tb (slotsSome_subFlow hsub τ hS0)
  -- the strips
  have hO := tablesAtV_oracle (X := 𝐗) (ws := ws) (letterCup := 𝐜𝐮) (outP := EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws)
    (A := A) (O := O) (Q := fun g σ => StripPairW (S := (plusRD X R ex).signature) ws stripL g (A.den σ) ∧ Q' g σ)
    hrT τ 1 c 0 0 0 hfit hτ0
  have hSd := tablesAtV_stripDiag hrT ρ e vb tb (tablesAtV_subFlow hsub hO) h3
  exact islandSlots_of_three _ (fun ρ' l s t' τ' σ' hc' hl' hs' => privTabC_of_three leafL stripL ws ρ' l s t' τ' σ'
    hc' hl' hs') ρ e vb tb h1 hSd hL

end SymPlGH.Paper.Section14Record
