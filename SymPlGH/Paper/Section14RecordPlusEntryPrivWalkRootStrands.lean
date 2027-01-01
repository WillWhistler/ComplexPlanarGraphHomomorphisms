module

public import SymPlGH.Paper.Section14RecordPlusEntryLive
public import SymPlGH.Even.Direct.Route.RouteLeafCoupons

/-!
# The node facts of the strands at the private expression of `D⁺` (Section 14.10; Lemma 14.37)

The node facts of the strands at the lifts (`LiftedLetters.LiftedStrandInputs`) at the expansion of `D⁺` with a table
`tbl` and a rail `rail` (the private expression), read at the lifted letters of the typed datum of the expansion, its
coupon image and the twist of the copy reorders, as at the expansion `D⁺` itself (`plusLiftedStrandInputs`):

* the table clause asks that the slots of an entry name its labels, on the diagonal at a leaf and at a strip (`privTabC`, `LeafDiag`,
  `StripDiagP`), and the output of a table is
  the output of its entry at the labels read from its slots (`privTabF`);
* when the entries of the table are untwisted and forced up to their read layers, the output of a table is the output
  selected word of its entry, its labels are fixed by its slots, and it vanishes off its clause (`privTableFlow`,
  `privTableLabels`, `privTableVanish`), and the top labels are read from the tuple (`privTop`);
* the read cups are those of `D⁺`; a cap reads its word unless it is a rail word, where it is the genuine cap
  (`privCapVanish`, `privCapLabels`);
* when the typed images of the entries keep the selected parts off the summed letters, so do the expansions of the
  word nodes (`privWordKeeps_of`).

So the node facts hold (`privLiftedStrandInputs`).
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

/-! ## The table clause and the table output -/

/-- **The diagonal of a leaf** with `n` letters on the source word `u` at the input selection `σ`: at
every letter `j` of its target `Z`, on the source `[Aᵛ] Z [A]`, when the letter `j + 1` of the source is not summed,
its four slots `4j, …, 4j + 3` (the read cup, the passage of the rail and the read cap of the letter) name the position
of that letter in `σ`. -/
def LeafDiag {d : ℕ} {readers : Fin (plusRD X R ex).letters → ℕ} (u : List (Fin (plusRD X R ex).letters)) (n : ℕ)
    (τ : List (Fin d)) (σ : TSel readers) : Prop :=
  ∀ j < n, ∀ h : j + 1 < u.length, plusSm X R ex u[j + 1] = false → ∀ i < 4, slotVal τ (4 * j + i) = σ.pos (j + 1)

/-- **The diagonal of a strip** with a far word of `m` letters: the slots of the read cup of the
strip word pair the slot `i` with the slot `2m - 1 - i`. -/
def StripDiagP {d : ℕ} (m : ℕ) (τ : List (Fin d)) : Prop :=
  ∀ i < m, slotVal τ i = slotVal τ (2 * m - 1 - i)

open Classical in
/-- **The table clause of the private expression** (Section 14.10, 'Numbered strings'): the slots of an
untwisted entry name its labels at the lift, and at a leaf of an island core (a label of the class `leafL`) with a
target off the summed letters they are on its diagonal, and at a strip (a label of the class `stripL`) they are on the
diagonal of its read cup. -/
def privTabC (leafL stripL : ℕ → Bool) (ws : WordProgram) {d : ℕ} (l : ℕ) (s t : ℕ × Bool) (ρ : Equiv.Perm 𝐕)
    (τ : List (Fin d)) (σ : TSel (fun a => (plusRD X R ex).readerCount a)) : Prop :=
  (match (𝐗).table l (portWordAt ws s) (portWordAt ws t) with
    | some e => if h : Expr.Untwisted (𝐓𝐋𝐔).σ e then
        ((𝐓𝐋𝐔).liftSlotLabels (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) ρ e h τ).isSome else True
    | none => True) ∧
  (leafL l = true → (∀ y ∈ portWordAt ws t, plusSm X R ex (plusLo X R ex y) = false) →
    LeafDiag X R ex ((portWordAt ws s).map (plusLo X R ex)) (portWordAt ws t).length τ σ) ∧
  (stripL l = true → StripDiagP (RouteCoupons.farWordOf (portWordAt ws t)).length τ)

/-- **The table output of the private expression**: the output selected word of its entry at the labels read from its
slots. -/
abbrev privTabF {d : ℕ} (ws : WordProgram) :
    ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin d) → TSel (fun a => (plusRD X R ex).readerCount a) →
      TSel (fun a => (plusRD X R ex).readerCount a) :=
  (𝐓𝐋𝐔).liftTabF (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) (𝐗) ws (plusCouponOutLS X R ex)

variable {X R ex rail tbl}
variable (hU : ∀ l us vs e, tbl l us vs = some e → Expr.Untwisted (𝐓𝐋𝐔).σ e)
  (hFo : ∀ l us vs e, tbl l us vs = some e → ForcedRBy (𝐋𝐍) e)

section Irreducible

attribute [local irreducible] plusCore plusTD

include hFo in
/-- **The typed images of the entries of the table are forced up to their read layers.** -/
theorem privXF : ∀ l us vs e, tbl l us vs = some e → ∀ ρ h,
    ForcedR (plusTDatum X R ex) (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) :=
  fun l us vs e he ρ h => LiftedLetters.forcedR_typedImage (plusTypedImage X R ex) (plusTD_laws X R ex)
    (plusTwist X R ex) (plusTwist_unit X R ex) ρ e h (hFo l us vs e he)

end Irreducible

variable {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d) (hr : ∀ a, (plusRD X R ex).readerCount a ≤ d)
  (ws : WordProgram)

include hU hFo in
/-- **The output of a table of the private expression is the output selected word of its entry** (`TableFlowL`). -/
theorem privTableFlow :
    (𝐓𝐋𝐔).TableFlowL (plusTD_laws X R ex) (𝐡𝐫𝐝) (plusCouponOutLS X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (plusTwist X R ex) 𝐚𝐜𝐭 (𝐗) ws code hr (privTabF X R ex rail tbl ws) :=
  fun l s t _ _ hE ρ ℓ τ tu hc hy _ => (𝐓𝐋𝐔).liftTabF_flow (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝)
    (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr
    (plusTD_readerCount_le X R ex hr) hU (privXF hFo) l s t hE ρ ℓ τ tu hc hy

include hU hFo in
/-- **The labels of a table of the private expression are fixed by its slots** (`TableLabelsL`). -/
theorem privTableLabels :
    (𝐓𝐋𝐔).TableLabelsL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (𝐗) ws code hr :=
  fun l s t _ _ hE ρ ℓ ℓ' τ hc hc' hy hy' => (𝐓𝐋𝐔).liftTab_labels (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝)
    (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr
    (plusTD_readerCount_le X R ex hr) hU (privXF hFo) l s t hE ρ ℓ ℓ' τ hc hc' hy hy'

include hFo in
/-- **The top labels of the private expression are read from the tuple at every right lift** (`TopL`). -/
theorem privTop :
    (𝐓𝐋𝐔).TopL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (𝐗) ws code hr
      (EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) :=
  fun c _ _ hE ρ ℓ y hc hy => topCL_spec code 𝐚𝐜𝐭 (EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws)
    (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) ws hr
    (liftedSelLaws_lift (laws := plusTD_laws X R ex) (A := plusTwist X R ex) (act := 𝐚𝐜𝐭) (𝐓𝐋𝐔)
      (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusCouponOutLS X R ex)
      (plusCouponOutLS_letters X R ex))
    (fun c _ _ hE => inPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws c hE)
    (fun c _ _ hE => outPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws c hE)
    (routeLeaf_htop (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (plusCore X R ex) rail tbl
      (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_laws X R ex) (copySlotConj_apply_one _ _)
      (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex) hFo (fun a => (plusRD X R ex).readerCount a) ws)
    c hE ρ ℓ y hc hy

variable (leafL : ℕ → Bool)
  (hleafV : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (𝐗) ws (.table l s t) = some (E, ps) → leafL l = true → ∀ (ρ : Equiv.Perm 𝐕)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) E.2.2)
    (τ : List (Fin d)) (tu : TSel (fun a => (plusRD X R ex).readerCount a)),
    (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 →
    (∀ y ∈ portWordAt ws t, plusSm X R ex (plusLo X R ex y) = false) →
    ¬ LeafDiag X R ex ((portWordAt ws s).map (plusLo X R ex)) (portWordAt ws t).length τ tu →
    (𝐓𝐋𝐔).unitL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex)
      (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) ρ E.2.2 ℓ *
        (𝐓𝐋𝐔).selAtL (plusTD_laws X R ex) E.1 (leftLift (𝐓𝐋𝐔).σ E.1 ρ) tu.pos = 0)
  (stripL : ℕ → Bool)
  (hstripV : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (𝐗) ws (.table l s t) = some (E, ps) → stripL l = true → ∀ (ρ : Equiv.Perm 𝐕)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) E.2.2)
    (τ : List (Fin d)) (tu : TSel (fun a => (plusRD X R ex).readerCount a)),
    (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 →
    ¬ StripDiagP (RouteCoupons.farWordOf (portWordAt ws t)).length τ →
    (𝐓𝐋𝐔).unitL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex)
      (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) ρ E.2.2 ℓ *
        (𝐓𝐋𝐔).selAtL (plusTD_laws X R ex) E.1 (leftLift (𝐓𝐋𝐔).σ E.1 ρ) tu.pos = 0)

include hU hFo hleafV hstripV in
/-- **A table of the private expression vanishes on the selection where its clause fails**, at every right lift: off
the labels named by its slots never (they are named), off the diagonal of a leaf by the vanishing of the leaf
(`hleafV`), off the diagonal of the read cup of a strip by the vanishing of the strip (`hstripV`). -/
theorem privTableVanish : ∀ (l : ℕ) (s t : ℕ × Bool)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (𝐗) ws (.table l s t) = some (E, ps) → ∀ (ρ : Equiv.Perm 𝐕)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) E.2.2)
    (τ : List (Fin d)) (tu : TSel (fun a => (plusRD X R ex).readerCount a)),
    (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ privTabC X R ex rail tbl leafL stripL ws l s t ρ τ tu →
    (𝐓𝐋𝐔).unitL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex)
      (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) ρ E.2.2 ℓ *
        (𝐓𝐋𝐔).selAtL (plusTD_laws X R ex) E.1 (leftLift (𝐓𝐋𝐔).σ E.1 ρ) tu.pos = 0 := by
  intro l s t E ps hE ρ ℓ τ tu hc hy htu hn
  by_cases hlf : leafL l = true ∧ (∀ y ∈ portWordAt ws t, plusSm X R ex (plusLo X R ex y) = false) ∧
      ¬ LeafDiag X R ex ((portWordAt ws s).map (plusLo X R ex)) (portWordAt ws t).length τ tu
  · exact hleafV l s t hE hlf.1 ρ ℓ τ tu hc hy htu hlf.2.1 hlf.2.2
  by_cases hst : stripL l = true ∧ ¬ StripDiagP (RouteCoupons.farWordOf (portWordAt ws t)).length τ
  · exact hstripV l s t hE hst.1 ρ ℓ τ tu hc hy htu hst.2
  obtain ⟨e, he, rfl, rfl⟩ := LiftedLetters.expandVars_table_inv hE
  refine absurd ⟨?_, fun hl hu => Classical.byContradiction fun hd => hlf ⟨hl, hu, hd⟩,
    fun hl => Classical.byContradiction fun hd => hst ⟨hl, hd⟩⟩ hn
  have hU' := hU l _ _ e he
  have hsl := (𝐓𝐋𝐔).liftSlotLabels_eq (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) (plusTwist X R ex)
    (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr (plusTD_readerCount_le X R ex hr) ρ e hU'
    (privXF hFo _ _ _ e he ρ hU') ℓ τ hc hy
  rw [show (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e from he]
  dsimp only
  simp only [hsl, Option.isSome_some]
  split <;> rfl

/-! ## The caps -/

/-- The cap of a word of the private expression is untwisted: a read cap or a genuine cap. -/
theorem privCapU (w : Word) : Expr.Untwisted (𝐓𝐋𝐔).σ (wordCapAt (plusLo X R ex) (𝐜𝐚) rail w) :=
  untwisted_wordCapAt (𝐓𝐋𝐔).σ (plusLo X R ex) _
    (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞)) rail w

/-- **The read cap of a word of the private expression off the rails vanishes off the diagonal of its slots**: it is the read cap of `D⁺`. -/
theorem privCapVanish : ∀ (w : Word), railWord rail w = false → ∀ (ρ : Equiv.Perm 𝐕)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a)
      (readCap (plusLo X R ex) (𝐜𝐚) w)) (τ : List (Fin d)),
    (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) ρ (readCap (plusLo X R ex) (𝐜𝐚) w) ℓ →
    Agrees code hr (readCap (plusLo X R ex) (𝐜𝐚) w) ℓ (readSlots (readCap (plusLo X R ex) (𝐜𝐚) w)) τ →
    ¬ TurnDiag w.length (LiftedLetters.slotPos τ) →
    (𝐓𝐋𝐔).unitL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex)
      (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) ρ (readCap (plusLo X R ex) (𝐜𝐚) w) ℓ = 0 :=
  fun w _ => plusCapVanish X R ex code hr w (railWord_noRail w)

/-- **The labels of the cap of a word of the private expression are fixed by its slots at every right lift**
(`CapLabelsL`), none at a rail word, whose cap is forced. -/
theorem privCapLabels (railT : Letter → Bool)
    (hrailT : ∀ x l, railT (routeTypedLetter (routeKeyData X R).names (routePerm X) x l) = rail x) :
    (𝐓𝐋𝐔).CapLabelsL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (𝐗)
      (𝐜𝐚) rail code hr :=
  fun w ρ ℓ ℓ' τ hc hc' hy hy' => (𝐓𝐋𝐔).labels_eq_of_slots (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝)
    (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr
    (plusTD_readerCount_le X R ex hr) ρ _ (privCapU w)
    (LiftedLetters.forcedR_typedWordCapAt (R₀ := plusRD X R ex) (plusTypedImage X R ex) (plusTD_laws X R ex)
      (lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex))
      (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
      (routeTypedLetter_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
      ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))
      (plusHcap X R ex) (plusCapForced X R ex) (rail' := railT) hrailT w ρ (privCapU w))
    ℓ ℓ' τ hc hc' hy hy'

/-! ## The word nodes -/

include hU in
/-- **The expansions of the word nodes of the private expression keep the selected parts off the colours at the
lifts**, when the typed images of the entries of its table keep them (`WordKeepsL`). -/
theorem privWordKeeps_of
    (hXK : ∀ l us vs e, tbl l us vs = some e → ∀ ρ h,
      KeepsSelS (plusTD_laws X R ex) (plusSmT X R ex) (plusCouponOutS X R ex)
        (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h)) :
    (𝐓𝐋𝐔).WordKeepsL (plusTD_laws X R ex) (plusSm X R ex) (𝐡𝐫𝐝) (plusCouponOutLS X R ex)
      (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (𝐗) ws :=
  (𝐓𝐋𝐔).liftWordKeeps (plusSm X R ex) (plusSmT X R ex) (plusSmT_lo X R ex) (plusTypedImage X R ex) (plusTD_laws X R ex)
    (𝐡𝐫𝐝) (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) (plusCouponOutS X R ex)
    (plusCouponOutLS X R ex) (plusCouponOutLS_spec X R ex) (plusCouponOutLS_letters X R ex) (𝐗) ws hU hXK
    (fun W e he => by
      have he' : some (readCup (plusLo X R ex) (𝐜𝐮) W) = some e := he
      obtain rfl := Option.some.inj he'
      exact ⟨plusCupU X R ex W, fun ρ => LiftedLetters.keepsSelS_typedReadCup (R₀ := plusRD X R ex)
        (plusTypedImage X R ex)
        (plusTD_laws X R ex) (lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex))
        (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
        (routeTypedLetter_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
        ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))
        (plusHcupT X R ex) (plusSmT X R ex) (plusCouponOutS_letters X R ex) W ρ (plusCupU X R ex W)⟩)

/-! ## The node facts -/

include hU hFo hleafV hstripV in
/-- **The node facts of the strands at the private expression at the lifts** (`LiftedStrandInputs`; Section 14.10, Lemma 14.37): at the lifted letters of the typed datum of the
expansion, its coupon image, the twist of the copy reorders, the colours summed, the coupons with summed outputs
carrying, no strip label, the rail `rail` read on the typed letters by `railT`, the table clause `privTabC` and the
table output `privTabF`, when the entries of the table are untwisted, forced up to their read layers, their typed
images keep the selected parts off the summed letters, and its leaves vanish off their diagonals. -/
theorem privLiftedStrandInputs (railT : Letter → Bool)
    (hrailT : ∀ x l, railT (routeTypedLetter (routeKeyData X R).names (routePerm X) x l) = rail x)
    (hXK : ∀ l us vs e, tbl l us vs = some e → ∀ ρ h,
      KeepsSelS (plusTD_laws X R ex) (plusSmT X R ex) (plusCouponOutS X R ex)
        (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h)) :
    (𝐓𝐋𝐔).LiftedStrandInputs (plusTD_laws X R ex) (plusSm X R ex) (𝐡𝐫𝐝) (plusCouponOutLS X R ex)
      (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (𝐗) ws (by exact 𝐜𝐮) (by exact 𝐜𝐚)
      rail code hr (plusCarries X R ex) (fun _ => false)
      (EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws)
      (privTabC X R ex rail tbl leafL stripL ws) (privTabF X R ex rail tbl ws) where
  couponLetters := plusCouponOutLS_letters X R ex
  couponSel := plusCouponSel X R ex
  couponFlow := plusCouponFlowLS X R ex
  wordKeeps := privWordKeeps_of hU ws hXK
  cupVanish := plusCupVanish X R ex code hr
  capVanish := privCapVanish code hr
  cupLabels := plusCupLabels X R ex code hr
  capLabels := privCapLabels code hr railT hrailT
  tableVanish := fun l s t _ _ hE _ => privTableVanish hU hFo code hr ws leafL hleafV stripL hstripV l s t hE
  tableCongr := fun l s t _ _ hE _ ρ τ tu tu' _ _ ha hC => by
    obtain ⟨e, he, rfl, rfl⟩ := LiftedLetters.expandVars_table_inv hE
    exact ⟨hC.1, fun hl hu j hj hlt hsm i hi => (hC.2.1 hl hu j hj hlt hsm i hi).trans (ha (j + 1) hlt hsm), hC.2.2⟩
  tableFlow := privTableFlow hU hFo code hr ws
  tableLabels := privTableLabels hU hFo code hr ws
  top := privTop hFo code hr ws

end SymPlGH.Paper.Section14Record
