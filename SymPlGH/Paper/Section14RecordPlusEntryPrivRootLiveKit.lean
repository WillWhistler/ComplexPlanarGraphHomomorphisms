module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeafLinks
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKeepsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsForced
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShare
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeaves
public import SymPlGH.Even.Direct.LetterFitBridge

/-!
# The forced turn slots of the root of a private entry of `D⁺` at the kit (Section 14.10; Lemma 14.37)

At the kit, the private expression of `D⁺` is the expansion with the island table of the kit and the caps read off
the rails of the route. Its node facts at the lifts hold (`privKitStrandInputs`): the entries of the island table are
untwisted, forced up to their read layers and keep the selected parts off the summed letters, its leaves vanish off
their diagonals and its strips off the diagonals of their read cups, and a rail is read on the typed letters by the
rail of the name of the letter (`routeRail_canonLetter`). So when the oracle reads the flow of a family of chains with
share steps with unsummed starts, every labelling consistent at the lift `1`, reading the text tuple, with a nonzero
record, reads the turns of the oracle at the turn coordinates (`privRoot_hlive`, the field `hlive` of the root data).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐑" => routeTyping X

/-- **A rail is read on the canonical letter**: the rails are names, and a letter off the names reads as the first
name, an old letter, off the rails. -/
theorem routeRail_canonLetter (x : Letter) :
    routeRail X (canonLetter (routeKeyData X 𝐑).names x) = routeRail X x := by
  by_cases hname : x.1 ∈ (routeKeyData X 𝐑).names
  · rw [show canonLetter (routeKeyData X 𝐑).names x = x from Prod.ext (canonName_of_mem hname) rfl]
  · have hc : canonName (routeKeyData X 𝐑).names x.1 = 0 := by
      unfold canonName
      rw [ite_eq_right hname, routeKeyData_names]
      obtain ⟨n, hn⟩ : ∃ n, (routeLetters X).letterCount = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero (routeOldLetters_pos X).ne'
      change (List.range (routeLetters X).letterCount ++ _).headD 0 = 0
      rw [hn, List.range_succ_eq_map]
      rfl
    have hx : routeRail X x = false := by
      rw [routeRail_eq X 𝐑, decide_eq_false_iff_not]
      obtain ⟨hL, hR, -⟩ := routeNames_phys X 𝐑
      rintro (e | e) <;> exact hname (e ▸ by assumption)
    rw [hx, routeRail_eq X 𝐑, decide_eq_false_iff_not]
    change ¬ (canonName (routeKeyData X 𝐑).names x.1 = _ ∨ canonName (routeKeyData X 𝐑).names x.1 = _)
    rw [hc, routeStrandL_eq, routeStrandR_eq]
    have := routeOldLetters_pos X
    omega

/-- **The rail on the typed letters of the route**: the rail of the name of a typed letter. -/
def routeRailT (y : Letter) : Bool := routeRail X ((Nat.unpair y.1).1, y.2)

/-- **The rail on the typed letters reads the rail of the letter.** -/
theorem routeRailT_typed (x : Letter) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    routeRailT X (routeTypedLetter (routeKeyData X 𝐑).names (routePerm X) x l) = routeRail X x := by
  rw [← routeRail_canonLetter X x]
  simp only [routeRailT, routeTypedLetter, typedLetter, typedName_name]

variable (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)

variable {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
  (ws : WordProgram)

/-- **The node facts of the strands at the private expression of the kit** (`LiftedStrandInputs`): `privLiftedStrandInputs` at the island table of the kit, its leaves and strips
vanishing off their diagonals, its rail read on the typed letters by `routeRailT`. -/
theorem privKitStrandInputs :
    (𝐓𝐋𝐔).LiftedStrandInputs (plusTD_laws X 𝐑 𝐱) (plusSm X 𝐑 𝐱) (𝐡𝐫𝐝) (plusCouponOutLS X 𝐑 𝐱)
      (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱) 𝐚𝐜𝐭 (𝐗) ws (by exact 𝐜𝐮) (by exact 𝐜𝐚)
      (routeRail X) code hr (plusCarries X 𝐑 𝐱) (fun _ => false)
      (EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws)
      (privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws)
      (privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) ws) :=
  privLiftedStrandInputs (plusIslandI_untwistedAll X B V) (plusIslandI_forced X B V) code hr ws (coreLeafL (𝐤))
    (fun l s t _ _ hE hl ρ ℓ τ tu hc hy htu hZ hn =>
      plusIslandLeaf_vanish X B V (routeRail X) code hr ws l s t hE hl ρ ℓ τ tu hc hy htu hZ hn)
    (coreStripL (𝐤))
    (fun l s t _ _ hE hl ρ ℓ τ tu hc hy htu hn =>
      plusIslandStrip_vanish X B V (routeRail X) code hr ws l s t hE hl ρ ℓ τ tu hc hy htu hn)
    (routeRailT X) (routeRailT_typed X) (plusIslandI_keeps X B V)

/-- **The oracle names the forced turn slots at the root of a private entry of the kit** (Lemmas 14.46 and
14.47; the field `hlive` of the root data of Lemma 14.37): at a closed expansion of the private
expression of the kit whose tables pass their letters and carry their turn slots, when the turn tuple read from the
oracle `O` is the turn tuple of a family of chains with share steps of the turn coordinates with unsummed starts at
the text tuple `y`, every labelling consistent at the lift `1`, reading `y`, with a nonzero record, reads the turns of
the oracle at the turn coordinates. -/
theorem privRoot_hlive {c : CExpr (plusRD X 𝐑 𝐱).signature} {e : OExpr (plusRD X 𝐑 𝐱).signature [] []}
    {ps : List ℕ} (h : CExpr.expandVars (𝐗) ws c = some (⟨[], [], e⟩, ps))
    (hP : TablesPassL (𝐗) ws (𝐜𝐮)
      (privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d := d))
      (privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) ws) (privPasses X 𝐑 (coreLeafL (𝐤)) ws)
      (privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws) c)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (hCh : ChainsOKS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (privPasses X 𝐑 (coreLeafL (𝐤)) ws)
      (privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws) c Ch)
    (hvar : StartsUnsummedS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) c Ch) (y : List (Fin d))
    (hrT : ∀ a, (plusTDatum X 𝐑 𝐱).readerCount a ≤ d) (AO : SelAlg (plusTDatum X 𝐑 𝐱)) (O : ℕ → AO.Sel)
    (hO : oracleTurns hrT AO O c 0 = flowTurnsS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws)
      (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) 1 c Ch y) :
    ∀ ℓ : Expr.Labels (plusTDatum X 𝐑 𝐱).Perms (fun a => (plusRD X 𝐑 𝐱).readerCount a) e,
      (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱)
        (fun a => (plusRD X 𝐑 𝐱).readerCount a) 1 e ℓ →
      Agrees code hr e ℓ ps y → plusRecord X 𝐑 𝐱 e ℓ ≠ 0 →
      Agrees code hr e ℓ (wordCoords ws (𝐗) (turnCoords (𝐗) (𝐜𝐮) ws) c) (oracleTurns hrT AO O c 0) := by
  have hcupX : ∀ w, (𝐗).cup w = some (readCup (plusLo X 𝐑 𝐱) (𝐜𝐮) w) := fun _ => rfl
  have hcapX : ∀ w, (𝐗).cap w = some (wordCapAt (plusLo X 𝐑 𝐱) (𝐜𝐚) (routeRail X) w) := fun _ => rfl
  have hcupT : ∀ w, readSlots (readCup (plusLo X 𝐑 𝐱) (𝐜𝐮) w) =
      (readsSlots ((w ++ WordNode.dualWord w).map (plusLo X 𝐑 𝐱))).map
        (· + (1 + Expr.arity (wordCup (plusLo X 𝐑 𝐱) (𝐜𝐮) w))) := fun w =>
    readSlots_readCup (laws := plusRD_laws X 𝐑 𝐱) _ _ (forced_letterCupOf (plusRD_laws X 𝐑 𝐱) _ _) w
  have hcapS : ∀ a, readSlots ((𝐜𝐚) a) = [] := fun a =>
    readSlots_letterCapOf (R := plusRD X 𝐑 𝐱) (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a
  have hact1 : ∀ u, 𝐚𝐜𝐭 u 1 = 1 := fun u => copySlotConj_apply_one _ _ u
  have hwc : ∀ p ∈ wordCoords ws (𝐗) (turnCoords (𝐗) (𝐜𝐮) ws) c, p < Expr.arity e := fun p hp => by
    refine wordCoords_lt ws (fun J hJ _ _ hE' p hp => ?_) c h p hp
    rw [turnCoords_eq_readSlots hcupX
      (readSlots_letterCupOf (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜))) J hJ hE'] at hp
    exact readSlots_lt _ p hp
  have hin : inLettersC (𝐗) ws c = [] := (EvenProg.inLettersC_spec (𝐗) ws c h).symm
  exact turnsForced_of_posWitS (privKitStrandInputs X B V code hr ws) (plusTwist_laws X 𝐑 𝐱)
    (plusTwistsLetters X 𝐑 𝐱) (plusTwistsReaders X 𝐑 𝐱) hact1 hcupX hcapX hcupT hcapS
    (fun g _ _ hg => inPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws g hg)
    (fun g _ _ hg => outPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws g hg)
    (fun l s t _ _ hE => privTableVanish (plusIslandI_untwistedAll X B V)
      (plusIslandI_forced X B V) code hr ws (coreLeafL (𝐤))
      (fun l s t _ _ hE hl ρ ℓ τ tu hc hy htu hZ hn =>
        plusIslandLeaf_vanish X B V (routeRail X) code hr ws l s t hE hl ρ ℓ τ tu hc hy htu hZ hn)
      (coreStripL (𝐤))
      (fun l s t _ _ hE hl ρ ℓ τ tu hc hy htu hn =>
        plusIslandStrip_vanish X B V (routeRail X) code hr ws l s t hE hl ρ ℓ τ tu hc hy htu hn)
      l s t hE)
    (plusSm_dual X 𝐑 𝐱) h hwc (letTyped_of_expandVars (𝐗) ws c h) hP
    (privCapsReadSm X 𝐑 𝐱 (plusIslandTableI X B V) ws c) (privCrossMask_kit (routeRail X) ws c h) hin Ch hCh hvar y
    hrT AO O hO

end SymPlGH.Paper.Section14Record
