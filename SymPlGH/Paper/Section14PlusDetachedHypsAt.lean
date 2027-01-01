module

public import SymPlGH.Paper.Section14PlusDetachedPlain
public import SymPlGH.Paper.Section14PlusDetachedSim
public import SymPlGH.Paper.Section14PlusPartialSimBody
public import SymPlGH.Paper.Section14PlusValueFacts
public import SymPlGH.Paper.Section14RecordPlusEntryForcedNatural
public import SymPlGH.Paper.Section14RecordPlusEntryEqValues
public import SymPlGH.Paper.Section14RecordPlusDatumReadings
public import SymPlGH.Paper.Section14RecordPlusValueTrees
public import SymPlGH.Paper.Section14RecordPlusValueOps2

/-!
# The facts of the data at a detached tree, at the expansion (proof of Lemma 14.36, with Lemmas 14.23,
14.24 and 14.43, 'Trees')

At the expansion `D⁺` of the kit, with the data of its summed terms with lifts (`plusPTData`):

* `detHyps_plus`: the facts of the data at a detached tree of either side (`DetHyps`). The colours have permutation
  one; the twists are unitary with the twist `1` at the lift `1`; the equality tensor of two legs of the colour is
  natural at every lift (Lemma 14.24); the moves of the codes fix the code of `1` and are injective; and every
  crossing of a colour with a string, cup and cap expands, over any program, to a plain expression (Lemma 14.23),
  whose summed term with no prescribed code is the identity of `R` beside its value, twisted by the identity.
The values at a detached tree are in `Section14PlusDetachedValuesAt` (`detValues_plus`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14Composite SymPlGH.Paper.Section14RecordKit
open scoped Kronecker

attribute [local instance] PTData.grp

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-! ## The moves of the codes -/

section Moves

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- The move of the code of a list by a lift is the code of the moved list. -/
theorem occMove_plus_code (l : Equiv.Perm (ClassVariant D DL DR C)) (g : (plusTDatum X R ex).Perms) :
    (plusPTData X R ex).occMove l (textLabelCode (plusTDatum X R ex) g) =
      textLabelCode (plusTDatum X R ex) (plusAct X R ex l g) := by
  have h1 : ∃ g', textLabelCode (plusTDatum X R ex) g' = textLabelCode (plusTDatum X R ex) g := ⟨g, rfl⟩
  simp only [plusPTData]
  rw [dite_eq_left h1]
  exact congrArg (fun g' => textLabelCode (plusTDatum X R ex) (plusAct X R ex l g'))
    ((textLabelCode (plusTDatum X R ex)).injective h1.choose_spec)

/-- The move of a code of no list is trivial. -/
theorem occMove_plus_other (l : Equiv.Perm (ClassVariant D DL DR C))
    {x : Fin (textLabelCount (plusTDatum X R ex))} (h : ¬ ∃ g, textLabelCode (plusTDatum X R ex) g = x) :
    (plusPTData X R ex).occMove l x = x := by
  simp only [plusPTData]
  rw [dite_eq_right h]

/-- **The move of the codes to a lift is undone by the move to the inverse lift.** -/
theorem occMove_plus_inv_left (l : Equiv.Perm (ClassVariant D DL DR C)) (x : Fin (textLabelCount (plusTDatum X R ex))) :
    (plusPTData X R ex).occMove l⁻¹ ((plusPTData X R ex).occMove l x) = x := by
  by_cases h : ∃ g, textLabelCode (plusTDatum X R ex) g = x
  · obtain ⟨g, rfl⟩ := h
    erw [occMove_plus_code, occMove_plus_code]
    congr 1
    exact (copySlotConj_comp _ _ l⁻¹ l g).symm.trans (by rw [inv_mul_cancel]; exact copySlotConj_one _ _ g)
  · erw [occMove_plus_other X R ex _ h, occMove_plus_other X R ex _ h]

/-- **The move of the codes to a lift is injective.** -/
theorem occMove_plus_injective (l : Equiv.Perm (ClassVariant D DL DR C)) :
    Function.Injective ((plusPTData X R ex).occMove l) := fun x y hxy => by
  rw [← occMove_plus_inv_left X R ex l x, hxy, occMove_plus_inv_left]

end Moves

/-! ## The facts of the data -/

section Hyps

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐂" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐃" => plusPTData X (routeTyping X) (kitExtra X B V)
set_option hygiene false in
local notation "𝐗" => plusX X (routeTyping X) (kitExtra X B V)

/-- The colour letters of the kit are the colour letters of the table. -/
theorem kit_colourLetter (s c : Bool) : (𝐂).colourLetter s c = colourAt X (routeTyping X) s c := by
  cases c <;> rfl

/-- **An expansion of a compressed expression without occurrences is twisted by the identity** at every lift. -/
theorem plus_twistedBy_one_of_occFree {ws : WordProgram} (c : CExpr (plusRD X (routeTyping X) 𝐱).signature)
    (hc : OccFree c = true) {u v : List (Fin (plusRD X (routeTyping X) 𝐱).letters)}
    {e : Expr (plusRD X (routeTyping X) 𝐱).signature u v} {ps : List ℕ}
    (he : CExpr.expandVars 𝐗 ws c = some (⟨u, v, e⟩, ps)) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (𝐃).R.TwistedBy (𝐃).laws 1 ((𝐃).den ρ e (fun _ => none)) := by
  rw [plus_den_noCodes_of_occFree c hc he ρ]
  exact twistedBy_one_kron _ _

set_option maxHeartbeats 2000000 in
/-- **The facts of the data at a detached tree hold at the expansion** (Lemmas 14.23 and 14.24), at either side and
over any program. -/
theorem detHyps_plus (ws : WordProgram) (s : Bool) : DetHyps 𝐂 ws 𝐃 𝐗 s where
  sigma_colour c := by
    show (routeLiftedU (plusTD X (routeTyping X) 𝐱) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) 𝐱)).σ
        (plusLo X (routeTyping X) 𝐱 ((𝐂).colourLetter s c)) = 1
    rw [kit_colourLetter]
    exact plusSigma_colour X (routeTyping X) 𝐱 s c
  B_unitary t := (plusTwist_laws X (routeTyping X) 𝐱).mul_adj t
  B_one := (plusTwist_laws X (routeTyping X) 𝐱).one
  two_natural k hk ρ := by
    have hk' : keyAt X (routeTyping X) 𝐱 (.eqCap (kitColour X s)) [colourAt X (routeTyping X) s true, kitColour X s]
        [] = some k := (plusCatalogue_eqTwo_eq X B V s).symm.trans hk
    unfold keyAt at hk'
    split_ifs at hk' with hm
    cases hk'
    exact plusEqCap_liftNatural X (routeTyping X) 𝐱 s hm.1 ρ
  move_one l := plusPTData_occMove_one X (routeTyping X) 𝐱 l
  move_inj l := occMove_plus_injective X (routeTyping X) 𝐱 l
  cross_natural ws' c p u v e ps h ρ := plus_twistedBy_one_of_occFree X B V _ rfl h ρ
  cup_natural ws' p u v e ps h ρ := plus_twistedBy_one_of_occFree X B V _ rfl h ρ
  cap_natural ws' p u v e ps h ρ := plus_twistedBy_one_of_occFree X B V _ rfl h ρ
  crossLeft_regTrivial ws' c Y u v e ps h ρ :=
    plus_den_noCodes_of_occFree _ (occFree_crossLeftRev 𝐂 ws s c Y.reverse) h ρ
  crossRight_regTrivial ws' c Y u v e ps h ρ :=
    plus_den_noCodes_of_occFree _ (occFree_crossRight_ports 𝐂 ws s c Y) h ρ
  cup_regTrivial ws' p u v e ps h ρ := plus_den_noCodes_of_occFree _ rfl h ρ
  cap_regTrivial ws' p u v e ps h ρ := plus_den_noCodes_of_occFree _ rfl h ρ

end Hyps

end SymPlGH.Paper.Section14Record
