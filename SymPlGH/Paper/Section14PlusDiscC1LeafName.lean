module

public import SymPlGH.Paper.Section14PlusLeafNames
public import SymPlGH.Paper.Section14PlusHiddenNameChains
public import SymPlGH.Paper.Section14PlusHidFollow
public import SymPlGH.Paper.Section14PlusWrapQuery
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsCodes

/-!
# The name of the run at a turn carried by the letter of a labelled leaf, from atoms (proof of Lemma 14.36)

At a turn coordinate carried by the letter of a labelled leaf `Y` of the program at its occurrence `x`, the name of the
run is the label at the start of the run of `Y` moved by `a_x ∘ w_Y` (Lemma 14.47; `plusHiddenName_leaf`), the start
being the reader of the variable `p.1` of the chain of the coordinate. So the name is a function of the bijection `a_x`
read at every fixed slot (the key `aoKey (Y, x)`), of the bijection `w_Y` of the leaf read at every fixed slot (the key
`c1LeafKey Y`), and of the code at the variable `p.1` (`c1LeafName_eq_of_atoms`).

* `listHom_eq_of_fixedAtoms`: equal images of all fixed slots under the value of a word key give equal permutations;
* `plusWordF_leaf`: the value of the key of a labelled leaf;
* `c1LeafName_eq`: **the names at the coordinate agree at two tuples where `a_x`, `w_Y` and the code at `p.1` agree**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.WalkTransport
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

attribute [local instance] Classical.propDecidable

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra
  X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul
local notation "𝐒𝐅" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ

/-- **The key of the bijection of a labelled leaf `Y`**, read at every fixed slot. -/
def c1LeafKey (Y : ℕ) : PlusLabKey X :=
  (discSlotsL (Sl := 𝐒𝐥)).map fun x => ((3, Y, [], 0, 0), (false, 0, x))

variable (r : Record)

local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐎𝐕" => Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
  (textLabelCode (𝐓𝐃))

variable (Cp) in
/-- **The value of the key of a labelled leaf** is its bijection `w_Y`. -/
theorem plusWordF_leaf {Y : ℕ} (hY : Y < (𝐃𝐠).nNodes) (hleaf : (𝐃𝐠).progNode Y = .leaf)
    (hlab : Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y) :
    plusWordF X Cp r (3, Y, [], 0, 0) = some fun y => (𝐃𝐠).wLeaf (𝐎𝐕 y) Y := by
  unfold plusWordF
  simp only [show ¬ ((3 : ℕ) = 0) by omega, show ¬ ((3 : ℕ) = 1) by omega, show ¬ ((3 : ℕ) = 2) by omega,
    ↓reduceIte]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hY, hleaf, hlab⟩)]
  rfl

variable {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth
local notation "𝐄𝐯" => (fun z : 𝒵 => List.ofFn (plusCodes (runWs X Cp r) hE z))
local notation "𝐈𝐧𝐯" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐨𝐤" => chainDartOK (fun _ => true) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮)
  (plusPasses (runWs X Cp r)) plusTabTurns (runText X Cp r)
local notation "𝐝𝐰" => chainDartW (𝐓𝐋𝐔) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
  (plusAct X (routeTyping X) (concExtra X)) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
  (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
  (runWs X Cp r) 1 (runText X Cp r)

/-- **Equal images of all fixed slots under the value of a word key give equal permutations** of the global slots. -/
theorem listHom_eq_of_fixedAtoms {w : PlusWordKey} {F : List (Fin 𝐝) → (𝐓𝐃).Perms ⋊[actHom (concHτ X).act
      (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)}
    (hw : plusWordF X Cp r w = some F) {z z' : 𝒵} (hz : 𝐈𝐧𝐯 z) (hz' : 𝐈𝐧𝐯 z')
    (h : ∀ x : 𝐒𝐥, plusAtom X r hE words (w, false, 0, x) z = plusAtom X r hE words (w, false, 0, x) z') :
    𝐋𝐇 (F (𝐄𝐯 z)) = 𝐋𝐇 (F (𝐄𝐯 z')) := by
  refine Equiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := plusSF_surjective X y
  have e := h x
  rw [plusAtom_fixed_word X r hE words hw x hz, plusAtom_fixed_word X r hE words hw x hz'] at e
  exact (𝐓𝐃).globalSlot_injective e

set_option maxHeartbeats 8000000 in
/-- **The names at a turn coordinate carried by the letter of a labelled leaf agree at two tuples where the bijection
`a_x` of its occurrence, the bijection `w_Y` of the leaf and the code at the variable of the chain agree** (Lemma 14.47,
at the text of a closed record; `plusHiddenName_leaf`): under the hypotheses of `plusHiddenName_of_pairChain` at the
turn coordinate `(wordCoords …)[m]` with the chain `p`, whose carrier is the letter of the labelled leaf `Y` at its
occurrence `x` alone, at two tuples of `Inv` at whose codes Lemma 14.47 holds. -/
theorem c1LeafName_eq
    (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r))
    (hd : 0 < 𝐝) {m : ℕ} (hm : m < (𝐰𝐜).length) (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m)
    (hmT : m < nTurns (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) (runText X Cp r))
    {p : ℕ × List (FlowStep × Bool)}
    (hp : plusChainAt X (routeTyping X) (concExtra X) (runWs X Cp r) (runText X Cp r) m = some p)
    {Y : ℕ} (hleaf : (𝐃𝐠).progNode Y = .leaf) {x0 : Occ} (hx0 : ((𝐃𝐠).path Y).head? = some x0)
    {x : Occ} (hx : x ∈ (𝐃𝐠).path Y) (hfl : 0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Y)
    (hlab : Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y)
    (hcar : ∀ x', (x', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns
      (runText X Cp r) 0 0 → x' = blockLetter (runWs X Cp r) Y (Record.occOf (concreteCat X) (recordKit X
        Cp.tagPeriod) r x) 0)
    (hone : ∀ (x₀ x₀' x₁ x₁' : ℕ × ℕ) (v v' m : ℕ) (s s' : List (FlowStep × Bool)),
      (x₀, v) ∈ varLetters (runText X Cp r) 0 0 → (x₀', v') ∈ varLetters (runText X Cp r) 0 0 →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀ s x₁ →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀' s' x₁' →
      (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns (runText X Cp r)
        0 0 →
      (x₁', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns (runText X Cp
        r) 0 0 →
      x₀ = x₀')
    {e : ℕ × ℕ} {s₀ : List (FlowStep × Bool)}
    (he : LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) e s₀
      (blockLetter (runWs X Cp r) Y (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r x) 0))
    {z z' : 𝒵} (hz : 𝐈𝐧𝐯 z) (hz' : 𝐈𝐧𝐯 z')
    (h1447 : Lemma1447At X Cp r (𝐄𝐯 z)) (h1447' : Lemma1447At X Cp r (𝐄𝐯 z'))
    (hbase : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (𝐄𝐯 z)) d₁ d₂)
    (hbase' : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (𝐄𝐯 z')) d₁ d₂)
    (hA : 𝐋𝐇 ((𝐃𝐠).aOcc (𝐎𝐕 (𝐄𝐯 z)) Y x.1 x.2) = 𝐋𝐇 ((𝐃𝐠).aOcc (𝐎𝐕 (𝐄𝐯 z')) Y x.1 x.2))
    (hW : 𝐋𝐇 ((𝐃𝐠).wLeaf (𝐎𝐕 (𝐄𝐯 z)) Y) = 𝐋𝐇 ((𝐃𝐠).wLeaf (𝐎𝐕 (𝐄𝐯 z')) Y))
    (hcode : (𝐄𝐯 z)[p.1]? = (𝐄𝐯 z')[p.1]?) :
    plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z (𝐰𝐜)[m] =
      plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z' (𝐰𝐜)[m] := by
  obtain ⟨x₀c, x₁c, hvc, hchc, htc, -⟩ := plusHiddenName_eq_chain (hE := hE) hpass hd hm hfirst hmT hp
  have e₁ := hcar x₁c htc
  -- the value of the name at one tuple, read at the start `v` of the run
  have key : ∀ ζ : 𝒵, 𝐈𝐧𝐯 ζ → Lemma1447At X Cp r (𝐄𝐯 ζ) →
      (∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
        Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (𝐄𝐯 ζ)) d₁ d₂) →
      p.1 = Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c ∧
      ∃ a : Fin (𝐓𝐃).letters, ∃ hv : Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c < ps.length,
        (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE
          ⟨Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c, hv⟩) = .reader a ∧
        ∃ hn : slotVal (𝐄𝐯 ζ) (Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c) <
            (𝐓𝐃).slots ((𝐓𝐃).letterSort a),
          ((plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) ζ (𝐰𝐜)[m]) : ℕ) =
            ((𝐋𝐇 ((𝐃𝐠).aOcc (𝐎𝐕 (𝐄𝐯 ζ)) Y x.1 x.2) (𝐋𝐇 ((𝐃𝐠).wLeaf (𝐎𝐕 (𝐄𝐯 ζ)) Y)
              ⟨(𝐓𝐃).letterSort a, ⟨slotVal (𝐄𝐯 ζ) (Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c),
                hn⟩⟩)).2 : ℕ) := by
    intro ζ hζ h47 hb
    obtain ⟨x₀, hv₀, hpc⟩ := leaf_name_pairChain X h47 hleaf hx0 hx hfl hlab
    obtain ⟨s, hs, -⟩ := id hpc
    have hs' : LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀ s x₁c := e₁ ▸ hs
    have hx₀ : x₀c = x₀ := hone x₀c x₀ x₁c x₁c p.1 _ m p.2 s hvc hv₀ hchc hs' htc htc
    subst hx₀
    refine ⟨varLetters_unique _ 0 0 hvc hv₀, ?_⟩
    obtain ⟨a, a', ha, -, H⟩ := plusHiddenName_of_pairChain (hE := hE) hpass hd hm hfirst hmT hp hcar hone hv₀ ζ
      hpc he hb
    obtain ⟨hvp, a'', hkind, hvk, hrc⟩ := plusVarKind hE hv₀ ha
    have hrange := (plusCodes_readsRange hζ).2 _ a'' hvk
    have hyv : (𝐄𝐯 ζ)[Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c]? =
        some (plusCodes (runWs X Cp r) hE ζ ⟨_, hvp⟩) := by
      rw [List.getElem?_ofFn]; simp [hvp]
    rw [hyv] at hrange
    simp only [Option.map_some, Option.getD_some] at hrange
    have hna : (plusCodes (runWs X Cp r) hE ζ ⟨_, hvp⟩ : ℕ) < (𝐓𝐃).readerCount a := by rw [hrc]; exact hrange
    have hsv : slotVal (𝐄𝐯 ζ) (Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c) =
        plusCodes (runWs X Cp r) hE ζ ⟨_, hvp⟩ := by
      unfold slotVal; rw [hyv]; rfl
    have hn : slotVal (𝐄𝐯 ζ) (Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c) <
        (𝐓𝐃).slots ((𝐓𝐃).letterSort a) := hsv ▸ (𝐓𝐃).readerCount_eq_slots a ▸ hna
    obtain ⟨h', hΦ⟩ := H hn
    refine ⟨a, hvp, hkind, hn, ?_⟩
    have := congrArg (fun q : Σ s, Fin ((𝐓𝐃).slots s) => (q.2 : ℕ)) hΦ
    have hm := map_mul (𝐋𝐇) ((𝐃𝐠).aOcc (𝐎𝐕 (𝐄𝐯 ζ)) Y x.1 x.2) ((𝐃𝐠).wLeaf (𝐎𝐕 (𝐄𝐯 ζ)) Y)
    refine this.symm.trans ?_
    exact congrArg (fun F : Equiv.Perm (Σ s, Fin ((𝐓𝐃).slots s)) =>
      ((F ⟨(𝐓𝐃).letterSort a, ⟨slotVal (𝐄𝐯 ζ) (Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c),
        hn⟩⟩).2 : ℕ)) hm
  obtain ⟨hp1, a, hv, hk, hn, hname⟩ := key z hz h1447 hbase
  obtain ⟨-, a₂, hv₂, hk₂, hn₂, hname₂⟩ := key z' hz' h1447' hbase'
  have ha : a₂ = a := by
    have := hk₂.symm.trans hk
    exact LabShape.reader.inj this
  subst ha
  have hsv : slotVal (𝐄𝐯 z) (Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c) =
      slotVal (𝐄𝐯 z') (Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀c) := by
    unfold slotVal
    rw [← hp1, hcode]
  refine Fin.ext ?_
  rw [hname, hname₂, hA, hW]
  exact congrArg (fun q : Σ s, Fin ((𝐓𝐃).slots s) =>
    ((𝐋𝐇 ((𝐃𝐠).aOcc (𝐎𝐕 (𝐄𝐯 z')) Y x.1 x.2) (𝐋𝐇 ((𝐃𝐠).wLeaf (𝐎𝐕 (𝐄𝐯 z')) Y) q)).2 : ℕ))
    (Sigma.ext rfl (heq_of_eq (Fin.ext hsv)))

set_option maxHeartbeats 8000000 in
/-- **The name of the run at a turn carried by the letter of a labelled leaf is read off atoms** (Lemma 14.47; the key
of such a turn): as `c1LeafName_eq`, at two tuples with the same images at the pairs of `aoKey (Y, x)` and of
`c1LeafKey Y` and the same code at the variable `p.1` of the chain, the names of the run at the turn index `m` (the
turns of the chains, `plusDiscTurns`) agree. -/
theorem c1LeafName_eq_of_atoms
    (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r))
    (hd : 0 < 𝐝) {m : ℕ} (hm : m < (𝐰𝐜).length) (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m)
    (hmT : m < nTurns (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) (runText X Cp r))
    {p : ℕ × List (FlowStep × Bool)}
    (hp : plusChainAt X (routeTyping X) (concExtra X) (runWs X Cp r) (runText X Cp r) m = some p)
    {Y : ℕ} (hleaf : (𝐃𝐠).progNode Y = .leaf) {x0 : Occ} (hx0 : ((𝐃𝐠).path Y).head? = some x0)
    {x : Occ} (hx : x ∈ (𝐃𝐠).path Y) (hfl : 0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Y)
    (hlab : Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y)
    (hcar : ∀ x', (x', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns
      (runText X Cp r) 0 0 → x' = blockLetter (runWs X Cp r) Y (Record.occOf (concreteCat X) (recordKit X
        Cp.tagPeriod) r x) 0)
    (hone : ∀ (x₀ x₀' x₁ x₁' : ℕ × ℕ) (v v' m : ℕ) (s s' : List (FlowStep × Bool)),
      (x₀, v) ∈ varLetters (runText X Cp r) 0 0 → (x₀', v') ∈ varLetters (runText X Cp r) 0 0 →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀ s x₁ →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀' s' x₁' →
      (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns (runText X Cp r)
        0 0 →
      (x₁', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns (runText X Cp
        r) 0 0 →
      x₀ = x₀')
    {e : ℕ × ℕ} {s₀ : List (FlowStep × Bool)}
    (he : LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) e s₀
      (blockLetter (runWs X Cp r) Y (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r x) 0))
    {z z' : 𝒵} (hz : 𝐈𝐧𝐯 z) (hz' : 𝐈𝐧𝐯 z')
    (h1447 : Lemma1447At X Cp r (𝐄𝐯 z)) (h1447' : Lemma1447At X Cp r (𝐄𝐯 z'))
    (hbase : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (𝐄𝐯 z)) d₁ d₂)
    (hbase' : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (𝐄𝐯 z')) d₁ d₂)
    (hY : Y < (𝐃𝐠).nNodes)
    (hat : ∀ b ∈ aoKey (Sl := 𝐒𝐥) (Y, x) ++ c1LeafKey X Y, plusAtom X r hE words b z = plusAtom X r hE words b z')
    (hcode : (𝐄𝐯 z)[p.1]? = (𝐄𝐯 z')[p.1]?) :
    ((plusDiscTurns (runWs X Cp r) hE z)[m]?).getD (textLabelCode (𝐓𝐃) 1) =
      ((plusDiscTurns (runWs X Cp r) hE z')[m]?).getD (textLabelCode (𝐓𝐃) 1) := by
  have hall : ∀ xs : 𝐒𝐥, xs ∈ (discSlotsL (Sl := 𝐒𝐥)) := fun xs => Finset.mem_toList.mpr (Finset.mem_univ xs)
  have hA := listHom_eq_of_fixedAtoms X r hE words (plusWordF_occ X Cp r hY hx) hz hz' fun xs =>
    hat _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun xs => ((1, Y, x.1, x.2, 0), (false, 0, xs))) (hall xs)))
  have hW := listHom_eq_of_fixedAtoms X r hE words (plusWordF_leaf X Cp r hY hleaf hlab) hz hz' fun xs =>
    hat _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun xs => ((3, Y, [], 0, 0), (false, 0, xs))) (hall xs)))
  rw [plusDiscTurns_getD_eq (hE := hE) z hm, plusDiscTurns_getD_eq (hE := hE) z' hm]
  exact c1LeafName_eq X r hE words hpass hd hm hfirst hmT hp hleaf hx0 hx hfl hlab hcar hone he hz hz' h1447 h1447'
    hbase hbase' hA hW hcode

end SymPlGH.Paper.Section14Record
