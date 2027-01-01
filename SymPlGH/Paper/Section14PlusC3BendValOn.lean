module

public import SymPlGH.Paper.Section14PlusC3BendVal
public import SymPlGH.Paper.Section14PlusC3PairValOn

/-!
# The value of the key of a bend at a closed text (Lemma 14.52, Rule 3 of the fold of Lemma 14.36)

As `Section14PlusC3BendVal`, at a closed text `t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c` of any
compressed expression over the program of the record, the colour coordinates being those of `c` (`plusColourCqOn`):
`plusKeyDiscSum_bend_on`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  (((concreteCat X).plusProgram r₀.program)) (c)

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a bend, at a closed text** (Lemma 14.52, Rule 3 of the fold of Lemma 14.36): at a key whose disc is the bend
`.bend Xw` of a string of old letters, with the colour summands summed, when the labels of the key are
consistent at its lift and the letters of its front are lines, the value of the key is `κ` times the unit row of the
empty port at its block; `κ ≠ 0` when the numbers of the front of the key are read at the coordinates of the readers
of the nested read cups of the bend (`cupChainCoords`, at the coordinate of the key) and the two legs of every letter
carry the same number. -/
theorem plusKeyDiscSum_bend_on {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) {Xw : Word} (hk : k.1 = .bend Xw)
    (hold : ∀ a ∈ Xw, a.1 ∈ (concreteCat X).oldNames)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (((concreteCat X).plusProgram r₀.program)) t.hE z = some ℓ)
    (hcons : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
      ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (hex.choose.lab z))))
    (hline : ∀ a ∈ hex.choose.v, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a)) :
    ∃ κ : (routeLetters X).K.K,
      (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t k (words := words)).val ℓ =
        κ • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
          (routeLetters X).K.K) [] rfl k.2.2.2 ∧
      (TSelReadAt (valsAt t.E (plusRootLab (((concreteCat X).plusProgram r₀.program)) t.hE (hid r₀ t) z))
          (frontOfNums hex.choose.v (frZ r₀ t k z))
          ((cupChainCoords (plusLoopCaps X (routeTyping X) (concExtra X))
            (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + hex.choose.o)) →
        LegsAgree (plusLoopCaps X (routeTyping X) (concExtra X)) k.2.2.1 (Xw.map fun x => 𝐥𝐨 (dualLetter x))
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums hex.choose.v (frZ r₀ t k z))
            (leftLift (𝐓𝐋𝐔).σ hex.choose.v k.2.2.1)) k.2.2.2 → κ ≠ 0) := by
  rw [plusKeyDiscSumOn_val_of X hid frZ dfl (plusColourCqOn X) hex hz]
  have hsp := hex.choose_spec
  generalize hex.choose = d at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  rw [hk] at hdk
  have hpl : (concreteCat X).Listed (Xw ++ WordNode.dualWord Xw) :=
    (hdk.1 ((plusKinds (concreteCat X) r₀.program).cup Xw) (by simp [Disc.term, Term.parts])).2.2
  have hlist : (concreteCat X).Listed Xw := fun a ha => hpl a (List.mem_append_left _ ha)
  have he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
      ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Xw)) =
        some (⟨du, dv, de⟩, dps) := by
    have h1 := hsp.1
    change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (((concreteCat X).plusProgram r₀.program))
      (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) = _ at h1
    rw [hk] at h1
    exact h1
  obtain ⟨hu, hv, hheq⟩ := plus_toMirrors_cupPorts_heq_all X r₀.program Xw hlist _ _ he
  simp only at hu hv hheq
  subst hu hv
  have hbw : bendWord (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x)) =
      (Xw ++ WordNode.dualWord Xw).map 𝐥𝐨 :=
    bendWord_lo_dual (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐡𝐝) (plusLoopCaps X (routeTyping X) (concExtra X)) (fun _ => rfl)
      (fun b => EvenDatumCore.dualAt_dualAt b) Xw
  -- no reader of the bend lies at a colour turn
  have hdisc := DiscAt.kindIdx_getD hsp.2
  have hfree : ∀ i ∈ readSlots de, (fun i => (𝐜𝐪 r₀) (i + dob)) i = false := by
    intro i hi
    obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? _ hk0
    have hmem : a ∈ (Xw ++ dualStr (𝐊 r₀) Xw).map 𝐥𝐨 := by
      rw [dualStr_eq, ← hbw]
      refine readLetters_readCupChain_mem (plusLoopCaps X (routeTyping X) (concExtra X)) _ a ?_
      have hm : a ∈ Expr.readLetters ((𝐔).toMirrors de) :=
        (congrArg (fun l => a ∈ l) (readLetters_mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx de)).mpr
          (List.mem_of_getElem? ha)
      exact (congrArg (fun l => a ∈ l) (plus_readLetters_heq X _ _ hbw.symm hheq)).mp hm
    have hlt : i < Expr.arity de := readSlots_lt de i hi
    refine plusColourCoords_false_of_kind_on X t (by rw [dualStr_eq]; exact hpl) hold hmem ?_
    rw [hdisc.2 _ hlt]
    exact hka
  -- the labels with the readers at the colour turns replaced are the labels
  obtain ⟨μ₀, hμ₀, hrow₀⟩ := plus_stationRow_eq_expr X (dropReads_eq_self_of_readSlots _ de hfree)
    (dropLab (fun i => (𝐜𝐪 r₀) (i + dob)) de (dlab z))
  have hc₀ := plus_consistent_eq_expr X (dropReads_eq_self_of_readSlots _ de hfree) _ μ₀ hμ₀ _ hcons
  have hμe : μ₀ = dlab z := eq_of_heq (hμ₀.symm.trans (dropLab_heq_self_of_readSlots _ de (dlab z) hfree))
  subst hμe
  -- the expression is the nested read cups
  obtain ⟨μ, hrow, hcc, hvals, har⟩ := plus_chain_transport X ((𝐔).toMirrors de)
    (readCupChain (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x))) hbw.symm
    hheq ((𝐔).labelsToMirrors de (dlab z))
  have hw : (frontOfNums ((Xw ++ WordNode.dualWord Xw).map 𝐥𝐨) (frZ r₀ t k z)).letters =
      bendWord (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x)) := by
    rw [frontOfNums_letters, hbw]
  have hl : ∀ a ∈ bendWord (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x)),
      ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a) := by
    rw [hbw]; exact hline
  have hR3 := stationRow_readCupChain_rule3 (plusLoopCaps X (routeTyping X) (concExtra X)) (𝐌𝐋)
    (lemma_14_52_printed X (routeTyping X) (concExtra X)).1 (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X)) k.2.2.1 _ μ (hcc _ hc₀) _ hw hl k.2.2.2
  refine ⟨_, (hrow₀ _ _ _ _).trans ((hrow _ _ _ hw _).trans hR3), fun hR hL => ?_⟩
  have hag : (𝐓𝐃).Agree ((𝐓𝐋𝐔).word (bendWord (plusLoopCaps X (routeTyping X) (concExtra X))
        (Xw.map fun x => 𝐥𝐨 (dualLetter x))) (leftLift (𝐓𝐋𝐔).σ (bendWord (plusLoopCaps X (routeTyping X) (concExtra X))
          (Xw.map fun x => 𝐥𝐨 (dualLetter x))) k.2.2.1))
      (frontOfNums ((Xw ++ WordNode.dualWord Xw).map 𝐥𝐨) (frZ r₀ t k z)).pos
      (readCupChainPos (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x)) μ) := by
    refine agree_readCupChainPos_of_readAt _ _ μ _ ?_ _
    unfold TSelReadAt at hR ⊢
    rw [hR, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj' := cupChainCoords_lt _ _ j hj
    have hj2 : j < Expr.arity ((𝐔).toMirrors de) := lt_of_lt_of_eq hj' har.symm
    have hj'' : j < Expr.arity de := lt_of_lt_of_eq hj2 (mapSig_arity _ _ _ de)
    show valsAt t.E _ (j + dob) = _
    refine ((hsp.2.labShift z).2 j hj'').trans (Eq.trans ?_ (congrFun hvals j))
    exact congrArg (fun l => l.getD j 0) (labelVals_labelsMap _ _ _ de (dlab z)).symm
  simp only [hag, ↓reduceIte]
  refine ((lemma_14_52_printed X (routeTyping X) (concExtra X)).1.2.1 k.2.2.1 _ _ hw hl k.2.2.2).2.2.2 ?_
  convert hL using 4

end SymPlGH.Paper.Section14Record
