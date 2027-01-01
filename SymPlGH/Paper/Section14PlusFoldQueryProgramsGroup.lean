module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsCommuting
public import SymPlGH.Paper.Section14PlusStringNames
public import SymPlGH.Paper.Section14PlusFoldQueryPrograms

/-!
# The group of the bijections of the strings of `D⁺` (proof of Lemma 14.36)

The bijections that the sets of the strings read act on the fixed slots by permutations commuting with the operation
`φ` (Lemma 14.54 (ML4)). They form a subgroup of the twisted product (`plusG`); a value of a fixed word in the leaves
of the root at a point of `Inv` lies in it (`plusPairWord_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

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

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

variable {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
  (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)

/-- **The bijections of the strings**: the members of the twisted product acting on the fixed slots by a permutation
commuting with the operation. -/
def plusG : Subgroup 𝔊 :=
  (plusTwistOperation (le_refl _) hmal hop).liftCommuting (listHom (concHτ X).act (concHτ X).mul)
    ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ) ((𝐓𝐃).sortFrame_label_injective (le_refl _) Finset.univ)

instance plusG_fintype : Fintype (plusG X hmal hop) := by
  classical
  exact Fintype.ofFinite _

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- **A value of a fixed word in the leaves of the root at a point of `Inv` is a bijection of the strings**
(Lemma 14.54 (ML3), (ML4)). -/
theorem plusPairWord_mem (hW : Lemma1454WordsAt X Cp r)
    {F : List (Fin (textLabelCount (𝐓𝐃))) → 𝔊}
    (hF : PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) F)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z) :
    F (List.ofFn (plusCodes (runWs X Cp r) hE z)) ∈ plusG X hmal hop := by
  obtain ⟨E', ps', hE', hWW⟩ := hW.2.2.2.2
  have e := hE.symm.trans hE'
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨W, hWo⟩ := hWW words F hF
  have hact := hWo.1 z (plusCodes (runWs X Cp r) hE z) hz (plusCodes_names hz)
  have hinj := (𝐓𝐃).sortFrame_label_injective (le_refl _) Finset.univ
  have hT := plusTwistOperation (le_refl _) hmal hop
  obtain ⟨lists, pos, hR, -⟩ := hz.1
  obtain ⟨l, -, hq4⟩ := TwistLayout.reads_combine hT hinj
    (plusLayout_closed (le_refl _) _ _ hE hmal hop words) hR hR hR
  have hl : l = lists := by
    funext f
    obtain ⟨κ, -, -, -, -, hc⟩ := hq4 f.val
    refine Equiv.ext fun x => ?_
    have h1 := hc x x x x rfl rfl rfl (hmal.1 _ _).symm
    simp only [TwistLayout.quad, TwistLayout.leafOf, f.isLt, ↓reduceDIte] at h1
    rw [hmal.1] at h1
    exact hinj h1
  subst hl
  have hc := TwistLayout.freeValue_commutes hT hinj hq4 W
  have hdec : (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).decodedLists z =
      l := (TwistLayout.decoded_eq_of_reads hinj (fun s => ⟨0, lt_of_le_of_lt (Nat.zero_le _) (pos s).isLt⟩) hR).1
  refine ⟨FreeGroup.lift ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).leafOf
    l) W, fun x => ?_, hc⟩
  rw [hdec] at hact
  exact (hact x).symm

end SymPlGH.Paper.Section14Record
