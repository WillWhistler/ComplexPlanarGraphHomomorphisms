module

public import SymPlGH.Paper.Section14PlusWrapStageFacClose

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks


open SymPlGH.Complexity.TM2ThreadedListFold
local notation "𝐒𝐞" => plusSeamFrZ X (Cp := Cp)
variable (words : List GroupWordNode)
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

variable (s₁ : Fin 𝐝)


local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)


local notation "𝐤𝐲" => fun x : Input D => (((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X (𝐒𝐞) dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X (𝐒𝐞) dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

/-- The entries with the gate. -/
local notation "𝐕" => plusGateVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐊𝐓" => fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (𝐒𝐞) dfl H.concrete rd x
  ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)


/-- At a named tuple, the permutation read from the closed text agrees with the reading at any labels named there. -/
theorem plusTextNamedOf_perm_of_names {κ : Type}
    (G : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → 𝐏)
    (k : κ) (p : 𝐏) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (z : Fin (plusTextArity X o) → Fin 𝐝)
      (ℓ : PlusTextLabels X o), plusTextNames X o z = some ℓ → p = plusTextPermOf X G o k ℓ →
      plusTextNamedOf X (fun r t zT => ∀ ℓT : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) t.hE zT = some ℓT → p = G r t k ℓT) o z
  | none, _, _, hn, _ => by simp [plusTextNames] at hn
  | some ⟨r,t⟩, _, _, hn, hp => by
    intro ℓT hT
    exact hp.trans (congrArg (G r t k) (Option.some.inj (hn.symm.trans hT)))

set_option maxHeartbeats 4000000 in
/-- At every ordinary entry the top label read at the gate is the top label of the corresponding key. -/
theorem plusWrap_cons_key_top_of_names {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length)
    {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} {ℓ : PlusTextLabels X (plusFoldText X H.concrete x)}
    (hn : plusFoldNames X H.concrete x z = some ℓ) {p : 𝐏} (hg : p = 𝐊𝐓 x t z) :
    plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
      plusLab (runWs X Cp r) tT.hE zT = some ℓT →
        p = (plusKeyDiscSumOn X (plusHidOn X) (𝐒𝐞) dfl (plusColourCoordsOn X) r (rd x r tT).tD
          ((𝐋' x)[t]) (words := words)).top ((rd x r tT).relabel ℓT)) (plusFoldText X H.concrete x) z := by
  refine plusTextNamedOf_perm_of_names X
    (fun r t k ℓ => plusRootTopOn X (𝐒𝐞) dfl r (rd x r t).tD k ((rd x r t).relabel ℓ)
      (words := words)) ((𝐋' x)[t]) p (plusFoldText X H.concrete x) z ℓ hn ?_
  refine hg.trans ?_
  show plusKeyTopAt X (𝐒𝐞) dfl H.concrete rd x _ z (words := words) = _
  rw [plusKeyTopAt_of_names X (𝐒𝐞) dfl H.concrete rd x _ z hn, List.getD_eq_getElem _ _ ht]

set_option maxHeartbeats 4000000 in
/-- A nonzero entry ensures that the top code at any ordinary entry reads the actual key label. -/
theorem plusWrap_cons_key_top {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length)
    {i : ℕ} {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} (hv : 𝐕 x i z ≠ 0)
    {p : 𝐏} (hg : p = 𝐊𝐓 x t z) :
    plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
      plusLab (runWs X Cp r) tT.hE zT = some ℓT →
        p = (plusKeyDiscSumOn X (plusHidOn X) (𝐒𝐞) dfl (plusColourCoordsOn X) r (rd x r tT).tD
          ((𝐋' x)[t]) (words := words)).top ((rd x r tT).relabel ℓT)) (plusFoldText X H.concrete x) z := by
  rcases hn : plusFoldNames X H.concrete x z with _ | ℓ
  · apply False.elim
    apply hv
    unfold plusGateVal
    rw [hn]
  exact plusWrap_cons_key_top_of_names X H words dfl s₁ ht hn hg


end SymPlGH.Paper.Section14Record
