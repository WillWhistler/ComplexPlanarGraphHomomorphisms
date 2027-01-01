module

public import SymPlGH.Paper.Section14PlusBandFacTable
public import SymPlGH.Paper.Section14PlusKeyXcnDone

/-! # Right labels of an actual rotation wrap with both sides identities -/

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

local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
local notation "𝐝𝐀" => fun (r₀ : Record) (i : ℕ) => Record.discAt' (concreteCat X)
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r₀) (plusSeamCands X) (recordKit X Cp.tagPeriod) r₀ i
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x



/-- For a rotation with two identity sides, the input of the crossing is the
port word. Validity therefore identifies it with the word of the entry. -/
theorem plusRotNil_pws {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋' x).length)
    {Y : List Letter} {q' : ℕ × Bool} {d : 𝐃𝐱}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Y (rotChi (concreteCat X) r.program none none q') d) :
    (concreteCat X).pws r.program [q'] = Y := by
  have hv := (plusSeamListKey_facts X H h (List.getElem_mem ht)).2.1
  rw [hk] at hv
  exact hv.2.2.2.1

set_option maxHeartbeats 4000000 in
/-- The child of the rotation contributes its actual front word. -/
theorem plusRotNil_front_at_entry {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋' x).length)
    {Y : List Letter} {q' : ℕ × Bool} {d : 𝐃𝐱}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Y (rotChi (concreteCat X) r.program none none q') d)
    {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd} {pd : List ℕ}
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
      (flatten (concreteCat X) r.program (d.term (𝐊 r))) = some (⟨[], vd, ed⟩, pd)) :
    vd = (d.front (𝐊 r)).map (𝐥𝐨) := by
  obtain ⟨hp, hv, hd, -⟩ := plusSeamListKey_facts X H h (List.getElem_mem ht)
  rw [hk] at hv hd
  have hs : ((Disc.wrap [] Y (rotChi (concreteCat X) r.program none none q') d).term (𝐊 r)).sub wrapSteps =
      some (d.term (𝐊 r)) := by
    simp [Disc.term, Term.sub, wrapSteps]
  obtain ⟨_, _, h₀⟩ := expandVars_at_disc hp (partsDen_at_sub hd hs) hv.1
  exact congrArg (fun y => y.1.2.1) (Option.some.inj (he.symm.trans h₀))

include dfl in
set_option maxHeartbeats 6000000 in
/-- The selected labels at the original right carriers agree with the labels
at the right front of the disc with seams. -/
theorem plusRotNil_labels {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋' x).length)
    {Y : List Letter} {q' : ℕ × Bool} {d : 𝐃𝐱}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Y (rotChi (concreteCat X) r.program none none q') d)
    (hYp : (concreteCat X).pws r.program [q'] = Y)
    {Yn : ℕ} {u : List (ℕ × ℕ) × ℕ}
    (hen : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, u))
    {κ : Equiv.Perm (ClassVariant D DL DR C)}
    (hκ : κ = wordPerm (𝐓𝐋𝐔).σ ((d.front (𝐊 r)).map (𝐥𝐨)))
    {tT : PlusClosedText X Cp r} (hx₀ : plusFoldText X H.concrete x = some ⟨r,tT⟩)
    (zT : plusTextTupleOf tT.hE)
    (hzT : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT)
    {tR : TSel (𝐫𝐝)}
    (htr : ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r Y d Yn u fv ∧
      tR = frontOfNums (Y.map fun y => 𝐥𝐨 (dualLetter y))
        (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
          (Y.length + (d.front (𝐊 r)).length + (Y.length - 1 - m))))
    (ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃))
    (hlab : plusLab (runWs X Cp r) tT.hE zT = some ℓT)
    (zD : (rd x r tT).tD.Tuple)
    (hzD : plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT))
    (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
      (flatten (concreteCat X) r.program (d.term (𝐊 r))) = some (⟨[],vd,ed⟩,pd)) :
    WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Y tR) κ =
      plusCrossLabels X vd Y (frontOfNums (Y.map fun y => 𝐥𝐨 (dualLetter y))
        (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
          (Y.length + vd.length + (Y.length - 1 - m)))) := by
  obtain ⟨fv, hcar, htR⟩ := htr
  have hs : PlusCrossChiShape (concreteCat X) r.program []
      (rotChi (concreteCat X) r.program none none q') Y :=
    Or.inr ⟨none,none,q',rfl,rfl,hYp⟩
  have hts := plusWrapCrossRightTrans_run X H words s₁ (fun r t => dfl r t.toOn)
    h ht hk hs hen hx₀ zT hzT hcar ℓT hlab zD hzD
  unfold plusCrossLabels
  rw [plusRotNil_front_at_entry X H h ht hk he, List.length_map, hts, ← htR, ← hκ]


end SymPlGH.Paper.Section14Record
