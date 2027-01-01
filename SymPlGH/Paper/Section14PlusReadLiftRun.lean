module

public import SymPlGH.Paper.Section14PlusReadLiftRoot
public import SymPlGH.Paper.Section14PlusLiftRun
public import SymPlGH.Paper.Section14PlusLiftDetachedInst
public import SymPlGH.Paper.Section14PlusKeyRotPair
public import SymPlGH.Paper.Section14PlusDiscVarRunC1
public import SymPlGH.Paper.Section14PlusRootInputPair

/-!
# The keyed readers of the closed texts of a record at the same lifts (proof of Lemma 14.36)

At the expansion of a record and the disc of its root node of the family with seams, the keyed readers sit at the same
lifts (`readParts_root_run`), under the hypotheses of the values of the discs: the readers of the sides of the maps of
rotated forms and the readers of their inclusions and seams sit at right contexts of the same permutation
(`wordPerm_rot_trans_pair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂𝐚𝐭" => concreteCat X
local notation "𝐊𝐢𝐭" => recordKit X Cp.tagPeriod
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐥𝐓" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
local notation "𝐥𝐃" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
local notation "𝐞𝐓" => fun j => ((concreteCat X).plusFrom r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD j none
local notation "𝐞𝐊" => fun j => (textKeysFrom (concreteCat X) r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) 0 [] r.exprs).getD j []
local notation "𝐩𝐃" => Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
local notation "𝐞𝐃" => fun j => (discKeysFrom (concreteCat X) r.program 𝐥𝐃 (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) 𝐫𝐃 (Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) cands r) 0 []
    r.exprs).getD j ⟨[], [], []⟩

set_option maxHeartbeats 8000000 in
/-- **The keyed readers of the expansion of a record and of the disc of its root node at the same lifts**, under the
hypotheses of the values of the discs, where the wires of the seams exist and the words of the program are not
empty. -/
theorem readParts_root_run (cands : Bool → List Letter) {r : Record}
    (hB : r.ExprsBackward) (hNT : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (H : ValueHyps (concreteCat X) dimE (recordKit X Cp.tagPeriod) wk m 𝐥𝐃 r)
    (hnc : NoColourLegs (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (hrot : RotLaws (concreteCat X) dimE (recordKit X Cp.tagPeriod))
    (hS : SeamWiresExist (concreteCat X) r.program cands)
    (hne : ∀ p < r.program.length, r.program.word p ≠ []) :
    ReadParts 𝐂𝐚𝐭 r.program (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ (fun _ => False)
      ((𝐞𝐓) r.rootNode) ((𝐞𝐊) r.rootNode) (𝐩𝐃 r.rootNode) ((𝐞𝐃) r.rootNode) := by
  have hrotT := rotTextKeys_count (Cat := 𝐂𝐚𝐭) (ws := r.program) (K := 𝐊𝐢𝐭) (leg := 𝐥𝐓) (legs := r.exprLegs 𝐊𝐢𝐭)
  have hrotD := rotDiscKeysS_ok' 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands
  have hcount := partsCount_from 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands 𝐥𝐓 (plusX X (routeTyping X) (concExtra X)) _ _ hrotT hrotD
  have hL := readParts_below 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ (fun _ => False) hB
    (fun i e he hne j o a => runLeg_eq_discLeg_of_ne he hne j o a)
    (fun j => wordsOK_all 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands (𝐓𝐋𝐔).σ H hnc hrot hS j) hcount
    (fun u f hu _ => discKeys_below 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands hB u f hu) (fun ps => H.pieces.pws ps)
    (fun a => plusWord_hmate X (routeTyping X) (concExtra X) a)
    (fun p => cupBlocks_listed 𝐂𝐚𝐭 r.program (fun ps => H.pieces.pws ps) p _)
    (fun j da h => tgtsListed_partsEnv' 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands H hnc hrot hS j da h)
    (fun j x hx => noRot_textKeys 𝐂𝐚𝐭 𝐊𝐢𝐭 r 𝐥𝐓 j x hx)
    (fun u tR tL j k he env penv envK envKP hdk hkJ => wordPerm_rot_trans_pair (K := 𝐊𝐢𝐭) (r := r) he
      (fun ps => H.pieces.pws ps) (fun a => plusWord_hmate X (routeTyping X) (concExtra X) a)
      (fun Y M h => trW_bank X Y h) (fun M hM => plusSigma_bankCurrent X (routeTyping X) (concExtra X) hM true)
      (concreteCat_trF X r.program) H.rots hne (recordKit_rotShape X Cp.tagPeriod) hdk hkJ)
    (fun _ _ _ hu => readParts_detached_at (Cat := 𝐂𝐚𝐭) (K := 𝐊𝐢𝐭) (r := r) (cands := cands) (σ := (𝐓𝐋𝐔).σ)
      (F := fun _ => False) H.back H.below H.pieces.pws H.pieces.wl
      (fun s => plusSigma_colour X (routeTyping X) (concExtra X) s false) hu)
  by_cases hu : r.rootNode < r.exprs.length
  · exact hL r.rootNode (r.exprs.length + 1) (by omega) hNT
  · have : (𝐞𝐓) r.rootNode = none := List.getD_eq_default _ _ (by rw [plusFrom_length]; simp; omega)
    rw [this]
    exact readParts_of_none 𝐂𝐚𝐭 r _ (𝐓𝐋𝐔).σ _ _ _ _

end SymPlGH.Paper.Section14Record
