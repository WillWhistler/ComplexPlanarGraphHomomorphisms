module

public import SymPlGH.Problem.Initial.InitialMixedSourceRoster
public import SymPlGH.Problem.Native.NativeLeftGlobalArmInBody
public import SymPlGH.Problem.Initial.InitialLeftInterleavedSite

/-!
# The full original left site with the common paid signed outlets

The original field point and split chain are unchanged. Each
original counted outlet is placed with the actual slot of the
shared fixed roster and its original two host pins.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle RightCarryLabel SymPlGH.Envelope
open SymPlGH.TwoSorted.FramedProductData SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)
  (F : OriginalLeftRootDecoder ML MR M divides twoPower x v)

local notation "graph" => x.val.val.val.val.graph
local notation "site" => (.inl v : PublicExteriorSite graph)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph site)).length
local notation "base" => leftMirrorBase M.large divides
local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "lead" => endsAt divides twoPower (base) m
local notation "K" => D.presentation.field.K
local notation "emb" => D.presentation.field.complexEmbedding
local notation "Colour" => Fin q ⊕ Fin q
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "enc[" tag "]" => (roster).encoding (.inl tag)
local notation "leaf[" tag "]" => originalLeftGlobalArmLeaf ML MR DL DR M C divides tag (base) (one) enc[tag]

/-- Retain the shared original packet chart at each original
left signed outlet. -/
def initialLeftMixedBody : LeftMirrorBody ML MR M (base) (lead) :=
  M.leftMirrorWholeBodyOf ML MR (base) divides twoPower m (fun tag => leaf[tag]) (initialLeftSiteArmCount_pos D x v)

local notation "B" => initialLeftMixedBody ML MR DL DR M C divides twoPower x v

/-- The literal left graph on the common original signed outlets. -/
def initialLeftMixedState : MarkedRectangularOperator D.residuePalette Fin.elim0 (Bool.not ∘ (B).word) 0
    (Prod.swap ∘ (B).currents) := originalLeftStateOfBody ML MR M divides twoPower x v F (B)

private theorem mixed_leaf_word (tag : RightCarryLabel period phasePeriod) :
    (M.leftMirrorBodyPortWord ML MR (base) leaf[tag]).map (fun (s,p) => (!s,p.swap)) =
      (List.ofFn fun i => ((enc[tag]).word i,(enc[tag]).currents i)) ++ [(false,1),(false,-1)] := by
  rw [leftMirrorBodyPortWord,List.map_ofFn]
  let E := enc[tag]
  let u : Fin 2 → Bool := Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)
  let p : Fin 2 → D.transpose.residuePalette.PortCurrent := Fin.append (fun _ : Fin 1 => 1) (fun _ : Fin 1 => -1)
  let word (i : Fin (E.arity+2)) := (!(Fin.append (Bool.not ∘ E.word) u i),
    (Fin.append (Prod.swap ∘ E.currents) p i).swap)
  change List.ofFn word = _
  let host : Fin 2 → Bool × D.residuePalette.PortCurrent := fun k => ((!u k),(p k).swap)
  change List.ofFn word = (List.ofFn fun i => (E.word i,E.currents i)) ++ List.ofFn host
  rw [← List.ofFn_fin_append (a := fun i => (E.word i,E.currents i)) (b := host)]
  apply congrArg List.ofFn
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [word,Fin.append_left,Function.comp_apply,Bool.not_not,Prod.swap_swap]
  · simp only [word,host,Fin.append_right]

/-- Every common old pin occurs at its original left arm, and the
pair of physical host pins stays primal then dual at that arm. -/
theorem initialLeftMixedState_word :
    (List.ofFn fun i => (!(B).word i,((B).currents i).swap)) =
      (List.ofFn (rightTailArmLabel divides twoPower (base) m)).flatMap (fun tag =>
        (List.ofFn fun i => ((enc[tag]).word i,(enc[tag]).currents i)) ++ [(false,1),(false,-1)]) := by
  have read := M.leftMirrorWholeBodyOf_word ML MR (base) divides twoPower m (fun tag => leaf[tag])
    (initialLeftSiteArmCount_pos D x v)
  change M.leftMirrorBodyPortWord ML MR (base) (B) = _ at read
  have pins : (List.ofFn fun i => (!(B).word i,((B).currents i).swap)) =
      (M.leftMirrorBodyPortWord ML MR (base) (B)).map (fun (s,p) => (!s,p.swap)) := by
    rw [leftMirrorBodyPortWord,List.map_ofFn]
    rfl
  rw [pins,read,List.map_flatMap]
  apply congrArg (fun f => (List.ofFn (rightTailArmLabel divides twoPower (base) m)).flatMap f)
  exact funext (mixed_leaf_word ML MR DL DR M C divides)

end SymPlGH.Record
