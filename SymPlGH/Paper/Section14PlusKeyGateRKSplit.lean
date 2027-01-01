module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateEvalRead
public import SymPlGH.Paper.Section14PlusKeyGateRKWord
public import SymPlGH.Paper.Section14PlusKeyGateRKNums
public import SymPlGH.Paper.Section14PlusKeyGateCapNest
public import SymPlGH.Paper.Section14PlusKeyGateXRBase

/-! # The cap table of a nonempty old word -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.StepsDiscs.GateValue

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐒" => (𝐔).withMirrors.signature

local notation "𝐂" => plusKeyGD X
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐟𝐛" => fun x => 𝐥𝐨 (dualLetter x)
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)

local notation "𝐡𝐩" => plusRD_readerCount_pos X (routeTyping X) (concExtra X)
local notation "𝐍" => numF (𝐂) (𝐡𝐩)

local notation "𝐋𝐂" => fun a => (𝐔).toMirrors (plusLCap X a)
local notation "𝐑𝐊" => readCap (𝐥𝐨) (𝐋𝐂)

theorem plusCrossRKW_bounds (Y : Word) (ns : ℕ → ℕ) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    {b} (h : plusCrossRKW X Y ns = some b) :
    ∀ i (hi : i < ((WordNode.dualWord Y ++ Y).map (𝐥𝐨)).length),
      capNums Y.length ns i < (𝐫𝐝) (((WordNode.dualWord Y ++ Y).map (𝐥𝐨))[i]) := by
  unfold plusCrossRKW at h
  rw [plusMirDrop_readCap X Y hold] at h
  have e := plusEvalL_bounds X _ _ h
  erw [plusRKWord_reads X Y] at e
  exact e

theorem plusCrossRKW_at_bounds (Y : Word) (ns : ℕ → ℕ) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (hv : ∀ i (hi : i < ((WordNode.dualWord Y ++ Y).map (𝐥𝐨)).length),
      capNums Y.length ns i < (𝐫𝐝) (((WordNode.dualWord Y ++ Y).map (𝐥𝐨))[i])) :
    plusCrossRKW X Y ns =
      some (eval (𝐂) ((𝐑𝐊) Y) (labF (𝐂) ((𝐍) (capNums Y.length ns)) _)
        (labOne_labF (𝐂) _ _) (plusRKWord_perm X Y)) := by
  unfold plusCrossRKW
  rw [plusMirDrop_readCap X Y hold]
  apply plusEvalL_at_bounds
  erw [plusRKWord_reads X Y]
  exact hv

/-- Split precisely the old-label cap table, keeping both identity strips. -/
theorem plusCrossRKW_cons (x : Letter) (xs : Word) (ns : ℕ → ℕ)
    (hold : ∀ a ∈ x :: xs, a.1 ∈ (concreteCat X).oldNames)
    {rk} (h : plusCrossRKW X (x :: xs) ns = some rk) :
    ∃ f g, plusCrossRKW X [x] (fun _ => ns 0) = some f ∧
      plusCrossRKW X xs (fun i => ns (i+1)) = some g ∧
      rk = ids (𝐂) ((WordNode.dualWord xs).map (𝐥𝐨)) ⊠ₗ f ⊠ₗ ids (𝐂) (xs.map (𝐥𝐨)) ≫ₗ g := by
  have hv := plusCrossRKW_bounds X _ _ hold h
  have hval := plusCrossRKW_at_bounds X _ _ hold hv
  let ll := (WordNode.dualWord xs).map (𝐥𝐨)
  let ii := (WordNode.dualWord [x] ++ [x]).map (𝐥𝐨)
  let rr := xs.map (𝐥𝐨)
  have hl : ll.length = xs.length := by simp only [ll, List.length_map, SymPlGH.Record.Direct.length_dualWord]
  have hfull : (WordNode.dualWord (x :: xs) ++ (x :: xs)).map (𝐥𝐨) = ll ++ ii ++ rr := by
    rw [← wordCap_eq (𝐥𝐨) x xs]
    rfl
  rw [hfull] at hv
  obtain ⟨hi,ht⟩ := capNums_split (𝐫𝐝) ll ii rr xs.length ns hl rfl (List.length_map _) hv
  have hx : ∀ a ∈ [x], a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hold a (List.mem_cons_self ..)
  have hw : ∀ a ∈ xs, a.1 ∈ (concreteCat X).oldNames := fun a ha => hold a (List.mem_cons_of_mem _ ha)
  have he : (WordNode.dualWord xs ++ xs).map (𝐥𝐨) = ll ++ rr := List.map_append
  refine ⟨_, _, plusCrossRKW_at_bounds X [x] _ hx hi,
    plusCrossRKW_at_bounds X xs _ hw (by rw [he]; exact ht), ?_⟩
  rw [Option.some.inj (h.symm.trans hval)]
  refine eval_readCap_cons (𝐂) (𝐥𝐨) (𝐋𝐂) (plusLCapM_nReads X) _ x xs _ _ _ _ _ ?_ ?_ ?_
  · intro k hk
    funext b
    simp only [numF, List.length_cons, capNums_L _ _ _ hk]
  · intro k hk
    funext b
    simp only [numF, List.length_cons, List.length_nil, capNums_I _ _ _ hk]
  · intro k hk
    funext b
    simp only [numF, List.length_cons, capNums_R _ _ _ hk]


end SymPlGH.Paper.Section14Record
