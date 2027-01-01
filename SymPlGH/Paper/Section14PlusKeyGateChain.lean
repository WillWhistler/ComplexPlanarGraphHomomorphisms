module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateDiag
public import SymPlGH.Paper.Section14PlusKeyGateCupsOn
public import SymPlGH.Paper.Section14PlusKeyGateShape

/-! # The per-letter data needed from the crossing syntax -/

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

variable {nP : ℕ} (tops : Fin nP → 𝐏) (shp : PlusCrossShp) (k : Fin nP)
local notation "𝐩" => plusCrossPort X shp
local notation "𝐮" => fun x => wordPerm_eq_of_untwisted (plusRC X (routeTyping X) (concExtra X) x)
  (untwisted_plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐛" => cups 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx 𝐫𝐜 𝐮

/-- A rightward crossing of the colour port through all the letters. -/
def PlusChiChain : List Letter → (ℕ → ℕ) → GateValue 𝐂 → Prop
  | [], _, χ => χ = ids 𝐂 𝐩
  | x :: xs, ns, χ =>
    ∃ f g, plusCrossChi1 X shp x (ns 0) = some f ∧ f.Moves [𝐥𝐨 x] 𝐩 𝐩 ∧
      χ = rightSteps f g [𝐥𝐨 x] (bandLeftW 𝐥𝐨 xs) ∧ PlusChiChain xs (fun i => ns (i+1)) g

theorem PlusChiChain.moves : ∀ {xs : List Letter} {ns : ℕ → ℕ} {χ : GateValue 𝐂},
    PlusChiChain X shp xs ns χ → χ.Moves (bandLeftW 𝐥𝐨 xs) 𝐩 𝐩
  | [], _, χ, h => by
    change χ = _ at h
    rw [h]
    exact ⟨(List.append_nil _).symm,rfl⟩
  | x :: xs, ns, χ, h => by
    obtain ⟨f,g,_,hf,hχ,hg⟩ := h
    rw [hχ]
    exact hf.rightSteps (PlusChiChain.moves hg)

/-- Right reader numbers, indexed from outside to inside. -/
def PlusGateNums : TSel (𝐫𝐝) → (ℕ → ℕ) → Prop
  | [], _ => True
  | t :: r, ns => ns 0 = t.2.val ∧ PlusGateNums r (fun i => ns (i+1))

theorem plusGateNums_of_get (ts : TSel (𝐫𝐝)) (ns : ℕ → ℕ)
    (h : ∀ i t, ts[i]? = some t → ns i = t.2.val) : PlusGateNums X ts ns := by
  induction ts generalizing ns with
  | nil => trivial
  | cons t ts ih =>
    refine ⟨h 0 t rfl,ih _ (fun i t' hi => h (i+1) t' ?_)⟩
    exact hi


end SymPlGH.Paper.Section14Record
