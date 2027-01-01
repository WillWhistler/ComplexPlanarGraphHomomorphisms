module

public import SymPlGH.Paper.Section14PlusKeyBaseGate

/-! # The gates of the colour crossings belong to the base closure -/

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
set_option maxHeartbeats 320000

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐂" => plusKeyGD X
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)

namespace BaseGate

section Stack
variable {X}

theorem stack {a b : GateValue (𝐂)} (ha : BaseGate X a) (hb : BaseGate X b) (U V : List (Fin (𝐔).letters)) :
    BaseGate X (stackSteps (C := 𝐂) a b U V) :=
  ((ids X U).tensor hb).comp (ha.tensor (ids X V))

theorem bent {c e k : GateValue (𝐂)} (hc : BaseGate X c) (he : BaseGate X e) (hk : BaseGate X k)
    (Y : List (Fin (𝐔).letters)) (u v : Fin (𝐔).letters) :
    BaseGate X (pinv (C := 𝐂) Y u v c e k) :=
  (hc.tensor ((ids X [u]).tensor (ids X Y))).comp
    (((ids X Y).tensor (he.tensor (ids X Y))).comp ((ids X Y).tensor ((ids X [v]).tensor hk)))

theorem dual {c e k : GateValue (𝐂)} (hc : BaseGate X c) (he : BaseGate X e) (hk : BaseGate X k)
    (Y U V : List (Fin (𝐔).letters)) : BaseGate X (dualCross (C := 𝐂) Y U V c e k) :=
  ((ids X U).tensor ((ids X Y).tensor hc)).comp
    (((ids X U).tensor (he.tensor (ids X V))).comp (hk.tensor ((ids X Y).tensor (ids X V))))

end Stack

theorem mirDrop {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v) (f : ℕ → ℕ)
    {g} (h : plusEvalL X (plusMirDrop X e) f = some g) : BaseGate X g :=
  lookup X (readDropK (plusColP X) e) f h

theorem rcW (Y : Word) (ns : ℕ → ℕ) {g} (h : plusCrossRCW X Y ns = some g) : BaseGate X g :=
  mirDrop X (readCup (𝐥𝐨) (plusLCup X) Y) (cupNums Y.length ns) h

theorem rkW (Y : Word) (ns : ℕ → ℕ) {g} (h : plusCrossRKW X Y ns = some g) : BaseGate X g :=
  mirDrop X (readCap (𝐥𝐨) (plusLCap X) Y) (capNums Y.length ns) h

theorem cupA (s : Bool) {g} (h : plusCrossCupA X s = some g) : BaseGate X g :=
  mirDrop X (readCup (𝐥𝐨) (plusLCup X) [colourAt X (routeTyping X) s false]) (fun _ => 0) h

theorem capA (s : Bool) {g} (h : plusCrossCapA X s = some g) : BaseGate X g :=
  mirDrop X (readCap (𝐥𝐨) (plusLCap X) [colourAt X (routeTyping X) s false]) (fun _ => 0) h

theorem ew (s : Bool) (Y : Word) {g} (h : plusCrossEW X s Y = some g) : BaseGate X g := by
  obtain ⟨e,-,he⟩ := Option.bind_eq_some_iff.mp h
  exact mirDrop X e (fun _ => 0) he

theorem xrW (s : Bool) (Y : Word) (ns : ℕ → ℕ) {g} (h : plusCrossXRW X s Y ns = some g) :
    BaseGate X g := by
  simp only [plusCrossXRW,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
  obtain ⟨c,hc,e,he,k,hk,rfl⟩ := h
  exact bent (rcW X Y ns hc) (ew X s (WordNode.dualWord Y) he) (rkW X Y ns hk) _ _ _

theorem xdW (s : Bool) (Y : Word) {g} (h : plusCrossXDW X s Y = some g) : BaseGate X g := by
  simp only [plusCrossXDW,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
  obtain ⟨c,hc,e,he,k,hk,rfl⟩ := h
  exact dual (cupA X s hc) (ew X s Y he) (capA X s hk) _ _ _

theorem sideW (s : Bool) (Y : Word) (ns : ℕ → ℕ) {g} (h : plusCrossSideW X s Y ns = some g) :
    BaseGate X g := by
  simp only [plusCrossSideW,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
  obtain ⟨r,hr,d,hd,rfl⟩ := h
  exact stack (xdW X s Y hd) (xrW X s Y ns hr) _ _

/-- Each defined crossing is obtained from base gates, including both copies of the
colour crossing in a detached branch. -/
theorem chiW (shp : PlusCrossShp) (Y : Word) (ns : ℕ → ℕ) {g} (h : plusCrossChiW X shp Y ns = some g) :
    BaseGate X g := by
  cases shp with
  | det s =>
    simp only [plusCrossChiW,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨r,hr,d,hd,rfl⟩ := h
    have b := xrW X s Y ns hr
    exact stack (xdW X s Y hd) (stack b b _ _) _ _
  | one s => exact sideW X s Y ns h
  | two sR sL =>
    simp only [plusCrossChiW,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨r,hr,l,hl,rfl⟩ := h
    exact stack (sideW X sR Y ns hr) (sideW X sL Y ns hl) _ _

theorem chi1 (shp : PlusCrossShp) (x : Letter) (j : ℕ) {g} (h : plusCrossChi1 X shp x j = some g) :
    BaseGate X g :=
  chiW X shp [x] (fun _ => j) h

theorem rc1 (x : Letter) (j : ℕ) {g} (h : plusCrossRC1 X x j = some g) : BaseGate X g := by
  unfold plusCrossRC1 plusEvalJ at h
  split at h
  · rw [← Option.some.inj h]
    exact of_eval X (readDropK (plusColP X) (plusRC X (routeTyping X) (concExtra X) x)) _ _ _
  · contradiction

theorem gate1 (shp : PlusCrossShp) (x : Letter) (j : ℕ) {g} (h : plusCrossGate1 X shp x j = some g) :
    BaseGate X g := by
  simp only [plusCrossGate1,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
  obtain ⟨c,hc,e,he,rfl⟩ := h
  exact wrapGate (ids X (plusCrossPort X shp)) (rc1 X x j hc) (chi1 X shp x j he) _


end BaseGate
end SymPlGH.Paper.Section14Record
