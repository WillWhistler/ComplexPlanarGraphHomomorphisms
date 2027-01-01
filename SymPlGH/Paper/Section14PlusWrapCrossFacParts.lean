module

public import SymPlGH.Paper.Section14PlusWrapCrossKeyFac
public import SymPlGH.Paper.Section14PlusGateRoot
public import SymPlGH.Paper.Section14PlusWrapCrossBandSlots
public import SymPlGH.Paper.Section14PlusWrapCrossInner
public import SymPlGH.Paper.Section14PlusKeyGateChain

/-!
# Parts of the facts of the gate of a crossing wrap for the factorisation of its value (Lemma 14.51)

At a key whose disc is a crossing wrap `.wrap p (x :: Xs) χ da`: the numbers `crossRightNums` of the right letters are
those of `crossTR` (`crossRightNums_gateNums`); the labels of the expansion with the readers at the colour turns
replaced have their gate labels one (`crossFac_wrapGateOne`); and with the front numbers at the front variables of the
keys, the numbers of the front of the wrapped disc are those of the key between the left and the right letters
(`crossFac_front`).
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

section Band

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

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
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
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)
local notation "𝐃𝐢" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))


variable (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))


/-- **The numbers of the right letters are those of the front of the key at the right letters.** -/
theorem crossRightNums_gateNums {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (z : t.Tuple) (x : Letter) (Xs : List Letter)
    (vd : List (Fin (𝐔).letters)) :
    PlusGateNums X (crossTR X frZ r₀ t k (x :: Xs) vd z) (crossRightNums X frZ r₀ t k z x Xs vd.length) := by
  refine plusGateNums_of_get X _ _ (fun i s hs => ?_)
  rw [getElem?_frontOfNums] at hs
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hs
  rw [List.getElem?_map] at ha
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ha
  unfold crossRightNums
  rw [List.getD_eq_getElem?_getD, hy, Option.getD_some]

set_option maxHeartbeats 4000000 in
/-- **The gate labels of a crossing wrap, with the readers at the colour turns replaced, are one.** -/
theorem crossFac_wrapGateOne {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : 𝐃𝐢} (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) {k : PlusDiscKey X}
    (hsub : (Δ.term (𝐊 r₀)).sub k.2.1 = some (k.1.term (𝐊 r₀)))
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐢} (hk : k.1 = .wrap p Y chi da) (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi Y)
    {wP wP' Cw up vd : List (Fin (𝐔).letters)} (eP : Expr (𝐔).signature wP wP')
    (cupE : Expr (𝐔).signature [] Cw)
    (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) Y) (bandLeftW (𝐥𝐨) Y ++ up))
    (ed : Expr (𝐔).signature up vd)
    (h₁ : (wP' ++ bandLeftW (𝐥𝐨) Y) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y = wP' ++ Cw)
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) Y))
      (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y)) chiE ed h₁)}
    {hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : Equiv.Perm 𝐕}
    (hdisc : DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) Y))
      (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y)) chiE ed h₁) lab 1 t.E (plusRootLab ws t.hE hid) k.2.1 W o ρ)
    (Q : ℕ → Bool) (z : t.Tuple) :
    WrapGateOne (plusCrossLabM X Q eP cupE chiE ed h₁ (lab z)) := by
  have hp : compressedSub c k.2.1 =
      some (flatten (concreteCat X) r₀.program ((Disc.wrap p Y chi da).term (𝐊 r₀))) := by
    rw [hc, ← hk]; exact compressedSub_flatten hsub
  exact plusCrossLabM_gateOne X Q eP cupE chiE ed h₁ _ (plusCross_wrapGateOne X t hws z hp hshape hdisc)

set_option maxHeartbeats 4000000 in
/-- **The numbers of the front of the wrapped disc of a crossing wrap** are those of the key between the left and the
right letters, with the front numbers at the front variables of the keys. -/
theorem crossFac_front (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {Δ : 𝐃𝐢} {leaf : 𝐃𝐢 → Bool} {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hv : Δ.Valid (𝐊 r₀))
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) {k : PlusDiscKey X}
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐢} {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hfr : ∀ (k' : PlusDiscKey X) (z' : t.Tuple), frZ r₀ t k' z' =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k'.2.1) z')
    {up vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature up vd} {pd : List ℕ}
    (hD : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd))
    (ς' : Equiv.Perm 𝐕) (c' : Fin (𝐌).blocks) (z : t.Tuple) :
    frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, ς', c') z) = crossTX X frZ r₀ t k (x :: Xs) vd z := by
  have hm : (Disc.wrap p (x :: Xs) chi da, k.2.1) ∈ discPrunedFamily leaf Δ := by
    rw [← hk]; exact (mem_plusDiscList.mp hmem).1
  have hl := plusCross_inner_length_on X r₀ hws h hv hd hm hD
  unfold crossTX
  rw [hfr, hfr]
  exact plusCross_inner_front_on X r₀ t (plusHidOn X r₀ t) hm vd hl.le z

end Band

end SymPlGH.Paper.Section14Record
