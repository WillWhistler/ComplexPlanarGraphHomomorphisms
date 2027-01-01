module

public import SymPlGH.Paper.Section14PlusWrapCrossNilSlots
public import SymPlGH.Paper.Section14PlusWrapCrossNilGate

/-!
# The slots of a crossing wrap by the empty string with the gate fixing the wrapped disc (Lemma 14.51 with no letter)

At a key of the list of the fold of `Δ` whose disc is a crossing wrap `.wrap p [] χ da` by the empty string, at a tuple
whose codes lie in the route domain, the slots `CrossNilFixSlotsOn` hold: at every expansion of the key the identity of
the port and the cup of the empty string are expressions of identities and the crossings with their colour readers
replaced are identities and colour snakes, so the gate is the identity at the lifts and fixes the value of the wrapped
disc (`plus_wrapCrossNil_fix`); and the numbers of the front of the wrapped disc are those of the key.

* `crossNilFixSlotsOn_of`: **the slots of a crossing wrap by the empty string with the gate fixing the wrapped disc**.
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

section Slots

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

set_option maxHeartbeats 2400000 in
/-- **The slots of a crossing wrap by the empty string with the gate fixing the wrapped disc, at a closed text** (Lemma
14.51 with no letter): at a key of the list of the fold whose disc is `.wrap p [] χ da`, at a tuple whose codes lie in
the route domain, with the numbers of the fronts of the keys read from the front variables of their positions, the gate
fixes the value of the wrapped disc (with the scalar `1`) and the numbers of its front are those of the key. -/
theorem crossNilFixSlotsOn_of {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : 𝐃𝐢} {leaf : 𝐃𝐢 → Bool} {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐢} (hk : k.1 = .wrap p [] chi da) (hq : CrossChiPortsBelow (X := X) (wsr := r₀.program) chi)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    (hfr : ∀ (k' : PlusDiscKey X) (z' : t.Tuple), frZ r₀ t k' z' =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k'.2.1) z') :
    CrossNilFixSlotsOn X (plusHidOn X) frZ (r₀ := r₀) t k p chi da z := by
  intro wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc
  have hR := (congrArg (CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws) hc.symm).trans t.hE
  obtain ⟨hρ, -⟩ := plusKey_discAt_lift_front_on X hws (plusHidOn X r₀ t) h hv hd hR hmem hfold hdisc
  have hfam := mem_family_of_mem_plusDiscList hmem
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  refine ⟨?_, ?_⟩
  · rw [hws] at hP hC
    have hPid : Expr.IdOnly eP := plusIdOnly_of_expand_idPorts (concreteCat X) r₀.program _ _ hP
    have hCid : Expr.IdOnly cupE := plusIdOnly_of_expand_idPorts (concreteCat X) r₀.program _ [] hC
    obtain rfl := Expr.IdOnly.eq eP hPid
    obtain ⟨pχ, hχ⟩ := hχ
    have hK := plusCross_chi_kindDrops X t hws hc (k := k) hsub hk hsh eP cupE chiE ed
      h₁ hχ hdisc
    rw [hws] at hχ
    have hdrop := dropReads_eq_readDropK _ _ chiE hK
    have hsn := nilOK_flatten_of_shape hsh hq _ _ hχ
    have hun : Expr.Untwisted (𝐓𝐋𝐔).σ chiE := plusX_expandVars_untwisted X (routeTyping X) (concExtra X) _ _
      (forced_flatten_of_shape (concreteCat X) r₀.program hsh) hχ
    have hun' := untwisted_dropReads (𝐓𝐋𝐔).σ (fun i => (𝐜𝐪 r₀) (i + (4 + Expr.arity eP + Expr.arity cupE) + o)) chiE
      hun
    have hsn' : PlusSnakeShape X (routeTyping X) (concExtra X)
        (dropReads (fun i => (𝐜𝐪 r₀) (i + (4 + Expr.arity eP + Expr.arity cupE) + o)) chiE) := by
      rw [hdrop]; exact hsn
    -- the consistency of the labels of the gate
    have hc0 := plusDiscAt_drop_consistent_routeDom (hE := t.hE) (plusHidOn X r₀ t) hdom hdisc
      (fun i => (𝐜𝐪 r₀) (i + o))
    rw [hρ] at hc0
    have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) _ _
      (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _) _ hc0
    have hc2 := assocLabels_consistent k.2.2.1 _ _ _ _ (plus_consistent_castComp X k.2.2.1 _ h₁ _ _ _ hc1)
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    exact plus_wrapCrossNil_fix X (routeTyping X) (concExtra X) k.2.2.1 _ (idOnly_dropReads _ _ hPid) _
      (idOnly_dropReads _ _ hCid) _ _ h₁ hun' (plusSnakeShape_valOne X (routeTyping X) (concExtra X) hsn' _ hun')
      _ hc2.1 _ (plus_stationRow_support X (routeTyping X) (concExtra X) k.2.2.1 _ _ _ _ k.2.2.2)
  · have hm : (Disc.wrap p [] chi da, k.2.1) ∈ discPrunedFamily leaf Δ := by
      rw [← hk]; exact (mem_plusDiscList.mp hmem).1
    have hl := plusCross_inner_length_on X r₀ hws h hv hd hm hD
    rw [hfr, hfr]
    refine (plusCross_inner_front_on X r₀ t (plusHidOn X r₀ t) hm vd hl.le z).trans ?_
    exact congrArg (frontOfNums vd) (funext fun m => by simp only [List.length_nil, Nat.add_zero])

end Slots

end SymPlGH.Paper.Section14Record
