module

public import SymPlGH.Paper.Section14PlusWrapKeyRule2On
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInnerKeyOn
public import SymPlGH.Paper.Section14PlusWrapVisibleOn

/-!
# (14.wrap) at a wrap by one letter for the values of the fold, at a closed text (proof of Lemma 14.36, Rule 2)

At a key of the list of the fold whose disc is a wrap by one old letter, at a closed text `t : ClosedTextOn X ws c`:
with the value of the key of the wrapped disc read as its station row (`plusKeyDiscSum_c2_inner_at_on`), (14.wrap) at
the key (`plusKeyDiscSumOn_wrap1_ne_zero_iff`) compares the key with the key of the wrapped disc
(`plusKeyDiscSumOn_wrap1_inner_ne_zero_iff`), and on `Inv` the values at the pairs (`plusWrapValSOn`) satisfy the
hypothesis `hw` of `rule2Pieces_union_of_wrap` (`plusWrapValSOn_wrap1_ne_zero_iff`).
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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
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
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)


variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by one letter against the key of the wrapped disc, at a closed text** (Lemma
14.51 and the identity (14.wrap) of the proof of Lemma 14.36): under the hypotheses of
`plusKeyDiscSumOn_wrap1_ne_zero_iff`, the numbers of the front of the key of `da` being those of the key between the
two ends, the value of the key does not vanish exactly when the value of the key of `da` at the position followed by
`wrapSteps`, the lift moved back by the dual letter and the station `c₂` does not. -/
theorem plusKeyDiscSumOn_wrap1_inner_ne_zero_iff {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {x : Letter}
    (hk : k.1 = .wrap [] [x] (.ident [x]) da) (hold : x.1 ∈ (concreteCat X).oldNames)
    (hx : x ∈ (concreteCat X).letters) (hx' : dualLetter x ∈ (concreteCat X).letters)
    {z : t.Tuple} (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (c₂ : Fin (𝐌).blocks)
    (hW : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusWrap1E X (routeTyping X) (concExtra X) x ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusWrap1SlotsOn X hid frZ r₀ t k x z c₂ ed lab ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1, c₂) z) =
          frontOfNums vd (fun m => frZ r₀ t k z (m + 1))) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c) r₀ t
        (da, k.2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1, c₂) (words := words)).val ℓ ≠ 0 :=
  plusKeyDiscSumOn_wrap1_ne_zero_iff X hid frZ dfl hws h hv hd hR hmem hfold hex hk hold hx hx' hinv hz c₂ _
    (fun vd ed pd lab W o hD hdisc => ⟨(hW vd ed pd lab W o hD hdisc).1,
      plusKeyDiscSum_c2_inner_at_on X hid frZ dfl _ r₀ t k.2.1 x da ed hD lab hdisc k.2.2.1 c₂ hz _
        (frontOfNums_letters _ _) (hW vd ed pd lab W o hD hdisc).2⟩)

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) for the values of the wrap and of the wrapped disc at the pairs, at a closed text** (the hypothesis
`hw` of `rule2Pieces_union_of_wrap` at a wrap by one letter): at a tuple of `Inv`, under the hypotheses of
`plusKeyDiscSumOn_wrap1_inner_ne_zero_iff` at the labels it names, the value of the wrap at its station does not
vanish exactly when the value of the wrapped disc does not at the pair of the lift moved back by the dual letter and
`c₂`. -/
theorem plusWrapValSOn_wrap1_ne_zero_iff {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {x : Letter}
    (hk : k.1 = .wrap [] [x] (.ident [x]) da) (hold : x.1 ∈ (concreteCat X).oldNames)
    (hx : x ∈ (concreteCat X).letters) (hx' : dualLetter x ∈ (concreteCat X).letters)
    {z : t.Tuple} (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
(c₂ : Fin (𝐌).blocks)
    (hW : ∀ ℓ, plusLab ws t.hE z = some ℓ →
      ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusWrap1E X (routeTyping X) (concExtra X) x ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusWrap1SlotsOn X hid frZ r₀ t k x z c₂ ed lab ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1, c₂) z) =
          frontOfNums vd (fun m => frZ r₀ t k z (m + 1))) :
    plusWrapValSOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c) r₀ t k.1 k.2.1 k.2.2.1 z k.2.2 (words := words) ≠ 0 ↔
      plusWrapValSOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c) r₀ t da (k.2.1 ++ wrapSteps)
        (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1) z (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1, c₂)
        (words := words) ≠ 0 := by
  have hkey := fun ℓ (hzl : plusLab ws t.hE z = some ℓ) =>
    plusKeyDiscSumOn_wrap1_inner_ne_zero_iff X hid frZ dfl hws h hv hd hR hmem hfold hex hk hold hx hx' hinv hzl c₂
      (hW ℓ hzl)
  clear hW hex hmem hfold hk
  obtain ⟨δk, pk, ρk, ck⟩ := k
  dsimp only at hkey ⊢
  rcases hzl : plusLab ws t.hE z with _ | ℓ
  · have h0 : ∀ (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
        (p : List Step) (ς : Equiv.Perm 𝐕) (b : Fin (𝐌).blocks),
        plusWrapValSOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c) r₀ t δ p ς z (ς, b) (words := words) = 0 := by
      intro δ p ς b
      unfold plusWrapValSOn plusWrapValOn
      rw [if_pos rfl, if_pos hinv, hzl]
      rfl
    rw [h0, h0]
  · rw [plusWrapValS_val_at_on X hid frZ dfl _ δk pk ρk ck hinv hzl,
      plusWrapValS_val_at_on X hid frZ dfl _ da _ _ c₂ hinv hzl]
    exact hkey ℓ hzl

end SymPlGH.Paper.Section14Record
