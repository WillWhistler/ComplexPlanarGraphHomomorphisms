module

public import SymPlGH.Paper.Section14PlusWrapKeyValOn
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveAtOn

/-!
# (14.wrap) at the key of a wrap by one letter, at a closed text (proof of Lemma 14.36, Rule 2)

At a closed text `t : ClosedTextOn X ws c` over the program of the record: the value of the key of a wrap by one old
letter is the station row of the wrap (`plusKeyDiscSumOn_wrap1_val`), and at matching slots (`PlusWrap1SlotsOn`) Rule 2
with `Ω` injective (`plusWrap1Labs_ne_zero_iff_on`) gives (14.wrap) at the key against the station row of the wrapped
disc (`plusKeyDiscSumOn_wrap1_ne_zero_iff`).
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

/-- **The slots at the two ends of a wrap by one letter at a key, at a closed text**, standing with the labels `lab` at
the position of the key (Lemma 14.51): `c₂` is the image of the station under the matching of the dual letter at the
number `j` of the right end; the number `i` of the left end moved back by the list of the wrapped disc is `j`; and the
two readers of the cup read `j`. -/
def PlusWrap1SlotsOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (x : Letter) (z : t.Tuple) (c₂ : Fin (𝐌).blocks)
    {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd)
    (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x ed)) : Prop :=
  (𝐌).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1) (𝐥𝐨 (dualLetter x))
      (frZ r₀ t k z (vd.length + 1) (𝐥𝐨 (dualLetter x)))] k.2.2.2 = some c₂ ∧
    ((𝐓𝐃).readerAct (Expr.top ed (lab z).2.2.2.2.2.2.2.1)⁻¹
        ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 x] (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐥𝐨 (dualLetter x)]) k.2.2.1)) (𝐥𝐨 x))
        (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 x] (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐥𝐨 (dualLetter x)]) k.2.2.1))
          (𝐥𝐨 x)).symm (frZ r₀ t k z 0 (𝐥𝐨 x)))).val =
      (frZ r₀ t k z (vd.length + 1) (𝐥𝐨 (dualLetter x))).val ∧
    (plusPresNum ws t.hE (hid r₀ t) z (offAt t.E k.2.1 + 13) (𝐥𝐨 x)).val =
      (frZ r₀ t k z (vd.length + 1) (𝐥𝐨 (dualLetter x))).val ∧
    (plusPresNum ws t.hE (hid r₀ t) z (offAt t.E k.2.1 + 16) (𝐥𝐨 (dualLetter x))).val =
      (frZ r₀ t k z (vd.length + 1) (𝐥𝐨 (dualLetter x))).val

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by one letter, at a closed text** (Lemma 14.51 and the identity (14.wrap) of the
proof of Lemma 14.36): at a key of the list of the fold of `Δ` whose disc is `.wrap [] [x] (.ident [x]) da` by one old
letter with an old front, at a tuple of `Inv` naming the labels `ℓ`, when at the data of the key the slots at the two
ends of the letter are related as in `PlusWrap1SlotsOn` and the value of the key `Ki` of the wrapped disc is the
station row of the wrapped disc at the lift moved back by the dual letter, the station `c₂` and the numbers of the
front of the key between the two ends (`hinner`), the value of the key does not vanish exactly when that of `Ki` does
not. -/
theorem plusKeyDiscSumOn_wrap1_ne_zero_iff {r₀ : Record} {ws : WordProgram}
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
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (c₂ : Fin (𝐌).blocks) (Ki : PlusKeyDiscZOn X r₀ t words)
    (hW : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusWrap1E X (routeTyping X) (concExtra X) x ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusWrap1SlotsOn X hid frZ r₀ t k x z c₂ ed lab ∧
        Ki.val ℓ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1)
          ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + wrap1Off X x + o)) ed))
          ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + wrap1Off X x + o)) ed
            (lab z).2.2.2.2.2.2.2.1))
          (frontOfNums vd (fun m => frZ r₀ t k z (m + 1))) (frontOfNums_letters _ _) c₂) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔ Ki.val ℓ ≠ 0 := by
  obtain ⟨vd, ed, pd, lab, W, o, hD, hdisc, hfree, hval⟩ :=
    plusKeyDiscSumOn_wrap1_val X hid frZ dfl (words := words) hws hex hk hold hx hx' hz
  obtain ⟨⟨hc₂, hdiag, h13, h16⟩, hinner⟩ := hW vd ed pd lab W o hD hdisc
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hdisc' := hdisc
  rw [hρ] at hdisc'
  rw [hval, hinner]
  exact plusWrap1Labs_ne_zero_iff_on X (hid r₀ t) x ed lab hdisc' hinv (fun i => (𝐜𝐪 r₀) (i + o)) hfree _ _ _
    (frontOfNums_letters _ _) hofront k.2.2.2 c₂ hc₂ hdiag h13 h16

end SymPlGH.Paper.Section14Record
