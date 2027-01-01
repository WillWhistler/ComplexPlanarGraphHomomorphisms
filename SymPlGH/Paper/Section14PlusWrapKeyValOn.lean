module

public import SymPlGH.Paper.Section14PlusWrapKeyVal
public import SymPlGH.Paper.Section14PlusWrapColourFreeOn
public import SymPlGH.Paper.Section14PlusKeyInnerValsOn

/-!
# The value of the key of a wrap by one letter, at a closed text (proof of Lemma 14.36, Rule 2)

As `plusKeyDiscSum_wrap1_val` of `Section14PlusWrapKeyVal`, at a closed text `t : ClosedTextOn X ws c` over the program
of the record: with the colour summands summed, the value of the key of a wrap by one old letter at the labels a tuple
names is the station row of `plusWrap1EM x ed'` at the labels `plusWrap1Labs` and at the front numbers of the key split
at the two ends of the letter (`plusKeyDiscSumOn_wrap1_val`).

* `plusKeyDiscSumOn_wrap1_val`: **the value of the key of a wrap by one letter as a station row of the wrap**.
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
/-- **The value of the key of a wrap by one letter as a station row of the wrap, at a closed text** (Lemma 14.51, in
Rule 2 of the proof of Lemma 14.36): as `plusKeyDiscSum_wrap1_val`, at a closed text over the program of the record,
the colour turns being those of its compressed expression. -/
theorem plusKeyDiscSumOn_wrap1_val {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {x : Letter}
    (hk : k.1 = .wrap [] [x] (.ident [x]) da) (hold : x.1 ∈ (concreteCat X).oldNames)
    (hx : x ∈ (concreteCat X).letters) (hx' : dualLetter x ∈ (concreteCat X).letters)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) :
    ∃ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) ∧
        DiscAt (𝐓𝐋𝐔).σ (plusWrap1E X (routeTyping X) (concExtra X) x ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) ∧
        (∀ i ∈ readSlots (Expr.tensor (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x)),
          (𝐜𝐪 r₀) (i + 1 + o) = false) ∧
        (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
            (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ =
          stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
            (plusWrap1EM X (routeTyping X) (concExtra X) x (dropReads (fun i => (𝐜𝐪 r₀) (i + wrap1Off X x + o)) ed))
            ((𝐔).labelsToMirrors _ (plusWrap1Labs X x ed (fun i => (𝐜𝐪 r₀) (i + wrap1Off X x + o)) (lab z)))
            ([⟨𝐥𝐨 x, frZ r₀ t k z 0 (𝐥𝐨 x)⟩] ++ (frontOfNums vd (fun m => frZ r₀ t k z (m + 1)) ++
              [⟨𝐥𝐨 (dualLetter x), frZ r₀ t k z (vd.length + 1) (𝐥𝐨 (dualLetter x))⟩]))
            (wrapFront_letters (𝐫𝐝) _ _ _ _ _ (frontOfNums_letters _ _)) k.2.2.2 := by
  obtain ⟨vd, ed, pd, hD, hE, hfree, -⟩ :=
    plusKey_wrap1_colourFree_on X hws (hid r₀ t) hk hold hx hx' hex.choose hex.choose_spec
  rw [plusKeyDiscSumOn_val_of X hid frZ dfl _ hex hz]
  have hsp := hex.choose_spec
  generalize hex.choose = d at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  simp only at hE hfree
  cases hE
  obtain ⟨he, hl⟩ := dropLab_plusWrap1E_heq X x ed (fun i => (𝐜𝐪 r₀) (i + dob)) hfree (dlab z)
  refine ⟨vd, ed, pd, dlab, dW, dob, hD, hsp.2, hfree, ?_⟩
  refine (plus_stationRow_heq X he _ _ hl _ _ _ _).trans ?_
  exact stationRow_front_congr X _ _ (frontOfNums_wrap _ _ vd _) _ _ _

end SymPlGH.Paper.Section14Record
