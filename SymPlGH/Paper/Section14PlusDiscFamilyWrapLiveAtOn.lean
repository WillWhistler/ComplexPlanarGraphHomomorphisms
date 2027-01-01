module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveAt
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveLinesOn

/-!
# The wrap by one letter at a labelled disc of the family, at a closed text

As `Section14PlusDiscFamilyWrapLiveAt`, at a closed text `t : ClosedTextOn X ws c` (over the program of the record for
the key facts), the domain being the points of `Inv` of the text: `plusKey_discAt_lift_front_on`,
`plusWrap1Labs_consistent_on`, `plusWrap1Labs_ne_zero_iff_on`.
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
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)

local notation "𝐖" => plusWrap1E X (routeTyping X) (concExtra X)
local notation "𝐖𝐌" => plusWrap1EM X (routeTyping X) (concExtra X)
local notation "𝐂𝐨𝐧𝐬" => (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰))
  (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝)

private theorem wrap_cons_heq_on {u v : List (Fin (𝐔).letters)} {e e' : Expr (𝐔).signature u v} (h : e = e')
    (l : Expr.Labels 𝐏 (𝐫𝐝) e) (l' : Expr.Labels 𝐏 (𝐫𝐝) e') (hl : HEq l l') (ρ : Equiv.Perm 𝐕)
    (hc : (𝐂𝐨𝐧𝐬) ρ ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e l)) :
    (𝐂𝐨𝐧𝐬) ρ ((𝐔).toMirrors e') ((𝐔).labelsToMirrors e' l') := by
  subst h
  cases hl
  exact hc

/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

set_option maxHeartbeats 4000000 in
/-- A labelled disc at the key position has the key lift and the numbered front, independently of the
witness of the expansion chosen for the key. -/
theorem plusKey_discAt_lift_front_on {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {Δ : 𝐃} {leaf : 𝐃 → Bool} {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    {u v : List (Fin (𝐔).letters)} {e : Expr (𝐔).signature u v}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) e} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : Equiv.Perm 𝐕}
    (hD : DiscAt (𝐓𝐋𝐔).σ e lab 1 t.E (plusRootLab ws t.hE hid) k.2.1 W o ρ) :
    ρ = k.2.2.1 ∧ ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  obtain ⟨hsub, hv'⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_plusDiscList hmem)
  obtain ⟨d, hdv⟩ := plusDiscAtDataOn_exists X r₀ t k hid (Δ.term (𝐊 r₀)) hR hsub hws
  have hρ := plusKey_lift_eq_on X hws hid h hR hd (Disc.term_typed (𝐊 r₀) Δ hv).1 hsub
    (plusKey_reached_offset X _ hmem).2 d hdv
  obtain ⟨he, _, _, hr⟩ := hD.unique hdv.2
  have hvd : v = d.v := congrArg (fun y => y.2.1) he
  refine ⟨hr.trans hρ.symm, ?_⟩
  rw [hvd]
  exact plusKey_oldFront_on X hws hid h (partsDen_at_sub hd hsub) hv' hold d hdv

variable {r₀ : Record} {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    {t : ClosedTextOn X ws c} {words : List GroupWordNode}
  (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd)
  (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐖 x ed))
  {p : List Step} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : Equiv.Perm 𝐕}
  (hD : DiscAt (𝐓𝐋𝐔).σ (𝐖 x ed) lab 1 t.E (plusRootLab ws t.hE hid) p W o ρ)
  {z : t.Tuple} (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
  (Q : ℕ → Bool)
  (hQ : ∀ i ∈ readSlots (Expr.tensor (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x)),
    Q (i + 1) = false)

local notation "𝐐𝐢" => fun i => Q (i + wrap1Off X x)
local notation "𝐞𝐢" => dropReads (𝐐𝐢) ed
local notation "𝐥𝐢" => (lab z).2.2.2.2.2.2.2.1
local notation "𝐥𝐰𝐫" => (𝐔).labelsToMirrors _ (plusWrap1Labs X x ed (𝐐𝐢) (lab z))

include hD hz hQ

set_option maxHeartbeats 3000000 in
/-- The labels of the gate and the inner disc with colour readers replaced are consistent at the lift. -/
theorem plusWrap1Labs_consistent_on : (𝐂𝐨𝐧𝐬) ρ (𝐖𝐌 x (𝐞𝐢)) (𝐥𝐰𝐫) := by
  obtain ⟨he, hl⟩ := dropLab_plusWrap1E_heq X x ed Q hQ (lab z)
  exact wrap_cons_heq_on X he _ _ hl ρ
    (plusDiscAt_drop_consistent (hE := t.hE) hid (words := words) (z := z) hz hD Q)

set_option maxHeartbeats 6000000 in
/-- The one-letter wrap on an old front preserves nonvanishing on the domain when the gate numbers match. -/
theorem plusWrap1Labs_ne_zero_iff_on
    (i : Fin ((𝐫𝐝) (𝐥𝐨 x))) (j : Fin ((𝐫𝐝) (𝐥𝐨 (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd)
    (hfront : ∀ a ∈ [𝐥𝐨 x] ++ (vd ++ [𝐥𝐨 (dualLetter x)]),
      (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (c c₂ : Fin (𝐌).blocks)
    (hc₂ : (𝐌).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] ρ) (𝐥𝐨 (dualLetter x)) j] c = some c₂)
    (hdiag : ((𝐓𝐃).readerAct (Expr.top ed (𝐥𝐢))⁻¹ ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 x]
      (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐥𝐨 (dualLetter x)]) ρ)) (𝐥𝐨 x))
      (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 x]
        (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐥𝐨 (dualLetter x)]) ρ)) (𝐥𝐨 x)).symm i)).val = j.val)
    (h13 : (plusPresNum ws t.hE hid z (offAt t.E p + 13) (𝐥𝐨 x)).val = j.val)
    (h16 : (plusPresNum ws t.hE hid z (offAt t.E p + 16) (𝐥𝐨 (dualLetter x))).val = j.val) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ (𝐖𝐌 x (𝐞𝐢)) (𝐥𝐰𝐫)
        ([⟨𝐥𝐨 x, i⟩] ++ (tX ++ [⟨𝐥𝐨 (dualLetter x), j⟩])) (wrapFront_letters (𝐫𝐝) _ _ i j tX htX) c ≠ 0 ↔
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] ρ)
        ((𝐔).toMirrors (𝐞𝐢)) ((𝐔).labelsToMirrors _ (dropLab (𝐐𝐢) ed (𝐥𝐢))) tX htX c₂ ≠ 0 := by
  have hc := plusWrap1Labs_consistent_on X hid x ed lab hD hz Q hQ
  obtain ⟨hx, hx', hl⟩ := plusWrap1_lines X (routeTyping X) (concExtra X) x ρ i j tX htX hfront
  obtain ⟨h₁, h₂⟩ := plusWrap1_vals_of_gate (hE := t.hE) hid x ed hD z (𝐞𝐢) (𝐥𝐰𝐫) rfl
  refine plusWrap1_ne_zero_iff_of_slots X (routeTyping X) (concExtra X) x (𝐞𝐢) ρ (𝐥𝐰𝐫) hc i j tX htX
    hx hx' hl c c₂ hc₂ ?_ (h₁.trans h13) (h₂.trans h16)
  have htop : Expr.top ((𝐔).toMirrors (𝐞𝐢)) (𝐥𝐰𝐫).2.2.2.2.2.2.2.1 = Expr.top ed (𝐥𝐢) :=
    (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
      (𝐞𝐢) (dropLab (𝐐𝐢) ed (𝐥𝐢))).trans (top_dropLab _ _ _)
  erw [htop]
  exact hdiag

end SymPlGH.Paper.Section14Record
