module

public import SymPlGH.Paper.Section14PlusDiscC1HidCover
public import SymPlGH.Paper.Section14PlusColourCoords

/-!
# The hidden readers of a key of Rule 1 at every closed text are listed turns (proof of Lemma 14.36)

Every coordinate of an expansion of `D⁺` is a variable, a turn coordinate off the colour turns, fixed by consistency,
or the slot of a reader at a colour turn (`plusColourCoords_cover`), at a closed text of any compressed expression. So at
every closed text, every hidden reader of the local tensor of a key of Rule 1 that the colour summands do not replace
is a listed turn (`c1HidTurns_cover_closed`). This holds in particular at the closed text of the disc of the root of the
family of discs with the seams at the maps of rotated forms (`rotMapDisc'`, `PlusDiscText.IsRoot'`), whose seams are
local tensors in their ports (C1): the reader at the source of the inclusion at a seam is a variable of that text, a
turn off the colour turns (then listed), fixed by consistency (then no reader) or a reader at a colour turn (then
replaced).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The untyped datum. -/
local notation "𝐔" => plusRD X R ex
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 4000000 in
/-- **At every closed text, every hidden reader of the local tensor of a key of Rule 1 that the colour summands do not
replace is a listed turn** (the fact `hcov` of `c1DecodeHyp_plusLab`; Lemmas 14.36, 14.37): for the disc
`comp eΛ₀ eb₀` of the key standing in the closed expression at the offset `o`, with the readers replaced at the colour
turns of the text shifted to its coordinates, the listed turns being those of its local tensor off the colour turns. -/
theorem c1HidTurns_cover_closed (Cat : PlusCatalogue (plusDataAt X R ex)) (wsr : WordProgram)
    (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    {u w v : List (Fin (𝐔).letters)} {eΛ₀ : Expr (𝐔).signature u w} {eb₀ : Expr (𝐔).signature w v}
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r') (Q : ℕ → Bool)
    (hQ : ∀ i, Q i = plusColourCoords X R ex Cat wsr ws c (i + o)) :
    ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i → (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) →
        ∃ m ∈ c1HidTurns (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c)
          (plusColourCoords X R ex Cat wsr ws c) o (Expr.arity eΛ₀),
          (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c).getD m 0 = i + 1 + o :=
  c1HidTurns_cover hid hD (plusColourCoords X R ex Cat wsr ws c) Q hQ
    (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c)
    (routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (plusTwist X R ex) (plusColourCoords_cover X R ex (Cat := Cat) (wsr := wsr) (ws := ws) hE 1)

end SymPlGH.Paper.Section14Record
