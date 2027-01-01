module

public import SymPlGH.Paper.Section14PlusDiscC1PlusVal
public import SymPlGH.Paper.Section14PlusColourKeyDisc

/-!
# The value of a key of `D⁺` with the colour summands summed, as a value of its disc (proof of Lemma 14.36)

The value at the labels `ℓ` of the text of the disc of a key at the data `plusDropData cq d₀` (the readers at the colour
turns replaced by identities) is the station row of `dropReads Q (toMirrors d₀.e)`, the expansion read with mirrors
with the readers replaced afterwards, at the labels of the dropped data carried along `toMirrors_dropReads`
(`plusDropKey_val`): the value of `plusC1Key_pieces_step` and `plusC1_hval`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Cast

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The value of a disc at a station read on an equal expression, with its labels carried along. -/
theorem stationRow_cast (ρ : H) {u v : List (Fin n)} {E E' : Expr S u v} (h : E = E')
    (μ : Expr.Labels R.Perms readers E) (tw : TSel readers) (hw : tw.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ E μ tw hw c =
      stationRow ML T mat A readers hreaders ρ E' (cast (congrArg (Expr.Labels R.Perms readers) h) μ) tw hw c := by
  subst h
  rfl

end Cast

/-- **The labels of an expression read with mirrors, with the readers replaced, on the expression read with mirrors
and the readers replaced afterwards** (along `toMirrors_dropReads`). -/
def dropMirrorLab {Lp : ExactFieldPresentation} (Rd : RecordDatum Lp) (Q : ℕ → Bool) {u v : List (Fin Rd.letters)}
    (e : Expr Rd.signature u v) (ℓ : Expr.Labels Rd.Perms Rd.readerCount (dropReads Q e)) :
    Expr.Labels Rd.withMirrors.Perms Rd.withMirrors.readerCount (dropReads Q (Rd.toMirrors e)) :=
  cast (congrArg (Expr.Labels Rd.withMirrors.Perms Rd.withMirrors.readerCount) (toMirrors_dropReads Rd Q e))
    (Rd.labelsToMirrors (dropReads Q e) ℓ)

section Plus

open SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {words : List GroupWordNode}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)

variable (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ →
    ∀ a, Fin ((𝐫𝐝) a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key at the dropped data of its disc**, at the labels `ℓ` of the text: the station row
of the expansion read with mirrors with the readers at `Q` replaced afterwards, at the labels of the dropped data at
`ℓ` carried along `toMirrors_dropReads`, at the front numbers named at `ℓ`. -/
theorem plusDropKey_val (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) (d₀ : PlusDiscAtData X r₀ t)
    (cq : ℕ → Bool) (ℓ : PlusTextLab X r₀ t) :
    (plusKeyDiscZOf X frZ dfl r₀ t k (plusDropData cq d₀) (words := words)).val ℓ =
      stationRow (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X (routeTyping X) (concExtra X))
        (𝐫𝐝) (𝐡𝐫) k.2.2.1 (dropReads (fun i => cq (i + d₀.o)) ((𝐔).toMirrors d₀.e))
        (dropMirrorLab (𝐔) (fun i => cq (i + d₀.o)) d₀.e (plusDiscLabK X (plusDropData cq d₀) ℓ))
        (frontOfNums d₀.v (plusFrontK X frZ r₀ t k ℓ)) (frontOfNums_letters _ _) k.2.2.2 := by
  rw [plusKeyDiscZOf_val]
  exact stationRow_cast (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦𝐌)
    (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) k.2.2.1
    (toMirrors_dropReads (𝐔) (fun i => cq (i + d₀.o)) d₀.e) _ _ _ _

end Plus

end SymPlGH.Paper.Section14Record
