module

public import SymPlGH.Paper.Section14PlusDiscWrapIdentityV
public import SymPlGH.Paper.Section14PlusDiscBandExpand

/-!
# The value identity of a wrap of `D⁺` by a band (Rule 2 along a band, proof of Lemma 14.36)

At a wrap (C2) of `D⁺` by a band `Xs` with the empty port and no crossing, Rule 2 is applied once for each letter, from
the outside in (Lemma 14.51). The value of the wrap key is the composite of the maps `Ω` of the letters at the value of
the key of the wrapped disc, with the scalar `1` (`plusBand_identity`). The map `Ω` of a letter is read off two labels
of the expansion, the labels of the gate of the letter and the top label of the regrouped inner disc
(`bandStageData`, `bandMapsOf`).

* `labEq`, `stationRow_labEq`, `consistent_labEq`: labels carried along an equality of expressions;
* `plusBandLab`, `plusBandInner`: the labels of the expansion read with the read cups with mirrors, and the labels of
  the wrapped disc read off them;
* `plusBand_identity`: **the value identity of a wrap by a band** (Lemma 14.51), in the form `PlusWrapIdentityV` with
  the scalar `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record

section LabEq

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- The labels of an expression carried along an equality of expressions. -/
def labEq {u v : List (Fin n)} {D D' : Expr S u v} (h : D = D') (μ : Expr.Labels R.Perms readers D) :
    Expr.Labels R.Perms readers D' :=
  h ▸ μ

theorem stationRow_labEq (ρ : H) {u v : List (Fin n)} {D D' : Expr S u v} (h : D = D')
    (μ : Expr.Labels R.Perms readers D) (tw : TSel readers) (hw : tw.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ D μ tw hw c =
      stationRow ML T mat A readers hreaders ρ D' (labEq h μ) tw hw c := by
  subst h
  rfl

theorem consistent_labEq (ρ : H) {u v : List (Fin n)} {D D' : Expr S u v} (h : D = D')
    (μ : Expr.Labels R.Perms readers D)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ D μ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ D' (labEq h μ) := by
  subst h
  exact hc

end LabEq

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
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
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)

/-- **The labels of the expansion of a wrap by a band with the read cups with mirrors**, carried from labels of the
expansion read with mirrors. -/
abbrev plusBandLab (Xs : List Letter) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed))) :
    Expr.Labels 𝐏 (𝐫𝐝) (bandX (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐑𝐂) Xs ((𝐔).toMirrors ed)) :=
  labEq (toMirrors_plusBandX X (routeTyping X) (concExtra X) Xs ed) μ

/-- **The labels of the wrapped disc** read off labels of the expansion of a wrap by a band read with mirrors: the
part at the position of the disc, read through the source of the identities of the band. -/
abbrev plusBandInner (Xs : List Letter) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed))) :
    Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors ed) :=
  bandInner (𝐑𝐂) Xs ((𝐔).toMirrors ed) (plusBandLab Xs ed μ)

variable {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode}

set_option maxHeartbeats 1600000 in
/-- **The value identity of a wrap by a band with the empty port** (Lemma 14.51 applied once for each letter from the
outside in), in the form `PlusWrapIdentityV` with the scalar `1`: let the value of the wrap key `Kw` at `ℓ` be the value
of the expansion `plusBandX Xs ed` read with mirrors at the labels `μ ℓ` (consistent), its right lift, its station and
the numbers `tL`, `tX`, `tRr` of its front (the left and right numbers of the band from the outside in), and the value of
the inner key `Ki` the value of `ed` at the labels `plusBandInner Xs ed (μ ℓ)`, the right lift past the right letters,
the station reached through their matchings and the numbers `tX`. The datum of `ℓ` is the list, over the letters from
the outside in, of the labels of the gate of the letter and the top label of the regrouped inner disc
(`bandStageData`); the map of the datum is the composite of the maps `Ω` of the letters at these data (`bandMapsOf`). -/
theorem plusBand_identity (Kw Ki : PlusKeyDisc X r₀ t words) (Xs : List Letter) (hne : Xs ≠ [])
    {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    (μ : PlusTextLab X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed)))
    (tL tX tRr : TSel (𝐫𝐝)) (htL : tL.letters = bandLeftW (𝐥𝐨) Xs)
    (htR : tRr.letters = Xs.map fun x => 𝐥𝐨 (dualLetter x)) (htX : tX.letters = vd)
    (hw : (bandFront tL tX tRr).letters =
      bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs))
    (hval : ∀ ℓ, Kw.val ℓ = stationRow (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
      (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) Kw.lift
      ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed)) (μ ℓ) (bandFront tL tX tRr) hw Kw.station)
    (hinner : ∀ ℓ, Ki.val ℓ = stationRow (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
      (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) tRr Kw.lift) ((𝐔).toMirrors ed)
      (plusBandInner Xs ed (μ ℓ)) tX htX (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr Kw.lift Kw.station))
    (hc : ∀ ℓ, (plusTDatum X (routeTyping X) (concExtra X)).LiftConsistentNode
      (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X (routeTyping X) (concExtra X))) (𝐦) (plusTwist X (routeTyping X) (concExtra X))
      (plusAct X (routeTyping X) (concExtra X)) (𝐫𝐝) Kw.lift
      ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed)) (μ ℓ))
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bandFront tL tX tRr)
      (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs)) Kw.lift),
      (𝐌).isLine y.1)
    (hch : BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr Kw.lift Kw.station) :
    PlusWrapIdentityV Kw Ki (fun _ => True)
      (fun ℓ => bandStageData (laws := plusTD_laws X (routeTyping X) (concExtra X)) (mat := 𝐦)
        (A := plusTwist X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (plusAct X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐑𝐂)
        ((𝐔).toMirrors ed) Xs Kw.lift tRr (plusBandLab Xs ed (μ ℓ)))
      (fun dl => bandComp (bandMapsOf (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
        (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (w := vd) Xs Kw.lift tL tRr Kw.station dl)) := by
  intro ℓ
  refine ⟨fun _ => ⟨1, one_ne_zero, ?_⟩, fun h => absurd trivial h⟩
  rw [hval, hinner, one_smul]
  refine (stationRow_labEq Kw.lift (toMirrors_plusBandX X (routeTyping X) (concExtra X) Xs ed) (μ ℓ) _ hw
    Kw.station).trans ((bandX_stationRow (𝐑𝐂) (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X)) _ tX htX Xs Kw.lift tL tRr hne htL htR Kw.station _
    (consistent_labEq Kw.lift _ _ (hc ℓ)) hl hch hw).trans ?_)
  exact congrArg (fun Ωs => bandComp Ωs _) (bandMapsOf_stageData _ _ Xs Kw.lift tL tRr Kw.station _).symm

end SymPlGH.Paper.Section14Record
