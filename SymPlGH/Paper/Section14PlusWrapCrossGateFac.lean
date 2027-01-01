module

public import SymPlGH.Paper.Section14PlusKeyGateFull
public import SymPlGH.Paper.Section14PlusKeyGateReadFull

/-!
# Lemma 14.36 at the table of `D⁺`: the value of a crossing wrap by a string, letter by letter

In the proof of Lemma 14.51 a string wrapping a disc with a port crossed by the string is taken letter by letter from
the outside in (Rule 2 once for each letter), the map `Ω` of each letter including its cup and its crossings with the
colour wires of the port (Lemma 14.s.crossing): the colour-major crossings of the whole string equal the letter-major
product of the crossings of its letters, by interchange of maps on disjoint wires, the nesting of the read cups and caps
of the string, the crossings of a colour with an appended word, and the snake of the colour. So at a crossing wrap by a
string `x :: xs` the value of the wrap at a station is, with the scalar `1`, the composite of the maps of the letters read
off the data of the letters (`plusCrossLetterMapTR`, the moves of the state `plusWrapLetterNextR`) at the value of the
wrapped disc at its station, for every code of the top label of the wrapped disc (`plusCrossGateFac_hfac`).

* `plusCrossGateFac_hfac`: **the value of a crossing wrap by a string is the composite of the maps of its letters at
  the value of the wrapped disc**.
-/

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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐒" => (𝐔).withMirrors.signature

local notation "𝐂" => plusKeyGD X
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐟𝐛" => fun x => 𝐥𝐨 (dualLetter x)
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)

variable {nP : ℕ} (tops : Fin nP → 𝐏) (shp : PlusCrossShp) (k : Fin nP)
local notation "𝐩" => plusCrossPort X shp
local notation "𝐮" => fun x => wordPerm_eq_of_untwisted (plusRC X (routeTyping X) (concExtra X) x)
  (untwisted_plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐛" => cups 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx 𝐫𝐜 𝐮

local notation "𝐏₀" => ids 𝐂 𝐩
local notation "𝐛₁" x:arg j:arg => readAt 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐫𝐜 x) (𝐮 x) j
local notation "𝐘" => PlusWrapRawR X
local notation "𝐍" => plusWrapLetterNextR X
local notation "𝐎𝐦" => fun a st => plusCrossLetterMapTR X tops shp a st k

local notation "𝐥" xs:arg => bandLeftW 𝐥𝐨 xs
local notation "𝐫" xs:arg => bandRightW 𝐟𝐛 xs

set_option maxHeartbeats 6000000 in
/-- **The value of a crossing wrap by a string is the composite of the maps of its letters at the value of the wrapped
disc** (Lemma 14.51 along the string, Rule 2 of Lemma 14.36): at a crossing wrap by the string `xs` of old letters with
the crossings of the shape `shp`, at consistent labels `μ` with the lists `1` on the gate, the port read as its
identity, the cups read at the numbers `ns` of the right ends, the crossings evaluating to `plusCrossChiW` at these
numbers, the numbers `tR` of the right ends the numbers `ns`, the numbers of the left ends those of the right ends moved
by the top label of the wrapped disc, the letters of the front lines and the stations chained, for every code `g` of
the top label of the wrapped disc the value `vw` of the wrap at the station `c` is `1 •` the composite of the maps
`plusCrossLetterMapTR` of the data of its letters along the moves `plusWrapLetterNextR` from the right lift `ρ` and `c`
at the value `vi` of the wrapped disc at its station. -/
theorem plusCrossGateFac_hfac (xs : List Letter) (ns : ℕ → ℕ)
    {wP wP' Cw up vd : List (Fin (𝐔).letters)} (ρ : 𝐇)
    {eP : Expr (𝐒) wP wP'} {cupE : Expr (𝐒) [] Cw}
    {chiE : Expr (𝐒) (wP' ++ 𝐥 xs) (𝐥 xs ++ up)}
    {ed : Expr (𝐒) up vd} {h₁ : (wP' ++ 𝐥 xs) ++ 𝐫 xs = wP' ++ Cw}
    (μ : Expr.Labels 𝐏 𝐫𝐝 (wrapYE eP cupE (idsE (𝐥 xs)) (idsE (𝐫 xs)) chiE ed h₁))
    (hμ : GateValue.Good 𝐂 ρ (wrapYE eP cupE (idsE (𝐥 xs)) (idsE (𝐫 xs)) chiE ed h₁) μ)
    (hg : WrapGateOne μ)
    (hp : wordPerm (𝐓𝐋𝐔).σ wP = wordPerm (𝐓𝐋𝐔).σ wP') (hc : wordPerm (𝐓𝐋𝐔).σ [] = wordPerm (𝐓𝐋𝐔).σ Cw)
    (hx : wordPerm (𝐓𝐋𝐔).σ (wP' ++ 𝐥 xs) = wordPerm (𝐓𝐋𝐔).σ (𝐥 xs ++ up))
    (hP : eval 𝐂 eP μ.2.1.2.1 hg.1.2.1 hp = 𝐏₀)
    (hC : eval 𝐂 cupE μ.2.1.2.2 hg.1.2.2 hc = 𝐛 xs ns ∧ CupSlots 𝐂 𝐫𝐜 xs ns)
    (hχ : plusCrossChiW X shp xs ns =
      some (eval 𝐂 chiE (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 hg.2.2.1 hx))
    (hold : ∀ x ∈ xs, x.1 ∈ (concreteCat X).oldNames)
    (tL tR t : TSel 𝐫𝐝) (hL : tL.letters = 𝐥 xs) (hR : tR.letters = xs.map 𝐟𝐛) (ht : t.letters = vd)
    (hn : PlusGateNums X tR ns)
    (hd : GateSlotDiag 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (Expr.top ed (wrapYInner μ)) vd tL tR ρ)
    (c : Fin (𝐌).blocks)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord 𝐫𝐝 𝐡𝐫 (bandFront tL t tR)
        (leftLift (𝐓𝐋𝐔).σ (𝐥 xs ++ (vd ++ 𝐫 xs)) ρ), (𝐌).isLine y.1)
    (hch : BandChain 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 tR ρ c)
    (hw : (bandFront tL t tR).letters = 𝐥 xs ++ (vd ++ 𝐫 xs))
    (vw vi : (𝐌).PRow)
    (hvw : vw = stationRow 𝐌𝐋 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝐡𝐫 ρ _ μ (bandFront tL t tR) hw c)
    (hvi : vi = stationRow 𝐌𝐋 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝐡𝐫 (bandInLift 𝐓𝐋𝐔 𝐫𝐝 tR ρ)
          ed (wrapYInner μ) t ht (bandInStation 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 tR ρ c)) :
    ∀ g : Fin nP, tops g = Expr.top ed (wrapYInner μ) →
      ∃ a : 𝐊𝐤, a ≠ 0 ∧ vw = a • linComp (threadMaps 𝐍 (fun b o => plusCrossLetterMapTR X tops shp b o g)
        (plusCrossLabels X vd xs tR) (ρ, c)) vi := by
  intro g hk
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul, hvw, hvi]
  exact plusCrossGate_row X tops shp g (plusCrossPasses_all X) xs ns ρ μ hμ hg hp hc hx hP hC hχ hold tL tR t hL hR ht hn hk hd c hl
    hch hw

end SymPlGH.Paper.Section14Record
