module

public import SymPlGH.Paper.Section14PlusWrapBandCupsTop

/-!
# The slots at the two ends of every letter of a band at a closed text (proof of Lemma 14.36, Rule 2)

At a wrap by a band standing in the closed expression of a closed text, the slots `PlusBandSlots` that Rule 2 along the
band asks for (`plusBand_ne_zero_iff`) hold at the labels of the band read with mirrors, its wrapped disc read down
(`plusBandSlots_at_text`), when the numbers of the left and right letters are the numbers at the coordinates of the
front, the right letters are lines and, at every letter, the two readers of its read cup stand at consecutive turn
coordinates carried by the leaf of the cup of the letter, a chain leads to the first of them, and the labels of the two
readers are the numbers prescribed there. The slots come from `plusBandSlots_of_letters`: the matchings along the way
from the lines (`plusBandChain_of_lines`), the top labels of the nested cups from `plusBand_cupsTop_mirror`, and at each
letter the reader relation and the two reader values from the wires of the cup of the letter (`plusBand_disc_ends`),
the top label of the wrapped disc read with mirrors and down being the top label of the wrapped disc
(`plusBand_inner_top_mirror`). The same with the values of the readers of the read cups given at the labels read
with mirrors: `plusBandSlots_at_text_mirror`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => ws
local notation "𝐜𝐭" => c
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0

open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐡" => plusHiddenName ws hE (plusDiscTurns ws hE) z
local notation "𝐧" => plusPresNum (𝐰) hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 5000000

local notation "𝐰𝐄" => plusBandX X (routeTyping X) (concExtra X) Xs ed
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐝" => fun t => 𝐥𝐨 (dualLetter t)
local notation "𝐂" => concreteCat X
local notation "𝐊" => plusKinds (𝐂) r.program
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐈" => compressedBase c p 0 + 1 + 2*i
local notation "𝐑" => Xs.length + vd.length + (Xs.length - 1 - i)
local notation "𝐖𝐜" => flatten (𝐂) r.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊))
local notation "𝐋" => leftLift (𝐓𝐋𝐔).σ ((Xs.drop i).map (𝐥𝐨))
  (leftLift (𝐓𝐋𝐔).σ (vd ++ bandRightW (𝐝) Xs) ρ)
local notation "𝐠" => Expr.top ed (bandInner (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs ed (lab z))
local notation "𝐚" => plusLo X (routeTyping X) (concExtra X) x
local notation "𝐛" => plusLo X (routeTyping X) (concExtra X) (dualLetter x)
local notation "𝐀𝐱" => (𝐓𝐋𝐔).lo (𝐋) (𝐚)
local notation "𝐅" => FeedsTurn (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c
  (List.ofFn (plusCodes ws hE z)) (fun w j => ∃ n, (𝐰𝐜)[n]? = some j ∧ (w, n) ∈ 𝐓𝐬)

local notation "𝐌" => WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c (List.ofFn (plusCodes ws hE z))
local notation "𝐢" => (𝐧) (fr.getD i 0) (𝐚)
local notation "𝐣" => (𝐧) (fr.getD (𝐑) 0) (𝐛)


/-- **The top label of the wrapped disc at the labels of the band read with mirrors, its disc read down**, is the top
label of the wrapped disc at the labels of the band. -/
theorem plusBand_inner_top_mirror {Xs : Word} {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    (μ : Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)) (Q : ℕ → Bool) :
    Expr.top ((𝐔).toMirrors (dropReads Q ed))
        (bandInner (fa := 𝐥𝐨) (fb := 𝐝) (plusBandRC X (routeTyping X) (concExtra X)) Xs
          ((𝐔).toMirrors (dropReads Q ed))
          (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed Q μ)))) =
      Expr.top ed (bandInner (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs ed μ) := by
  erw [plusBandInner_labelsToMirrors X Xs (dropReads Q ed) (bandDropLab (𝐫𝐜) Xs ed Q μ)]
  refine (Expr.top_labelsMap _ _ _ _ _).trans ?_
  exact (congrArg (Expr.top (dropReads Q ed)) (bandInner_bandDropLab (𝐫𝐜) Xs ed Q μ)).trans (top_dropLab Q ed _)

set_option maxHeartbeats 16000000 in
/-- **The slots at the two ends of every letter of a band at a closed text** (Lemma 14.51 at each letter, in the proof
of Lemma 14.36): at the expansion of a wrap by a band `Xs` round `ed` standing with labels `lab` at the position `p` of
the closed expression, with the right lift `ρ`, the front fed at the coordinates `fr`, the numbers `fL` of the left
letters and `fR` of the right letters (from the outside in) those at the coordinates of the front, the right letters
being lines, when at every letter `x` numbered `i` the two readers of its read cup stand at consecutive turn
coordinates `i₁`, `i₂` carried by the leaf of the cup of the letter in the compressed expression, a chain leads to the
first of them, and the labels of the two readers are the numbers prescribed at `i₁` and `i₂`, the slots
`PlusBandSlots` of the band hold at the labels of the band read with mirrors, its wrapped disc read down at any `Q`,
at any station `c₀`. -/
theorem plusBandSlots_at_text (hone : PlusOneStart X ws c)
    {words : List GroupWordNode} {z : 𝒵} (hz : plusInv (le_refl _) (𝐗) ws hE words z)
    {r : Record} (hws : ws = (𝐂).plusProgram r.program)
    {p : List Step} {Xs : Word} {da : 𝔻}
    (hp : compressedSub c p = some (𝐖𝐜)) (hl : (𝐂).Listed Xs)
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE (plusHiddenName ws hE (plusDiscTurns ws hE))) p W o ρ)
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐅) (𝐖𝐜) (compressedBase c p 0) fr)
    {ρ' : 𝐇} (hk : FrontKinds (𝐓𝐋𝐔) E 1 ρ' (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (𝐝) Xs)) fr)
    (fL fR : ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (hfL : ∀ (i : ℕ) (x : Letter), Xs[i]? = some x → fL i (𝐥𝐨 x) = (𝐧) (fr.getD i 0) (𝐥𝐨 x))
    (hfR : ∀ (i : ℕ) (x : Letter), Xs[i]? = some x →
      fR i (𝐝 x) = (𝐧) (fr.getD (Xs.length + vd.length + (Xs.length - 1 - i)) 0) (𝐝 x))
    (hlines : ∀ x ∈ Xs, ∀ l, (plusML X (routeTyping X) (concExtra X)).isLine ((𝐓𝐋𝐔).lo l (𝐝 x)))
    (hlet : ∀ (i : ℕ) (x : Letter), Xs[i]? = some x → ∃ (m i₁ i₂ : ℕ) (l₁ l₂ : 𝐇),
      (𝐰𝐜)[m]? = some i₁ ∧ (𝐰𝐜)[m+1]? = some i₂ ∧
      ((compressedBase c p 0 + 1 + 2*i, 0), m) ∈ 𝐓𝐬 ∧ ((compressedBase c p 0 + 1 + 2*i, 0), m+1) ∈ 𝐓𝐬 ∧
      (𝐓𝐋𝐔).kindAt 1 E i₁ = .reader ((𝐓𝐋𝐔).lo l₁ (𝐥𝐨 x)) ∧
      (𝐓𝐋𝐔).kindAt 1 E i₂ = .reader ((𝐓𝐋𝐔).lo l₂ (𝐝 x)) ∧
      (plusChainAt X (routeTyping X) (concExtra X) ws c m).isSome ∧
      (bandCupLetterVals (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs (lab z).2.1.2.2 i).getD 10 0 = ((𝐧) i₁ (𝐥𝐨 x)).val ∧
      (bandCupLetterVals (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs (lab z).2.1.2.2 i).getD 13 0 = ((𝐧) i₂ (𝐝 x)).val)
    (Q : ℕ → Bool) (c₀ : Fin (plusML X (routeTyping X) (concExtra X)).blocks) :
    PlusBandSlots X (routeTyping X) (concExtra X) ((𝐔).toMirrors (dropReads Q ed)) Xs ρ fL fR c₀
      (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed Q (lab z)))) := by
  refine plusBandSlots_of_letters X (routeTyping X) (concExtra X) _ Xs ρ fL fR c₀ _
    (plusBandChain_of_lines X (routeTyping X) (concExtra X) Xs ρ fR c₀ hlines)
    (plusBand_cupsTop_mirror X z hp ha Q) ?_ ?_
  · intro i x hx
    obtain ⟨m, i₁, i₂, l₁, l₂, hm, hm', ht, ht', hk₁, hk₂, hstart, -, -⟩ := hlet i x hx
    have H := plusBand_disc_ends X (hE := hE) hone hz hws hp hl hx ha hfr hk hm hm' ht ht' hk₁ hk₂ hstart
    erw [plusBand_inner_top_mirror X ed (lab z) Q, hfL i x hx, hfR i x hx]
    exact H.1
  · intro i x hx
    obtain ⟨m, i₁, i₂, l₁, l₂, hm, hm', ht, ht', hk₁, hk₂, hstart, h10, h13⟩ := hlet i x hx
    have H := plusBand_disc_ends X (hE := hE) hone hz hws hp hl hx ha hfr hk hm hm' ht ht' hk₁ hk₂ hstart
    rw [plusBand_cupLetterVals_mirror X (lab z) Q i, hfR i x hx]
    exact ⟨h10.trans H.2.1, h13.trans H.2.2.1⟩

set_option maxHeartbeats 16000000 in
/-- **The slots at the two ends of every letter of a band at a closed text**, with the values of the readers of the
read cups given at the labels of the band read with mirrors, its wrapped disc read down at `Q` (as
`plusBandSlots_at_text`). -/
theorem plusBandSlots_at_text_mirror (hone : PlusOneStart X ws c)
    {words : List GroupWordNode} {z : 𝒵} (hz : plusInv (le_refl _) (𝐗) ws hE words z)
    {r : Record} (hws : ws = (𝐂).plusProgram r.program)
    {p : List Step} {Xs : Word} {da : 𝔻}
    (hp : compressedSub c p = some (𝐖𝐜)) (hl : (𝐂).Listed Xs)
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE (plusHiddenName ws hE (plusDiscTurns ws hE))) p W o ρ)
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐅) (𝐖𝐜) (compressedBase c p 0) fr)
    {ρ' : 𝐇} (hk : FrontKinds (𝐓𝐋𝐔) E 1 ρ' (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (𝐝) Xs)) fr)
    (fL fR : ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (hfL : ∀ (i : ℕ) (x : Letter), Xs[i]? = some x → fL i (𝐥𝐨 x) = (𝐧) (fr.getD i 0) (𝐥𝐨 x))
    (hfR : ∀ (i : ℕ) (x : Letter), Xs[i]? = some x →
      fR i (𝐝 x) = (𝐧) (fr.getD (Xs.length + vd.length + (Xs.length - 1 - i)) 0) (𝐝 x))
    (hlines : ∀ x ∈ Xs, ∀ l, (plusML X (routeTyping X) (concExtra X)).isLine ((𝐓𝐋𝐔).lo l (𝐝 x)))
    (Q : ℕ → Bool)
    (hlet : ∀ (i : ℕ) (x : Letter), Xs[i]? = some x → ∃ (m i₁ i₂ : ℕ) (l₁ l₂ : 𝐇),
      (𝐰𝐜)[m]? = some i₁ ∧ (𝐰𝐜)[m+1]? = some i₂ ∧
      ((compressedBase c p 0 + 1 + 2*i, 0), m) ∈ 𝐓𝐬 ∧ ((compressedBase c p 0 + 1 + 2*i, 0), m+1) ∈ 𝐓𝐬 ∧
      (𝐓𝐋𝐔).kindAt 1 E i₁ = .reader ((𝐓𝐋𝐔).lo l₁ (𝐥𝐨 x)) ∧
      (𝐓𝐋𝐔).kindAt 1 E i₂ = .reader ((𝐓𝐋𝐔).lo l₂ (𝐝 x)) ∧
      (plusChainAt X (routeTyping X) (concExtra X) ws c m).isSome ∧
      (bandCupLetterVals (plusBandRC X (routeTyping X) (concExtra X)) Xs
          (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed Q (lab z)))).2.1.2.2
          i).getD 10 0 = ((𝐧) i₁ (𝐥𝐨 x)).val ∧
      (bandCupLetterVals (plusBandRC X (routeTyping X) (concExtra X)) Xs
          (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed Q (lab z)))).2.1.2.2
          i).getD 13 0 = ((𝐧) i₂ (𝐝 x)).val)
    (c₀ : Fin (plusML X (routeTyping X) (concExtra X)).blocks) :
    PlusBandSlots X (routeTyping X) (concExtra X) ((𝐔).toMirrors (dropReads Q ed)) Xs ρ fL fR c₀
      (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed Q (lab z)))) :=
  plusBandSlots_at_text X hone hz hws hp hl ha hfr hk fL fR hfL hfR hlines (fun i x hx => by
    obtain ⟨m, i₁, i₂, l₁, l₂, hm, hm', ht, ht', hk₁, hk₂, hs, h10, h13⟩ := hlet i x hx
    rw [plusBand_cupLetterVals_mirror X (lab z) Q i] at h10 h13
    exact ⟨m, i₁, i₂, l₁, l₂, hm, hm', ht, ht', hk₁, hk₂, hs, h10, h13⟩) Q c₀

end SymPlGH.Paper.Section14Record
