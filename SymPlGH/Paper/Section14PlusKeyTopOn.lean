module

public import SymPlGH.Paper.Section14PlusKeyTop
public import SymPlGH.Paper.Section14PlusKeyFactsOn

/-!
# The top labels of the discs of the keys of the fold at a closed text (proof of Lemma 14.36, Rule 1)

As the keys of `Section14PlusKeyTop`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression `c`:

* `plusKeyDiscTopZOn`: the top label of the disc of a key at a tuple;
* `plusKeyDiscOn_top`, `plusKeyDiscOn_topK`: it is the top label of the restriction of the root at the position of the
  key, at a tuple and at the labels of the text;
* `plusKey_rule1_top_on`, `plusKey_rule1_keyTop_on`: the top label of a key of Rule 1 from the top labels of the keys of
  the discs of its body.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false


namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)


variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (fr : PlusDiscKey X → ℕ → ∀ a, Fin ((𝐫𝐝) a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

/-- **The top label of the disc of a key at a tuple**: the top label of the image of its expression in the signature
with mirrors at the labelling by the tuples. -/
abbrev plusKeyDiscTopZOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (z : t.Tuple) : 𝐏 :=
  Expr.top ((𝐔).toMirrors (plusKeyDiscOn X hid fr dfl r₀ t k (words := words)).expr)
    ((𝐔).labelsToMirrors (plusKeyDiscOn X hid fr dfl r₀ t k (words := words)).expr
      ((plusKeyDiscOn X hid fr dfl r₀ t k (words := words)).labZ z))

set_option maxHeartbeats 4000000 in
/-- **The top label of the disc of a key is the top label of the restriction of the root at its position** (Lemma
14.55): the readers at the numbers of the front carry `1` and the composite with them has equal words; so the top label
does not depend on the station of the key. -/
theorem plusKeyDiscOn_top (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) (z : t.Tuple) :
    plusKeyDiscTopZOn X hid fr dfl r₀ t k z (words := words) =
      optTop (subAt t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1) z := by
  unfold plusKeyDiscTopZOn
  rw [plusKeyDiscOn_eq X hid fr dfl hex, DiscAt.subAt_eq hex.choose_spec.2]
  refine (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (frontReadE hex.choose.e) _).trans ?_
  change Expr.top (readsOn hex.choose.v) (readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 hex.choose.v (fr k)) *
    (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ hex.choose.v hex.choose.v k.2.2.1) (Expr.top hex.choose.e (hex.choose.lab z)) = _
  rw [top_readsLabN_plus, nodeTwist_self, plusAct_one, one_mul]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The top label of the disc of a key at the labels of the text** named by a tuple is its top label at the tuple. -/
theorem plusKeyDiscOn_topK (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {z : t.Tuple} {ℓ : PlusTextLabOn t}
    (hz : plusLab ws t.hE z = some ℓ) :
    Expr.top ((𝐔).toMirrors (plusKeyDiscOn X hid fr dfl r₀ t k (words := words)).expr)
        ((𝐔).labelsToMirrors (plusKeyDiscOn X hid fr dfl r₀ t k (words := words)).expr
          ((plusKeyDiscOn X hid fr dfl r₀ t k (words := words)).labK ℓ)) =
      plusKeyDiscTopZOn X hid fr dfl r₀ t k z (words := words) := by
  unfold plusKeyDiscTopZOn
  rw [plusKeyDiscOn_eq X hid fr dfl hex]
  change Expr.top _ ((𝐔).labelsToMirrors _ (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 hex.choose.e
    (plusDiscLabKOn X hex.choose ℓ) (fr k))) = Expr.top _ ((𝐔).labelsToMirrors _ (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1
      hex.choose.e (hex.choose.lab z) (fr k)))
  unfold plusDiscLabKOn
  rw [ofPlusLab_spec ws t.hE hex.choose.lab _ hz]

set_option maxHeartbeats 4000000 in
/-- **The top label at the position of a key of Rule 1** on `Inv` (Lemma 14.55, the top `g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`):
let the disc of the key be `.local p (some l) b` and its lift the right lift of the disc standing at its position.
Then the top label of the restriction of the root at the position is `bodyTopF`, at the lift of the key, of the top
labels at the positions of the discs of the body, times the top label at the position of the local tensor moved by the
twist of the composite. -/
theorem plusKey_rule1_top_on {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record} {t : ClosedTextOn X ws c} (pt : Word)
    (l : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ω : Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (Disc.local pt (some l) b, p, ω))
    (hlift : ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (Disc.local pt (some l) b, p, ω) →
      ω.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : (Disc.local pt (some l) b).Valid (𝐊 r₀))
    (hdd : PartsDen (concreteCat X) r₀.program ((Disc.local pt (some l) b).term (𝐊 r₀)))
    (hh : PlusHiddenNamed ws t.hE words (dfl r₀ t) (hid r₀ t)) (z : t.Tuple)
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z) :
    optTop (subAt t.E (plusRootLab ws t.hE (hid r₀ t)) p) z =
      bodyTopF (𝐊 r₀) (𝐓𝐋𝐔).σ (𝐚𝐜𝐭) (plusX X (routeTyping X) (concExtra X)).letterOf ω.1 b
          ((bodyDiscPaths b).map fun x =>
            optTop (subAt t.E (plusRootLab ws t.hE (hid r₀ t)) (p ++ Step.compR :: x.2)) z) *
        (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ (b.src.map (plusX X (routeTyping X) (concExtra X)).letterOf)
          ((b.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf) ω.1)
          (optTop (subAt t.E (plusRootLab ws t.hE (hid r₀ t)) (p ++ [Step.compL])) z) := by
  subst hws
  obtain ⟨d, hd⟩ := hex
  have hs := DiscAt.subAt_eq hd.2
  have hdec := plusDecorated_discAt hd.2 (plusRootLab_decorated (hid r₀ t) hh)
  rw [← hlift d hd] at hdec
  simp only [subAt_append, hs, Option.bind_some]
  exact plusDecorated_rule1_top (concreteCat X) r₀.program h pt l b hv hdd ω.1 d.e d.ps d.lab hd.1 hdec z hz

set_option maxHeartbeats 4000000 in
/-- **The top label of a key of Rule 1 from the top labels of the keys of the discs of its body** (Lemma 14.55, in
the proof of Lemma 14.36; the top `g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`): on `Inv`, when the key and the keys of the discs of its
body (at any stations) have the data of discs at their positions, the top label of the key is `bodyTopF`, at its lift,
of the top labels of the keys of the discs of its body, times the top label at the position of its local tensor moved
by the twist of the composite. -/
theorem plusKey_rule1_keyTop_on {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record} {t : ClosedTextOn X ws c} (pt : Word)
    (l : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ω : Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (ωs : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) × List Step →
      Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (Disc.local pt (some l) b, p, ω))
    (hexs : ∀ x ∈ bodyDiscPaths b, ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (x.1, p ++ Step.compR :: x.2, ωs x))
    (hlift : ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (Disc.local pt (some l) b, p, ω) →
      ω.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : (Disc.local pt (some l) b).Valid (𝐊 r₀))
    (hdd : PartsDen (concreteCat X) r₀.program ((Disc.local pt (some l) b).term (𝐊 r₀)))
    (hh : PlusHiddenNamed ws t.hE words (dfl r₀ t) (hid r₀ t)) (z : t.Tuple)
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z) :
    plusKeyDiscTopZOn X hid fr dfl r₀ t (Disc.local pt (some l) b, p, ω) z (words := words) =
      bodyTopF (𝐊 r₀) (𝐓𝐋𝐔).σ (𝐚𝐜𝐭) (plusX X (routeTyping X) (concExtra X)).letterOf ω.1 b
          ((bodyDiscPaths b).map fun x =>
            plusKeyDiscTopZOn X hid fr dfl r₀ t (x.1, p ++ Step.compR :: x.2, ωs x) z (words := words)) *
        (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ (b.src.map (plusX X (routeTyping X) (concExtra X)).letterOf)
          ((b.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf) ω.1)
          (optTop (subAt t.E (plusRootLab ws t.hE (hid r₀ t)) (p ++ [Step.compL])) z) := by
  rw [plusKeyDiscOn_top X hid fr dfl r₀ t _ hex z,
    plusKey_rule1_top_on X hid dfl pt l b p ω hex hlift hws h hv hdd hh z hz]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  exact (plusKeyDiscOn_top X hid fr dfl r₀ t _ (hexs x hx) z).symm

end SymPlGH.Paper.Section14Record
