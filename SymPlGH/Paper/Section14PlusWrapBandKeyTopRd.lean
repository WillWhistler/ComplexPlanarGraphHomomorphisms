module

public import SymPlGH.Paper.Section14PlusWrapBandKeyTopOn
public import SymPlGH.Paper.Section14PlusWrapCrossConsTop
public import SymPlGH.Paper.Section14PlusC3RootRouteDom
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveCons
public import SymPlGH.Paper.Section14PlusDiscBandExpandAll

/-!
# The top label of the key of a wrap by a band on the route domain (proof of Lemma 14.36, Rule 2)

At a wrap by a band standing in the closed expression of a text, at a tuple whose codes lie in the route domain, the
labels of the expansion of the wrap are lift-consistent (`plusRootLab_consistent_of_routeDom`) and the nested read cups
carry the label `1` (`plusBand_cupsTop_full`), so the regrouping of the tops leaves the top label of the wrapped disc
(`top_bandIn_ids`, `plusBand_wrap_top_rd`). At the keys: `plusKeyDiscSumOn_band_top_rd`, and at the keys of the list of
a disc `plusKeyDiscSumOn_band_top_rd_mem`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TopBand

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}

variable (laws T mat A act) in
/-- **The top label of the expansion of a wrap by a band is that of the wrapped disc** when the cups carry the label
`1`, at lift-consistent labels: the identities of the band and of its dual carry `1`. -/
theorem top_bandIn_ids (hA : TwistLaws R A act) (ρ : H) {m l r w : List (Fin n)} (CUP : Expr S [] m)
    (Y : Expr S [] w) (h' : l ++ r = [] ++ m)
    (μ : Expr.Labels R.Perms readers (bandIn CUP (Expr.tensor (idsE l) (idsE r)) (idsE l) (idsE r) Y h'))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (bandIn CUP (Expr.tensor (idsE l) (idsE r)) (idsE l) (idsE r) Y h') μ)
    (hcup : Expr.top CUP μ.2.1.2.2 = 1) :
    Expr.top (bandIn CUP (Expr.tensor (idsE l) (idsE r)) (idsE l) (idsE r) Y h') μ =
      Expr.top Y (castSourceLabInv h' _ μ.2.2).2.2.2.2.2.1 := by
  have hids : ∀ (ρ' : H) (v : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (idsE (S := S) v)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ' (idsE (S := S) v) ℓ →
        Expr.top (idsE (S := S) v) ℓ = 1 := top_idsE_of_consistent laws T mat A act hA
  obtain ⟨c1, c2, h3⟩ := hc
  change μ.1 = _
  have ht : Expr.top (Expr.tensor (Expr.id []) CUP) μ.2.1 = 1 := by
    obtain ⟨d1, -, e⟩ := c1
    change μ.2.1.1 = 1
    rw [e, hcup, RecordDatum.act_one_right laws hA, mul_one]
    exact d1
  rw [h3, ht, RecordDatum.act_one_right laws hA, mul_one, top_castSource_inv]
  have c2' := consistent_castSource_inv ρ h' _ μ.2.2 c2
  obtain ⟨b1, b2, e3⟩ := c2'
  change (castSourceLabInv h' _ μ.2.2).1 = _
  have hB : Expr.top (Expr.tensor (idsE (S := S) l) (idsE (S := S) r)) (castSourceLabInv h' _ μ.2.2).2.1 = 1 := by
    obtain ⟨f1, f2, e⟩ := b1
    change (castSourceLabInv h' _ μ.2.2).2.1.1 = 1
    rw [e, hids _ _ _ f1, hids _ _ _ f2, RecordDatum.act_one_right laws hA, mul_one]
  rw [e3, hB, RecordDatum.act_one_right laws hA, mul_one]
  obtain ⟨g1, g2, e5⟩ := b2
  change (castSourceLabInv h' _ μ.2.2).2.2.1 = _
  rw [e5, hids _ _ _ g1, one_mul]
  obtain ⟨-, k2, e6⟩ := g2
  change act _ (castSourceLabInv h' _ μ.2.2).2.2.2.2.1 = _
  rw [e6, hids _ _ _ k2, RecordDatum.act_one_right laws hA, mul_one, nodeTwist_self, RecordDatum.one_act laws hA]

end TopBand

end SymPlGH.Paper.StepsDiscs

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
local notation "𝐖𝐜" => flatten (𝐂) r.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊))

/-- **The top label of a wrap by a band is the top label of the wrapped disc on the route domain** (Rule 2): at a wrap
standing in the closed expression, at a tuple whose codes lie in the route domain, the labels of the expansion are
lift-consistent and the nested read cups carry the label `1`. -/
theorem plusBand_wrap_top_rd {r : Record} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))} (z : 𝒵)
    (hz : PlusRouteDomAt ws hE z) {p : List Step} {Xs : Word} {da : 𝔻} (hp : compressedSub c p = some (𝐖𝐜))
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE hid) p W o ρ) :
    Expr.top (𝐰𝐄) (lab z) = Expr.top ed (bandInner (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs ed (lab z)) :=
  top_bandIn_ids (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔)
    (routeMat (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (plusTwist X (routeTyping X) (concExtra X)) (𝐀)
    (plusTwist_lawsAct X (routeTyping X) (concExtra X)) ρ _ ed _ (lab z)
    (ha.liftConsistent (plusRootLab_consistent_of_routeDom hid hz)) (plusBand_cupsTop_full X z hp ha)

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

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
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The discs of the keys. -/
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The read cups of the letters. -/
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
/-- The read cups of the letters with mirrors. -/
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
/-- The offset of the wrapped disc of a band. -/
local notation "𝐨𝐟𝐟" Xs => bandOff (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs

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


set_option maxHeartbeats 8000000 in
/-- **The top label of the key of a wrap by a band is the top label of the key of the wrapped disc, on the route
domain** (Rule 2, Lemma 14.51): as `plusKeyDiscSumOn_band_top`, at a tuple naming the labels `ℓ` whose codes lie in the
route domain, with no condition on the hidden readers of the root: the top label of `kw` is that of the key of the
wrapped disc `da` at the position followed by `wrapSteps`, at any lift and station. -/
theorem plusKeyDiscSumOn_band_top_rd (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (kw : PlusDiscKey X) (Xs : List Letter) (da : 𝐃)
    {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd) {pd pw : List ℕ}
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd))
    (W : List (Fin (𝐔).letters)) (o : ℕ)
    (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
    (hwv : (⟨[], _, plusBandX X (routeTyping X) (concExtra X) Xs ed, pw, W, o, lab⟩ : PlusDiscAtDataOn X r₀ t).Valid
      (hid r₀ t) kw)
    (hp : compressedSub c kw.2.1 =
      some (flatten (concreteCat X) r₀.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊 r₀))))
    (ς : Equiv.Perm 𝐕) (c₂ : Fin (𝐌).blocks) {z : t.Tuple} {ℓ : PlusTextLabOn t}
    (hdom : PlusRouteDomAt ws t.hE z) (hz : plusLab ws t.hE z = some ℓ) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t kw (words := words)).top ℓ =
      (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (da, kw.2.1 ++ wrapSteps, ς, c₂) (words := words)).top ℓ := by
  have hexw : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) kw := ⟨_, hwv⟩
  let di : PlusDiscAtDataOn X r₀ t :=
    ⟨[], vd, ed, pd, ([] ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs) ++ W, (𝐨𝐟𝐟 Xs) + o,
      fun z => bandInner (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐫𝐜) Xs ed (lab z)⟩
  have hdi : di.Valid (hid r₀ t) (da, kw.2.1 ++ wrapSteps, ς, c₂) := by
    refine ⟨he, ?_⟩
    have h := (bandInnerAt (R := 𝐓𝐃) (𝐓𝐋𝐔).σ (𝐫𝐜) Xs ed lab (leftLift (𝐓𝐋𝐔).σ W 1)).trans hwv.2
    rw [h.lift] at h
    exact h
  have hexi : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (da, kw.2.1 ++ wrapSteps, ς, c₂) := ⟨di, hdi⟩
  rw [plusKeyDiscSumOn_top_of X hid frZ dfl cq hexw hz, plusKeyDiscSumOn_top_of X hid frZ dfl cq hexi hz,
    plusDiscAt_valid_unique_on X hexw.choose_spec hwv, plusDiscAt_valid_unique_on X hexi.choose_spec hdi]
  exact plusBand_wrap_top_rd X z hdom hp hwv.2

set_option maxHeartbeats 16000000 in
/-- **The top label at the key of a wrap by a band of the list of a disc, on the route domain** (Rule 2, Lemma 14.51):
at a key of the list of the fold of `Δ`, at a closed text of the flattened term of `Δ`, whose disc is the wrap
`.wrap [] Xs (.ident Xs) da` by a band of listed letters with listed duals, at a tuple naming the labels `ℓ` whose codes
lie in the route domain, the top label of the key is that of the key of `da` at the position followed by `wrapSteps`,
at any lift and station. -/
theorem plusKeyDiscSumOn_band_top_rd_mem {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program) {Δ : 𝐃} {leaf : 𝐃 → Bool} (hv : Δ.Valid (𝐊 r₀))
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {da : 𝐃} {Xs : List Letter}
    (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    (hXs : ∀ a ∈ Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    (ς : Equiv.Perm 𝐕) (c₂ : Fin (𝐌).blocks) {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).top ℓ =
      (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (da, k.2.1 ++ wrapSteps, ς, c₂) (words := words)).top ℓ := by
  subst hws hc
  have hd := hex.choose_spec
  have he := hd.1
  change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) _
    (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) = _ at he
  rw [hk] at he
  obtain ⟨vd, ed, pd, hD, hE⟩ := plusBand_expand_all X (routeTyping X) (concExtra X) (concreteCat X) r₀.program Xs
    hXs da he
  have hs := (Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_plusDiscList hmem)).1
  change (Δ.term (𝐊 r₀)).sub k.2.1 = some (k.1.term (𝐊 r₀)) at hs
  rw [hk] at hs
  have hp := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hs
  generalize hex.choose = d at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  simp only at hE
  cases hE
  exact plusKeyDiscSumOn_band_top_rd X hid frZ dfl cq r₀ t k Xs da ed hD dW dob dlab hd hp ς c₂ hdom hz


end SymPlGH.Paper.Section14Record
