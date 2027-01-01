module

public import SymPlGH.Paper.Section14PlusDiscMirrorBank
public import SymPlGH.Paper.Section14CompositeLemmaDiscLeg
public import SymPlGH.Paper.Section14PlusSupportFold
public import SymPlGH.Paper.Section14PlusPrefixKey
public import SymPlGH.Paper.Section14PlusValueRays
public import SymPlGH.Paper.Section14RecordPlusEntryLive

/-!
# The shape code of a disc of Rule 1 by the summaries of the values (Lemma 14.36, with Lemma 14.37)

From a program printing the compressed local tensor in the port of a disc (C1) of the family of the disc of the root and
a program printing the word program of the expansion, the key of the local tensor gives the nodes of its expansion in
prefix order (`preKeyP`); paired with the code of a labelling, the machine of the summaries computes the summary of the
value of the expansion, read with mirrors (`valFoldP`), and a table fixed once gives a member of the family of local
matrices whose line contains the local matrix of that value (`plusShapeCodeP_of_narrow`). The summaries are finitely
many because the values at the unit lie on finitely many rays (`plusUnitLRays`) when every node of the expansion has
words of length at most `N'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct (CExpr compressBits WordProgram wordNodeBits portWordAt)
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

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

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦𝐌" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The number of the label codes. -/
local notation "𝐝𝐋" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)

set_option maxHeartbeats 20000000 in
/-- **Finitely many summaries of the short expressions of the expansion**, read with mirrors. -/
theorem plusValSum_finite (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X 𝐑 𝐞𝐱) (N' : ℕ) :
    (valSumSet₀ N' (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
      (plusRD X 𝐑 𝐞𝐱).embedIdx (plusRD X 𝐑 𝐞𝐱).input_embedIdx (plusRD X 𝐑 𝐞𝐱).output_embedIdx).Finite := by
  have hR := plusUnitLRays X 𝐑 𝐞𝐱 Cp₀ finite hcoupon
  refine valSum₀_finite N' (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐞𝐱).embedIdx
    (plusRD X 𝐑 𝐞𝐱).input_embedIdx (plusRD X 𝐑 𝐞𝐱).output_embedIdx ?_
  intro u v ρ _ _
  refine (hR u v ρ).subset ?_
  rintro _ ⟨W, ⟨e, ℓ, rfl⟩, rfl⟩
  refine ⟨_, ⟨e, ℓ, ?_⟩, rfl⟩
  exact routeUnitL_toMirrors (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X 𝐑 𝐞𝐱) (plusCore X 𝐑 𝐞𝐱) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
    ρ e ℓ

set_option maxHeartbeats 4000000 in
/-- **The good members of the family depend on the summary only**: two expressions with the same summary have the same
local matrix up to a nonzero scalar at every right lift. -/
theorem plusGood_det {nb : ℕ} (brep : Fin nb → (plusML X 𝐑 𝐞𝐱).LMat) {N : ℕ}
    {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v)
    (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e) {u' v' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)}
    (e' : Expr (plusRD X 𝐑 𝐞𝐱).signature u' v') (ℓ' : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e')
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (idx : Fin nb)
    (hs : valSum₀ (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐞𝐱).embedIdx
        (plusRD X 𝐑 𝐞𝐱).input_embedIdx (plusRD X 𝐑 𝐞𝐱).output_embedIdx e ℓ =
      valSum₀ (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐞𝐱).embedIdx
        (plusRD X 𝐑 𝐞𝐱).input_embedIdx (plusRD X 𝐑 𝐞𝐱).output_embedIdx e' ℓ')
    (hg : u.length ≤ N → v.length ≤ N → ∃ c : (routeLetters X).K.K,
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e) ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e ℓ) 1 1) =
          c • brep idx) :
    u'.length ≤ N → v'.length ≤ N → ∃ c : (routeLetters X).K.K,
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u' ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e') ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e' ℓ') 1 1) =
          c • brep idx := by
  intro h1 h2
  have e0 := congrArg Sigma.fst hs
  simp only [valSum₀, valSum, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨-, hray⟩ := valSum_parts hs
  obtain ⟨c, hc⟩ := hg h1 h2
  obtain ⟨c0, hc0⟩ := (projectiveRay_eq_iff _ _ _).mp (hray ρ)
  refine ⟨c0 * c, ?_⟩
  have hv : (𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e') ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e' ℓ') 1 1 =
      (c0 : (routeLetters X).K.K) • (𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e) ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e ℓ) 1 1 := by
    have hc0' : (c0 : (routeLetters X).K.K) • (𝐓𝐋𝐔).unitL (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) ρ
        ((plusRD X 𝐑 𝐞𝐱).toMirrors e) ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e ℓ) =
        (𝐓𝐋𝐔).unitL (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) ρ
        ((plusRD X 𝐑 𝐞𝐱).toMirrors e') ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e' ℓ') := by
      rw [← Units.smul_def]; exact hc0
    rw [(𝐓𝐋𝐔).typedVal_one (plusTwist_laws X 𝐑 𝐞𝐱), (𝐓𝐋𝐔).typedVal_one (plusTwist_laws X 𝐑 𝐞𝐱), ← hc0']
    rfl
  rw [hv, ← smul_smul, ← hc]
  exact ((plusMLs X 𝐑 𝐞𝐱).lmatML _ _).map_smul _ _

set_option maxHeartbeats 8000000 in
/-- **The shape code of a disc of Rule 1 by the summaries of the values** (Lemma 14.36, with Lemma 14.37): at a finite
family `brep` of local matrices whose lines contain the local matrix of the value, read with mirrors, of every
expression of the expansion at input and output words of length at most `N`, one program reads, at an input `x` whose
run ends with a record `r`, a position `t` in the family of the disc of the root of `r`, the index of an offset `ρ` and
the code of a labelling `μ` of the expansion `eΛ` of the local tensor in its port of a disc (C1) at the position `t`,
an index of the family whose member has in its line the local matrix of the value of `eΛ` at `ρ` and `μ`. -/
theorem plusShapeCodeP_of_narrow (S : Section14Concrete X Cp) (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X 𝐑 𝐞𝐱) (N nb : ℕ) (brep : Fin nb → (plusML X 𝐑 𝐞𝐱).LMat)
    (hbank : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)}
      (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v)
      (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) ((plusRD X 𝐑 𝐞𝐱).toMirrors e)),
      u.length ≤ N → v.length ≤ N →
        ∃ (i : Fin nb) (c : (routeLetters X).K.K),
          (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
            (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e) μ 1 1) = c • brep i)
    (lamC : Program (Input D × ℕ) (CExpr (plusRD X 𝐑 𝐞𝐱).signature) (prodBitEncoding (InputBits D) NB) compressBits)
    (wsP : Program (Input D) WordProgram (InputBits D) (listBitEncoding wordNodeBits)) (Ls : List Letter) (B N' : ℕ)
    (hlam : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
        ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step),
          Δ.family[t]? = some (δ, pos) →
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
            δ = .local p (some l) b →
            ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
              CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                  lamC.run (x, t) = flatten 𝐂 r.program l ∧ wsP.run x = 𝐂.plusProgram r.program ∧
                  (∀ q ∈ cPorts (flatten 𝐂 r.program l), (∀ a ∈ portWordAt (𝐂.plusProgram r.program) q, a ∈ Ls) ∧
                    (portWordAt (𝐂.plusProgram r.program) q).length ≤ B) ∧
                  Narrow N' eΛ) :
    ∃ P : Program ((Input D × ℕ) × (ℕ × List (Fin 𝐝𝐋))) ℕ
        (prodBitEncoding (prodBitEncoding (InputBits D) NB) (prodBitEncoding NB (listBitEncoding (finBitEncoding 𝐝𝐋))))
        NB,
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step), Δ.family[t]? = some (δ, pos) →
            ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
              δ = .local p (some l) b →
              ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
                CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                  some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C))
                  (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) eΛ),
                  ∃ h : P.run ((x, t), ((Fintype.equivFin _ ρ : ℕ),
                      Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
                        (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)) eΛ μ)) < nb,
                    ∃ c : (routeLetters X).K.K,
                      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
                        (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors eΛ)
                        ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors eΛ μ) 1 1) = c • brep ⟨_, h⟩ := by
  classical
  have htab : ∀ l u v, l ≠ plusTrLabel X 𝐑 → (plusX X 𝐑 𝐞𝐱).table l u v = none := fun l u v hl => by
    show plusTableT X 𝐑 𝐞𝐱 l u v = none
    simp [plusTableT, hl]
  have hr : ∀ a : Fin (plusRD X 𝐑 𝐞𝐱).letters, (plusRD X 𝐑 𝐞𝐱).readerCount a ≤ 𝐝𝐋 := fun a =>
    (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)
  have hfin := plusValSum_finite X Cp₀ finite hcoupon N'
  by_cases hnb : nb = 0
  · subst hnb
    refine ⟨constant _ NB 0, fun x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw ρ μ => ?_⟩
    obtain ⟨i, -⟩ := hbank ρ eΛ ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors eΛ μ) hu hw
    exact i.elim0
  let Good : ∀ {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v),
      Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e → Equiv.Perm (ClassVariant D DL DR C) → Fin nb → Prop :=
    fun {u v} e μ ρ i => u.length ≤ N → v.length ≤ N → ∃ c : (routeLetters X).K.K,
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e) ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e μ) 1 1) =
          c • brep i
  let P0 := valFoldP N' (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
    (plusRD X 𝐑 𝐞𝐱).embedIdx (plusRD X 𝐑 𝐞𝐱).input_embedIdx (plusRD X 𝐑 𝐞𝐱).output_embedIdx
    (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) hfin Good
  let keyP : Program ((Input D × ℕ) × (ℕ × List (Fin 𝐝𝐋)))
      (List (RTok (plusRD X 𝐑 𝐞𝐱).letters (plusRD X 𝐑 𝐞𝐱).signature.coupons Ls.length B)) _
      (listBitEncoding (rtokBits Ls B (S := (plusRD X 𝐑 𝐞𝐱).signature))) :=
    (localKeyP Ls B (plusTrLabel X 𝐑) (S := (plusRD X 𝐑 𝐞𝐱).signature)).comp
      ((wsP.comp ((projectFirst (InputBits D) NB).comp (projectFirst (prodBitEncoding (InputBits D) NB)
        (prodBitEncoding NB (listBitEncoding (finBitEncoding 𝐝𝐋)))))).fanout
        (lamC.comp (projectFirst (prodBitEncoding (InputBits D) NB) (prodBitEncoding NB (listBitEncoding (finBitEncoding 𝐝𝐋))))))
  let nodesP := (preKeyP Ls B (plusTrLabel X 𝐑) N' (plusX X 𝐑 𝐞𝐱)).comp keyP
  let P := P0.comp ((nodesP.fanout ((projectSecond NB _).comp (projectSecond _ _))).fanout
    ((projectFirst NB _).comp (projectSecond _ _)))
  refine ⟨P, fun x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw ρ μ => ?_⟩
  obtain ⟨hc, hws, hports, hn⟩ := hlam x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw
  have hnodes : ∀ cs : List (Fin 𝐝𝐋), nodesP.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), cs)) = preN N' eΛ := by
    intro cs
    simp only [nodesP, keyP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      localKeyP_run, hc, hws]
    exact preKeyP_localKey Ls B (plusTrLabel X 𝐑) N' (plusX X 𝐑 𝐞𝐱) htab _ _ hexp
      (fun q hq => spellCode_isSome Ls B (hports q hq).1 (hports q hq).2)
  have hrun : ∀ cs : List (Fin 𝐝𝐋), P.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), cs)) =
      P0.run ((preN N' eΛ, cs), (Fintype.equivFin _ ρ : ℕ)) := by
    intro cs
    simp only [P, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
    rw [hnodes]
  have hgood : ∀ {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v)
      (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e) (ρ : Equiv.Perm (ClassVariant D DL DR C)),
      Narrow N' e → ∃ idx, Good e ℓ ρ idx := by
    intro u v e ℓ ρ _
    by_cases hb : u.length ≤ N ∧ v.length ≤ N
    · obtain ⟨i, c, hi⟩ := hbank ρ e ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e ℓ) hb.1 hb.2
      exact ⟨i, fun _ _ => ⟨c, hi⟩⟩
    · exact ⟨⟨0, Nat.pos_of_ne_zero hnb⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  have hdet : ∀ {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v)
      (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e) {u' v' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)}
      (e' : Expr (plusRD X 𝐑 𝐞𝐱).signature u' v') (ℓ' : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e')
      (ρ : Equiv.Perm (ClassVariant D DL DR C)) (idx : Fin nb),
      valSum₀ (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐞𝐱).embedIdx
          (plusRD X 𝐑 𝐞𝐱).input_embedIdx (plusRD X 𝐑 𝐞𝐱).output_embedIdx e ℓ =
        valSum₀ (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐞𝐱).embedIdx
          (plusRD X 𝐑 𝐞𝐱).input_embedIdx (plusRD X 𝐑 𝐞𝐱).output_embedIdx e' ℓ' →
        Good e ℓ ρ idx → Good e' ℓ' ρ idx := by
    intro u v e ℓ u' v' e' ℓ' ρ idx hs hg
    exact plusGood_det X brep e ℓ e' ℓ' ρ idx hs hg
  rw [hrun]
  obtain ⟨h, hg⟩ := valFoldP_spec N' (hfin := hfin) (code := textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (hr := hr)
    (plusTwist_laws X 𝐑 𝐞𝐱) (plusTwistsLetters X 𝐑 𝐞𝐱) hgood hdet eΛ μ ρ hn
  exact ⟨h, hg hu hw⟩

end SymPlGH.Paper.Section14Record
