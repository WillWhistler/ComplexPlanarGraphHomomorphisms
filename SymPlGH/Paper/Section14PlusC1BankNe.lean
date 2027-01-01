module

public import SymPlGH.Paper.Section14PlusDiscFamilyBankProgram

/-!
# The bank index of a dropped local tensor spanned with a nonzero scalar (Lemma 14.36, with Lemma 14.37)

Two expressions with the same summary have local matrices related by a unit, so a member of the family spanning a
nonzero multiple of the value depends on the summary only (`plusGood_det_ne`). When every short value is a nonzero
multiple of a member of the family (the zero matrix being a member), the bank lookup prints a member of which the value
is a nonzero multiple (`plusBankEvalP_ne`), also for a local tensor with selected readers replaced by identities
(`plusShapeCodeDropP_ne`). The value then vanishes exactly when the member printed vanishes.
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
open SymPlGH.Record.Direct.CompileProg (NB BB)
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


set_option maxHeartbeats 4000000 in
/-- **The members of the family spanning a nonzero multiple depend on the summary only**: two expressions with the
same summary have the same local matrix up to a nonzero scalar at every right lift. -/
theorem plusGood_det_ne {nb : ℕ} (brep : Fin nb → (plusML X 𝐑 𝐞𝐱).LMat) {N : ℕ}
    {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v)
    (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e) {u' v' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)}
    (e' : Expr (plusRD X 𝐑 𝐞𝐱).signature u' v') (ℓ' : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e')
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (idx : Fin nb)
    (hs : valSum₀ (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐞𝐱).embedIdx
        (plusRD X 𝐑 𝐞𝐱).input_embedIdx (plusRD X 𝐑 𝐞𝐱).output_embedIdx e ℓ =
      valSum₀ (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐞𝐱).embedIdx
        (plusRD X 𝐑 𝐞𝐱).input_embedIdx (plusRD X 𝐑 𝐞𝐱).output_embedIdx e' ℓ')
    (hg : u.length ≤ N → v.length ≤ N → ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e) ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e ℓ) 1 1) =
          c • brep idx) :
    u'.length ≤ N → v'.length ≤ N → ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u' ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e') ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e' ℓ') 1 1) =
          c • brep idx := by
  intro h1 h2
  have e0 := congrArg Sigma.fst hs
  simp only [valSum₀, valSum, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨-, hray⟩ := valSum_parts hs
  obtain ⟨c, hcne, hc⟩ := hg h1 h2
  obtain ⟨c0, hc0⟩ := (projectiveRay_eq_iff _ _ _).mp (hray ρ)
  refine ⟨c0 * c, mul_ne_zero c0.ne_zero hcne, ?_⟩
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
/-- **A bank index for the value at the boundary words of a narrow expression, spanned with a nonzero scalar**, when
every short value is a nonzero multiple of a member of the family (the zero matrix being a member). -/
theorem plusBankEvalP_ne (Cp₀ : FramedCyclicPresentation D period)
    (finite : Cp₀.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X 𝐑 𝐞𝐱) (N nb : ℕ) (brep : Fin nb → (plusML X 𝐑 𝐞𝐱).LMat)
    (hbank : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)}
      (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v)
      (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) ((plusRD X 𝐑 𝐞𝐱).toMirrors e)),
      u.length ≤ N → v.length ≤ N →
        ∃ (i : Fin nb) (c : (routeLetters X).K.K), c ≠ 0 ∧
          (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
            (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e) μ 1 1) = c • brep i) (N' : ℕ) :
    ∃ V : Program ((List (NTok (plusRD X 𝐑 𝐞𝐱).letters (plusRD X 𝐑 𝐞𝐱).signature.coupons N') ×
          List (Fin 𝐝𝐋)) × ℕ) ℕ
        (prodBitEncoding (prodBitEncoding (listBitEncoding (ntokBits N' (S₀ := (plusRD X 𝐑 𝐞𝐱).signature)))
          (listBitEncoding (finBitEncoding 𝐝𝐋))) NB) NB,
      ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : Expr (plusRD X 𝐑 𝐞𝐱).signature u w),
        Narrow N' eΛ → u.length ≤ N → w.length ≤ N →
        ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C))
          (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) eΛ),
          ∃ h : V.run ((preN N' eΛ, Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
              (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)) eΛ μ),
              (Fintype.equivFin _ ρ : ℕ)) < nb,
            ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
              (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
                (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors eΛ)
                ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors eΛ μ) 1 1) = c • brep ⟨_, h⟩ := by
  classical
  have hr : ∀ a : Fin (plusRD X 𝐑 𝐞𝐱).letters, (plusRD X 𝐑 𝐞𝐱).readerCount a ≤ 𝐝𝐋 := fun a =>
    (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)
  have hfin := plusValSum_finite X Cp₀ finite hcoupon N'
  by_cases hnb : nb = 0
  · subst hnb
    refine ⟨constant _ NB 0, fun {u w} eΛ _ hu hw ρ μ => ?_⟩
    obtain ⟨i, -⟩ := hbank ρ eΛ ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors eΛ μ) hu hw
    exact i.elim0
  let Good : ∀ {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v),
      Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e → Equiv.Perm (ClassVariant D DL DR C) → Fin nb → Prop :=
    fun {u v} e μ ρ i => u.length ≤ N → v.length ≤ N → ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e) ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e μ) 1 1) =
          c • brep i
  let P0 := valFoldP N' (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
    (plusRD X 𝐑 𝐞𝐱).embedIdx (plusRD X 𝐑 𝐞𝐱).input_embedIdx (plusRD X 𝐑 𝐞𝐱).output_embedIdx
    (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) hfin Good
  have hgood : ∀ {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v)
      (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e) (ρ : Equiv.Perm (ClassVariant D DL DR C)),
      Narrow N' e → ∃ idx, Good e ℓ ρ idx := by
    intro u v e ℓ ρ _
    by_cases hb : u.length ≤ N ∧ v.length ≤ N
    · obtain ⟨i, c, hc, hi⟩ := hbank ρ e ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e ℓ) hb.1 hb.2
      exact ⟨i, fun _ _ => ⟨c, hc, hi⟩⟩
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
    exact plusGood_det_ne X brep e ℓ e' ℓ' ρ idx hs hg
  refine ⟨P0, fun {u w} eΛ hn hu hw ρ μ => ?_⟩
  obtain ⟨h, hg⟩ := valFoldP_spec N' (hfin := hfin) (code := textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (hr := hr)
    (plusTwist_laws X 𝐑 𝐞𝐱) (plusTwistsLetters X 𝐑 𝐞𝐱) hgood hdet eΛ μ ρ hn
  exact ⟨h, hg hu hw⟩

set_option maxHeartbeats 8000000 in
/-- **The bank index for a local tensor with the readers selected by a local mask replaced by identities, spanned with
a nonzero scalar** (Lemma 14.36, with Lemma 14.37), when every short value is a nonzero multiple of a member of the
family: the local matrix of the value is a nonzero multiple of the member printed, so it vanishes exactly when the
member does. -/
theorem plusShapeCodeDropP_ne {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X 𝐑 𝐞𝐱) (N nb : ℕ) (brep : Fin nb → (plusML X 𝐑 𝐞𝐱).LMat)
    (hbank : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)}
      (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v)
      (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) ((plusRD X 𝐑 𝐞𝐱).toMirrors e)),
      u.length ≤ N → v.length ≤ N →
        ∃ (i : Fin nb) (c : (routeLetters X).K.K), c ≠ 0 ∧
          (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
            (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e) μ 1 1) = c • brep i) :
    ∃ P : Program ((Input D × ℕ) × (ℕ × List Bool × List (Fin 𝐝𝐋))) ℕ
        (prodBitEncoding (prodBitEncoding (InputBits D) NB)
          (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding (finBitEncoding 𝐝𝐋))))) NB,
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step), Δ.family[t]? = some (δ, pos) →
            ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
              δ = .local p (some l) b →
              ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
                CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                  some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (qs : List Bool) (Q : ℕ → Bool),
                  (∀ j < Expr.arity eΛ, qs.getD j false = Q j) →
                  ∀ μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) (dropReads Q eΛ),
                    ∃ h : P.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs,
                        Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
                          (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a))
                          (dropReads Q eΛ) μ)) < nb,
                      ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
                        (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
                          (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors (dropReads Q eΛ))
                          ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors (dropReads Q eΛ) μ) 1 1) = c • brep ⟨_, h⟩ := by
  classical
  obtain ⟨lamC, hlamC⟩ := discLamC_exists X H.concrete H.mapCosts
    (detTreeP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)
      (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm) N
  let N' := plusBndN X N
  let B := plusBndM X N
  let Ls := catLs 𝐂
  obtain ⟨V, hV⟩ := plusBankEvalP_ne X Cp₀ finite hcoupon N nb brep hbank N'
  let keyP := (localKeyP Ls B (plusTrLabel X 𝐑) (S := (plusRD X 𝐑 𝐞𝐱).signature)).comp
    (((plusDiscWsP X H.concrete).comp (projectFirst (InputBits D) NB)).fanout lamC)
  let nodesP := (preKeyP Ls B (plusTrLabel X 𝐑) N' (plusX X 𝐑 𝐞𝐱)).comp keyP
  let addrB := prodBitEncoding (InputBits D) NB
  let maskB := listBitEncoding BB
  let labB := listBitEncoding (finBitEncoding 𝐝𝐋)
  let argsB := prodBitEncoding NB (prodBitEncoding maskB labB)
  let args := projectSecond addrB argsB
  let codes := (projectSecond NB (prodBitEncoding maskB labB)).comp args
  let mask := (projectFirst maskB labB).comp codes
  let labs := (projectSecond maskB labB).comp codes
  let off := (projectFirst NB (prodBitEncoding maskB labB)).comp args
  let nodes := (dropPreP N' (plusRD X 𝐑 𝐞𝐱).signature).comp
    ((nodesP.comp (projectFirst addrB argsB)).fanout mask)
  let P := V.comp ((nodes.fanout labs).fanout off)
  refine ⟨P, ?_⟩
  intro x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw ρ qs Q hQ μ
  obtain ⟨hports, hn⟩ := plusEntry_narrow X H.concrete N x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw
  have hc := hlamC x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw
  have hws := plusDiscWsP_run X H.concrete hout
  have htab : ∀ l u v, l ≠ plusTrLabel X 𝐑 → (plusX X 𝐑 𝐞𝐱).table l u v = none := fun l u v hl => by
    show plusTableT X 𝐑 𝐞𝐱 l u v = none
    simp [plusTableT, hl]
  have hnodes : nodesP.run (x, t) = preN N' eΛ := by
    simp only [nodesP, keyP, Program.comp_run, Program.fanout_run, projectFirst_run, localKeyP_run, hc, hws]
    exact preKeyP_localKey Ls B (plusTrLabel X 𝐑) N' (plusX X 𝐑 𝐞𝐱) htab _ _ hexp hports
  have hrun (cs : List (Fin 𝐝𝐋)) : P.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs, cs)) =
      V.run ((preN N' (dropReads Q eΛ), cs), (Fintype.equivFin _ ρ : ℕ)) := by
    simp only [P, nodes, labs, off, codes, mask, args, Program.comp_run, Program.fanout_run,
      projectFirst_run, projectSecond_run, hnodes, dropPreP_run, dropReads_eq_of_arity eΛ _ Q hQ]
  rw [hrun]
  exact hV (dropReads Q eΛ) (narrow_dropReads N' eΛ Q hn) hu hw ρ μ

end SymPlGH.Paper.Section14Record
