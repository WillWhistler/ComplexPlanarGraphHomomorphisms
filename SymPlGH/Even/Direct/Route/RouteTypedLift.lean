module

public import SymPlGH.Even.Direct.Route.RouteTypedDatum
public import SymPlGH.Even.Direct.Route.RouteRailGates
public import SymPlGH.Even.Direct.Route.RouteNameReads
public import SymPlGH.Even.Direct.Table.TableVariantSquares
public import SymPlGH.Even.Direct.Table.TableCodeGatesOf
public import SymPlGH.Even.Direct.StateTransportTyped

/-!
# The coupons of the route are natural at the datum of the typed names

Section 14 (if `X` has both physical passages with cubes, `beta_(X,M)` is natural for both strands) and Lemma 14.24
(with local codes `P` on entry and `σ_X P` on exit the passage equation of the gate holds; in the transport equation on
`P X M` the two code passages on the `M` side are both `c_(σ_X P, A_s)` and on the `N` side both `c_(P, A_s)`; the
typed letters read the local codes at their lifts).

The names of the route read the table (`routeLabelledName_identified`, from the identification of the labelled names
of the keys, `routeKeyLabelledName_identified`), and its strands read their strands
(`routeLabelledName_railIdentified`).

A letter transport `[x, M] → [N, x]` is natural for a code of a datum when the datum passes its three letters by
numbered blocks and the transport satisfies the square of Section 14 with them (`EvenDatumCore.TransportGateData`,
`EvenDatumCore.codeNatural_transport`). At the datum of the typed names the typed transport has these data at every
code (`EvenTableLetters.typedDatum_transportGateData`): the letter at the lift `λ` reads the local code `λ t`, the
current before it the local code `(s x λ) t` and the current after it `λ t`; a copy satisfies the local square of the
letter transport (`EvenTableLetters.tableVariant_localSquares`), a pointed code the code square of Section 14, whose
passages through the strands are the same at every source. The typed transport of a bank current through an old
letter at the right lift `ρ` reads the letter at `(s x)⁻¹ ρ`, the current before it at `ρ` and the transported current
at `(s x)⁻¹ ρ` (`typedTransport_words`). So the transports of the route are natural at the typed datum at every lift
(`routeTD_codeNatural_transport`), in the form of the transports of the states (`routeTD_natural_stateTp`) and of the
lifted terms (`routeTD_transport_liftNatural`, from `routeTransport_liftNatural`).

The route has no strip and no chart entries outside its island cores: no owner recipe of the seed or of the replay
carries a coupon at a strip label, and no node recipe along the run has a chart label (`routeStripShape`,
`routeStripAt`, `routeChartAt`, with their vacuous entries `route_strip_entries`, `route_chart_entries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker Matrix

/-! ## The transports of a datum -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The gate data of a letter transport at a code of the datum** (Section 14 and Lemma 14.24): numbered
atoms of the code; the blocks `hx`, `hM`, `hN` of the code through the travelling letter `x`, the current `M` before it
and the current `N` after it, by which the datum passes these letters; the entries `β` of the table `G` of the transport
`[x, M] → [N, x]`; and the square of the passages of the code through `x M` and through `N x` with `β`. -/
def TransportGateData (t : C.sorts) (x M N : Letter) (G : List ℕ → List ℕ → K') : Prop :=
  ∃ (p dx dM dN : ℕ) (atom : C.family.X t ≃ Fin p) (hx hM hN β : ℕ → ℕ → ℕ → ℕ → ℂ),
    C.dim (C.lo x) = dx ∧ C.dim (C.lo M) = dM ∧ C.dim (C.lo N) = dN ∧
    (∀ l c (a b : Fin (C.dim (C.lo x))), passageBlock ((C.letterCarrier (C.lo x)).pass t) l c a b =
      hx (atom l) (atom c) a b) ∧
    (∀ l c (a b : Fin (C.dim (C.lo M))), passageBlock ((C.letterCarrier (C.lo M)).pass t) l c a b =
      hM (atom l) (atom c) a b) ∧
    (∀ l c (a b : Fin (C.dim (C.lo N))), passageBlock ((C.letterCarrier (C.lo N)).pass t) l c a b =
      hN (atom l) (atom c) a b) ∧
    (∀ n' b'' b a, n' < dN → b'' < dx → b < dx → a < dM → e (G [n', b''] [b, a]) = β n' b'' b a) ∧
    ∀ i j, i < p → j < p → ∀ n' b'' b a, n' < dN → b'' < dx → b < dx → a < dM →
      ∑ n0 : Fin dN, ∑ b0 : Fin dx, (∑ k : Fin p, hN k i n' n0 * hx j k b'' b0) * β n0 b0 b a =
        ∑ b0 : Fin dx, ∑ a0 : Fin dM, β n' b'' b0 a0 * ∑ k : Fin p, hx k i b0 b * hM j k a0 a

variable {C}

/-- **A transport with gate data intertwines the passages of the code through its two words** (Section 14). -/
theorem wordIntertwines_transport {t : C.sorts} {x M N : Letter} {G : List ℕ → List ℕ → K'}
    (data : C.TransportGateData t x M N G) :
    WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) [C.lo x, C.lo M])
      (wordC (fun a => (C.letterCarrier a).pass t) [C.lo N, C.lo x])
      (fun o i => e (G (idxList C.dim [C.lo N, C.lo x] o) (idxList C.dim [C.lo x, C.lo M] i))) := by
  obtain ⟨p, dx, dM, dN, atom, hx, hM, hN, β, edx, edM, edN, ix, iM, iN, hG, sq⟩ := data
  subst edx edM edN
  intro l' l
  rw [passageBlock_wordC_pair, passageBlock_wordC_pair]
  ext ⟨o0, o1, ⟨⟩⟩ ⟨i0, i1, ⟨⟩⟩
  have hβ : ∀ (a0 : Fin (C.dim (C.lo N))) (a1 : Fin (C.dim (C.lo x))) (b0 : Fin (C.dim (C.lo x)))
      (b1 : Fin (C.dim (C.lo M))), e (G [a0.val, a1.val] [b0.val, b1.val]) = β a0 a1 b0 b1 :=
    fun a0 a1 b0 b1 => hG _ _ _ _ a0.isLt a1.isLt b0.isLt b1.isLt
  have eL : ∀ (a0 : Fin (C.dim (C.lo N))) (a1 : Fin (C.dim (C.lo x))),
      ∑ u, hN (atom u) (atom l) o0 a0 * (hx (atom l') (atom u) o1 a1 * 1) =
        ∑ k : Fin p, hN k (atom l) o0 a0 * hx (atom l') k o1 a1 :=
    fun a0 a1 => Fintype.sum_equiv atom _ _ fun u => by rw [mul_one]
  have eR : ∀ (a0 : Fin (C.dim (C.lo x))) (a1 : Fin (C.dim (C.lo M))),
      ∑ u, hx (atom u) (atom l) a0 i0 * (hM (atom l') (atom u) a1 i1 * 1) =
        ∑ k : Fin p, hx k (atom l) a0 i0 * hM (atom l') k a1 i1 :=
    fun a0 a1 => Fintype.sum_equiv atom _ _ fun u => by rw [mul_one]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Fintype.sum_unique, Matrix.one_apply_eq, iN, ix, iM, idxList, hβ, eL, eR]
  exact sq _ _ (atom l).isLt (atom l').isLt _ _ _ _ o0.isLt o1.isLt i0.isLt i1.isLt

/-- **A transport with gate data at every code is natural for every code** (Section 14 and Lemma 14.24). -/
theorem codeNatural_transport (k : Fin C.coupons) {x M N : Letter} (hw : C.couponWords k = ([x, M], [N, x]))
    (data : ∀ t, C.TransportGateData t x M N (C.couponTable k)) : C.CodeNatural k := by
  intro t
  show WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) ((C.couponWords k).1.map C.lo))
    (wordC (fun a => (C.letterCarrier a).pass t) ((C.couponWords k).2.map C.lo))
    (fun o i => e (C.couponTable k (idxList C.dim ((C.couponWords k).2.map C.lo) o)
      (idxList C.dim ((C.couponWords k).1.map C.lo) i)))
  rw [hw]
  exact wordIntertwines_transport (data t)

end EvenDatumCore

/-! ## The transports at the datum of the typed names -/

section TypedTransport

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  (E : EvenTableLetters D DL DR C)
  {names : List ℕ} {dimOf : ℕ → ℕ} (σ' : ℕ → Equiv.Perm (ClassVariant D DL DR C))
  (s₀ : ℕ → VariantCode D DL DR C)
  (N : ∀ n, n ∈ names → LabelledName (R := ClassVariant D DL DR C)
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → VariantCode D DL DR C) {k : ℕ}
  (Rs : (localFamily (R := ClassVariant D DL DR C)
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := ClassVariant D DL DR C)
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)).slotCount sort s =
      Fintype.card ((localFamily (R := ClassVariant D DL DR C)
        (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := ClassVariant D DL DR C)
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)

local notation "TDg" => typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
  reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact

include fixed finite in
/-- **The passage of a pointed code through a current is the same at every source** (Section 14 and Lemma 14.24): the
passages of a pointed code through the strands are the same at every source. -/
theorem EvenTableLetters.codeAtSource_maximal (b : Bool) (p M' : ℕ) :
    E.codeAtSource (entranceCodeNum (LocalCode.forget (.inr b : VariantCode D DL DR C))) p M' =
      E.codeAtSource (entranceCodeNum (LocalCode.forget (.inr b : VariantCode D DL DR C))) 1 M' := by
  unfold EvenTableLetters.codeAtSource
  simp only [E.codePassage_maximal_sourceFree fixed finite]

include fixed finite in
/-- **The typed transport has its gate data at every code of the typed datum** (Section 14 and Lemma 14.24): when the
letters are typed by the permutations of the table and every name among the old letters reads the
table, the transport of a bank current `m` through an old letter `x`, from `[(x, λ), (m, s x λ)]` to `[(N, λ), (x, λ)]`
with `N` the transported current, has at the global code `t` the gate data of the local codes: the letter and the
current after it read `λ t`, the current before it reads `(s x λ) t`; a copy satisfies the local square of the letter
transport at its label, a pointed code the code square of the transport (Section 14), its passages being the same at
every source. -/
theorem EvenTableLetters.typedDatum_transportGateData (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (hs : ∀ x, s x = tablePerm D DL DR C fixed finite x) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hN : ∀ n (hn : n ∈ names), n ∈ E.oldLetters →
      E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
        (keyVariantReads D DL DR C fixed finite) n (N n hn))
    (x : Letter) (hx : x.1 ∈ names) (hxo : x.1 ∈ E.oldLetters) (hdx : dimOf x.1 = E.dim x.1)
    (m : ℕ) (hm : m ∈ E.bankLetterList) (hmn : m ∈ names) (hdm : dimOf m = E.dim m)
    (hmt : E.letterTr x m ∈ names) (hdt : dimOf (E.letterTr x m) = E.dim (E.letterTr x m))
    (lam : Equiv.Perm (ClassVariant D DL DR C)) (G : List ℕ → List ℕ → K')
    (hG : ∀ n' b'' b a, n' < E.dim (E.letterTr x m) → b'' < E.dim x.1 → b < E.dim x.1 → a < E.dim m →
      e (G [n', b''] [b, a]) = E.K.complexEmbedding (E.letterBeta x m n' b'' b a))
    (t : VariantCode D DL DR C) :
    (TDg).TransportGateData t (typedLetter s x lam) (typedLetter s (m, false) (s x * lam))
      (typedLetter s (E.letterTr x m, false) lam) G := by
  have hdim : ∀ (y : Letter) (hy : y.1 ∈ names) (μ : Equiv.Perm (ClassVariant D DL DR C)),
      (TDg).dim ((TDg).lo (typedLetter s y μ)) = dimOf y.1 := fun y hy μ => by
    rw [EvenDatumCore.dim_lo _ (typedName_mem _ hy _)]
    exact typedDimOf_typedName _ dimOf y.1 _
  have hmo : m ∈ E.oldLetters := by
    obtain ⟨sh, A, rfl⟩ := E.mem_bankLetterList.mp hm
    exact E.bankKey_mem sh A
  have hto : E.letterTr x m ∈ E.oldLetters := by
    obtain ⟨sh, A, hA⟩ := E.mem_bankLetterList.mp (E.letterTr_mem_bankLetterList x hm)
    rw [← hA]
    exact E.bankKey_mem sh A
  have ident := fun (y : Letter) (hy : y.1 ∈ names) (hyo : y.1 ∈ E.oldLetters) (μ : Equiv.Perm _) =>
    E.typedDatum_identified ex opposite fixes probes fixed M edge left right conjK keep finite σ' s₀ N names_pos sort
      Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords
      couponTable table_algebraic Aact s hcons mate hN y hy hyo μ t
  refine ⟨E.Ts.size (LocalCode.forget t), E.dim x.1, E.dim m, E.dim (E.letterTr x m), E.Ts.eZ (LocalCode.forget t),
    fun j i a b => E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite)
      (LocalCode.relabel lam t) x j i a b),
    fun j i a b => E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite)
      (LocalCode.relabel (s x * lam) t) (m, false) j i a b),
    fun j i a b => E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite)
      (LocalCode.relabel lam t) (E.letterTr x m, false) j i a b),
    fun n' b'' b a => E.K.complexEmbedding (E.letterBeta x m n' b'' b a),
    (hdim x hx lam).trans hdx, (hdim (m, false) hmn _).trans hdm, (hdim (E.letterTr x m, false) hmt lam).trans hdt,
    fun l c a b => ident x hx hxo lam l c a b, fun l c a b => ident (m, false) hmn hmo (s x * lam) l c a b,
    fun l c a b => ident (E.letterTr x m, false) hmt hto lam l c a b, hG, ?_⟩
  intro i j hi hj n' b'' b a hn' hb'' hb ha
  rcases t with w | b'
  · rcases (E.tableVariant_localSquares fixed finite) x hxo m hmo with zero | ⟨-, -, law⟩
    · simp [zero]
    · have e' := congrArg E.K.complexEmbedding (law (lam w) ⟨i, hi⟩ ⟨j, hj⟩ n' b'' b a hn' hb'' hb ha)
      simp only [map_sum, map_mul] at e'
      simp only [LocalCode.relabel, EvenTableLetters.localCodePass, hs x, Equiv.Perm.mul_apply]
      exact e'
  · cases b' with
    | false =>
      have hmax : ∀ p M', E.codeAtSource 1 p M' = E.codeAtSource 1 1 M' := E.codeAtSource_maximal fixed finite false
      have step := E.stepNatural_code 1 (fun sh a ha => E.codeGates fixed finite 1 (by norm_num) (by norm_num) sh a ha)
        x hxo m hmo i j hi hj n' b'' b a hn' hb'' hb ha
      simp only [hmax, E.codeAtSource_one, mapBlocks] at step
      simp only [LocalCode.relabel, EvenTableLetters.localCodePass]
      exact step
    | true =>
      have hmax : ∀ p M', E.codeAtSource 0 p M' = E.codeAtSource 0 1 M' := E.codeAtSource_maximal fixed finite true
      have step := E.stepNatural_code 0 (fun sh a ha => E.codeGates fixed finite 0 (by norm_num) (by norm_num) sh a ha)
        x hxo m hmo i j hi hj n' b'' b a hn' hb'' hb ha
      simp only [hmax, E.codeAtSource_one, mapBlocks] at step
      simp only [LocalCode.relabel, EvenTableLetters.localCodePass]
      exact step

/-- **A bank current does not permute the copies** (Lemma 14.24): its letter reads a current key. -/
theorem EvenTableLetters.tablePerm_bankLetter {m : ℕ} (hm : m ∈ E.bankLetterList) :
    tablePerm D DL DR C fixed finite (m, false) = 1 := by
  obtain ⟨sh, A, rfl⟩ := E.mem_bankLetterList.mp hm
  exact EvenTableLetters.tablePerm_bank fixed finite sh _ ⟨A, rfl⟩

end TypedTransport

/-! ## The transports of the route at the datum of the typed names -/

section RouteTransport

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} {x : Letter} {m : ℕ}

/-- **The typed words of the transport of a current through a letter** (Lemma 14.24): at the right lift `ρ`
the current `m`, of permutation one, passes the letter `x` from `[x, m]`, the letter at `(s x)⁻¹ ρ` and the current at
`s x (s x)⁻¹ ρ`, to `[N, x]`, both at `(s x)⁻¹ ρ`, where `N` is the transported current, of permutation one. -/
theorem typedTransport_words (hTC : TypedCouponsOf TD s C) (hx : x.1 ∈ κ.names) (hm : m ∈ κ.names)
    (hN : routeTr κ x m ∈ κ.names) (hsm : s (m, false) = 1) (hsN : s (routeTr κ x m, false) = 1)
    (ρ : Equiv.Perm V) :
    TD.couponWords (hTC.num (.inl (H.transIdx x m, ρ))) =
      ([typedLetter s x ((s x)⁻¹ * ρ), typedLetter s (m, false) (s x * ((s x)⁻¹ * ρ))],
        [typedLetter s (routeTr κ x m, false) ((s x)⁻¹ * ρ), typedLetter s x ((s x)⁻¹ * ρ)]) := by
  have hcx : canonLetter κ.names x = x := Prod.ext (canonName_of_mem hx) rfl
  have hcm : canonLetter κ.names (canonName κ.names m, false) = (m, false) := by
    rw [canonName_of_mem hm]
    exact Prod.ext (canonName_of_mem hm) rfl
  have hcN : canonLetter κ.names (routeTr κ x m, false) = (routeTr κ x m, false) :=
    Prod.ext (canonName_of_mem hN) rfl
  rw [(hTC.num_spec _).1]
  simp only [typedCouponWords, couponWords_transIdx H, List.map_cons, List.map_nil, hcx, hcm, hcN,
    LiftedCodes.walk, hsm, hsN, one_mul, mul_one, typedWord]

/-- **The transport of a current through a letter at a right lift is natural for every code of the typed datum**
(Section 14 and Lemma 14.24), given its gate data at every code. -/
theorem codeNatural_routeTransport (hTC : TypedCouponsOf TD s C) (hx : x.1 ∈ κ.names) (hm : m ∈ κ.names)
    (hN : routeTr κ x m ∈ κ.names) (hsm : s (m, false) = 1) (hsN : s (routeTr κ x m, false) = 1)
    (ρ : Equiv.Perm V)
    (data : ∀ t, TD.TransportGateData t (typedLetter s x ((s x)⁻¹ * ρ))
      (typedLetter s (m, false) (s x * ((s x)⁻¹ * ρ))) (typedLetter s (routeTr κ x m, false) ((s x)⁻¹ * ρ))
      (C.couponTable (H.transIdx x m))) :
    TD.CodeNatural (hTC.num (.inl (H.transIdx x m, ρ))) := by
  refine TD.codeNatural_transport _ (typedTransport_words H hTC hx hm hN hsm hsN ρ) fun t => ?_
  rw [(hTC.num_spec _).2]
  exact data t

/-- **The transport of a current through a letter is natural at the typed datum** (Section 14 and Lemma 14.24: the
transports of the currents are untwisted): at every lift, given the gate data of the typed transports at
every right lift and every code. -/
theorem routeTransport_liftNatural (hTC : TypedCouponsOf TD s C) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hB1 : B 1 = 1) (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (hx : x.1 ∈ κ.names) (hm : m ∈ κ.names)
    (hN : routeTr κ x m ∈ κ.names) (hsm : s (m, false) = 1) (hsN : s (routeTr κ x m, false) = 1)
    (data : ∀ ρ t, TD.TransportGateData t (typedLetter s x ((s x)⁻¹ * ρ))
      (typedLetter s (m, false) (s x * ((s x)⁻¹ * ρ))) (typedLetter s (routeTr κ x m, false) ((s x)⁻¹ * ρ))
      (C.couponTable (H.transIdx x m))) :
    RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (H.transIdx x m)) := by
  have hσ : ∀ y : Letter, y.1 ∈ κ.names → (routeLifted TD f conj s).σ (C.lo y) = s y := fun y hy => by
    change s (untypedLetter (C.lo y)) = s y
    rw [untypedLetter_lo_canon C y, show canonLetter κ.names y = y from Prod.ext (canonName_of_mem hy) rfl]
  have hk : wordPerm (routeLifted TD f conj s).σ
        ((C.datum f conj).signature.input (C.tableCoupon f conj (H.transIdx x m))) =
      wordPerm (routeLifted TD f conj s).σ
        ((C.datum f conj).signature.output (C.tableCoupon f conj (H.transIdx x m))) := by
    rw [H.transIdx_input, H.transIdx_output]
    simp only [wordPerm_cons, wordPerm_nil, hσ x hx, hσ (m, false) hm, hσ (routeTr κ x m, false) hN, hsm, hsN,
      one_mul, mul_one]
  refine (routeLiftNatural_iff_naturalCoupon
    (routeCouponImage hTC mate hf hfT (RingHom.id L.K) (fun _ => rfl)) hB1 _ hk).mpr fun ρ => ?_
  change (TD.datum f conj).NaturalCoupon laws (routeTypedCoupon hTC ρ (C.tableCoupon f conj (H.transIdx x m)))
  rw [routeTypedCoupon_table]
  exact TD.naturalCoupon_tableCoupon hfT laws _ (codeNatural_routeTransport H hTC hx hm hN hsm hsN ρ (data ρ))

end RouteTransport

/-! ## The route at the datum of its typed names -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The labelled name of a key reads the table at the letter of the key**
(Lemmas 14.24 and 14.32): the carrier `W` of a
tag, and a current, a pad or a field current of either bank, each moved to the
letter coordinates by the change of coordinates of its key. -/
theorem routeKeyLabelledName_identified (k : EntranceTableKey D period phasePeriod DL DR) {n : ℕ}
    (hk : tableLetterIndex D DL DR k = n) :
    (routeLetters X).NameIdentified X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep
      X.finite (keyVariantReads D DL DR C X.fixed X.finite) n (routeKeyLabelledName X k) := by
  subst hk
  rcases k with ((tag | x | y) | ⟨_ | _, a, b⟩ | (⟨x, u⟩ | ⟨y, u⟩))
  · exact (routeLetters X).carrierLabelledName_identified X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left
      X.right X.conjK X.keep X.finite tag (anchor_of_column (opposite := X.opposite) X.colR)
      (anchor_of_column (opposite := X.opposite) X.colL) (tableProbeR D DL DR C X.fixed (nativeSourceOne C.large))
      X.colR X.colL ((routeLetters X).dim_index _)
  · exact (routeLetters X).leftBankLabelledName_identified_bank X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge
      X.left X.right X.conjK X.keep X.finite (Equiv.refl _) DL.root
      (localProbeL_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
      (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite X.colL)
      x ((routeLetters X).dim_index _)
  · exact (routeLetters X).rightBankLabelledName_identified_bank X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge
      X.left X.right X.conjK X.keep X.finite (Equiv.refl _) DR.root
      (localProbeR_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
      (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite X.colR)
      y ((routeLetters X).dim_index _)
  · exact (routeLetters X).leftBankLabelledName_identified_pad X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge
      X.left X.right X.conjK X.keep X.finite (Equiv.refl _) DL.root
      (localProbeL_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
      (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite X.colL)
      a b ((routeLetters X).dim_index _)
  · exact (routeLetters X).rightBankLabelledName_identified_pad X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge
      X.left X.right X.conjK X.keep X.finite (Equiv.refl _) DR.root
      (localProbeR_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
      (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite X.colR)
      a b ((routeLetters X).dim_index _)
  · exact (routeLetters X).leftBankLabelledName_identified_field X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge
      X.left X.right X.conjK X.keep X.finite (Equiv.refl _) DL.root
      (localProbeL_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
      (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite X.colL)
      x u ((routeLetters X).dim_index _)
  · exact (routeLetters X).rightBankLabelledName_identified_field X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge
      X.left X.right X.conjK X.keep X.finite (Equiv.refl _) DR.root
      (localProbeR_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
      (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite X.colR)
      y u ((routeLetters X).dim_index _)

variable (R : RouteTyping)

/-- **Every old name of the route reads the table at its letter** (Lemmas 14.24 and 14.32): it is
the labelled name of its key. -/
theorem routeLabelledName_identified (n : ℕ) (hn : n ∈ (routeKeyData X R).names)
    (h : n ∈ (routeLetters X).oldLetters) :
    (routeLetters X).NameIdentified X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep
      X.finite (keyVariantReads D DL DR C X.fixed X.finite) n (routeLabelledName X R n hn) := by
  unfold routeLabelledName
  rw [dite_eq_left (show n ∈ (routeTable X R).oldLetters from h)]
  exact LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => (routeLetters X).NameIdentified X.ex X.opposite X.fixes
    X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite (keyVariantReads D DL DR C X.fixed X.finite) n N)
    (routeKeyLabelledName_identified X _ ((routeLetters X).index_keyOf h))

/-- **A rail of the route reads its strand** (Lemma 14.24): the name of `A_s` passes every local code by the
numbered passage of the code through the strand `s`; the host is read in the chart of `A_L`. -/
theorem routeLabelledName_railIdentified (n : ℕ) (hn : n ∈ (routeKeyData X R).names) (sh : Bool)
    (hs : n = (routeTable X R).L.strand sh ∨ (sh = false ∧ n = (routeTable X R).L.host)) :
    (routeLetters X).RailNameIdentified X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep
      X.finite sh (routeLabelledName X R n hn) := by
  obtain ⟨hL, hR, hH⟩ := (routeTable X R).physicalLetters
  have hnot : n ∉ (routeTable X R).oldLetters := by
    rcases hs with e | ⟨-, e⟩
    · rw [e]
      cases sh
      · exact hL
      · exact hR
    · rw [e]
      exact hH
  unfold routeLabelledName
  rw [dite_eq_right hnot]
  cases sh with
  | true =>
    have e : n = (routeTable X R).L.strandR := by
      rcases hs with e | ⟨h, -⟩
      · exact e
      · cases h
    rw [dite_eq_left e]
    refine LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => (routeLetters X).RailNameIdentified X.ex X.opposite
      X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite true N) ?_
    intro c j l y f
    rw [rightRailLabelledName, LabelledName.ofNameCarriersOne_carrier]
    change passageBlock (((localRailCarrierR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left
      X.right X.conjK X.keep X.finite).conj (physicalChange _) (physicalChange_iso _)
        (physicalChange_coiso _)).pass c) j l y f = _
    rw [conj_physicalChange_block]
    cases c with
    | inl v =>
      rw [localRailCarrierR_pass_variant]
      exact ((routeLetters X).localPassage_variant true v _ _ j l).symm
    | inr b =>
      rw [localRailCarrierR_pass X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
        X.finite (routeLetters X)]
      exact ((routeLetters X).localPassage_maximal true b _ _ j l).symm
  | false =>
    have e : n ≠ (routeTable X R).L.strandR := by
      have hLR : (routeTable X R).L.strandL ≠ (routeTable X R).L.strandR := by
        change (routeLetters X).letterCount ≠ (routeLetters X).letterCount + 1
        omega
      have hHR : (routeTable X R).L.host ≠ (routeTable X R).L.strandR := by
        change (routeLetters X).letterCount + 2 ≠ (routeLetters X).letterCount + 1
        omega
      rcases hs with e | ⟨-, e⟩
      · rw [e]
        exact hLR
      · rw [e]
        exact hHR
    rw [dite_eq_right e]
    refine LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => (routeLetters X).RailNameIdentified X.ex X.opposite
      X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite false N) ?_
    intro c j l y f
    rw [leftRailLabelledName, LabelledName.ofNameCarriersOne_carrier]
    change passageBlock (((localRailCarrierL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left
      X.right X.conjK X.keep X.finite).conj (physicalChange _) (physicalChange_iso _)
        (physicalChange_coiso _)).pass c) j l y f = _
    rw [conj_physicalChange_block]
    cases c with
    | inl v =>
      rw [localRailCarrierL_pass_variant]
      exact ((routeLetters X).localPassage_variant false v _ _ j l).symm
    | inr b =>
      rw [localRailCarrierL_pass_maximal X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
        X.keep X.finite (routeLetters X) b]
      exact ((routeLetters X).localPassage_maximal false b _ _ j l).symm

/-- **The transport of a bank current through an old letter has the entries of the letter transport of the table**
(Section 14). -/
theorem routeTransport_table (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ)
    (hm : m ∈ (routeLetters X).bankLetterList) (n' b'' b a : ℕ) (ha : a < (routeLetters X).dim m) :
    (routeDatumAt X R).couponTable ((routeCouponsAt X R).transIdx x m) [n', b''] [b, a] =
      (routeLetters X).letterBeta x m n' b'' b a := by
  rw [(routeCouponsAt X R).transIdx_table]
  exact routeLeafE X R x hx m hm n' b'' b a ha

/-- **The typed transports of the route have their gate data at every code** (Section 14 and Lemma 14.24):
the transport of a bank current `m` through an old letter `x` at the right lift `ρ`, its table read by the letter
transport of the table. -/
theorem routeTD_transportGateData (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ)
    (hm : m ∈ (routeLetters X).bankLetterList) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (t : VariantCode D DL DR C) :
    (routeTD X R).TransportGateData t
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) x ((tablePerm D DL DR C X.fixed X.finite x)⁻¹ * ρ))
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (m, false)
        (tablePerm D DL DR C X.fixed X.finite x * ((tablePerm D DL DR C X.fixed X.finite x)⁻¹ * ρ)))
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (routeTr (routeKeyData X R) x m, false)
        ((tablePerm D DL DR C X.fixed X.finite x)⁻¹ * ρ))
      ((routeDatumAt X R).couponTable ((routeCouponsAt X R).transIdx x m)) := by
  have hmo := routeBankLetter_old X R hm
  have hto := routeBankLetter_old X R ((routeLetters X).letterTr_mem_bankLetterList x hm)
  have htr : routeTr (routeKeyData X R) x m = (routeLetters X).letterTr x m := by
    have h := (routeTrW X R [x] (fun a ha => by rw [List.mem_singleton.mp ha]; exact hx) m hm).1
    simpa only [trW] using h
  rw [htr]
  exact (routeLetters X).typedDatum_transportGateData X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left
    X.right X.conjK X.keep X.finite (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite) (fun _ => rfl)
    (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite) (routeLabelledName_identified X R) x
    (routeNames_old X R _ hx) hx (routeTable_dim_old X R hx) m hm (routeNames_old X R _ hmo)
    (routeTable_dim_old X R hmo) (routeNames_old X R _ hto) (routeTable_dim_old X R hto)
    ((tablePerm D DL DR C X.fixed X.finite x)⁻¹ * ρ)
    ((routeDatumAt X R).couponTable ((routeCouponsAt X R).transIdx x m))
    (fun n' b'' b a _ _ _ ha =>
      congrArg (routeLetters X).K.complexEmbedding (routeTransport_table X R x hx m hm n' b'' b a ha)) t

/-- **The typed transports of the route are natural for every code of the typed datum** (Section 14
and Lemma 14.24): the
transport of a bank current through an old letter at every right lift. -/
theorem routeTD_codeNatural_transport (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ)
    (hm : m ∈ (routeLetters X).bankLetterList) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (routeTD X R).CodeNatural ((routeTypedCouponsOf X R).num (.inl ((routeCouponsAt X R).transIdx x m, ρ))) :=
  codeNatural_routeTransport (routeCouponsAt X R) (routeTypedCouponsOf X R) (routeNames_old X R _ hx)
    (routeNames_old X R _ (routeBankLetter_old X R hm))
    (routeNames_old X R _ (routeBankLetter_old X R (routeCur_closed X R m hm x)))
    ((routeLetters X).tablePerm_bankLetter X.fixed X.finite hm)
    ((routeLetters X).tablePerm_bankLetter X.fixed X.finite (routeCur_closed X R m hm x)) ρ
    (routeTD_transportGateData X R x hx m hm ρ)

/-- **The letter transports of the states of the route are natural at the typed datum** (Section 14
and Lemma 14.24): the
letter transport at a state is the typed coupon of the transport of its current, a bank current,
at the lift of the state. -/
theorem routeTD_natural_stateTp {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
    (hf : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (laws : ((routeTD X R).datum f conj).Laws) {m₀ : ℕ} (hm₀ : m₀ ∈ (routeLetters X).bankLetterList) (x : Letter)
    (hx : x.1 ∈ (routeLetters X).oldLetters) (M : ℕ) :
    ((routeTD X R).datum f conj).NaturalCoupon laws (stateTp (κ := routeKeyData X R) (routeTD X R)
      (routeCouponsAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) f conj
      (· ∈ (routeLetters X).bankLetterList) m₀ x M) :=
  (routeTD X R).naturalCoupon_tableCoupon hf laws _ (routeTD_codeNatural_transport X R x hx
    (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M) (cur_stateCur hm₀ M) (stateLift (ClassVariant D DL DR C) M))

/-- **The transports of the route are natural at the typed datum** (Section 14 and Lemma 14.24): the
transport of a bank current through an old letter, at every lift. -/
theorem routeTD_transport_liftNatural {f : ℂ → (routeLetters X).K.K}
    {conj : (routeLetters X).K.K →+* (routeLetters X).K.K} {laws : ((routeTD X R).datum f conj).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K}
    (hB1 : B 1 = 1) (hf : ∀ z ∈ (routeDatumAt X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z) (x : Letter)
    (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ) (hm : m ∈ (routeLetters X).bankLetterList) :
    RouteLiftNatural (κ := routeKeyData X R) (routeTD X R) (routeDatumAt X R) f conj
      (tablePerm D DL DR C X.fixed X.finite) laws B
      ((routeDatumAt X R).tableCoupon f conj ((routeCouponsAt X R).transIdx x m)) :=
  routeTransport_liftNatural (routeCouponsAt X R) (routeTypedCouponsOf X R) (tablePerm_dual D DL DR C X.fixed X.finite)
    hB1 hf hfT (routeNames_old X R _ hx) (routeNames_old X R _ (routeBankLetter_old X R hm))
    (routeNames_old X R _ (routeBankLetter_old X R (routeCur_closed X R m hm x)))
    ((routeLetters X).tablePerm_bankLetter X.fixed X.finite hm)
    ((routeLetters X).tablePerm_bankLetter X.fixed X.finite (routeCur_closed X R m hm x))
    (fun ρ => routeTD_transportGateData X R x hx m hm ρ)

/-! ## The strips and the charts of the route -/

/-- **The strip shapes of the route** (for Lemma 14.13): none. The strips are of list `1` and lie on the
edges of the detached trees inside the island completions; outside the island cores the typed seeds of the route exist
at every strip shape and its terminal states carry the old plain vertices alone, so the route reads no strip coupon. -/
def routeStripShape : Bool → Word → Word → Prop := fun _ _ _ => False

/-- **The strip entries of the route** (for Lemma 14.13): none, there being no strip shape. -/
def routeStripAt (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) :
    Bool → (u v : Word) → Option (SymPlGH.Evaluation.Odd.Record.Expr ((routeDatumAt X R).datum f conj).signature
      (u.map (routeDatumAt X R).lo) (v.map (routeDatumAt X R).lo)) :=
  fun _ _ _ => none

/-- Every strip shape has a strip entry representing its map. -/
theorem route_strip_entries (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) :
    ∀ s u v, routeStripShape s u v → ∃ e, routeStripAt X R f conj s u v = some e ∧
      MapRep ((routeDatumAt X R).datum f conj).letterDim ((routeDatumAt X R).datum f conj).signatureMat e
        ((routeTable X R).alphabet.coupon ((routeTable X R).strip s) u v) :=
  fun _ _ _ h => h.elim

/-- **The chart entries of the route** (for Lemma 14.13): none. No node recipe of the route has a chart label: a
chart is read inside the closure of its vacuum alone, whose island label is apart from the charts, and the charts have
no listed type at the route (`routeTypes_chart_nil`). -/
def routeChartAt (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) :
    ℕ → (u v : Word) → Option (SymPlGH.Evaluation.Odd.Record.Expr ((routeDatumAt X R).datum f conj).signature
      (u.map (routeDatumAt X R).lo) (v.map (routeDatumAt X R).lo)) :=
  fun _ _ _ => none

/-- Every chart type has a chart entry representing its map. -/
theorem route_chart_entries (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) :
    ∀ s, ∀ l ∈ (routeTable X R).charts s, ∀ u v,
      (u, v) ∈ routeTypes (routeTable X R) (routeKeyData X R).couponType (routeKeyData X R).extraTypes l →
        ∃ e, routeChartAt X R f conj l u v = some e ∧
          MapRep ((routeDatumAt X R).datum f conj).letterDim ((routeDatumAt X R).datum f conj).signatureMat e
            ((routeTable X R).alphabet.coupon l u v) := by
  intro s l hl u v h
  rw [routeTypes_chart_nil X R hl] at h
  exact absurd h List.not_mem_nil

end Route

end SymPlGH.Record.Direct
