module

public import SymPlGH.Even.Direct.KeyNameIdentified
public import SymPlGH.Even.Direct.Route.RouteRailNatural
public import SymPlGH.Even.Direct.Table.TableVariantCubes
public import SymPlGH.Even.Direct.Table.TableCodeGatesOf

@[expose] public section

attribute [local simp] Function.swap

/-!
# The gate data of the passages of the rails at the typed datum

See Lemma 14.24 (the gate square `(p_S^X ⊗ 1)(1 ⊗ h_P^X)(c_(P,S) ⊗ 1) =
(1 ⊗ c_(σ_X P,S))(h_P^X ⊗ 1)(1 ⊗ p_S^X)` of every old letter `X` and physical strand `S`, with `c_(v,A) = v`,
`c_(v,B) = g⁻¹`), Lemma 13.25 (the typed letters read the local codes at their lifts), Lemma 14.34 (natural gates)
and Section 14.

Every local code passes every old letter by a gate square of the table between its passages through a strand, read at
the code and at the code permuted by the letter (`EvenTableLetters.localPassage_gate`): the copies by the cubes of the
packets (`variantGates_of_cubes`), the pointed codes by the gate squares of the codes, whose passages through a strand
are the same at every source. A rail named with the identity unitary passes every local code by its numbered passage
through the strand (`EvenTableLetters.RailNameIdentified`, `leftRailLabelledName_identified`,
`rightRailLabelledName_identified`). At the typed datum the passage of the dual rail through a line letter at a lift
then has its gate data at every global code (`EvenTableLetters.typedDatum_swapGateData`): the line letter reads the
table at the local code of its lift, the rail at the output reads the strand at that local code, the rail at the input
at the local code permuted by the letter, and the gate square of the table joins them. For the rail coupons of the
route, whose tables are the passages of the dual rail through the old letters (`rotRailEntry`), this is the gate data
at every right lift (`EvenTableLetters.routeRail_swapGateData`), the premise `data` of `routeRail_liftNatural` and
`routeRail_selMapS`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

/-! ## The gate squares of the local codes -/

section Table

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The numbered passages of the local codes through a strand are unitary with self-adjoint blocks**
(Lemma 14.24). -/
theorem localPassage_unitary (s : Bool) (c : VariantCode D DL DR C) :
    UnitaryPassage q (E.Ts.size (LocalCode.forget c)) (E.localPassage s c) := by
  cases c with
  | inl v => exact E.variantPassage_unitary s v
  | inr b =>
    cases b
    · exact E.codePassage_unitary 1 s 1
    · exact E.codePassage_unitary 0 s 1

include fixed finite in
/-- **Every local code passes every old letter by a gate square of the table** (Lemma 14.24):
from its passage through the strand to the passage of the code permuted by the letter; a copy by the cube of the
packet of the key, a pointed code by the gate square of its code, its passages through the strand being the same at
every source (Lemma 14.24). -/
theorem localPassage_gate (s : Bool) (x : Letter) (hx : x.1 ∈ E.oldLetters) (c : VariantCode D DL DR C) :
    LetterGate E.dim q (E.Ts.size (LocalCode.forget c)) (mapBlocks E.K.complexEmbedding (E.pass s))
      (mapBlocks E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite) c)) x
      (E.localPassage s c) (E.localPassage s (LocalCode.relabel (tablePerm D DL DR C fixed finite x) c)) := by
  cases c with
  | inl v =>
    exact E.variantGates_of_cubes fixed finite (keyVariantReads_shared D DL DR C fixed finite)
      (fun s k v => variantPacketCube_all fixed finite s k v) s x hx v
  | inr b =>
    cases b
    · have g := E.codeGates fixed finite 1 (by norm_num) (by norm_num) s x hx
      have h : ∀ t, E.codePassage 1 s t = E.localPassage s (.inr false) :=
        fun t => E.codePassage_maximal_sourceFree fixed finite s false t
      simp only [h] at g
      exact g
    · have g := E.codeGates fixed finite 0 (by norm_num) (by norm_num) s x hx
      have h : ∀ t, E.codePassage 0 s t = E.localPassage s (.inr true) :=
        fun t => E.codePassage_maximal_sourceFree fixed finite s true t
      simp only [h] at g
      exact g

/-- **The blocks of a rail read in the table** (Lemma 14.24): in the forward orientation the numbered passage of the
local code through the strand, in the dual orientation its mate. -/
def railTab (s : Bool) (c : VariantCode D DL DR C) (y : Letter) (j l a b : ℕ) : ℂ :=
  if y.2 then E.localPassage s c b l j a else E.localPassage s c a j l b

end EvenTableLetters

end Table

/-! ## The rails read the strands -/

section Rails

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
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

variable {D DL DR C} (E : EvenTableLetters D DL DR C)

namespace EvenTableLetters

/-- **A rail as a name reads its strand** (Lemma 14.24): the forward orientation of the name passes every local code
by the numbered passage of the code through the strand `s`. -/
def RailNameIdentified (s : Bool) {m : ℕ} {σ : Equiv.Perm (ClassVariant D DL DR C)} {s₀ : VariantCode D DL DR C}
    (N : LabelledName (R := ClassVariant D DL DR C)
      (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) m σ s₀) : Prop :=
  ∀ (c : VariantCode D DL DR C)
    (j l : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).X c) (y f : Fin m),
    passageBlock ((N.carrier false).pass c) j l y f =
      E.localPassage s c y (E.Ts.eZ (LocalCode.forget c) j) (E.Ts.eZ (LocalCode.forget c) l) f

/-- **Both orientations of a rail of permutation one read the strand** (Theorem 14.1): the dual orientation by the mates
of the forward one. -/
theorem railNameIdentified_both (s : Bool) {m : ℕ} {σ : Equiv.Perm (ClassVariant D DL DR C)}
    {s₀ : VariantCode D DL DR C}
    (N : LabelledName (R := ClassVariant D DL DR C)
      (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) m σ s₀)
    (hσ : ∀ w, σ w = w)
    (hN : E.RailNameIdentified ex opposite fixes probes M edge left right conjK keep finite s N) (n : ℕ)
    (o : Bool) (c : VariantCode D DL DR C)
    (j l : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).X c) (a b : Fin m) :
    passageBlock ((N.carrier o).pass c) j l a b =
      E.railTab s c (n, o) (E.Ts.eZ (LocalCode.forget c) j) (E.Ts.eZ (LocalCode.forget c) l) a b := by
  cases o
  · exact hN c j l a b
  · cases c with
    | inl w =>
      have hm := congrFun (congrFun (N.mate_inl w j l) a) b
      rw [hσ w] at hm
      rw [hm, Matrix.transpose_apply]
      exact hN (.inl w) l j b a
    | inr b' =>
      have hm := congrFun (congrFun (N.mate_inr b' j l) a) b
      rw [hm, Matrix.transpose_apply]
      exact hN (.inr b') l j b a

end EvenTableLetters

section RailNames

variable
  (flipsL : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).PointFlips
    (.inr false) DL.root)
  (flipsR : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).PointFlips
    (.inr true) DR.root)

end RailNames

end Rails

/-! ## The gate data of the passages of the rails at the typed datum -/

section TypedSwap

open SymPlGH.Evaluation.Odd.Record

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

/-- **The passage of the dual rail through a line letter at a lift has its gate data at every code of the typed
datum** (Section 13 and Lemma 14.24): when the letters are typed by the permutations of the table,
every name among the old letters reads the table, and the rail `r` of the strand `s` reads its strand with
permutation one, the swap of the dual rail with the typed letter `z` at the lift `λ`, from `[(z, λ), (rᵛ, s z λ)]` to
`[(rᵛ, λ), (z, λ)]`, has at the global code `t` the gate data of the local code `λ t`: the letter reads the table at
`λ t`, the rail at the output reads the strand at `λ t`, the rail at the input at `(s z λ) t`, and the gate square of
the table at `z` joins them; the table `G` of the swap reads the strand blocks of `z`. -/
theorem EvenTableLetters.typedDatum_swapGateData (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (hs : ∀ x, s x = tablePerm D DL DR C fixed finite x) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hN : ∀ n (hn : n ∈ names), n ∈ E.oldLetters →
      E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
        (keyVariantReads D DL DR C fixed finite) n (N n hn))
    (sh : Bool) (r : ℕ) (hr : r ∈ names) (hσr : ∀ w, σ' r w = w)
    (hR : E.RailNameIdentified ex opposite fixes probes M edge left right conjK keep finite sh (N r hr))
    (hq : dimOf r = q) (z : Letter) (hz : z.1 ∈ names) (hzo : z.1 ∈ E.oldLetters) (hdz : dimOf z.1 = E.dim z.1)
    (lam : Equiv.Perm (ClassVariant D DL DR C)) (G : List ℕ → List ℕ → K')
    (hG : ∀ m a' a i, e (G [m, a'] [a, i]) = E.K.complexEmbedding (E.pass sh z i m a' a))
    (t : VariantCode D DL DR C) :
    (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).SwapGateData t
        (typedLetter s z lam) (typedLetter s (r, true) (s z * lam)) (typedLetter s (r, true) lam) G := by
  have hdim : ∀ (x : Letter) (hx : x.1 ∈ names) (μ : Equiv.Perm (ClassVariant D DL DR C)),
      (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s x μ)) =
        dimOf x.1 := fun x hx μ => by
    rw [EvenDatumCore.dim_lo _ (typedName_mem _ hx _)]
    exact typedDimOf_typedName _ dimOf x.1 _
  have railBlock := fun (μ : Equiv.Perm (ClassVariant D DL DR C)) (c : VariantCode D DL DR C) =>
    typedDatum_letterCarrier_block σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact s hcons mate
      (· = r) (E.railTab sh) (fun c j => E.Ts.eZ c j)
      (fun n hn hnr => by
        subst hnr
        exact E.railNameIdentified_both ex opposite fixes probes M edge left right conjK keep finite sh (N n hn) hσr
          hR n)
      (r, true) hr rfl μ c
  refine ⟨E.Ts.size (LocalCode.forget t), q, E.Ts.eZ (LocalCode.forget t), E.dim, z,
    mapBlocks E.K.complexEmbedding (E.pass sh),
    mapBlocks E.K.complexEmbedding (E.localCodePass (keyVariantReads D DL DR C fixed finite) (LocalCode.relabel lam t)),
    E.localPassage sh (LocalCode.relabel lam t), E.localPassage sh (LocalCode.relabel (s z * lam) t),
    hdz.symm.trans (hdim z hz lam).symm, (hdim (r, true) hr _).trans hq, (hdim (r, true) hr _).trans hq, ?_, ?_, ?_,
    fun l c i j => E.typedDatum_identified ex opposite fixes probes fixed M edge left right conjK keep finite σ' s₀ N
      names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic
      coupons couponWords couponTable table_algebraic Aact s hcons mate hN z hz hzo lam t l c i j,
    fun t' l f y => railBlock lam t t' l f y, fun l' t' f y => railBlock (s z * lam) t l' t' f y,
    fun m a' a i => hG m a' a i⟩
  · have g := E.localPassage_gate fixed finite sh z hzo (LocalCode.relabel lam t)
    rw [LocalCode.forget_relabel, ← LocalCode.relabel_mul, ← hs z] at g
    exact g
  · have u := E.localPassage_unitary sh (LocalCode.relabel lam t)
    rw [LocalCode.forget_relabel] at u
    exact u
  · have u := E.localPassage_unitary sh (LocalCode.relabel (s z * lam) t)
    rw [LocalCode.forget_relabel] at u
    exact u

end TypedSwap

/-! ## The gate data of the rail coupons of the route -/

section RouteSwap

open SymPlGH.Evaluation.Odd.Record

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
  (names_pos : 0 < names.length) {m : ℕ}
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
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → E.K.K)
  (table_algebraic : ∀ x, IsAlgebraic ℚ (E.K.complexEmbedding x)) (Aact : RangeActuals Rs)

/-- **The rail coupons of the route have their gate data at the typed datum** (Section 13 and Lemma 14.24): for a rail
coupon of the untyped datum whose table is the passage of the dual rail through an old letter `z` of the names
(`rotRailEntry`), the typed swap of the rail through `z` at the right lift `ρ` has its gate data at
every global code. This is the premise `data` of `routeRail_liftNatural` and `routeRail_selMapS` at `z`. -/
theorem EvenTableLetters.routeRail_swapGateData (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (hs : ∀ x, s x = tablePerm D DL DR C fixed finite x) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hN : ∀ n (hn : n ∈ names), n ∈ E.oldLetters →
      E.NameIdentified ex opposite fixes probes M edge left right conjK keep finite
        (keyVariantReads D DL DR C fixed finite) n (N n hn))
    (sh : Bool) (r : ℕ) (hr : r ∈ names) (hσr : ∀ w, σ' r w = w)
    (hR : E.RailNameIdentified ex opposite fixes probes M edge left right conjK keep finite sh (N r hr))
    (hq : dimOf r = q) (Cu : EvenDatumCore E.K.K E.K.complexEmbedding names dimOf) (rotIdx : Letter → Fin Cu.coupons)
    (Tr : ReplayTable E.K.K) (hT : ∀ b, Tr.pass b = E.pass b) (z : Letter) (hz : z.1 ∈ names)
    (hzo : z.1 ∈ E.oldLetters) (hdz : dimOf z.1 = E.dim z.1)
    (rotTable : ∀ o i, Cu.couponTable (rotIdx z) o i = rotRailEntry Tr sh z o i)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (t : VariantCode D DL DR C) :
    (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).SwapGateData t
        (typedLetter s (canonLetter names z) (railLineLift s names z ρ)) (typedLetter s (r, true) ρ)
        (typedLetter s (r, true) (railLineLift s names z ρ)) (Cu.couponTable (rotIdx z)) := by
  have hc : canonLetter names z = z := by simp [canonLetter, canonName, hz]
  have hl : railLineLift s names z ρ = (s z)⁻¹ * ρ := by simp [railLineLift, hc]
  have hG : ∀ m a' a i, E.K.complexEmbedding (Cu.couponTable (rotIdx z) [m, a'] [a, i]) =
      E.K.complexEmbedding (E.pass sh z i m a' a) := fun m a' a i => by
    rw [rotTable]
    change E.K.complexEmbedding (Tr.pass sh (dualLetter z) m i a a') = _
    rw [hT]
    exact congrArg E.K.complexEmbedding (E.mate sh z hzo m i a a')
  have h := E.typedDatum_swapGateData ex opposite fixes probes fixed M edge left right conjK keep finite σ' s₀ N
    names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic coupons
    couponWords couponTable table_algebraic Aact s hs hcons mate hN sh r hr hσr hR hq z hz hzo hdz ((s z)⁻¹ * ρ)
    (Cu.couponTable (rotIdx z)) hG t
  rw [mul_inv_cancel_left] at h
  rw [hc, hl]
  exact h

end RouteSwap

end SymPlGH.Record.Direct
