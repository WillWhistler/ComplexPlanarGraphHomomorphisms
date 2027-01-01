module

public import SymPlGH.Paper.Section14RecordPlusEntryFactsSwap
public import SymPlGH.Even.Direct.Route.RouteRailGates
public import SymPlGH.Even.Direct.Route.RouteTypedClosure

/-!
# The gate data of the passages of the forward rails at the typed datum

The forward orientation of a rail of permutation one reads its strand by the transposed passage (`railTab`). At the
typed datum the swap of the forward rail with a typed line letter `z` at the lift `λ`, from `[(z, λ), (r, s z λ)]` to
`[(r, λ), (z, λ)]`, has at the global code `t` the forward gate data (`EvenDatumCore.SwapGateDataF`): the letter reads
the table at `λ t` (its blocks are those at `(s z λ) t`, the blocks of an old letter being unchanged by its own
permutation), the rail at the output reads the strand at `λ t`, the rail at the input at `(s z λ) t`, and the gate
square of the dual letter at `(s z λ) t` joins them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

/-! ## The code blocks of an old letter -/

section CodeBlocks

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
  (E : EvenTableLetters D DL DR C)

namespace EvenTableLetters

/-- **The code blocks of an old letter are unchanged by its own permutation of the code.** -/
theorem localCodePass_relabel_self (x : Letter) (hx : x.1 ∈ E.oldLetters) (c : VariantCode D DL DR C) :
    E.localCodePass (keyVariantReads D DL DR C fixed finite)
        (LocalCode.relabel (tablePerm D DL DR C fixed finite x) c) x =
      E.localCodePass (keyVariantReads D DL DR C fixed finite) c x := by
  cases c with
  | inl v => exact E.variantPass_tablePerm fixed finite (keyVariantReads_shared D DL DR C fixed finite) x hx v
  | inr b => rfl

/-- **The code blocks of the dual of an old letter are the mates.** -/
theorem localCodePass_mate (c : VariantCode D DL DR C) (x : Letter) (hx : x.1 ∈ E.oldLetters) (j i a b : ℕ) :
    E.localCodePass (keyVariantReads D DL DR C fixed finite) c (x.1, !x.2) j i a b =
      E.localCodePass (keyVariantReads D DL DR C fixed finite) c x i j b a := by
  obtain ⟨n, o⟩ := x
  cases o
  · exact E.localCodePass_dual fixed finite c hx j i a b
  · exact (E.localCodePass_dual fixed finite c hx i j b a).symm

end EvenTableLetters

end CodeBlocks

section TypedSwapF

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


/-- **The passage of the forward rail through a line letter at a lift has its forward gate data at every code of the
typed datum**: with the letters typed by the permutations of the
table, every name among the old letters reading the table, and the rail `r` of the strand `s` reading its strand with
permutation one, the swap of the forward rail with the typed letter `z` at the lift `λ`, from `[(z, λ), (r, s z λ)]`
to `[(r, λ), (z, λ)]`, has at the global code `t` the forward gate data: the table `G` of the swap reads the strand
blocks of `z`. -/
theorem EvenTableLetters.typedDatum_swapGateDataF (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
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
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).SwapGateDataF t
        (typedLetter s z lam) (typedLetter s (r, false) (s z * lam)) (typedLetter s (r, false) lam) G := by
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
      (r, false) hr rfl μ c
  have hrel : LocalCode.relabel (tablePerm D DL DR C fixed finite (z.1, !z.2)) (LocalCode.relabel (s z * lam) t) =
      LocalCode.relabel lam t := by
    rw [← hs, mate, ← LocalCode.relabel_mul, inv_mul_cancel_left]
  have hcode : ∀ c : VariantCode D DL DR C,
      E.localCodePass (keyVariantReads D DL DR C fixed finite) (LocalCode.relabel (s z * lam) t) z =
        E.localCodePass (keyVariantReads D DL DR C fixed finite) (LocalCode.relabel lam t) z := fun _ => by
    rw [LocalCode.relabel_mul, hs]
    exact E.localCodePass_relabel_self fixed finite z hzo _
  refine ⟨E.Ts.size (LocalCode.forget t), q, E.Ts.eZ (LocalCode.forget t), E.dim, z,
    mapBlocks E.K.complexEmbedding (E.pass sh),
    mapBlocks E.K.complexEmbedding
      (E.localCodePass (keyVariantReads D DL DR C fixed finite) (LocalCode.relabel (s z * lam) t)),
    E.localPassage sh (LocalCode.relabel lam t), E.localPassage sh (LocalCode.relabel (s z * lam) t),
    hdz.symm.trans (hdim z hz lam).symm, (hdim (r, false) hr _).trans hq, (hdim (r, false) hr _).trans hq, ?_,
    fun j i r' s' => by simp only [mapBlocks]; rw [E.mate sh z hzo],
    fun j i r' s' => by simp only [mapBlocks]; rw [E.localCodePass_mate fixed finite _ z hzo], ?_, ?_,
    fun l c i j => by
      rw [E.typedDatum_identified ex opposite fixes probes fixed M edge left right conjK keep finite σ' s₀ N
        names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic
        coupons couponWords couponTable table_algebraic Aact s hcons mate hN z hz hzo lam t l c i j]
      simp only [mapBlocks]
      rw [hcode t]
      rfl,
    fun t' l f y => by
      rw [railBlock lam t t' l f y]
      rfl,
    fun l' t' f y => by
      rw [railBlock (s z * lam) t l' t' f y]
      rfl,
    fun m a' a i => hG m a' a i⟩
  · have g := E.localPassage_gate fixed finite sh (z.1, !z.2) hzo (LocalCode.relabel (s z * lam) t)
    rw [hrel, LocalCode.forget_relabel] at g
    exact g
  · have u := E.localPassage_unitary sh (LocalCode.relabel lam t)
    rw [LocalCode.forget_relabel] at u
    exact u
  · have u := E.localPassage_unitary sh (LocalCode.relabel (s z * lam) t)
    rw [LocalCode.forget_relabel] at u
    exact u

end TypedSwapF

end SymPlGH.Record.Direct
