module

public import SymPlGH.Hardness.Sorted.CyclesExtractReduce

/-!
# The structured reduction of the extraction source to the host

See Lemma 27.12. The recovery reads the host answers in the
statement value code of the extraction palette, maps them into the field
of the Boolean language by the embedding of the exact fields
(`fp_answerMap`) and runs `extractionRecoverProgram` (`fp_extractionRecover`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.Problem.CSP
open scoped Classical

section Answers

variable {d : ℕ} (P : Presentation d) (P2 : Presentation 2) (θ : P.K →ₗ[ℚ] P2.K)

/-- **The host answers mapped into the field of the Boolean language.** -/
theorem fp_answerMap :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal (valueBitEncoding P))
      (PlanarHom.Complexity.BitEncoding.ofLocal P2.bitEncoding) θ := by
  let basisB : Module.Basis (Fin P2.dimension) ℚ P2.K := Module.Basis.ofEquivFun P2.coordinates
  have h1 := FP.ofLocalProgram (presentation_value_encoding_adapters P).toCoordinatesProgram
  have h2 := PlanarHomFieldAnswerReverse.presentation_to_source_basis_fp P basisB θ
  have h3 := PlanarHomFieldAnswerRecode.source_to_presentation_bits basisB P2 (LinearMap.id : P2.K →ₗ[ℚ] P2.K)
  exact ((h1.comp h2).comp h3).congr fun _ => rfl

abbrev RawBits_cyclesExtractReduction := RawInstance.complexityBitEncoding
abbrev NumericBits := PlanarHom.Complexity.BitEncoding.ofLocal RawBits_cyclesExtractReduction

/-- The first projection of a source word is polynomial-time computable. -/
theorem fp_numericSourceE : FP sourceE NumericBits (Prod.fst : SourceWord → RawInstance) :=
  (FP.ofLocalProgram (projectFirst RawBits_cyclesExtractReduction rawCodeBitEncoding)).congr (fun _ => rfl)

/-- **The full recovery is polynomial time.** -/
theorem fp_extractionRecover
    (recover : Program (RawInstance × List P2.K) P2.K
      (prodBitEncoding RawBits_cyclesExtractReduction (listBitEncoding P2.bitEncoding)) P2.bitEncoding) :
    FP (sourceE.prod (PlanarHom.Complexity.BitEncoding.ofLocal (valueBitEncoding P)).list)
      (PlanarHom.Complexity.BitEncoding.ofLocal P2.bitEncoding)
      (fun p : SourceWord × List P.K => recover.run (p.1.1, p.2.map θ)) := by
  let ew := PlanarHom.Complexity.BitEncoding.ofLocal (valueBitEncoding P)
  let value := PlanarHom.Complexity.BitEncoding.ofLocal P2.bitEncoding
  let answerBits := PlanarHom.LocalListRecode.localListEncoding value
  have numeric := (fp_fst sourceE ew.list).comp fp_numericSourceE
  have answers := (fp_snd sourceE ew.list).comp
    (PlanarHom.ListMapMachines.fp_map ew value _ (fp_answerMap P P2 θ))
  have answerList : FP (sourceE.prod ew.list) answerBits
      (fun p : SourceWord × List P.K => p.2.map θ) :=
    (answers.comp (PlanarHom.LocalListRecode.fp_recode value)).congr (fun _ => rfl)
  let packed := (numeric.pair answerList).comp
    (PlanarHom.LocalProductRecode.fp_recode NumericBits answerBits)
  have recoverFP : FP (PlanarHom.LocalProductRecode.localProductEncoding NumericBits answerBits)
      value recover.run :=
    FP.transportInput id (fun _ => rfl) (FP.ofLocalProgram recover)
  exact (packed.comp recoverFP).congr fun _ => rfl

end Answers

/-- The powers of two of the value chain. -/
theorem chain_scale (m e V S : ℕ) (X Z : ℂ)
    (h : (2 : ℂ) ^ (m * V) * X = ((1 / 2 : ℂ) ^ e) ^ S * (2 : ℂ) ^ (e * V) * ((2 : ℂ) ^ S * Z) ^ m) :
    (2 : ℂ) ^ (m * V) * (2 : ℂ) ^ (e * S) * (((2 : ℂ)⁻¹) ^ (e * V) * ((2 : ℂ)⁻¹) ^ (m * S)) * X =
      Z ^ m := by
  have h2 : ∀ k : ℕ, (2 : ℂ) ^ k * ((2 : ℂ)⁻¹) ^ k = 1 := fun k => by
    rw [← mul_pow]; norm_num
  have key : (2 : ℂ) ^ (e * S) * (((2 : ℂ)⁻¹) ^ (e * V) * ((2 : ℂ)⁻¹) ^ (m * S)) *
      ((2 : ℂ) ^ (m * V) * X) = Z ^ m := by
    rw [h]
    simp only [inv_pow, one_div, mul_pow, ← pow_mul]
    field_simp
    ring
  linear_combination key

/-- The numeric form of raw codes is injective. -/
theorem toNumeric_injective : Function.Injective RawCode.toNumeric := fun c1 c2 h => by
  apply rawCodeBitEncoding.encode_injective
  rw [← rawCode_toNumeric_encode c1, ← rawCode_toNumeric_encode c2, h]

/-! ### The reduction -/

section Reduction

open SymPlGH.SheetSelector

variable {e : ℕ} {G : Type} [Fintype G] {group : Fin e → G} (C : PlaneClass group) {n : ℕ}
  {Q : Tensor e} (F₁ : (oneNet n).Factorization group (fun _ => walshFn n Q)) (g : Net.Grp group)
  (F₁W : (oneNet 2).Factorization group (fun _ => walshFn 2 (isingT group g.1)))
  (P2 : Presentation 2) (ιB : P2.K →+* ℂ) (φ' : Finset (Fin n) → P2.K) (ρ' : P2.K)

include F₁ F₁W in
/-- **The structured reduction of the extraction source to the host.** -/
theorem exists_extractionReduction [CharZero P2.K] {d : ℕ} [NeZero d] (hcut : CutBinaries C)
    (he : 0 < e) (PF : PlaneFactorization) (hn : 0 < n) (hQ : Q ∈ C.mem n)
    (hAQ : NormalFn group n (walshFn n Q))
    (hφ : ∀ S, ιB (φ' S) = phi F₁ g S) (hρ : ιB ρ' = phi F₁W g Finset.univ) (hρ1 : 1 + ρ' ≠ 0)
    (h0 : φ' ∅ ≠ 0)
    (F : PlanarCounting.Statement.ExactFieldPresentation) (cube : Fin d ≃ PlanarHom.Boolean.Cube e)
    (Pal : Palette F.K d) (B : ℕ) (hP : PaletteShape F cube Pal B group (seedW g.1) (isingW g.1) n Q)
    (hQval : ∀ l : List (PlanarHom.Boolean.Cube e), l.length = n → Q l ∈ coeffField F)
    (hwI : ∀ h t, isingW g.1 h t ∈ coeffField F)
    {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (acc : AtomPaletteAccess host (exactPresentation F Pal))
    (θ : F.K →ₗ[ℚ] P2.K) (hθ : ∀ z, ιB (θ z) = F.complexEmbedding z) :
    Nonempty (StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P2 (chainLang P2 φ' ρ'))
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (valueBitEncoding P2)
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P2 (chainLang P2 φ' ρ'))
      (SymPlGH.GHStatement.value host)) := by
  obtain ⟨A⟩ := acc
  let Ph := exactPresentation F Pal
  let L := chainLang P2 φ' ρ'
  let m := mult group g.1
  have hm : 0 < m := by
    obtain ⟨i, hi⟩ := g.2
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let basisB : Module.Basis (Fin P2.dimension) ℚ P2.K := Module.Basis.ofEquivFun P2.coordinates
  obtain ⟨root, hroot⟩ := exists_zeroPinRawRecoveryProgram P2 basisB L
    (chainLang_live P2 φ' ρ' h0 hρ1) hm
  let recP := extractionRecoverProgram P2 m e root
  let value : SourceWord → P2.K := fun a =>
    if hv : RawPlanarIncidenceValid P2 L a then (a.1.denoteWeighted L hv.wellFormed).partitionFunction else 0
  let target : NumericCode → F.K := fun q =>
    if hq : IsPlaneWord Ph q then holant Pal (Classical.choose hq).val else 0
  have htargetCode : ∀ x : PlaneInput Ph, target x.val.toNumeric = holant Pal x.val := by
    intro x
    have hq : IsPlaneWord Ph x.val.toNumeric := ⟨x, rfl⟩
    have key : ∀ h : IsPlaneWord Ph x.val.toNumeric, holant Pal (Classical.choose h).val = holant Pal x.val :=
      fun h => by rw [toNumeric_injective (Classical.choose_spec h)]
    simp only [target]
    split
    · exact key _
    · contradiction
  let recover : SourceWord → List F.K → P2.K := fun a answers => recP.run (a.1, answers.map θ)
  have hqueries : FP sourceE (PlanarHom.Complexity.BitEncoding.ofLocal numericCodeBitEncoding).list
      (queriesN B m) :=
    ((fp_queriesN B m).comp (PlanarHom.ListMapMachines.fp_map codeE _ id fp_codeRecode)).congr
      fun a => List.map_id _
  have hrecover := fp_extractionRecover Ph P2 θ recP
  have hcodes : ∀ (input : FixedLanguageRawPlanarIncidenceSource P2 L) (j : ℕ),
      ∃ x : PlaneInput Ph, x.val = queryCodeR B (inCode P2 L input)
        (labelledCode_left_count (inI P2 L input) (inNum P2 L input) (inLab P2 L input)) (j + 1) := by
    intro input j
    have hL := labelledCode_left_count (inI P2 L input) (inNum P2 L input) (inLab P2 L input)
    have hR := labelledCode_right_count (inI P2 L input) (inNum P2 L input) (inLab P2 L input)
    have hwf := queryCodeR_wellFormed B (inCode P2 L input) hL (j + 1) Pal
      (queryCode_wellFormed F cube Pal B group g.1 (isingW g.1) n Q (inCode P2 L input) hL hR hP
        (chain_labelOK P2 φ' ρ' input hn) (j + 1))
    have hpl := queryCodeR_isPlane B (inCode P2 L input) hL hR (j + 1) (inCode_isPlane P2 L input)
    exact ⟨⟨_, hwf, hpl⟩, rfl⟩
  have hgood : ∀ a, RawPlanarIncidenceValid P2 L a → ∀ q ∈ queriesN B m a, IsPlaneWord Ph q := by
    intro a ha q hq
    let input : FixedLanguageRawPlanarIncidenceSource P2 L := ⟨a, ha⟩
    rw [show a = input.val from rfl, queriesN_eq P2 L input B m] at hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨x, hx⟩ := hcodes input j
    exact ⟨x, by rw [hx]⟩
  have hcorrect : ∀ a, RawPlanarIncidenceValid P2 L a →
      recover a ((queriesN B m a).map target) = value a := by
    intro a ha
    let input : FixedLanguageRawPlanarIncidenceSource P2 L := ⟨a, ha⟩
    have hval : value a = (inI P2 L input).partitionFunction := by
      simp only [value]
      split <;> rfl
    rw [hval]
    change recP.run (a.1, ((queriesN B m input.val).map target).map θ) = _
    rw [queriesN_eq P2 L input B m, List.map_map, List.map_map, extractionRecoverProgram_run,
      List.map_map]
    have hsample : ∀ j : ℕ, sampleScale P2 m e a.1 * θ (target (queryCodeR B (inCode P2 L input)
        (labelledCode_left_count (inI P2 L input) (inNum P2 L input) (inLab P2 L input))
          (j + 1)).toNumeric) =
        (zeroPinnedValue (inI P2 L input) ((2 : P2.K) ^ (j + 1))) ^ m := by
      intro j
      obtain ⟨x, hx⟩ := hcodes input j
      rw [← hx, htargetCode x, hx]
      apply ιB.injective
      have hc := holant_chain C F₁ g F₁W P2 ιB φ' ρ' input hcut he PF hn hQ hAQ hφ hρ hρ1 F cube
        Pal B hP hQval hwI j
      rw [map_mul, hθ, map_pow]
      have hs : ιB (sampleScale P2 m e a.1) = (2 : ℂ) ^ (m * a.1.variableCount) *
          (2 : ℂ) ^ (e * a.1.scopeEntryCount) * (((2 : ℂ)⁻¹) ^ (e * a.1.variableCount) *
            ((2 : ℂ)⁻¹) ^ (m * a.1.scopeEntryCount)) := by
        simp [sampleScale, map_mul, map_pow, map_inv₀, map_ofNat]
      rw [hs]
      exact chain_scale m e a.1.variableCount a.1.scopeEntryCount _ _ hc
    have hlist : (List.range (sampleCount m input.val)).map (fun j =>
        sampleScale P2 m e a.1 * θ (target (queryCodeR B (inCode P2 L input)
          (labelledCode_left_count (inI P2 L input) (inNum P2 L input) (inLab P2 L input))
            (j + 1)).toNumeric)) =
        List.ofFn fun i : Fin (m * a.1.scopeEntryCount + 1) =>
          (zeroPinnedValue (inI P2 L input) ((2 : P2.K) ^ (i.val + 1))) ^ m := by
      rw [← ofFn_val_eq_range_map]
      exact congrArg List.ofFn (funext fun i => hsample i.val)
    simp only [Function.comp_def] at hlist ⊢
    rw [hlist]
    let μ := fun i : Fin (m * a.1.scopeEntryCount + 1) => (2 : P2.K) ^ (i.val + 1)
    have unique : (List.ofFn μ).Nodup := List.nodup_ofFn.mpr (zeroPinSampleNodes_injective _)
    have enough : m * a.1.scopeEntryCount < (List.ofFn μ).length := by simp
    simpa only [List.length_ofFn, List.get_ofFn, μ, Fin.val_cast] using
      hroot a.1 ha.wellFormed (List.ofFn μ) unique enough
  let R0 := sourceCertifiedBatchFiniteQuery sourceE
    (PlanarHom.Complexity.BitEncoding.ofLocal numericCodeBitEncoding)
    (PlanarHom.Complexity.BitEncoding.ofLocal P2.bitEncoding)
    (PlanarHom.Complexity.BitEncoding.ofLocal (valueBitEncoding Ph))
    (RawPlanarIncidenceValid P2 L) (IsPlaneWord Ph) value target (queriesN B m) recover
    hqueries hrecover hgood hcorrect
  have hs : (fun a : {a // RawPlanarIncidenceValid P2 L a} => value a.val) =
      fixedLanguageRawPlanarIncidenceCSPValue P2 L := by
    funext a
    have := a.property
    simp only [value]
    split <;> rfl
  have ht : (fun q : {q // IsPlaneWord Ph q} => target q.val) =
      fun q => planarHolantTarget Ph ((toPlaneProgram Ph).run q) := by
    funext q
    have := q.property
    simp only [target]
    split <;> rfl
  let R1 := R0.changeSemantics hs ht
  let S := A.precomposeInput (toPlaneProgram Ph)
  exact ⟨(S.comp R1).recodeValues (presentation_value_encoding_adapters P2).toStatementProgram
    (Program.identity _) (fun _ => rfl) (fun _ => rfl)⟩

end Reduction

end SymPlGH.Hardness.Sorted.Cycles.Extract
