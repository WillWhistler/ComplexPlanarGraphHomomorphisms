module

public import SymPlGH.Decision.Compile.Bal.Graded.OddSound

/-!
# Theorem 44.2, the containment: the certified space contains the powers

Theorem 44.2: let `D` be a twinned Hadamard matrix of the bipartite kind with candidate data whose weighted Hadamard
matrix `W` has a nonzero weight at an odd degree. If a valid shape of a certificate of this case, completed, has a
true sentence, then `D` has finite type; and the certified space contains the power `pw(f)` of the value `f` of every
connected gadget of `W` with two left terminals whose degrees are multiples of the period.

In the formal setting the certificate is a shape, a grading part and the candidate data `w` (the certificate of the
outcome of the candidate search); the sentence gives matrices `A` and a model `M` of the shape, and the certified
space is the span of the decoded test values (`oddCertSpace M ts`, at the tests `ts = oddTests c w s g`). The weighted
Hadamard matrix of the candidate data is the cyclic datum `P.cyclic` of the outcome `P` that `w` describes, its
connected gadgets with two bare left terminals whose degrees are multiples of the period are its neutral tables
(`leftNeutralTables`), and the power is the mixed replica at the exponents `(1, 1, 1, 3)` (`sortedLam`) read at the
replica tuples (`posRep 4 n`), for a table with values in `ℚ(ζ_h)`, `h = 2^(t+1)`.

* `oddNeutral_contains`: from the drawn tables in the span, the span contains a tensor reading `pw(g)` for a table
  `g` over `ℚ(ζ_h)` with `f = κ g`, `κ ≠ 0`, for every neutral table `f` of the palette that the datum denotes.
* `sortedOdd_contains_of_lit`: from the literal states in the span, the span contains `pw(ft)` for every neutral
  table `f` of the cyclic datum of `P` and every table `ft` over `ℚ(ζ_h)` with `f = ft` in `ℂ`.
* `sortedOdd_theorem_containment`: **Theorem 44.2**, both assertions, at a valid certificate with a true sentence.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Diagram SymPlGH.Decision.Branch
open SymPlGH.Decision.Replica SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Arithmetic (cycField sortedWeight sortedLam detectsTorsion_sortedLam sortedLam_coprime)
open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

/-- **The tested span contains the powers of the neutral tables of a cyclic datum** (the step of Theorem 44.2 from the
drawn tables to the gadget values). Let the cyclic datum `cc` denote a residue palette `R` whose pair lists are closed
under products, and let the drawn tables of the datum lie in the span of `T` (`OddDrawnSpan`). Then for every neutral
table `f` of `R` (a connected gadget with two bare left terminals whose degrees are multiples of the period) there
are a table `g` with values in `ℚ(ζ_h)`, `h = 2^(t+1)`, and a nonzero number `κ` with `f = κ g`, read in `ℂ`, such that
the span of `T` contains a tensor whose reading at the replica tuples is the power `pw(g)`, the mixed replica at the
exponents `(1, 1, 1, 3)`. -/
theorem oddNeutral_contains (cc : CycCode) [NeZero cc.2.2.1] {n : ℕ} [NeZero n] {Q : Presentation n n}
    (R : ResiduePalette Q) (hden : CycDenotes cc R)
    (hclL : PairsClosed (zetaTwo cc.1) cc.2.1 n cc.2.2.2.2.1)
    (hclR : PairsClosed (zetaTwo cc.1) cc.2.1 n cc.2.2.2.2.2.1)
    {period : ℕ} (positive : 0 < period) (ld : R.leftOrder ∣ period) (rd : R.rightOrder ∣ period)
    (T : Set FM) (hspan : OddDrawnSpan cc T) :
    ∀ f ∈ SymPlGH.Decision.Even.neutralTables R period positive ld rd,
      ∃ (g : Fin n × Fin n → cycField (2 ^ (cc.1 + 1))) (κ : ℂ), κ ≠ 0 ∧
        (∀ z, Q.field.complexEmbedding (f z) = κ * (g z : ℂ)) ∧
        ∃ F ∈ Submodule.span ℂ T, posReadAt (posRep 4 n) F = mixedReplica (2 ^ (cc.1 + 1)) sortedLam g := by
  obtain ⟨hn, hLo, hRo, ⟨eL, hL⟩, ⟨eR, hR⟩, hblock⟩ := hden
  subst hn
  rintro f ⟨G, ⟨hreach, -⟩, hbare, htag, rfl⟩
  let H := G.toLocal ld rd
  let e := Q.field.complexEmbedding
  let N := graphWithOrderedPorts G.graph G.ports
  let cn := SymPlGH.TwoSorted.orderedPortVertexEquiv G.ports
  have hD := exists_graphWithOrderedPorts_drawing G.graph G.ports G.ordered
  let wt0 : {v : ShoreVertices G.graph.val // v ∉ Set.range G.ports} → Fin cc.2.2.1 → ℂ :=
    fun v a => e (gadgetField H (cn (.inr v)) a)
  let wt : {v : ShoreVertices G.graph.val // v ∉ Set.range G.ports} →
      (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ := fun v a => ∏ t, wt0 v (a t) ^ sortedWeight t
  let W0 : Fin cc.2.2.1 → Fin cc.2.2.1 → ℂ := fun x y =>
    zetaTwo cc.1 ^ ((cc.2.2.2.1.getD x.val []).getD y.val 0)
  let τ : Fin cc.2.2.1 × Fin cc.2.2.1 → ℂ := fun p =>
    SymPlGH.Decision.Negative.gval N (Matrix.of W0) wt0 ![p.1, p.2]
  have hdegN : ∀ u, N.degree u = TwinPhaseCompletionData.boundaryVertexDegree G.graph.val (cn u) := by
    intro u
    rw [← PlanarHom.MultiGraph.selectedDegree_univ_eq_degree, graphWithOrderedPorts_degree]
  have hportL : ∀ i, ∃ v, G.ports i = .inl v := by
    intro i
    have := G.typed i
    rcases hp : G.ports i with v | v
    · exact ⟨v, rfl⟩
    · rw [hp] at this; exact absurd this (by simp [shoreSide])
  -- the shores
  let side := orderedGraphShore G.graph G.ports
  have hside : ∀ i, side (.inl i) = false := by
    intro i
    obtain ⟨v, hv⟩ := hportL i
    show shoreSide (cn (.inl i)) = false
    simp only [cn, orderedPortVertexEquiv_inl, hv, shoreSide]
    rfl
  -- the marks
  have hmark : ∀ i, N.degree (.inl i) % cc.2.1 = 0 := by
    intro i
    obtain ⟨v, hv⟩ := hportL i
    have ht := congrArg Fin.val (congrFun htag i)
    simp only [CyclicBoundaryGadget.terminalTag, hv, Sum.elim_inl, hbare i v hv, List.map_nil,
      List.sum_nil, Nat.zero_mod, Nat.sub_zero] at ht
    rw [Nat.add_mod_right] at ht
    rw [hdegN, show cn (.inl i) = G.ports i from rfl, hv]
    have hg : cc.2.1 ∣ period := hLo ▸ ld
    exact Nat.mod_eq_zero_of_dvd (hg.trans (Nat.dvd_of_mod_eq_zero ht))
  -- the inner vertices
  have hcnr : ∀ v, cn (.inr v) = v.val := fun v => rfl
  have hwt1 : ∀ v, ∃ p ∈ (if side (.inr v) then cc.2.2.2.2.2.1 else cc.2.2.2.2.1),
      N.degree (.inr v) % cc.2.1 = p.1 % cc.2.1 ∧ ∀ x, wt0 v x = patVal (zetaTwo cc.1) p.2 x.val := by
    rintro ⟨sv, hsv⟩
    rcases sv with i | j
    · obtain ⟨p, hp, htg, hvl⟩ := listed_of_marks e Q.leftFields cc.2.2.2.2.1 eL (fun m x => (hL m).2 x)
        hclL (H.input.leftMarks i)
      refine ⟨p, hp, ?_, hvl⟩
      rw [hdegN, hcnr, htg]
      have law := H.legal.1 i hsv
      rw [hLo] at law
      show H.input.graph.val.leftDegree i % cc.2.1 = _
      rw [← law]
      congr 2
      exact List.map_congr_left fun m _ => (hL m).1
    · obtain ⟨p, hp, htg, hvl⟩ := listed_of_marks e Q.rightFields cc.2.2.2.2.2.1 eR (fun m x => (hR m).2 x)
        hclR (H.input.rightMarks j)
      refine ⟨p, hp, ?_, hvl⟩
      rw [hdegN, hcnr, htg]
      have law := H.legal.2 j hsv
      rw [hRo] at law
      show H.input.graph.val.rightDegree j % cc.2.1 = _
      rw [← law]
      congr 2
      exact List.map_congr_left fun m _ => (hR m).1
  have hwt : ∀ v, 0 < N.degree (.inr v) ∧
      ∃ p ∈ (if side (.inr v) then cc.2.2.2.2.2.1 else cc.2.2.2.2.1),
        N.degree (.inr v) % cc.2.1 = p.1 % cc.2.1 ∧ wt v = repPat cc (repDeg cc) p.2 := by
    intro v
    refine ⟨?_, ?_⟩
    · obtain ⟨term, ⟨i, rfl⟩, hpath⟩ := hreach v.val
      rcases incident_of_eqvGen hpath with heq | ⟨⟨e', he'⟩, -⟩
      · exact absurd ⟨i, heq.symm⟩ v.property
      · rcases he' with hs | hd
        · have h1 : N.src e' = .inr v := cn.injective (by rw [graphWithOrderedPorts_source, hcnr]; exact hs)
          have hc : 0 < (Finset.univ.filter fun e => N.src e = .inr v).card :=
            Finset.card_pos.mpr ⟨e', by simp [h1]⟩
          have := lt_of_lt_of_le hc (Nat.le_add_right _ (Finset.univ.filter fun e => N.dst e = .inr v).card)
          unfold PlanarHom.MultiGraph.degree
          convert this
        · have h1 : N.dst e' = .inr v := cn.injective (by rw [graphWithOrderedPorts_target, hcnr]; exact hd)
          have hc : 0 < (Finset.univ.filter fun e => N.dst e = .inr v).card :=
            Finset.card_pos.mpr ⟨e', by simp [h1]⟩
          have := lt_of_lt_of_le hc (Nat.le_add_left _ (Finset.univ.filter fun e => N.src e = .inr v).card)
          unfold PlanarHom.MultiGraph.degree
          convert this
    · obtain ⟨p, hp, htg, hvl⟩ := hwt1 v
      exact ⟨p, hp, htg, funext fun a => Finset.prod_congr rfl fun t _ => by rw [hvl (a t)]⟩
  have hF := hspan _ _ N hD side wt hside (fun e => orderedGraphShore_source G.graph G.ports e)
    (fun e => orderedGraphShore_target G.graph G.ports e) hwt hmark
  -- the value of a neutral table
  have hnpos : (0 : ℝ) < cc.2.2.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hs : (Real.sqrt cc.2.2.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hnpos).ne'
  have hval : ∀ x y : Fin cc.2.2.1, e (H.tensor ![Sum.inl x, Sum.inl y]) =
      ((Real.sqrt cc.2.2.1 : ℂ)⁻¹) ^ Fintype.card (Fin G.graph.val.edges.length) * τ (x, y) := by
    intro x y
    rw [tensor_eq_pinned H _ (fun i => by fin_cases i <;> rfl)]
    have hpins : (Sum.elim id id ∘ ![Sum.inl x, Sum.inl y] : Fin 2 → Fin cc.2.2.1) = ![x, y] := by
      funext i; fin_cases i <;> rfl
    rw [hpins]
    have hport : ∀ i c, (gadgetField H ∘ cn) (.inl i) c = 1 := by
      intro i c
      obtain ⟨v, hv⟩ := hportL i
      show gadgetField H (G.ports i) c = 1
      rw [hv]
      show gradedProductTable Q.leftFields ((G.left v).map Prod.fst) c = 1
      rw [hbare i v hv]
      simp [gradedProductTable]
    have hp := pinned_eq_gval N (Matrix.of Q.block) (gadgetField H ∘ cn) hport ![x, y]
    rw [show weightedPinnedGraphValue (graphWithOrderedPorts H.input.graph H.ports) Q.block
      (gadgetField H ∘ ⇑(SymPlGH.TwoSorted.orderedPortVertexEquiv H.ports)) Sum.inl ![x, y] =
      SymPlGH.Decision.Negative.gval N (Matrix.of Q.block) (fun v => (gadgetField H ∘ cn) (.inr v)) ![x, y]
      from hp, gval_map]
    have hW : (Matrix.of Q.block).map e = ((Real.sqrt cc.2.2.1 : ℂ)⁻¹) • Matrix.of W0 := by
      ext a b
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, W0]
      rw [← hblock a b]
      field_simp
      rfl
    rw [hW, gval_smul]
    rfl
  -- the two-mark sum over `ℚ(ζ_h)`, `h = 2^{t+1}`
  have hh : 0 < 2 ^ (cc.1 + 1) := by positivity
  have h3 : Nat.Coprime 3 (2 ^ (cc.1 + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  have hW0 : ∀ x y, W0 x y ^ 2 ^ (cc.1 + 1) = 1 := fun x y => zetaTwo_pow_rootOf cc.1 _
  have hwt0 : ∀ v x, wt0 v x = 0 ∨ wt0 v x ^ 2 ^ (cc.1 + 1) = 1 := by
    intro v x
    obtain ⟨p, -, -, hvl⟩ := hwt1 v
    rw [hvl x]
    exact patVal_rootOrZero cc.1 p.2 x.val
  obtain ⟨g, hg, hgt⟩ := gval_fieldRep hh N W0 hW0 wt0 hwt0
  refine ⟨fun p => g ![p.1, p.2], ((Real.sqrt cc.2.2.1 : ℂ)⁻¹) ^ Fintype.card (Fin G.graph.val.edges.length),
    pow_ne_zero _ (inv_ne_zero hs), fun z => ?_, _, hF, ?_⟩
  · change e (H.tensor ![Sum.inl z.1, Sum.inl z.2]) = _
    rw [hval z.1 z.2, hg]
  · funext w
    rw [posReadAt_apply]
    simp only [posRep]
    refine (flat_apply_idx (C := Fin (repDeg cc) → Fin cc.2.2.1) (m := 2) (n := 0) _
      [fun t => (w t).1, fun t => (w t).2] [] rfl rfl).trans ?_
    simp only [twoMarkTab]
    rw [mixedReplica_apply]
    refine (gval_repBy N (fun t x y => W0 x y ^ sortedWeight t) (fun t v x => wt0 v x ^ sortedWeight t)
      (fun t => (w t).1) (fun t => (w t).2)).trans (Finset.prod_congr rfl fun t _ => ?_)
    exact (hgt _ (sortedWeight_pos t) (sortedLam_coprime h3 t) _).symm

/-- The hypotheses of the containment at a certificate: the certificate `w` describes an outcome `P` of the
candidate search, and the literal states on `V_{L,0} V_{L,0}` lie in the span of `T`. -/
theorem sortedOdd_contains_scaled {F : PlanarCounting.Statement.ExactFieldPresentation} {l r : ℕ}
    {B : Fin l → Fin r → F.K} (P : PrimaryData F B) (c : SymPlGH.Decision.Run.SheetCode)
    {w : PrimCert} (hm : CertMatches w P) {cc : CycCode} (hcc : cycOf c w = some cc) [NeZero cc.2.2.1] [NeZero P.n]
    {κ Λ : Type} {nL : Λ ⊕ κ → ℕ} {lt : OddSort (2 ^ (cc.1 + 1)) → Λ ⊕ κ}
    (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1))
    (T : Set FM)
    (hT : ∀ t : List (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ,
      SymPlGH.Decision.Diagram.LitF nL (OddBase cc lt) .empty (SymPlGH.Decision.Diagram.wT lt [eS, eS]) 0 2
        (fun y _ => t y) →
      SymPlGH.Decision.Diagram.flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (fun y _ => t y) ∈
        Submodule.span ℂ T) :
    ∀ f ∈ P.cyclic.leftNeutralTables,
      ∃ (g : Fin P.n × Fin P.n → cycField (2 ^ (cc.1 + 1))) (κ₀ : ℂ), κ₀ ≠ 0 ∧
        (∀ z, P.cycPres.field.complexEmbedding (f z) = κ₀ * (g z : ℂ)) ∧
        ∃ G ∈ Submodule.span ℂ T, posReadAt (posRep 4 P.n) G = mixedReplica (2 ^ (cc.1 + 1)) sortedLam g := by
  obtain ⟨left, right, R, hden, -, hDR⟩ := cycOf_sound c hm
  have hd := hden cc hcc
  have hcl := cycOf_pairsClosed c w hcc
  have hn : cc.2.2.1 = P.n := hd.1
  have ld' : P.cycPal.leftOrder ∣ P.cyclic.tagPeriod :=
    (Nat.gcd_dvd_left _ _).trans P.cyclic.leftDivides
  have rd' : P.cycPal.rightOrder ∣ P.cyclic.tagPeriod :=
    (Nat.gcd_dvd_left _ _).trans P.cyclic.rightDivides
  have ld : R.leftOrder ∣ P.cyclic.tagPeriod := hDR.1 ▸ ld'
  have rd : R.rightOrder ∣ P.cyclic.tagPeriod := hDR.2.1 ▸ rd'
  have hspan := oddDrawnSpan_of_lit cc hlt (cycOf_grade_dvd c w hcc) hcl.1 hcl.2 T hT
  have hcon := oddNeutral_contains cc R hd (hn ▸ hcl.1) (hn ▸ hcl.2) P.cyclic.tag_period_positive ld rd T hspan
  intro f' hf'
  obtain ⟨f, hf, s, hs, rfl⟩ :=
    Primary.neutralTables_rescaled hDR P.cyclic.tag_period_positive ld rd ld' rd' f' hf'
  obtain ⟨g, κ₀, hκ₀, hfg, F₀, hF₀, hread⟩ := hcon f hf
  refine ⟨g, P.cycPres.field.complexEmbedding s * κ₀,
    mul_ne_zero ((map_ne_zero _).2 hs) hκ₀, fun z => ?_, F₀, hF₀, hread⟩
  rw [map_mul, mul_assoc]
  exact congrArg _ (hfg z)

/-- **The span contains the powers of the neutral tables of the cyclic datum of the outcome** (Theorem 44.2, second
assertion, from the literal states): if the certificate `w` describes an outcome `P` of the candidate search and the
literal states on `V_{L,0} V_{L,0}` lie in the span of `T`, then for every connected gadget of the cyclic datum of `P`
with two bare left terminals whose degrees are multiples of the period (`leftNeutralTables`), and every table `ft`
with values in `ℚ(ζ_h)`, `h = 2^(t+1)`, that is its value in `ℂ`, the span of `T` contains a tensor whose reading at
the replica tuples is the power `pw(ft)`. -/
theorem sortedOdd_contains_of_lit {F : PlanarCounting.Statement.ExactFieldPresentation} {l r : ℕ}
    {B : Fin l → Fin r → F.K} (P : PrimaryData F B) (c : SymPlGH.Decision.Run.SheetCode)
    {w : PrimCert} (hm : CertMatches w P) {cc : CycCode} (hcc : cycOf c w = some cc) [NeZero cc.2.2.1] [NeZero P.n]
    {κ Λ : Type} {nL : Λ ⊕ κ → ℕ} {lt : OddSort (2 ^ (cc.1 + 1)) → Λ ⊕ κ}
    (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1))
    (T : Set FM)
    (hT : ∀ t : List (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ,
      SymPlGH.Decision.Diagram.LitF nL (OddBase cc lt) .empty (SymPlGH.Decision.Diagram.wT lt [eS, eS]) 0 2
        (fun y _ => t y) →
      SymPlGH.Decision.Diagram.flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (fun y _ => t y) ∈
        Submodule.span ℂ T) :
    ∀ f ∈ P.cyclic.leftNeutralTables, ∀ ft : Fin P.n × Fin P.n → cycField (2 ^ (cc.1 + 1)),
      (∀ z, P.cycPres.field.complexEmbedding (f z) = (ft z : ℂ)) →
      ∃ G ∈ Submodule.span ℂ T, posReadAt (posRep 4 P.n) G = mixedReplica (2 ^ (cc.1 + 1)) sortedLam ft := by
  intro f hf ft hft
  obtain ⟨g, κ₀, -, hfg, F₀, hF₀, hread⟩ := sortedOdd_contains_scaled P c hm hcc hlt T hT f hf
  have hcoe : ∀ z, (ft z : ℂ) = κ₀ * (g z : ℂ) := fun z => by rw [← hft z, hfg z]
  by_cases h0 : ∀ z, g z = 0
  · have hz : ∀ z, ft z = 0 := fun z => Subtype.ext (by rw [hcoe, h0]; simp)
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    funext w
    rw [mixedReplica_apply, Finset.prod_eq_zero (i := 0) (Finset.mem_univ _) (by rw [hz, map_zero]; rfl)]
    rfl
  · push Not at h0
    obtain ⟨z0, hz0⟩ := h0
    set u := ft z0 / g z0
    have hu : ∀ z, ft z = u * g z := fun z => Subtype.ext (by
      have hne : (g z0 : ℂ) ≠ 0 := fun h => hz0 (Subtype.ext (by simpa using h))
      have hu' : ((u : _) : ℂ) = κ₀ := by
        simp only [u, IntermediateField.coe_div, hcoe z0]; field_simp
      rw [IntermediateField.coe_mul, hu', hcoe])
    set κ' : ℂ := ∏ i, ((SymPlGH.Decision.Arithmetic.cycTwist (2 ^ (cc.1 + 1)) (sortedLam i) u : _) : ℂ)
    refine ⟨κ' • F₀, Submodule.smul_mem _ _ hF₀, ?_⟩
    rw [map_smul, hread]
    funext w
    rw [Pi.smul_apply, smul_eq_mul, mixedReplica_apply, mixedReplica_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hu, map_mul, IntermediateField.coe_mul]

end SymPlGH.Decision.Compile.Bal.OddPal

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Bounded
open SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Compile
open SymPlGH.Decision.Arithmetic (cycField sortedLam)

/-- **The certified space of a certificate of the sorted odd branch**: the decoded values of the listed terms of the
tests at a model of the shape. -/
def oddCertSpace {s : Shape} {A : ℕ → FM} (M : Model s A) (ts : List TestSpec) : Set FM :=
  {W | ∃ t ∈ ts, ∃ h ∈ M.hterms (s.odec t.1.1.1) (s.odec t.1.2.1) (s.canonS t.1.1.2) (s.canonS t.1.2.2),
    W = s.decodeF A t (M.r.read h)}

/-- **Theorem 44.2 (containment, a weight at an odd degree).** At a code `c` denoting a
sorted sheet (a twinned Hadamard matrix of the bipartite kind whose weighted Hadamard matrix has a nonzero weight at
an odd degree), let a certificate `(s, g, w)` (a shape, a grading part and the candidate data `w`) be valid and have
a true sentence at the described numbers `L`. Then the sheet has finite type; and `w` describes an outcome `P` of
the candidate search with `n > 0` colours, and there are matrices `A` and a model `M` of the shape making the sentence
true (the literal tests at a chain `Lz` pinning `ζ`, the further identities, the action and symmetry checks, and the
linear tests on the certified space `oddCertSpace M (oddTests c w s g)`) whose certified space contains the power
`pw(ft)` (the mixed replica at the exponents `(1, 1, 1, 3)`, read at the replica tuples) of the value `ft` of every
connected gadget of the weighted Hadamard matrix of `P` with two left terminals whose degrees are multiples of the
period (`leftNeutralTables`), for every table `ft` with values in `ℚ(ζ_h)`, `h = 2^(t+1)`, that is that value; and
every such value is a nonzero multiple `κ₀ g'` of a table `g'` over `ℚ(ζ_h)` whose power `pw(g')` lies in the certified
space. -/
theorem sortedOdd_theorem_containment (size : SheetCode → ℕ) (hsize : Computable size) (c : SheetCode) {l r : ℕ}
    {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K} (s : Shape) (g : GPart)
    (w : PrimCert) (L : List ℝ) (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet)
    (hv : (oddGSpec oddMoreW oddMoreW_computable size hsize).valid c ((s, g, w) : Shape × GPart × PrimCert) = true)
    (hh : ((oddGSpec oddMoreW oddMoreW_computable size hsize).sent c
      ((s, g, w) : Shape × GPart × PrimCert)).Holds (envOf L)) :
    (EdgeProblem.sorted F B).FRT ∧ ∃ P : PrimaryData F B, CertMatches w P ∧ 0 < P.n ∧
      ∃ (Lz : List ℝ) (A : ℕ → FM) (M : Model s A), s.Lits (Lz ++ L) A ∧ s.Extra A ∧ s.ActionChecks A ∧
        s.SymChecks A ∧
        (∀ v ∈ oddCertSpace M (oddTests c w s g), ∀ q ∈ mixedPairs P.n 3, v q.1.1 q.1.2 = v q.2.1 q.2.2) ∧
        ∀ [NeZero P.n],
          (∀ f ∈ P.cyclic.leftNeutralTables, ∀ ft : Fin P.n × Fin P.n → cycField (2 ^ (w.t + 1)),
            (∀ z, P.cycPres.field.complexEmbedding (f z) = (ft z : ℂ)) →
            ∃ G ∈ Submodule.span ℂ (oddCertSpace M (oddTests c w s g)),
              SymPlGH.Decision.Replica.posReadAt (OrdPal.posRep 4 P.n) G =
                SymPlGH.Decision.Replica.mixedReplica (2 ^ (w.t + 1)) sortedLam ft) ∧
          ∀ f ∈ P.cyclic.leftNeutralTables,
            ∃ (g' : Fin P.n × Fin P.n → cycField (2 ^ (w.t + 1))) (κ₀ : ℂ), κ₀ ≠ 0 ∧
              (∀ z, P.cycPres.field.complexEmbedding (f z) = κ₀ * (g' z : ℂ)) ∧
              ∃ G ∈ Submodule.span ℂ (oddCertSpace M (oddTests c w s g)),
                SymPlGH.Decision.Replica.posReadAt (OrdPal.posRep 4 P.n) G =
                  SymPlGH.Decision.Replica.mixedReplica (2 ^ (w.t + 1)) sortedLam g' := by
  have hv' : (primaryCertFull c w && (cycOf c w).isSome && oddRV oddMoreW c w s g && gpOK s g &&
      s.plainGensListed) = true := hv
  simp only [Bool.and_eq_true] at hv'
  obtain ⟨⟨⟨⟨hw, -⟩, hrv⟩, hgp⟩, hcov⟩ := hv'
  obtain ⟨Lz, -, hzeta, hsent⟩ := zetaWrap_sound (show (gSent oddTests c (s, g, w)).Holds (envOf L) from hh)
  -- the outcome of the candidate search and its cyclic datum
  obtain ⟨P, hm⟩ := primaryCertFull_matches hd hS hw
  set cc := cycData w.couponExponent w.period w.t w.n w.cExp w.moments with hccdef
  have hcc : cycOf c w = some cc := rfl
  have hn : 0 < w.n := hm.2.2.1 ▸ Nat.zero_lt_of_lt (P.row ⟨0, P.positive⟩).2.isLt
  have hnP : P.n = w.n := hm.2.2.1
  have : NeZero cc.2.2.1 := ⟨hn.ne'⟩
  have hz : NumC.val (envOf (Lz ++ L)) (zetaN cc.1) = zetaTwo cc.1 := hzeta
  -- the checks of the branch
  unfold oddRV at hrv
  cases hlay : s.layout Cols.ColsLayout with
  | none =>
    rw [hlay] at hrv
    exact absurd hrv Bool.false_ne_true
  | some lay =>
  rw [hlay] at hrv
  simp only [Option.elim] at hrv
  -- the model of the sentence
  obtain ⟨A, hbx, hLits, hEx, hAc, hSym, ⟨M₀, Dt₀, -, hck₀, -⟩, hall, htab⟩ :=
    Shape.listed_of_compileVT _ _ _ _ hsent
  by_cases hne : g.brg = []
  · -- no bridges: the layout in row form at the shape
    rw [ite_of hne] at hrv
    simp only [oddRVplain, Bool.and_eq_true] at hrv
    obtain ⟨⟨⟨hcore, hchk⟩, hblk⟩, hmoreB⟩ := hrv
    rw [OddPal.oddPalW_eq, OddPal.oddPullW_eq, hcc] at hcore
    rw [OddPal.oddCheckW_eq, hcc] at hchk
    simp only [Option.map_some, Option.getD_some] at hcore hchk
    have hmore : ∀ e ∈ OddPal.oddMore cc s lay, e ∈ s.extra := fun e he' => by
      have h' := List.all_eq_true.1 hmoreB e he'
      simp only [memE, List.any_eq_true, decide_eq_true_eq] at h'
      obtain ⟨e', he'', rfl⟩ := h'
      exact he''
    have hcore' := hcore
    simp only [Cols.colsCore, Bool.and_eq_true] at hcore'
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hbas⟩, -⟩ := hcore'
    obtain ⟨M⟩ : Nonempty (Model s A) := ⟨Shape.slotModel hAc⟩
    have hD : M.slotDt.Matches := Model.slotDt_matches (slotsRead_transfer hbx hck₀.slots)
    obtain ⟨hck, hrep⟩ := hall M M.slotDt hD
    have ht : oddTests c w s g = testsAtFn s lay.toRows (mixedPairs w.n 3) := by
      unfold oddTests
      rw [hlay]
      exact ite_of hne _ _
    have hGS : Cols.ColsGS M lay (oddCertSpace M (oddTests c w s g)) :=
      Cols.ColsGS.of_rowsHS hD hck (RowsRd.rowsHS_of_blk hD hck hEx hAc hSym hLits hbas hblk _ _
        fun t htm h hh => ⟨t, ht ▸ htm, h, hh, (Shape.decodeF_one s A (testsAtFn_one htm) _).symm⟩)
    have hspan := OddPal.oddColSpan_of_checks cc hEx hck.slots.catGen hLits hz hcore hchk
      (Cols.blkSz_of_blkOK hblk) hmore _ hGS
    have htest : ∀ v ∈ oddCertSpace M (oddTests c w s g), ∀ q ∈ mixedPairs cc.2.2.1 3,
        v q.1.1 q.1.2 = v q.2.1 q.2.2 := by
      rintro v ⟨t, ht, h, hh, rfl⟩ q hq
      have hpairs : t.2.2.2 = mixedPairs cc.2.2.1 3 := oddTests_pairs ht
      exact hrep t ht h hh q (hpairs ▸ hq)
    refine ⟨OddPal.sortedOdd_frt_of_lit P hS c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ htest hspan,
      P, hm, hnP ▸ hn, Lz, A, M, hLits, hEx, hAc, hSym, hnP ▸ htest, fun {_} => ?_⟩
    exact ⟨OddPal.sortedOdd_contains_of_lit P c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ hspan,
      OddPal.sortedOdd_contains_scaled P c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ hspan⟩
  · -- bridges: the layout in column form at the column shape, with the decoding
    rw [ite_of_not hne] at hrv
    simp only [oddRVbrg, Bool.and_eq_true] at hrv
    obtain ⟨⟨⟨⟨⟨hcore, hchk⟩, hsh⟩, hsz⟩, hmoreB⟩, hdec⟩ := hrv
    rw [OddPal.oddPalW_eq, OddPal.oddPullW_eq, hcc] at hcore
    rw [OddPal.oddCheckW_eq, hcc] at hchk
    simp only [Option.map_some, Option.getD_some] at hcore hchk
    have hmore : ∀ e ∈ OddPal.oddMore cc (colShape s g lay) lay, e ∈ (colShape s g lay).extra := fun e he' => by
      have h' := List.all_eq_true.1 hmoreB e he'
      simp only [memE, List.any_eq_true, decide_eq_true_eq] at h'
      obtain ⟨e', he'', rfl⟩ := h'
      exact he''
    have hcore' := hcore
    simp only [Cols.colsCore, Bool.and_eq_true] at hcore'
    obtain ⟨⟨⟨⟨⟨⟨-, hcodes⟩, -⟩, -⟩, -⟩, hbas⟩, -⟩ := hcore'
    have hdec' := hdec
    simp only [decOK, Bool.and_eq_true] at hdec'
    obtain ⟨⟨⟨-, hmap⟩, -⟩, -⟩ := hdec'
    -- the model of the shape with the outer letters appended, read at the shape
    have hns := (blkShapeOK_spec hsh).2.2.2
    obtain ⟨M₁, hOF⟩ := exists_model_withOuter hLits hAc hEx hgp hns
    have hD : (M₁.ofWithOuter hns).slotDt.Matches := Model.slotDt_matches (slotsRead_transfer hbx hck₀.slots)
    obtain ⟨hck, hrep⟩ := hall (M₁.ofWithOuter hns) (M₁.ofWithOuter hns).slotDt hD
    have ht : oddTests c w s g = decTests s g lay (mixedPairs w.n 3) := by
      unfold oddTests
      rw [hlay]
      exact ite_of_not hne _ _
    have hbasS : basisOK s.view lay.toRows = true := hbas
    have hW : TableGen (M₁.ofWithOuter hns) (M₁.ofWithOuter hns).slotDt g :=
        htab (M₁.ofWithOuter hns) (M₁.ofWithOuter hns).slotDt hD hcov
    have hGS := colsGS_of_dec M₁ hns hLits hEx hAc hSym hD hck hOF hgp hne hsh hbasS hsz hcodes hdec
      (mixedPairs w.n 3) (oddCertSpace (M₁.ofWithOuter hns) (oddTests c w s g))
      (fun t htm h hh => ⟨t, ht ▸ htm, h, hh, rfl⟩) hW
    -- the column certificate at the column shape
    have hcat := catSlots_colShape M₁ hns (brEnv_of_brg hLits hEx hgp hD hck hOF hne hW) hEx hmap
    have hExC : (colShape s g lay).Extra A := hEx
    have hLitsC : (colShape s g lay).Lits (Lz ++ L) A := hLits
    have hspan := OddPal.oddColSpan_of_checks cc (M := M₁.withCats (origGens lay)) hExC hcat hLitsC hz hcore hchk
      (blkSzOK_spec hsz).1 hmore _ hGS
    have htest : ∀ v ∈ oddCertSpace (M₁.ofWithOuter hns) (oddTests c w s g), ∀ q ∈ mixedPairs cc.2.2.1 3,
        v q.1.1 q.1.2 = v q.2.1 q.2.2 := by
      rintro v ⟨t, ht, h, hh, rfl⟩ q hq
      have hpairs : t.2.2.2 = mixedPairs cc.2.2.1 3 := oddTests_pairs ht
      exact hrep t ht h hh q (hpairs ▸ hq)
    refine ⟨OddPal.sortedOdd_frt_of_lit P hS c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ htest hspan,
      P, hm, hnP ▸ hn, Lz, A, M₁.ofWithOuter hns, hLits, hEx, hAc, hSym, hnP ▸ htest, fun {_} => ?_⟩
    exact ⟨OddPal.sortedOdd_contains_of_lit P c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ hspan,
      OddPal.sortedOdd_contains_scaled P c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ hspan⟩

end SymPlGH.Decision.Compile.Bal.Graded
