module

public import SymPlGH.Decision.Compile.Bal.OddPal.Adm
public import SymPlGH.Decision.Compile.Bal.OddPal.GadgetRead
public import SymPlGH.Decision.Compile.Bal.OddPal.TwoMarkField
public import SymPlGH.Decision.Compile.Bal.OrdPal.Frt
public import SymPlGH.Decision.Mixed.Flat
public import SymPlGH.Decision.Mixed.Pass
public import SymPlGH.Decision.Even.Sound
public import SymPlGH.Decision.Branch.CycSound

/-!
# Flat neutral tables of a cyclic datum from the tested span

Section 44 (the column test only at `V_{L,0}V_{L,0}`) with Theorem 41.3 (it suffices that the tested space
contain the replicas of the connected bare tables with these two terminals and both degrees divisible by `h`,
and a passing test makes them flat; the neutral test uses `N = h` and the field `ℚ(ζ_h)`).

Let `cc` be a cyclic datum denoting a residue palette `R` (`CycDenotes`) whose pair lists are closed
under products (`PairsClosed`). If a set `T` of flat matrices passes the linear tests at the
coordinate pairs `mixedPairs n 3` of `V_{L,0} V_{L,0}` (the head tuple `(x, x, x, y)` and the tail tuple
`(y, y, y, x)` of the four digits), and the drawn two-mark table of every drawn
graph of the datum (`OddDrawnSpan`: edges from the row shore to the column shore, terminals on the row
shore of degree `0` mod `g`, every inner vertex of positive degree with a listed field of its shore whose
tag is its degree mod `g`) lies in the span of `T`, then every neutral table of `R` has torsion ratios
(`oddNeutral_flat`).

The route: the tensor of a neutral gadget is the two-mark sum of its ordered graph (`tensor_eq_pinned`,
`pinned_eq_gval`); the block is `n^{-1/2} ζ^{cExp}`, so the table is `n^{-|E|/2}` times the two-mark sum
`τ` with edge `ζ^{cExp}` (`gval_map`, `gval_smul`); the ordered graph is a drawn graph of the datum whose
vertex weights are the products of the marked fields, which are listed fields by closure; its replicated
table, digit `t` read at the `λ_t`-th powers of the edge and of the weights, lies in the span of `T`. The values of
`τ` are roots of unity of order dividing `h` or zero, so `τ` is the reading of a table `g` over `ℚ(ζ_h)` whose twist
`σ_a` reads the two-mark sum at the `a`-th powers (`gval_fieldRep`); hence the replicated table reads the mixed
replica `R_λ(g)` at the replica tuples (`gval_repBy`), a passing test makes `g`, hence `τ`, flat
(`hasTorsionRatios_of_mixedSpan_scaled`), and so the table (`hasTorsionRatios_of_pullback`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Diagram SymPlGH.Decision.Branch
open SymPlGH.Decision.Replica SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Arithmetic (cycField sortedWeight sortedLam detectsTorsion_sortedLam sortedLam_coprime)
open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

/-! ### Two-mark sums under edge scalars -/

/-- Scaling the edge matrix by `c` scales the graph value by `c` to the number of edges. -/
theorem gval_smul {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommRing K]
    (H : MultiGraph (Fin 2 ⊕ V) E) (c : K) (W : Matrix C C K) (wt : V → C → K) (x : Fin 2 → C) :
    SymPlGH.Decision.Negative.gval H (c • W) wt x =
      c ^ Fintype.card E * SymPlGH.Decision.Negative.gval H W wt x := by
  simp only [SymPlGH.Decision.Negative.gval, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

/-! ### The data -/

/-- **A pair list closed under products**: every finite product of listed fields is a listed field, its
tag the sum of the tags modulo `g` (the empty product included: a listed constant `1` of tag `0`). -/
def PairsClosed (ζ : ℂ) (g n : ℕ) (L : List (ℕ × Pat)) : Prop :=
  ∀ ps : List (ℕ × Pat), (∀ p ∈ ps, p ∈ L) → ∃ p ∈ L, p.1 % g = (ps.map Prod.fst).sum % g ∧
    ∀ x < n, patVal ζ p.2 x = (ps.map fun r => patVal ζ r.2 x).prod

/-- **The drawn tables of a cyclic datum lie in the span of `T`** (Theorem 41.3 and Section 44): for every drawn
graph with edges from the row shore (`side = false`) to the column shore, terminals on the row shore of
degree `0` modulo `g`, and at every inner vertex positive degree and the replicated listed field of its
shore whose tag is its degree modulo `g`, the replicated two-mark table with edge `ζ^{cExp}`, as a state on
`V_{L,0} V_{L,0}`, lies in the span of `T`. -/
def OddDrawnSpan (cc : CycCode) [NeZero cc.2.2.1] (T : Set FM) : Prop :=
  ∀ (V E0 : Type) [Fintype V] [Fintype E0] [DecidableEq E0] (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0),
    Nonempty (SymPlGH.OrderedBoundaryDrawing Gr) → ∀ (side : Fin 2 ⊕ V → Bool)
    (wt : V → (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ),
    (∀ i, side (.inl i) = false) → (∀ e, side (Gr.src e) = false) → (∀ e, side (Gr.dst e) = true) →
    (∀ v, 0 < Gr.degree (.inr v) ∧ ∃ p ∈ (if side (.inr v) then cc.2.2.2.2.2.1 else cc.2.2.2.2.1),
      Gr.degree (.inr v) % cc.2.1 = p.1 % cc.2.1 ∧ wt v = repPat cc (repDeg cc) p.2) →
    (∀ i, Gr.degree (.inl i) % cc.2.1 = 0) →
    flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0
      (fun y _ => twoMarkTab Gr (Matrix.of (repEdge cc (repDeg cc))) wt y) ∈ Submodule.span ℂ T

/-! ### Degrees of the ordered graph -/

/-- Two vertices joined through edges are equal or both incident to some edge. -/
theorem incident_of_eqvGen {V E : Type} {src dst : E → V} {a b : V}
    (h : Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep src dst) a b) :
    a = b ∨ ((∃ e, src e = a ∨ dst e = a) ∧ ∃ e, src e = b ∨ dst e = b) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, rfl, rfl⟩ := hxy
    exact Or.inr ⟨⟨e, Or.inl rfl⟩, ⟨e, Or.inr rfl⟩⟩
  | refl => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h2, h1⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨h1, h2⟩
    · exact ih2
    · rcases ih2 with rfl | ⟨_, h3⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h3⟩

/-! ### Listed products -/

/-- The product of the marked fields at a vertex is a listed field, with the sum of the tags. -/
theorem listed_of_marks {K : Type} [Field K] (e : K →+* ℂ) {ζ : ℂ} {g n : ℕ} (fields : List (Fin n → K))
    (L : List (ℕ × Pat)) (eq : fields.length = L.length)
    (hv : ∀ i : Fin fields.length, ∀ x : Fin n, e (fields.get i x) = patVal ζ (L.get (Fin.cast eq i)).2 x.val)
    (hcl : PairsClosed ζ g n L) (marks : List (Fin fields.length)) :
    ∃ p ∈ L, p.1 % g = (marks.map fun m => (L.get (Fin.cast eq m)).1).sum % g ∧
      ∀ x : Fin n, e (gradedProductTable fields marks x) = patVal ζ p.2 x.val := by
  obtain ⟨p, hpL, htag, hval⟩ := hcl (marks.map fun m => L.get (Fin.cast eq m))
    (fun r hr => by
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hr
      exact List.get_mem _ _)
  refine ⟨p, hpL, by rw [htag, List.map_map]; rfl, fun x => ?_⟩
  rw [hval x.val x.isLt, gradedProductTable, Pi.list_prod_apply, map_list_prod, List.map_map, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, List.get_eq_getElem]
  exact hv m x

/-! ### Roots of unity at the dyadic period -/

/-- A power of `ζ = exp(2πi/2^t)` is a root of unity of order dividing `h = 2^{t+1}`. -/
theorem zetaTwo_pow_rootOf (t e : ℕ) : (zetaTwo t ^ e) ^ 2 ^ (t + 1) = 1 := by
  rw [← pow_mul, show e * 2 ^ (t + 1) = 2 ^ t * (2 * e) by ring, pow_mul, zetaTwo_pow, one_pow]

/-- A value of a pattern at `ζ = exp(2πi/2^t)` is zero or a root of unity of order dividing `2^{t+1}`. -/
theorem patVal_rootOrZero (t : ℕ) (f : Pat) (x : ℕ) :
    patVal (zetaTwo t) f x = 0 ∨ patVal (zetaTwo t) f x ^ 2 ^ (t + 1) = 1 := by
  unfold patVal
  rcases f.getD x none with _ | e
  · exact Or.inl rfl
  · exact Or.inr (zetaTwo_pow_rootOf t e)

/-! ### Flatness -/

/-- **The neutral tables of a cyclic datum are flat when the tested span contains its drawn tables**
(Theorem 41.3 and Section 44). -/
theorem oddNeutral_flat (cc : CycCode) [NeZero cc.2.2.1] {n : ℕ} {Q : Presentation n n}
    (R : ResiduePalette Q) (hden : CycDenotes cc R)
    (hclL : PairsClosed (zetaTwo cc.1) cc.2.1 n cc.2.2.2.2.1)
    (hclR : PairsClosed (zetaTwo cc.1) cc.2.1 n cc.2.2.2.2.2.1)
    {period : ℕ} (positive : 0 < period) (ld : R.leftOrder ∣ period) (rd : R.rightOrder ∣ period)
    (T : Set FM)
    (htest : ∀ v ∈ T, ∀ p ∈ mixedPairs cc.2.2.1 3, v p.1.1 p.1.2 = v p.2.1 p.2.2)
    (hspan : OddDrawnSpan cc T) :
    ∀ f ∈ SymPlGH.Decision.Even.neutralTables R period positive ld rd, SymPlGH.HasTorsionRatios f := by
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
  have hev : Even (2 ^ (cc.1 + 1)) := Nat.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩
  have h3 : Nat.Coprime 3 (2 ^ (cc.1 + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  have hW0 : ∀ x y, W0 x y ^ 2 ^ (cc.1 + 1) = 1 := fun x y => zetaTwo_pow_rootOf cc.1 _
  have hwt0 : ∀ v x, wt0 v x = 0 ∨ wt0 v x ^ 2 ^ (cc.1 + 1) = 1 := by
    intro v x
    obtain ⟨p, -, -, hvl⟩ := hwt1 v
    rw [hvl x]
    exact patVal_rootOrZero cc.1 p.2 x.val
  obtain ⟨g, hg, hgt⟩ := gval_fieldRep hh N W0 hW0 wt0 hwt0
  -- flatness
  have hτ : SymPlGH.HasTorsionRatios τ := by
    refine hasTorsionRatios_of_mixedSpan_scaled (detectsTorsion_sortedLam hh hev h3)
      (posReadAt (posRep 4 cc.2.2.1)) (fun v hv x y => htest v hv _ (posRep_mixedPairs_mem x y)) hF
      (fun p => g ![p.1, p.2]) one_ne_zero ?_ one_ne_zero (fun p => by rw [one_mul, hg])
    funext w
    rw [Pi.smul_apply, one_smul, posReadAt_apply]
    simp only [posRep]
    refine (flat_apply_idx (C := Fin (repDeg cc) → Fin cc.2.2.1) (m := 2) (n := 0) _
      [fun t => (w t).1, fun t => (w t).2] [] rfl rfl).trans ?_
    simp only [twoMarkTab]
    rw [mixedReplica_apply]
    refine (gval_repBy N (fun t x y => W0 x y ^ sortedWeight t) (fun t v x => wt0 v x ^ sortedWeight t)
      (fun t => (w t).1) (fun t => (w t).2)).trans (Finset.prod_congr rfl fun t _ => ?_)
    exact (hgt _ (sortedWeight_pos t) (sortedLam_coprime h3 t) _).symm
  exact hasTorsionRatios_of_pullback e (fun x y => H.tensor ![Sum.inl x, Sum.inl y]) τ id
    (pow_ne_zero _ (inv_ne_zero hs)) (fun x y => hval x y) hτ


end SymPlGH.Decision.Compile.Bal.OddPal
