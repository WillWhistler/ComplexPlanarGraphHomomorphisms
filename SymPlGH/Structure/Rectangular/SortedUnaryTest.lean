module

public import SymPlGH.Structure.Rectangular.OrdinaryUnaryTest
public import SymPlGH.Problem.TwoSorted.TwoSortedCrossDomainQuery
public import SymPlGH.FiniteType.SortedReadings

/-!
# The unary test of a nonhard sorted sheet, and `UnaryTestOfNonhard`

Theorem 26.1, in sorted mode, and the
proposition `SymPlGH.Assembly.UnaryTestOfNonhard`, closed.

* `sortedMarked_rooted`: a live one-mark row tensor of the sorted
  palette is the rooted unary of a plane graph whose edges all join
  opposite shores, read on the row colours of `Fin (l + r)`.
* `sorted_unaryTest`: as in ordinary mode, through the separating
  specialization and
  `paidZeroFreeBlock_uniformProportionalRowUnary` on the cross-shore
  language `crossDomainProductQuery`.
* `unaryTestOfNonhard`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Rectangular

open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Tools
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators ComplexConjugate Classical

variable {l r : ℕ}

/-- A colour lies in cross domain `t` exactly when it is on shore `t`. -/
theorem finSumFinEquiv_mem_crossDomains (u : Fin l ⊕ Fin r) (t : Fin 2) :
    finSumFinEquiv u ∈ crossDomains l r t ↔ shoreOf u = t := by
  rcases u with a | b <;> fin_cases t <;>
    simp [crossDomains, PlanarHom.FixedRealRootRestrictions.Bipartite.domains, shoreOf,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- The symmetric block matrix, read through `finSumFinEquiv`, is the doubled table. -/
theorem symmetricBlock_finSumFinEquiv {K : Type} [Field K] (B : Fin l → Fin r → K)
    (u u' : Fin l ⊕ Fin r) :
    symmetricBlock B (finSumFinEquiv u) (finSumFinEquiv u') = doubleTable (Matrix.of B) u u' := by
  rcases u with a | b <;> rcases u' with a' | b' <;>
    simp [doubleTable, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- The doubled table vanishes between colours on the same shore. -/
theorem doubleTable_sameShore {K : Type} [Field K] (B : Fin l → Fin r → K) {u u' : Fin l ⊕ Fin r}
    (h : shoreOf u = shoreOf u') : doubleTable (Matrix.of B) u u' = 0 := by
  rcases u with a | b <;> rcases u' with a' | b' <;> simp_all [doubleTable, shoreOf]

/-- A live one-mark row tensor is a rooted plane unary on the
cross-shore language. -/
theorem sortedMarked_rooted (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    {f : (Fin 1 → Fin l ⊕ Fin r) → F.K}
    (hf : f ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 1 => (0 : Fin 2)))
    (live : ∃ x, f x ≠ 0) :
    ∃ (p e : ℕ) (G' : PlanarHom.MultiGraph (Unit ⊕ Fin p) (Fin e)) (privateTag : Fin p → Fin 2),
      G'.Planar ∧
      (∀ k, sidePolicies ((fun _ : Fin e => (0 : Fin 1)) k)
        (Sum.elim (fun _ => (0 : Fin 2)) privateTag (G'.src k))
        (Sum.elim (fun _ => (0 : Fin 2)) privateTag (G'.dst k))) ∧
      ∀ a : Fin l, f (fun _ => Sum.inl a) =
        rootedDomainUnary G' (fun _ => (0 : Fin 1)) privateTag
          (fun _ : Fin 1 => symmetricBlock B) (crossDomains l r) (Fin.castAdd r a) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  let s : Fin 1 ⊕ V → Fin 2 := Sum.elim (fun _ => 0) sort
  -- every edge joins opposite sorts, otherwise the tensor vanishes
  have cross : ∀ e, s (G.src e) ≠ s (G.dst e) := by
    intro e same
    obtain ⟨x, hx⟩ := live
    apply hx
    by_cases fits : ∀ i, shoreOf (x i) = s (.inl i)
    · rw [SymPlGH.typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
      refine Finset.sum_eq_zero fun fc _ => ?_
      by_cases good : ∀ v, shoreOf (fc v) = sort v
      · apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ e)
        apply doubleTable_sameShore
        have agree (w : Fin 1 ⊕ V) : shoreOf (Sum.elim x fc w) = s w := by
          rcases w with i | v
          · exact fits i
          · exact good v
        rw [agree, agree, same]
      · obtain ⟨v, hv⟩ := not_forall.mp good
        apply mul_eq_zero_of_left
        exact Finset.prod_eq_zero (Finset.mem_univ v) (by split_ifs with h; exacts [absurd h hv, rfl])
    · obtain ⟨i, hi⟩ := not_forall.mp fits
      exact SymPlGH.typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i hi
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let vmap : Fin 1 ⊕ V ≃ Unit ⊕ Fin (Fintype.card V) := Equiv.sumCongr finOneEquiv eV
  let privateTag : Fin (Fintype.card V) → Fin 2 := sort ∘ eV.symm
  have tagRead (w : Fin 1 ⊕ V) : Sum.elim (fun _ => (0 : Fin 2)) privateTag (vmap w) = s w := by
    rcases w with i | v
    · rfl
    · simp [vmap, privateTag, s]
  refine ⟨_, _, G.reindex vmap eE, privateTag,
    (MultiGraph.planar_reindex_iff G vmap eE).mpr ⟨D.drawing⟩, fun k => ?_, fun a => ?_⟩
  · change PlanarHom.TypedBipartiteContext.crossPolicy _ _
    simp only [MultiGraph.reindex, tagRead]
    exact cross _
  · have fits : ∀ i, shoreOf ((fun _ : Fin 1 => (Sum.inl a : Fin l ⊕ Fin r)) i) = s (.inl i) :=
      fun _ => rfl
    rw [SymPlGH.typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
    unfold rootedDomainUnary
    refine Fintype.sum_equiv (Equiv.arrowCongr eV finSumFinEquiv) _ _ fun fc => ?_
    have arrow : (Equiv.arrowCongr eV finSumFinEquiv) fc = finSumFinEquiv ∘ fc ∘ eV.symm := rfl
    rw [arrow]
    have elim (w : Fin 1 ⊕ V) : Sum.elim (fun _ => Fin.castAdd r a) (finSumFinEquiv ∘ fc ∘ eV.symm)
        (vmap w) = finSumFinEquiv (Sum.elim (fun _ => Sum.inl a) fc w) := by
      rcases w with i | v
      · simp [vmap, finSumFinEquiv_apply_left]
      · simp [vmap]
    congr 1
    · refine Fintype.prod_equiv eV _ _ fun v => ?_
      simp only [indicator, Function.comp_apply, Equiv.symm_apply_apply, privateTag,
        finSumFinEquiv_mem_crossDomains]
      by_cases h : shoreOf (fc v) = sort v <;> simp [s, h]
    · refine Fintype.prod_equiv eE _ _ fun e => ?_
      simp only [MultiGraph.reindex, Equiv.symm_apply_apply, elim, symmetricBlock_finSumFinEquiv]

end SymPlGH.Structure.Rectangular

namespace SymPlGH.Structure.Rectangular

open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Tools
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators ComplexConjugate Classical

variable {l r : ℕ}

/-- Every colour of cross domain 0 is a left colour. -/
theorem exists_row_of_mem_crossDomains {x : Fin (l + r)} (hx : x ∈ crossDomains l r 0) :
    ∃ a, x = Fin.castAdd r a := by
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective x
  rcases u with a | b
  · exact ⟨a, finSumFinEquiv_apply_left a⟩
  · exact absurd ((finSumFinEquiv_mem_crossDomains _ _).mp hx) (by simp [shoreOf])

/-- A table with a periodic lift has no zero entries. -/
theorem _root_.SymPlGH.Assembly.PeriodicLift.unit_ne_zero {D : Fin l → Fin r → ℂ}
    (P : PeriodicLift D) (x : Fin l) (y : Fin r) : D x y ≠ 0 := by
  intro zero
  have h := P.unit_norm x y
  rw [PeriodicLift.unit, zero, zero_div, norm_zero] at h
  exact zero_ne_one h

/-- **Theorem 26.1, sorted mode**: under nonhardness every one-mark row
unary of a sorted sheet has torsion ratios. -/
theorem sorted_unaryTest (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (Pl : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (notHard : ¬ IsTuringHard (EdgeProblem.sorted F B).member.2) :
    ∀ f ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 1 => (0 : Fin 2)),
      SymPlGH.HasTorsionRatios f := by
  let : CharZero F.K := F.charZero
  let ι := F.complexEmbedding
  let P0 := unmarkedPresentation F B
  intro f hf i j hi hj
  by_contra free
  have rowOf (p : Fin 1 → Fin l ⊕ Fin r) (hp : f p ≠ 0) : ∃ a, p = fun _ => Sum.inl a := by
    rcases hq : p 0 with a | y
    · exact ⟨a, funext fun k => by rw [Subsingleton.elim k 0, hq]⟩
    · exact absurd (rowTensors_zero hf p 0 y hq) hp
  obtain ⟨a, rfl⟩ := rowOf i hi
  obtain ⟨b, rfl⟩ := rowOf j hj
  obtain ⟨p, e, G', privateTag, plane, edges, read⟩ := sortedMarked_rooted F B hf ⟨_, hi⟩
  let u := rootedDomainUnary G' (fun _ => (0 : Fin 1)) privateTag
    (fun _ : Fin 1 => symmetricBlock B) (crossDomains l r)
  have readU (c : Fin l) : f (fun _ => Sum.inl c) = u (Fin.castAdd r c) := read c
  -- twin covariance of `u` on the rows
  have twins (c c' : Fin l) (same : Pl.rowClass c = Pl.rowClass c') :
      (u (Fin.castAdd r c) = 0 ↔ u (Fin.castAdd r c') = 0) ∧
        (u (Fin.castAdd r c) ≠ 0 → u (Fin.castAdd r c') ≠ 0 →
          IsOfFinOrder (u (Fin.castAdd r c) / u (Fin.castAdd r c'))) := by
    have hf' := hf
    obtain ⟨V, E, _, _, G, -, sort, hfG⟩ := hf'
    have tw := sorted_twin ι Pl G (Sum.elim (fun _ : Fin 1 => (0 : Fin 2)) sort)
      (fun _ => Sum.inl c) (fun _ => Sum.inl c') (fun _ => by simp [sClass, same])
    simp only [Fin.prod_univ_one] at tw
    have result := twin_torsion ι Pl.period_pos (sPhase_pow_period ι Pl _)
      (sPhase_pow_period ι Pl _) tw
    rw [← hfG, readU, readU] at result
    exact result
  have ui : u (Fin.castAdd r a) ≠ 0 := by rw [← readU]; exact hi
  have uj : u (Fin.castAdd r b) ≠ 0 := by rw [← readU]; exact hj
  have freeU : ¬ IsOfFinOrder (u (Fin.castAdd r a) / u (Fin.castAdd r b)) := by
    rw [← readU, ← readU]; exact free
  obtain ⟨v, nonneg, zeros, special, separated, torsion⟩ :=
    exists_separatingSpecialization u ui uj freeU
  -- the paid cross-shore language with `u` and its specialization
  let Dm := crossDomains l r
  let U := appendOne (Fin.elim0 : Fin 0 → Fin (l + r) → F.K) u
  let M := appendOne (fun _ : Fin 1 => symmetricBlock B) (fun x _ => u x)
  let Bp := appendOne sidePolicies (fun (x y : Fin 2) => x = 0 ∧ y = 0)
  let T := appendOne emptyPolicies (fun (x : Fin 2) => x = 0)
  have rowMem (c : Fin l) : Fin.castAdd r c ∈ Dm 0 := by
    rw [← finSumFinEquiv_apply_left, finSumFinEquiv_mem_crossDomains]; rfl
  have colMem (c : Fin r) : Fin.natAdd l c ∈ Dm 1 := by
    rw [← finSumFinEquiv_apply_right, finSumFinEquiv_mem_crossDomains]; rfl
  let : Nonempty (Dm 0) := ⟨⟨_, rowMem a⟩⟩
  have : Nonempty (Fin r) := Pl.nonempty_cols
  let : Nonempty (Dm 1) := ⟨⟨_, colMem (Classical.choice inferInstance)⟩⟩
  have paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) Dm Bp T
      publicInputBits.toFinEncoding (numberFieldEncoding P0.field.planarHomBasis).toFinEncoding
      (value P0.symmetricBlockPresentation) :=
    rootedDomainUnaryAppendStructuredFiniteQuery F.planarHomBasis G'
      (fun _ => 0) privateTag plane (fun _ : Fin 1 => symmetricBlock B) Fin.elim0 Dm
      sidePolicies emptyPolicies 0 edges (crossDomainProductQuery P0)
  let mark : Fin 1 := Fin.last 0
  have markRead : U mark = u := appendOne_aux _ _
  have matrixRead : M 0 = symmetricBlock B := appendOne_old _ _ (0 : Fin 1)
  let vK : Fin (l + r) → F.K := fun x => ((v x : ℚ) : F.K)
  have specialU : IsZeroPreservingSpecialization (U mark) vK := markRead ▸ special
  let append := domainUnaryAppendProductStructuredFiniteQuery F.planarHomBasis M U
    (fun _ => 1) Dm Bp T (T mark) vK mark (fun _ => id) specialU.1
    (hasProductMaps_of_specialization _ _ specialU)
  let U' := appendOne U vK
  let T' := appendOne T (T mark)
  let mark' : Fin 2 := Fin.last 1
  have markAt (x : Fin (l + r)) : U' mark' x = vK x := congrFun (appendOne_aux U vK) x
  have available : DomainProductQuery F.planarHomBasis M U' (fun _ => 1) Dm Bp T'
      publicInputBits.toFinEncoding (numberFieldEncoding P0.field.planarHomBasis).toFinEncoding
      (value P0.symmetricBlockPresentation) := paid.comp append
  have markPlaced' : T' mark' 0 := by
    change appendOne T (T mark) (Fin.last 1) 0
    rw [appendOne_aux]
    change appendOne emptyPolicies (fun (x : Fin 2) => x = 0) (Fin.last 0) 0
    rw [appendOne_aux]
  have placed : Bp 0 0 1 := by
    change appendOne sidePolicies (fun (x y : Fin 2) => x = 0 ∧ y = 0) (Fin.castAdd 1 0) 0 1
    rw [appendOne_old]
    exact (by decide : (0 : Fin 2) ≠ 1)
  let S := {x : Fin (l + r) // x ∈ Dm 0 ∧ U' mark' x ≠ 0}
  let eS := (Fintype.equivFin S).symm
  let w (k : Fin (Fintype.card S)) : ℝ := (v (eS k).val : ℝ)
  have weight (k : Fin (Fintype.card S)) : ι (U' mark' (eS k).val) = (w k : ℂ) := by
    rw [markAt]
    simp only [vK, w, map_ratCast, Complex.ofReal_ratCast]
  have neutral (k k' : Fin (Fintype.card S)) (related : ∃ c : ℂ, c ≠ 0 ∧ ∀ y : Dm 1,
      ι (M 0 (eS k).val y.val) = c * ι (M 0 (eS k').val y.val)) : w k = w k' := by
    obtain ⟨c, hc, rows⟩ := related
    obtain ⟨x, hx⟩ := exists_row_of_mem_crossDomains (eS k).property.1
    obtain ⟨x', hx'⟩ := exists_row_of_mem_crossDomains (eS k').property.1
    have same : Pl.rowClass x = Pl.rowClass x' :=
      Pl.rowClass_eq_of_proportional hc fun y => by
        have := rows ⟨_, colMem y⟩
        simp only [matrixRead, hx, hx', symmetricBlock_left_right] at this
        exact this
    obtain ⟨zeroIff, ratio⟩ := twins _ _ same
    simp only [w]
    congr 1
    rw [hx, hx']
    by_cases hz : u (Fin.castAdd r x) = 0
    · rw [(zeros _).mpr hz, (zeros _).mpr (zeroIff.mp hz)]
    · exact torsion _ _ hz (fun h0 => hz (zeroIff.mpr h0))
        (ratio hz (fun h0 => hz (zeroIff.mpr h0)))
  have zeroFree : ∀ (x : Dm 0) (y : Dm 1), M 0 x.val y.val ≠ 0 := by
    intro x y zero
    obtain ⟨c, hc⟩ := exists_row_of_mem_crossDomains x.property
    obtain ⟨d, hd⟩ : ∃ d, y.val = Fin.natAdd l d := by
      obtain ⟨u', hu⟩ := finSumFinEquiv.surjective y.val
      rcases u' with c' | d
      · exact absurd ((finSumFinEquiv_mem_crossDomains _ _).mp (hu ▸ y.property))
          (by simp [shoreOf])
      · exact ⟨d, by rw [← hu, finSumFinEquiv_apply_right]⟩
    rw [matrixRead, hc, hd, symmetricBlock_left_right] at zero
    exact Pl.unit_ne_zero c d (by rw [zero, map_zero])
  have constant := paidZeroFreeBlock_uniformProportionalRowUnary
    P0.symmetricBlockPresentation F M U' Dm Bp T' 0 mark' 0 1 placed markPlaced' zeroFree eS w
    weight (fun k => by simp only [w]; exact_mod_cast nonneg _) neutral available notHard
  have live (x : Fin (l + r)) (h : u x ≠ 0) : U' mark' x ≠ 0 := by
    rw [markAt]
    simp only [vK]
    exact_mod_cast fun h0 => h ((zeros x).mp h0)
  let ki := eS.symm ⟨_, rowMem a, live _ ui⟩
  let kj := eS.symm ⟨_, rowMem b, live _ uj⟩
  have equal := constant ki kj
  simp only [w, ki, kj, Equiv.apply_symm_apply] at equal
  exact separated (by exact_mod_cast equal)

/-- **`UnaryTestOfNonhard`** (Theorem 26.1, Lemmas 19.3 and 31.1 and Corollary 26.8, first
sentence), closed. -/
theorem unaryTestOfNonhard : UnaryTestOfNonhard := by
  intro S sheet nonhard
  cases S with
  | ordinary P =>
    obtain ⟨Lf⟩ := sheet
    exact ordinary_unaryTest P Lf nonhard
  | sorted F B =>
    obtain ⟨Pl⟩ := sheet
    exact sorted_unaryTest F B Pl nonhard

end SymPlGH.Structure.Rectangular
