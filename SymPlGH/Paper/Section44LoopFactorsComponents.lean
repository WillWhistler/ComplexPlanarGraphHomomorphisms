module

public import SymPlGH.Paper.LoopGenerators.ShortLoops
public import SymPlGH.Decision.Compile.Bal.OddCol.CompBridge

/-!
# The cyclic factors of the loop groups of the components (Table 45.bounds, row 20)

The loop group at a vertex `b` has at most as many cyclic factors as there are edges of the component of `b` outside
a spanning tree (`exists_loopFactors_shortC`, Section 44.4 Step 4), hence at most `|R_b| · #positions` where `R_b`
is the component (`SpanTree.card_CE_le`). Over vertices in pairwise distinct components the components are
disjoint, so all factors together are at most `nv · #positions ≤ nv²` (`sum_card_R_le`). At the actual graph, a path
between the vertices of two simple units joins them in the graph of nonzero cut letters and chains
(`fullGraph_reachable_of_path`), so the chosen units of distinct components lie at vertices with no path between
them.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph} {b : Fin g.nv}

open Classical in
/-- **The edges of a component outside a spanning tree** are at most the vertices of the component times the
positions. -/
theorem SpanTree.card_CE_le (T : SpanTree g b) : T.CE.card ≤ T.R.card * (g.hL * g.hR) := by
  classical
  have h : T.CE ⊆ T.R ×ˢ (Finset.univ : Finset g.Pos) := by
    intro e he
    simp only [SpanTree.CE, Finset.mem_filter] at he
    exact Finset.mem_product.2 ⟨he.2.2, Finset.mem_univ _⟩
  refine (Finset.card_le_card h).trans ?_
  rw [Finset.card_product, Finset.card_univ]
  simp

/-- **Spanning trees at vertices without paths between them have disjoint vertex sets, whose sizes sum to at most
`nv`.** -/
theorem sum_card_R_le {N : ℕ} (bs : Fin N → Fin g.nv) (T : ∀ j, SpanTree g (bs j))
    (hsep : ∀ j j' (w : List g.Letter), g.Path (bs j) (bs j') w → j = j') :
    ∑ j, (T j).R.card ≤ g.nv := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) fun j => (T j).R := by
    intro j _ j' _ hjj
    refine Finset.disjoint_left.2 fun x hx hx' => hjj ?_
    exact hsep j j' _ (Path.append ((T j).path x hx) (Path.inv ((T j').path x hx')))
  rw [← Finset.card_biUnion hdisj]
  exact (Finset.card_le_univ _).trans (by simp)

/-- **The cyclic factors of the loop group at `b` with generating loops of at most `2k (k² + k² c)` arrows, at most
the edges of the component outside the spanning tree** (Section 44.4 Step 4): `exists_loopFactors_short` with the
count of the factors bounded by the coordinate edges of its spanning tree. -/
theorem exists_loopFactors_shortC (hc : g.Checks) (b : Fin g.nv) {k ℓ : ℕ} (hk : g.nv ≤ k)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) :
    ∃ (fac : List ℕ) (gens : List (List g.Letter)) (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ facBound k ℓ) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ genLoopShort k ℓ) ∧
      (∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1) ∧
      (∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
        (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0) ∧
      (∀ w w', g.Path b b w → g.Path b b w' →
        ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') [])) ∧
      (∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
        ∃ M ≤ Nbound k ℓ w.length, g.StepIn b b M w []) ∧
      (∀ f ∈ fac, f ≠ 1) ∧
      (∀ w i, |normal w i| ≤ (normBound k ℓ : ℤ) * (w.length + 1)) ∧
      ∃ (T : SpanTree g b) (gm : (Fin g.nv × g.Pos → ℤ) → Fin fac.length → ℤ), fac.length ≤ T.CE.card ∧
        (∀ w, normal w = gm (T.cnt w)) ∧ (∀ v, T.InL v → ∀ i, gm v i % (fac.get i : ℤ) = 0) ∧
        ∀ v v' i, (gm (fun e => v e + v' e) i - (gm v i + gm v' i)) % (fac.get i : ℤ) = 0 := by
  classical
  obtain ⟨T⟩ := exists_spanTree b
  set ℓ' := max ℓ 1
  have hℓ1 : 1 ≤ ℓ' := le_max_right ℓ 1
  have hrow : ∀ i, ∑ j, |T.RC i j| ≤ (ℓ' : ℤ) := by
    intro i
    simp only [SpanTree.RC]
    rw [T.sum_CE (fun e => |T.row (g.rels.dedup.get i) e|)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans ?_
    refine (T.sum_abs_row _).trans ?_
    have := hℓ _ (List.mem_dedup.1 (List.get_mem g.rels.dedup i))
    exact_mod_cast this.trans (le_max_left ℓ 1)
  obtain ⟨s, a, G, φ, hs, ha, hG, hker, hadd, hsub, hgen, hφb⟩ := exists_factors_short T.RC hℓ1 hrow
  have hlen : (List.ofFn a).length = s := List.length_ofFn
  have hCE : T.CE.card ≤ k ^ 2 := by
    have h1 : T.CE.card ≤ Fintype.card (Fin g.nv × g.Pos) := Finset.card_le_univ _
    rw [card_edge] at h1
    have h2 := Nat.mul_le_mul hk ((card_pos_le hc).trans hk)
    rw [sq]; omega
  have hget : ∀ i : Fin (List.ofFn a).length, (List.ofFn a).get i = a (Fin.cast hlen i) := fun i => by
    rw [List.get_ofFn]
  refine ⟨List.ofFn a, List.ofFn fun i => T.gw (G i), fun w i => φ (T.vecC w) (Fin.cast hlen i),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 9
  · -- the normal coordinates are bounded
    intro w i
    have h1 := hφb (T.vecC w) (Fin.cast hlen i)
    have h2 := T.sum_abs_vecC_le w
    have hP : (ℓ' : ℤ) ^ T.CE.card ≤ (ℓ' : ℤ) ^ (k ^ 2) := by
      exact_mod_cast Nat.pow_le_pow_right hℓ1 hCE
    have hC : (cfB T.CE.card ℓ' : ℤ) ≤ (cfB (k ^ 2) ℓ' : ℤ) := by exact_mod_cast cfB_mono hℓ1 hCE
    have hC0 : (0 : ℤ) ≤ (cfB (k ^ 2) ℓ' : ℤ) := Nat.cast_nonneg _
    have hsum : 0 ≤ ∑ j, |T.vecC w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hw : (0 : ℤ) ≤ w.length := Nat.cast_nonneg _
    have hnb : (normBound k ℓ : ℤ) = (ℓ' : ℤ) ^ (k ^ 2) + (cfB (k ^ 2) ℓ' : ℤ) := by
      have e : normBound k ℓ = ℓ' ^ (k ^ 2) + cfB (k ^ 2) ℓ' := rfl
      rw [e]; push_cast; ring
    have hP0 : (0 : ℤ) ≤ (ℓ' : ℤ) ^ (k ^ 2) := by positivity
    calc |φ (T.vecC w) (Fin.cast hlen i)|
        ≤ (ℓ' : ℤ) ^ T.CE.card + (cfB T.CE.card ℓ' : ℤ) * ∑ j, |T.vecC w j| := h1
      _ ≤ (ℓ' : ℤ) ^ (k ^ 2) + (cfB (k ^ 2) ℓ' : ℤ) * w.length :=
          add_le_add hP (mul_le_mul hC h2 hsum hC0)
      _ ≤ (normBound k ℓ : ℤ) * (w.length + 1) := by
          rw [hnb]; nlinarith
  · -- the normal map on the counts of the spanning tree
    refine ⟨T, fun v i => φ (fun j => v (T.eC.symm j).1) (Fin.cast hlen i), by rw [hlen]; exact hs,
      fun w => rfl, ?_, ?_⟩
    · intro v hv i
      obtain ⟨c, hcv⟩ := hv
      have hmem : ∃ c' : Fin g.rels.dedup.length → ℤ, ∀ j,
          (fun j => v (T.eC.symm j).1) j = ∑ i', c' i' * T.RC i' j := ⟨c, fun j => hcv _⟩
      rw [hget]
      exact (hker _).2 hmem (Fin.cast hlen i)
    · intro v v' i
      rw [hget]
      exact hadd _ _ _
  · rw [hlen]; exact hs.trans hCE
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact (ha i).2.trans (Nat.pow_le_pow_right hℓ1 hCE)
  · simp
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    refine ⟨T.path_gw _, (T.length_gw _).trans ?_⟩
    have h1 : (∑ j, |G i j|).toNat ≤ genShort T.CE.card ℓ' := by
      have := hG i; omega
    calc (∑ j, |G i j|).toNat * (2 * g.nv) ≤ genShort T.CE.card ℓ' * (2 * g.nv) := Nat.mul_le_mul_right _ h1
      _ ≤ genShort (k ^ 2) ℓ' * (2 * k) := Nat.mul_le_mul (genShort_mono hCE) (by omega)
      _ = genLoopShort k ℓ := (genLoopShort_eq k ℓ).symm
  · intro i
    have hi : i.1 < (List.ofFn fun i => T.gw (G i)).length := by simpa [hlen] using (Fin.cast hlen i).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
    funext i'
    have : (⟨i.1, by simpa using hi⟩ : Fin s) = Fin.cast hlen i := rfl
    rw [this]
    dsimp only
    rw [T.vecC_gw, hgen]
    simp only [Pi.single_apply, Fin.cast_inj]
  · intro w w' hw hw' i
    rw [hget]
    dsimp only
    rw [T.vecC_append]
    exact hadd _ _ _
  · intro w w' hw hw'
    have hww : g.Path b b (w ++ g.inv w') := Path.append hw (Path.inv hw')
    rw [T.trivial_iff hc hww, T.InL_iff (T.fst_mem hww T.b_mem), T.vecC_append, T.vecC_inv, ← sub_eq_add_neg,
      ← hker]
    simp only [hget]
    rw [forall_cast_iff hlen (fun j => (φ (T.vecC w) j - φ (T.vecC w') j) % (a j : ℤ) = 0)]
    refine forall_congr' fun j => ?_
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (hsub (T.vecC w) (T.vecC w') j)]
  · intro w hw h
    have h' : ∀ j, φ (T.vecC w) j % (a j : ℤ) = 0 := by
      intro j
      have := h (Fin.cast hlen.symm j)
      simpa [hget] using this
    have hin := (T.InL_iff (T.fst_mem hw T.b_mem)).2 ((hker _).1 h')
    obtain ⟨M, hM, hst⟩ := SpanTree.StepLe.nbound T hc hk hℓ hw hin
    exact ⟨M, hM, hst⟩
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact (ha i).1

end LoopGraph

end SymPlGH.Decision.Loops

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d)

/-- Simple units joined by nonzero cut chains are joined in the graph of nonzero cut letters and chains. -/
theorem fullGraph_reachable_of_chain {i j : Fin Us.m} (h : (L.chainGraph Us).Reachable i j) :
    (fullGraph L Us).Reachable i j := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih =>
    obtain ⟨hne, s, hs⟩ := hadj
    exact (SimpleGraph.Adj.reachable (G := fullGraph L Us) ⟨hne, .chn _ s _, rfl, rfl, hs⟩).trans ih

theorem fullGraph_reachable_of_cls {i j : Fin Us.m} (h : L.cls Us i = L.cls Us j) :
    (fullGraph L Us).Reachable i j :=
  fullGraph_reachable_of_chain L Us ((L.cls_eq_iff Us).1 h)

/-- The units of a vertex and of its image under a corner map are joined in the graph of nonzero cut letters and
chains. -/
theorem fullGraph_reachable_edge (c : Fin hL × Fin hR) (x : Fin (L.nv Us)) {i j : Fin Us.m}
    (hi : L.cls Us i = x) (hj : L.cls Us j = L.edge Us c x) : (fullGraph L Us).Reachable i j := by
  have h1 : (fullGraph L Us).Reachable i (L.rep Us x) :=
    fullGraph_reachable_of_cls L Us (by rw [hi, L.cls_rep])
  have h2 : (fullGraph L Us).Reachable (L.edgeUnit Us c (L.rep Us x)) j :=
    fullGraph_reachable_of_cls L Us hj.symm
  have h3 : (fullGraph L Us).Reachable (L.rep Us x) (L.edgeUnit Us c (L.rep Us x)) := by
    by_cases he : L.rep Us x = L.edgeUnit Us c (L.rep Us x)
    · rw [← he]
    · refine SimpleGraph.Adj.reachable (SimpleGraph.Adj.symm (G := fullGraph L Us) ⟨Ne.symm he, .ltr _ true _, rfl, rfl,
        (L.edgeUnit_spec Us c (L.rep Us x)).2⟩)
  exact h1.trans (h3.trans h2)

/-- **A path of the graph of the corner maps joins the units of its ends** in the graph of nonzero cut letters and
chains. -/
theorem fullGraph_reachable_of_path {R : L.RelList Us} : ∀ {x y : Fin (L.nv Us)} (w : List (L.graphR Us R).Letter),
    (L.graphR Us R).Path x y w → ∀ {i j : Fin Us.m}, L.cls Us i = x → L.cls Us j = y →
      (fullGraph L Us).Reachable i j
  | x, y, [], h, i, j, hi, hj => fullGraph_reachable_of_cls L Us (by rw [hi, hj]; exact h)
  | x, y, a :: w, h, i, j, hi, hj => by
    obtain ⟨hs, hp⟩ : (L.graphR Us R).src a = x ∧ (L.graphR Us R).Path ((L.graphR Us R).tgt a) y w := h
    have ih := fullGraph_reachable_of_path w hp (i := L.rep Us ((L.graphR Us R).tgt a)) (j := j)
      (L.cls_rep Us _) hj
    refine SimpleGraph.Reachable.trans ?_ ih
    obtain ⟨x0, c, sg⟩ := a
    cases sg
    · -- the reverse letter: from `edge c x0` to `x0`
      simp only [LoopGraph.src, LoopGraph.tgt, Bool.false_eq_true, ite_false] at hs ⊢
      exact (fullGraph_reachable_edge L Us c x0 (i := L.rep Us x0) (j := i) (L.cls_rep Us x0)
        (by rw [hi, ← hs])).symm
    · simp only [LoopGraph.src, LoopGraph.tgt, ite_true] at hs ⊢
      exact fullGraph_reachable_edge L Us c x0 (by rw [hi, hs]) (L.cls_rep Us _)

end SymPlGH.Decision.Compile.Bal.OddCol
