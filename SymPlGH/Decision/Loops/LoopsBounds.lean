module

public import SymPlGH.Decision.Loops.LoopFactors

/-!
# The finite list of loop graphs and the loop bounds (Section 44)

Section 44: for a bound independent of `𝒞`, all rectangular position sets of the indicated sizes are listed, with
sets of between one and `k` vertices in total partitioned into nonempty parts indexed by the positions, the
bijections of the moves and all subsets of the formal loops of length at most `ℓ`, closed under inversion.
`retainedGraphs k ℓ` lists the graphs with at most `k` rows, columns and vertices and duplicate-free relator lists
of loops of length at most `ℓ`; every graph passing the checks with at most `k` vertices is equivalent
(`LoopGraph.Equiv`: equal after removing duplicate relators) to one of them. `LoopsBounds` collects the facts of
Section 44 used by the graded certificate: the list, and at every base vertex the cyclic factors of the loop group
with orders at most `facBound k ℓ`, generator loops of length at most `genBound k ℓ`, normal exponent vectors, and
derivations of length at most `Nbound k ℓ |w|` for trivial loops.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

/-- The graph with duplicate relators removed. -/
def dedup (g : LoopGraph) : LoopGraph := { g with rels := g.rels.dedup }

/-- Two loop graphs are equivalent when the first is the second with duplicate relators removed. -/
def Equiv (g' g : LoopGraph) : Prop := g' = g.dedup

end LoopGraph

open Classical in
/-- The formal loops of length at most `ℓ` over the letters of a rectangle and vertex set. -/
noncomputable def shortLoops (hL hR nv ℓ : ℕ) : Finset (List (Fin nv × (Fin hL × Fin hR) × Bool)) :=
  (Finset.range (ℓ + 1)).biUnion fun i => Finset.univ.image fun f : Fin i → Fin nv × (Fin hL × Fin hR) × Bool =>
    List.ofFn f

/-- The duplicate-free lists of formal loops of length at most `ℓ`. -/
noncomputable def relLists (hL hR nv ℓ : ℕ) : List (List (List (Fin nv × (Fin hL × Fin hR) × Bool))) :=
  (shortLoops hL hR nv ℓ).powerset.toList.flatMap fun F => F.toList.permutations

/-- **The retained graphs** (Section 44). -/
noncomputable def retainedGraphs (k ℓ : ℕ) : List LoopGraph :=
  (List.range (k + 1)).flatMap fun hL => (List.range (k + 1)).flatMap fun hR =>
    (List.range (k + 1)).flatMap fun nv =>
      (Finset.univ : Finset (Fin nv → Fin hL × Fin hR)).toList.flatMap fun part =>
        (Finset.univ : Finset (Fin hL × Fin hR → Fin nv → Fin nv)).toList.flatMap fun edge =>
          (relLists hL hR nv ℓ).map fun rels => ⟨hL, hR, nv, part, edge, rels⟩

/-- Every relation of length at most `ℓ` occurs in the enumeration `shortLoops`. -/
theorem mem_shortLoops {hL hR nv ℓ : ℕ} {r : List (Fin nv × (Fin hL × Fin hR) × Bool)} (h : r.length ≤ ℓ) :
    r ∈ shortLoops hL hR nv ℓ := by
  classical
  simp only [shortLoops, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨r.length, by omega, fun i => r.get i, List.ofFn_get r⟩

/-- Every list of distinct relators of length at most `ℓ` is listed. -/
theorem mem_relLists {hL hR nv ℓ : ℕ} {rels : List (List (Fin nv × (Fin hL × Fin hR) × Bool))}
    (hnd : rels.Nodup) (h : ∀ r ∈ rels, r.length ≤ ℓ) : rels ∈ relLists hL hR nv ℓ := by
  classical
  simp only [relLists, List.mem_flatMap, Finset.mem_toList, Finset.mem_powerset, List.mem_permutations]
  refine ⟨rels.toFinset, fun r hr => mem_shortLoops (h r (List.mem_toFinset.1 hr)), ?_⟩
  exact (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).2 fun r => by simp

/-- **Every checked graph is in the list** (Section 44). -/
theorem retainedGraphs_complete {k ℓ : ℕ} {g : LoopGraph} (hk : g.nv ≤ k) (hpos : 0 < g.nv)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) (hc : g.Checks) : g.dedup ∈ retainedGraphs k ℓ := by
  classical
  have hpos' := LoopGraph.card_pos_le hc
  have hL : 0 < g.hL := Fin.pos (g.part ⟨0, hpos⟩).1
  have hR : 0 < g.hR := Fin.pos (g.part ⟨0, hpos⟩).2
  have hLk : g.hL ≤ k := by
    have := Nat.le_mul_of_pos_right g.hL hR; omega
  have hRk : g.hR ≤ k := by
    have := Nat.le_mul_of_pos_left g.hR hL; omega
  simp only [retainedGraphs, List.mem_flatMap, List.mem_range, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_map]
  exact ⟨g.hL, by omega, g.hR, by omega, g.nv, by omega, g.part, g.edge, g.rels.dedup,
    mem_relLists (List.nodup_dedup _) fun r hr => hℓ r (List.mem_dedup.1 hr), rfl⟩

/-- **The bounds of Section 44** used by the graded certificate. -/
def LoopsBounds : Prop :=
  (∀ k ℓ (g : LoopGraph), g.nv ≤ k → 0 < g.nv → (∀ r ∈ g.rels, r.length ≤ ℓ) → g.Checks →
    ∃ g' ∈ retainedGraphs k ℓ, g'.Equiv g) ∧
  ∀ k ℓ (g : LoopGraph) (b : Fin g.nv), g.nv ≤ k → (∀ r ∈ g.rels, r.length ≤ ℓ) → g.Checks →
    ∃ (fac : List ℕ) (gens : List (List g.Letter)) (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ LoopGraph.facBound k ℓ) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ LoopGraph.genBound k ℓ) ∧
      (∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1) ∧
      (∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
        (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0) ∧
      (∀ w w', g.Path b b w → g.Path b b w' →
        ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') [])) ∧
      (∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
        ∃ M ≤ LoopGraph.Nbound k ℓ w.length, g.StepIn b b M w [])

/-- **The bounds of Section 44 hold.** -/
theorem loopsBounds : LoopsBounds :=
  ⟨fun _ _ _ hk hpos hℓ hc => ⟨_, retainedGraphs_complete hk hpos hℓ hc, rfl⟩,
    fun _ _ _ b hk hℓ hc => by
      obtain ⟨fac, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := LoopGraph.exists_loopFactors hc b hk hℓ
      exact ⟨fac, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

section Primrec

open SymPlGH.Algorithm

/-- `LoopGraph.facBound` is primitive recursive as a function of the tuple of its arguments. -/
theorem facBound_primrec : Primrec fun p : ℕ × ℕ => LoopGraph.facBound p.1 p.2 := by
  unfold LoopGraph.facBound
  exact primrec₂_natPow.comp (Primrec.nat_max.comp Primrec.snd (Primrec.const 1))
    (primrec₂_natPow.comp Primrec.fst (Primrec.const 2))

/-- `genB` is primitive recursive in its arguments. -/
theorem genB_primrec' {α : Type} [Primcodable α] {f₁ f₂ : α → ℕ} (h₁ : Primrec f₁) (h₂ : Primrec f₂) :
    Primrec fun a => genB (f₁ a) (f₂ a) := by
  unfold genB
  have hp := primrec₂_natPow.comp h₂ h₁
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp h₁ h₂) (Primrec.nat_mul.comp h₁ hp))
    (Primrec.nat_mul.comp h₁ (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp h₁
      (Primrec.nat_add.comp hp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h₁ (Primrec.nat_mul.comp h₁ hp))
        h₂)))))

/-- `LoopGraph.genBound` is primitive recursive as a function of the tuple of its arguments. -/
theorem genBound_primrec : Primrec fun p : ℕ × ℕ => LoopGraph.genBound p.1 p.2 := by
  unfold LoopGraph.genBound
  exact Primrec.nat_mul.comp (genB_primrec' (primrec₂_natPow.comp Primrec.fst (Primrec.const 2))
    (Primrec.nat_max.comp Primrec.snd (Primrec.const 1))) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)

end Primrec

end SymPlGH.Decision.Loops
