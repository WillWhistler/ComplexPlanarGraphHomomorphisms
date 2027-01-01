module

public import PlanarHom.PrescribedDomains

/-!
# Plane graphs over piecewise labels on two shores

The colours carry a shore `tag : C → Fin 2`. Every label `M j` reads, on each
pair of shores `(s, t)`, as one of four pieces (`PieceKind`): zero, the
identity, a label `N i` of a fixed language, or a Hadamard power `N i ^ p`
(`KindSpec`). The value of a binary graph over `M` is the sum, over the shore
assignments `τ` of its vertices, of the values with every vertex `v`
restricted to the shore `τ v` (`evaluate_eq_sum_restricted`). For one `τ`:

* if some edge reads the zero piece, or reads the identity piece across
  different shores, the restricted value is zero (`restricted_eq_zero`);
* otherwise (`Live`) it is the restricted value of the graph whose edges are
  rewritten piece by piece (`relabel`): a placed edge keeps its endpoints with
  the label of `N`, a power edge becomes `p` parallel edges of that label
  (none when `p = 0`), and an identity edge gets the extra label `a`, read as
  the identity (`restricted_relabel`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.ShoreRewrite

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open scoped BigOperators Classical

variable {C R : Type} [Fintype C] [DecidableEq C] [CommSemiring R] {a b : ℕ}

/-- The four pieces of a label on one pair of shores. -/
inductive PieceKind (a : ℕ) where
  | zero : PieceKind a
  | identity : PieceKind a
  | placed (i : Fin a) : PieceKind a
  | power (i : Fin a) (p : ℕ) : PieceKind a

/-- The table of a piece. -/
def pieceTable (N : Fin a → Matrix C C R) : PieceKind a → Matrix C C R
  | .zero => 0
  | .identity => 1
  | .placed i => N i
  | .power i p => fun x y => N i x y ^ p

/-- Every label reads, on each pair of shores, as its piece. -/
def KindSpec (tag : C → Fin 2) (M : Fin b → Matrix C C R) (N : Fin a → Matrix C C R)
    (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) : Prop :=
  ∀ j x y, M j x y = pieceTable N (kind j (tag x) (tag y)) x y

/-- The shore domains. -/
def shoreDomains (tag : C → Fin 2) : Fin 2 → Set C := fun s => {x | tag x = s}

/-- The language with the identity appended as the label `a`. -/
def extTables (N : Fin a → Matrix C C R) : Fin (a + 1) → Matrix C C R :=
  fun i => if h : i.val < a then N ⟨i.val, h⟩ else 1

/-- The rewrite of one edge at the shore assignment `τ`. -/
def rewriteEdge (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2)
    (e : ℕ × (ℕ × ℕ)) : List (ℕ × (ℕ × ℕ)) :=
  if h : e.2.2 < b then
    match kind ⟨e.2.2, h⟩ (τ e.1) (τ e.2.1) with
    | .zero => []
    | .identity => [(e.1, (e.2.1, a))]
    | .placed i => [(e.1, (e.2.1, i.val))]
    | .power i p => List.replicate p (e.1, (e.2.1, i.val))
  else []

/-- **The rewritten graph** at the shore assignment `τ`. -/
def relabel (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2) (g : MixedCode) :
    MixedCode :=
  ⟨g.vertices, g.edges.flatMap (rewriteEdge kind τ), g.unaries⟩

/-- No edge reads the zero piece, and identity pieces stay on one shore. -/
def Live (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2) (g : MixedCode) : Prop :=
  ∀ e ∈ g.edges, ∀ h : e.2.2 < b, kind ⟨e.2.2, h⟩ (τ e.1) (τ e.2.1) ≠ .zero ∧
    (kind ⟨e.2.2, h⟩ (τ e.1) (τ e.2.1) = .identity → τ e.1 = τ e.2.1)

/-- Relabelling a valid graph by pieces gives a valid graph over the labels with the identity
    appended. -/
theorem relabel_valid (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2)
    {g : MixedCode} {u : ℕ} (hg : g.Valid b u) : (relabel kind τ g).Valid (a + 1) u := by
  refine ⟨fun e he => ?_, hg.2⟩
  obtain ⟨e₀, he₀, hmem⟩ := List.mem_flatMap.mp he
  obtain ⟨h1, h2, h3⟩ := hg.1 e₀ he₀
  simp only [rewriteEdge, h3, dite_true] at hmem
  split at hmem
  · simp at hmem
  · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨h1, h2, by simp⟩
  · simp only [List.mem_singleton] at hmem; subst hmem
    exact ⟨h1, h2, by simp only; omega⟩
  · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hmem
    exact ⟨h1, h2, by simp only; omega⟩

omit [DecidableEq C] in
/-- **The sum over shore assignments.** -/
theorem evaluate_eq_sum_restricted (tag : C → Fin 2) (M : Fin b → Matrix C C R) {u : ℕ}
    (U : Fin u → C → R) (w : C → R) (g : MixedCode) (hg : g.Valid b u) :
    g.evaluate hg M U w =
      ∑ τ : Fin g.vertices → Fin 2, evaluateRestricted g hg M U w (shoreDomains tag) τ := by
  unfold evaluate evaluateRestricted
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (fun v => tag (σ v))]
  · exact (ite_eq_left (fun v => (rfl : tag (σ v) = tag (σ v)))).symm
  · intro τ _ hτ
    refine ite_eq_right fun hall => ?_
    exact absurd (funext fun v => (hall v).symm) hτ
  · simp

section Restricted

variable (tag : C → Fin 2) (M : Fin b → Matrix C C R) (N : Fin a → Matrix C C R)
  (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (spec : KindSpec tag M N kind)
  (τ : ℕ → Fin 2) {u : ℕ} (U : Fin u → C → R) (w : C → R)
omit [Fintype C] [DecidableEq C] in
private theorem prod_map_flatMap {α β : Type} (f : α → List β) (h : β → R) (l : List α) :
    ((l.flatMap f).map h).prod = (l.map fun x => ((f x).map h).prod).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

omit [Fintype C] [DecidableEq C] in
private theorem binaryValue_eq {n : ℕ} {b' : ℕ} (M' : Fin b' → Matrix C C R) (σ : Fin n → C)
    (e : ℕ × (ℕ × ℕ)) (h : e.1 < n ∧ e.2.1 < n ∧ e.2.2 < b') :
    binaryValue n b' M' σ e = M' ⟨e.2.2, h.2.2⟩ (σ ⟨e.1, h.1⟩) (σ ⟨e.2.1, h.2.1⟩) := by
  simp only [binaryValue, h.1, h.2.1, h.2.2, and_self, ↓reduceDIte]

include spec

omit [Fintype C] in
/-- One edge under an assignment respecting the shores. -/
theorem binaryValue_rewrite {n : ℕ} (σ : Fin n → C) (hσ : ∀ v, tag (σ v) = τ v.val)
    (e : ℕ × (ℕ × ℕ)) (h : e.1 < n ∧ e.2.1 < n ∧ e.2.2 < b)
    (live : kind ⟨e.2.2, h.2.2⟩ (τ e.1) (τ e.2.1) ≠ .zero) :
    binaryValue n b M σ e = ((rewriteEdge kind τ e).map (binaryValue n (a + 1) (extTables N) σ)).prod := by
  have hv : binaryValue n b M σ e = pieceTable N (kind ⟨e.2.2, h.2.2⟩ (τ e.1) (τ e.2.1))
      (σ ⟨e.1, h.1⟩) (σ ⟨e.2.1, h.2.1⟩) := by
    rw [binaryValue_eq M σ e h, spec, hσ, hσ]
  rw [hv, rewriteEdge]
  simp only [h.2.2, ↓reduceDIte]
  generalize kind ⟨e.2.2, h.2.2⟩ (τ e.1) (τ e.2.1) = k at live ⊢
  cases k with
  | zero => exact absurd rfl live
  | identity =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [binaryValue_eq (extTables N) σ (e.1, (e.2.1, a)) ⟨h.1, h.2.1, by simp⟩]
    simp [extTables, pieceTable]
  | placed i =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [binaryValue_eq (extTables N) σ (e.1, (e.2.1, i.val)) ⟨h.1, h.2.1, by simp⟩]
    simp [extTables, pieceTable]
  | power i p =>
    simp only [List.map_replicate, List.prod_replicate]
    rw [binaryValue_eq (extTables N) σ (e.1, (e.2.1, i.val)) ⟨h.1, h.2.1, by simp⟩]
    simp [extTables, pieceTable]

/-- **The restricted value of a live shore assignment** is that of the
rewritten graph. -/
theorem restricted_relabel (g : MixedCode) (hg : g.Valid b u) (live : Live kind τ g) :
    evaluateRestricted g hg M U w (shoreDomains tag) (fun v => τ v.val) =
      evaluateRestricted (relabel kind τ g) (relabel_valid kind τ hg) (extTables N) U w
        (shoreDomains tag) (fun v => τ v.val) := by
  unfold evaluateRestricted
  dsimp only [relabel]
  refine Finset.sum_congr rfl fun σ _ => ?_
  show (if Allowed (shoreDomains tag) (fun v : Fin g.vertices => τ v.val) σ then _ else 0) =
    (if Allowed (shoreDomains tag) (fun v : Fin g.vertices => τ v.val) σ then _ else 0)
  split_ifs with hA
  · congr 2
    have hσ : ∀ v, tag (σ v) = τ v.val := hA
    rw [prod_map_flatMap]
    congr 1
    refine List.map_congr_left fun e he => ?_
    exact binaryValue_rewrite tag M N kind spec τ σ hσ e (hg.1 e he) (live e he (hg.1 e he).2.2).1
  · rfl

/-- **A shore assignment that is not live contributes zero.** -/
theorem restricted_eq_zero (g : MixedCode) (hg : g.Valid b u) (dead : ¬ Live kind τ g) :
    evaluateRestricted g hg M U w (shoreDomains tag) (fun v => τ v.val) = 0 := by
  unfold evaluateRestricted
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases hA : Allowed (shoreDomains tag) (fun v : Fin g.vertices => τ v.val) σ
  · rw [ite_eq_left hA]
    have hσ : ∀ v, tag (σ v) = τ v.val := hA
    simp only [Live, not_forall] at dead
    obtain ⟨e, he, h3, hbad⟩ := dead
    have h := hg.1 e he
    have zero : binaryValue g.vertices b M σ e = 0 := by
      rw [binaryValue_eq M σ e h, spec, hσ, hσ]
      by_cases hz : kind ⟨e.2.2, h3⟩ (τ e.1) (τ e.2.1) = .zero
      · rw [hz]; rfl
      · have hid : kind ⟨e.2.2, h3⟩ (τ e.1) (τ e.2.1) = .identity ∧ τ e.1 ≠ τ e.2.1 := by
          by_contra hn
          exact hbad ⟨hz, fun hi => by by_contra hne; exact hn ⟨hi, hne⟩⟩
        rw [hid.1]
        simp only [pieceTable, Matrix.one_apply]
        refine ite_eq_right fun heq => hid.2 ?_
        have := congrArg tag heq
        rwa [hσ, hσ] at this
    have : (g.edges.map (binaryValue g.vertices b M σ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨e, he, zero⟩)
    rw [this, mul_zero, zero_mul]
  · rw [ite_eq_right hA]

end Restricted

end SymPlGH.Hardness.Sorted.ShoreRewrite
