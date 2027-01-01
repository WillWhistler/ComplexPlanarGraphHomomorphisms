module

public import SymPlGH.Problem.Rooted.RootedMixedClassFiniteQuery

/-!
# Two root classes selected by probes glued at both roots

See Section 32 (the restriction of a plane CSP to one block
by rooted interpolation: the colours are partitioned by equality of all rooted
instance values, a separating rooted test is chosen for each pair of different
parts, and a bounded number of each test is glued), in the form needed for a
cabled variable, which is pinned on its two strands at once.

An input carries two roots. A probe is an input of the same language with its
own two roots; it is glued to the host by two bridges, one between the first
roots and one between the second roots (`attachPair`). With bridges reading
the equality of the classes `cls₀`, `cls₁` of their ends, the total value of a
host with a word of probes is the sum over pairs of root classes of the pinned
value of the host times the product of the pinned values of the probes
(`evaluate_attachPairWord_eq_pairMoments`). Since the probes are drawn from the
inputs themselves, equal probe profiles give equal pinned values, and the
moment grid recovers the pinned value at one pair of classes from finitely
many total values (`rootedPairMixedFiniteQueryOn`). The promise of the queried
graphs is a parameter, closed under the attachment of probe words; this is
where planarity of the gluing enters.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedRootedPair

open SymPlGH.IsingAmbient
open SymPlGH.GHStatement (ComponentMomentGrid componentProbeMoment componentMomentRecover
  componentMomentRecover_ofFn fp_componentMomentRecover)
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {C I₀ I₁ K : Type} [Fintype C] [Field K] {b : ℕ}

/-! ### Gluing a probe at two roots -/

/-- The template of a probe glued at two roots: the boundary vertices `0`, `1`
are joined by the two bridges to the two roots of the probe. -/
def pairTemplate (probe : MixedCode) (p₀ p₁ : Fin probe.vertices) (bridge₀ bridge₁ : Fin b) :
    Template where
  boundary := 2
  privateCount := probe.vertices
  edges := (0, 2 + p₀.val, bridge₀.val) :: (1, 2 + p₁.val, bridge₁.val) ::
    probe.edges.map (fun e => (2 + e.1, 2 + e.2.1, e.2.2))
  unaries := []

/-- The pair template is valid. -/
theorem pairTemplate_valid (probe : MixedCode) (valid : probe.Valid b 0) (p₀ p₁ : Fin probe.vertices)
    (bridge₀ bridge₁ : Fin b) : (pairTemplate probe p₀ p₁ bridge₀ bridge₁).code.Valid b 0 := by
  constructor
  · intro edge member
    simp only [pairTemplate, Template.code, List.mem_cons, List.mem_map] at member
    rcases member with rfl | rfl | ⟨e, he, rfl⟩
    · exact ⟨by change 0 < 2 + probe.vertices; omega, Nat.add_lt_add_left p₀.isLt 2, bridge₀.isLt⟩
    · exact ⟨by change 1 < 2 + probe.vertices; omega, Nat.add_lt_add_left p₁.isLt 2, bridge₁.isLt⟩
    · have bounds := valid.1 e he
      exact ⟨Nat.add_lt_add_left bounds.1 2, Nat.add_lt_add_left bounds.2.1 2, bounds.2.2⟩
  · simp [pairTemplate, Template.code]

/-- **The probe glued at the two roots `host.1` of the host.** -/
def attachPair (probe : MixedCode) (p₀ p₁ : Fin probe.vertices) (bridge₀ bridge₁ : Fin b)
    (host : (ℕ × ℕ) × MixedCode) : MixedCode :=
  attachTemplate (pairTemplate probe p₀ p₁ bridge₀ bridge₁) host.2 [host.1.1, host.1.2]

/-- Attaching a probe at two roots adds the probe's vertices to the host. -/
@[simp] theorem attachPair_vertices (probe : MixedCode) (p₀ p₁ : Fin probe.vertices)
    (bridge₀ bridge₁ : Fin b) (host : (ℕ × ℕ) × MixedCode) :
    (attachPair probe p₀ p₁ bridge₀ bridge₁ host).vertices = host.2.vertices + probe.vertices := rfl

/-- Attaching a valid probe to a valid host at two roots gives a valid code. -/
theorem attachPair_valid (probe : MixedCode) (valid : probe.Valid b 0) (p₀ p₁ : Fin probe.vertices)
    (bridge₀ bridge₁ : Fin b) (host : MixedCode) (hostValid : host.Valid b 0)
    (r₀ r₁ : Fin host.vertices) :
    (attachPair probe p₀ p₁ bridge₀ bridge₁ ((r₀.val, r₁.val), host)).Valid b 0 :=
  attachTemplate_valid _ _ _ (pairTemplate_valid probe valid p₀ p₁ bridge₀ bridge₁) hostValid rfl
    (by simp)

omit [Fintype C] in
private theorem factor_pairTemplate {R : Type} [CommSemiring R]
    (probe : MixedCode) (valid : probe.Valid b 0) (p₀ p₁ : Fin probe.vertices) (bridge₀ bridge₁ : Fin b)
    (M : Fin b → Matrix C C R) (outer : Fin 2 → C) (assignment : Fin probe.vertices → C) :
    factor (pairTemplate probe p₀ p₁ bridge₀ bridge₁).code M (Fin.elim0 : Fin 0 → C → R)
      (mergeColor outer assignment) =
      M bridge₀ (outer 0) (assignment p₀) *
        (M bridge₁ (outer 1) (assignment p₁) * binaryWeight probe M assignment) := by
  simp only [factor, pairTemplate, Template.code, List.map_cons, List.map_map,
    List.map_nil, List.prod_nil, List.prod_cons, mul_one, binaryWeight]
  congr 1
  · have bounds : 0 < 2 + probe.vertices ∧ 2 + (p₀ : ℕ) < 2 + probe.vertices ∧ (bridge₀ : ℕ) < b :=
      ⟨by omega, Nat.add_lt_add_left p₀.isLt 2, bridge₀.isLt⟩
    simp only [MixedCode.binaryValue, dite_eq_left bounds]
    exact congrArg₂ (M bridge₀) (mergeColor_left outer assignment 0)
      (mergeColor_right outer assignment p₀)
  congr 1
  · have bounds : 1 < 2 + probe.vertices ∧ 2 + (p₁ : ℕ) < 2 + probe.vertices ∧ (bridge₁ : ℕ) < b :=
      ⟨by omega, Nat.add_lt_add_left p₁.isLt 2, bridge₁.isLt⟩
    simp only [MixedCode.binaryValue, dite_eq_left bounds]
    exact congrArg₂ (M bridge₁) (mergeColor_left outer assignment 1)
      (mergeColor_right outer assignment p₁)
  · apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    have old := valid.1 e he
    have bounds : 2 + e.1 < 2 + probe.vertices ∧ 2 + e.2.1 < 2 + probe.vertices ∧ e.2.2 < b :=
      ⟨Nat.add_lt_add_left old.1 2, Nat.add_lt_add_left old.2.1 2, old.2.2⟩
    simp only [Function.comp_apply, MixedCode.binaryValue, dite_eq_left bounds, dite_eq_left old]
    exact congrArg₂ (M ⟨e.2.2, old.2.2⟩)
      (mergeColor_right outer assignment ⟨e.1, old.1⟩)
      (mergeColor_right outer assignment ⟨e.2.1, old.2.1⟩)

omit [Fintype C] in
private theorem factor_eq_binaryWeight' {R : Type} [CommSemiring R] (g : MixedCode)
    (M : Fin b → Matrix C C R) (assignment : Fin g.vertices → C) :
    factor g M (Fin.elim0 : Fin 0 → C → R) assignment = binaryWeight g M assignment := by
  have unit : (fun occ => MixedCode.unaryValue g.vertices 0 (Fin.elim0 : Fin 0 → C → R)
      assignment occ) = fun _ => 1 := by
    funext occ
    simp [MixedCode.unaryValue]
  simp [factor, binaryWeight, unit]

/-- The weight of a merged assignment of a glued probe factors into the host,
the two bridge entries and the probe. -/
theorem binaryWeight_attachPair_mergeColor {R : Type} [CommSemiring R]
    (probe : MixedCode) (valid : probe.Valid b 0) (p₀ p₁ : Fin probe.vertices) (bridge₀ bridge₁ : Fin b)
    (host : MixedCode) (hostValid : host.Valid b 0) (r₀ r₁ : Fin host.vertices)
    (M : Fin b → Matrix C C R) (assignment : Fin host.vertices → C) (colours : Fin probe.vertices → C) :
    binaryWeight (attachPair probe p₀ p₁ bridge₀ bridge₁ ((r₀.val, r₁.val), host)) M
        (mergeColor assignment colours) =
      binaryWeight host M assignment *
        (M bridge₀ (assignment r₀) (colours p₀) *
          (M bridge₁ (assignment r₁) (colours p₁) * binaryWeight probe M colours)) := by
  let template := pairTemplate probe p₀ p₁ bridge₀ bridge₁
  have width : [r₀.val, r₁.val].length = template.boundary := rfl
  have sites : ∀ v ∈ [r₀.val, r₁.val], v < host.vertices := by simp
  refine (factor_eq_binaryWeight'
    (attachTemplate template host [r₀.val, r₁.val]) M (mergeColor assignment colours)).symm.trans ?_
  refine (factor_attachTemplate template host [r₀.val, r₁.val]
    (pairTemplate_valid probe valid p₀ p₁ bridge₀ bridge₁) hostValid width sites
    M Fin.elim0 assignment colours).trans ?_
  exact congrArg₂ (· * ·) (factor_eq_binaryWeight' host M assignment)
    (factor_pairTemplate probe valid p₀ p₁ bridge₀ bridge₁ M
      (portsColor template [r₀.val, r₁.val] width sites assignment) colours)

/-! ### Pinned values at two roots -/

/-- The value of a mixed code with its two roots in the classes `s`. -/
def atPair (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁) (s : I₀ × I₁)
    (g : MixedCode) (r₀ r₁ : Fin g.vertices) : K :=
  ∑ colour : Fin g.vertices → C,
    if cls₀ (colour r₀) = s.1 ∧ cls₁ (colour r₁) = s.2 then binaryWeight g M colour else 0

/-- Both roots lie among the vertices of a valid code. -/
def pairValid (b : ℕ) (p : (ℕ × ℕ) × MixedCode) : Prop :=
  p.2.Valid b 0 ∧ p.1.1 < p.2.vertices ∧ p.1.2 < p.2.vertices

/-- The pinned value of an input with two roots (zero off the roots). -/
def rootedPairValue (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁) (s : I₀ × I₁)
    (input : (ℕ × ℕ) × MixedCode) : K :=
  if h : input.1.1 < input.2.vertices ∧ input.1.2 < input.2.vertices then
    atPair M cls₀ cls₁ s input.2 ⟨input.1.1, h.1⟩ ⟨input.1.2, h.2⟩ else 0

/-- A probe with two roots. -/
structure PairProbe (b : ℕ) where
  code : MixedCode
  valid : code.Valid b 0
  root₀ : Fin code.vertices
  root₁ : Fin code.vertices

/-- Glue the probes of a word one after the other at the same two roots. -/
def attachPairWord (word : List (PairProbe b)) (bridge₀ bridge₁ : Fin b)
    (host : (ℕ × ℕ) × MixedCode) : MixedCode :=
  word.foldl (fun current probe =>
    attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁ (host.1, current)) host.2

/-- Attaching a pair word does not decrease the vertex count. -/
theorem attachPairWord_vertices_ge (word : List (PairProbe b)) (bridge₀ bridge₁ : Fin b)
    (roots : ℕ × ℕ) (host : MixedCode) :
    host.vertices ≤ (attachPairWord word bridge₀ bridge₁ (roots, host)).vertices := by
  induction word generalizing host with
  | nil => exact le_rfl
  | cons probe rest ih =>
      exact (Nat.le_add_right _ _).trans (ih (attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁
        (roots, host)))

/-- Attaching a pair word keeps the code valid. -/
theorem attachPairWord_valid (word : List (PairProbe b)) (bridge₀ bridge₁ : Fin b)
    (host : MixedCode) (hostValid : host.Valid b 0) (r₀ r₁ : Fin host.vertices) :
    (attachPairWord word bridge₀ bridge₁ ((r₀.val, r₁.val), host)).Valid b 0 := by
  induction word generalizing host with
  | nil => exact hostValid
  | cons probe rest ih =>
      exact ih _ (attachPair_valid probe.code probe.valid probe.root₀ probe.root₁ bridge₀ bridge₁ host
        hostValid r₀ r₁) ⟨r₀.val, r₀.isLt.trans_le (Nat.le_add_right _ _)⟩
        ⟨r₁.val, r₁.isLt.trans_le (Nat.le_add_right _ _)⟩

variable (M : Fin b → Matrix C C K) (cls₀ : C → I₀) (cls₁ : C → I₁) (bridge₀ bridge₁ : Fin b)
  (scale₀ scale₁ : K)
  (read₀ : ∀ x y, M bridge₀ x y = if cls₀ x = cls₀ y then scale₀ else 0)
  (read₁ : ∀ x y, M bridge₁ x y = if cls₁ x = cls₁ y then scale₁ else 0)

include read₀ read₁ in
/-- Attaching a pair probe multiplies the pair-restricted value by the probe value. -/
theorem atPair_attachPair (host : MixedCode) (hostValid : host.Valid b 0) (r₀ r₁ : Fin host.vertices)
    (probe : PairProbe b) (s : I₀ × I₁) :
    atPair M cls₀ cls₁ s (attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁ ((r₀.val, r₁.val), host))
        (Fin.castAdd probe.code.vertices r₀) (Fin.castAdd probe.code.vertices r₁) =
      atPair M cls₀ cls₁ s host r₀ r₁ *
        (scale₀ * scale₁ * atPair M cls₀ cls₁ s probe.code probe.root₀ probe.root₁) := by
  let joined := attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁ ((r₀.val, r₁.val), host)
  let term (colour : Fin (host.vertices + probe.code.vertices) → C) :=
    if cls₀ (colour (Fin.castAdd probe.code.vertices r₀)) = s.1 ∧
        cls₁ (colour (Fin.castAdd probe.code.vertices r₁)) = s.2 then
      binaryWeight joined M colour else 0
  change (∑ colour, term colour) = _
  unfold atPair
  rw [sum_mergeColor term, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro hostColour _
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro probeColour _
  change (if cls₀ (mergeColor hostColour probeColour (Fin.castAdd probe.code.vertices r₀)) = s.1 ∧
      cls₁ (mergeColor hostColour probeColour (Fin.castAdd probe.code.vertices r₁)) = s.2 then
    binaryWeight joined M (mergeColor hostColour probeColour) else 0) = _
  rw [mergeColor_left, mergeColor_left, binaryWeight_attachPair_mergeColor probe.code probe.valid
    probe.root₀ probe.root₁ bridge₀ bridge₁ host hostValid r₀ r₁ M hostColour probeColour, read₀, read₁]
  by_cases k₀ : cls₀ (hostColour r₀) = s.1 <;> by_cases k₁ : cls₁ (hostColour r₁) = s.2
  · by_cases o₀ : cls₀ (probeColour probe.root₀) = s.1 <;> by_cases o₁ : cls₁ (probeColour probe.root₁) = s.2
    · simp only [k₀, k₁, o₀, o₁, and_self, ↓reduceIte]
      ring
    · simp only [k₀, k₁, o₀, o₁, and_self, and_false, ↓reduceIte, Ne.symm o₁]
      ring
    · simp only [k₀, k₁, o₀, o₁, and_self, false_and, ↓reduceIte, Ne.symm o₀]
      ring
    · simp only [k₀, k₁, o₀, o₁, and_self, ↓reduceIte, Ne.symm o₀]
      ring
  all_goals simp_all

include read₀ read₁ in
/-- Attaching a pair word multiplies the pair-restricted value by the word value. -/
theorem atPair_attachPairWord (word : List (PairProbe b)) (host : MixedCode) (hostValid : host.Valid b 0)
    (r₀ r₁ : Fin host.vertices) (s : I₀ × I₁) :
    atPair M cls₀ cls₁ s (attachPairWord word bridge₀ bridge₁ ((r₀.val, r₁.val), host))
        ⟨r₀.val, r₀.isLt.trans_le (attachPairWord_vertices_ge word bridge₀ bridge₁ _ host)⟩
        ⟨r₁.val, r₁.isLt.trans_le (attachPairWord_vertices_ge word bridge₀ bridge₁ _ host)⟩ =
      atPair M cls₀ cls₁ s host r₀ r₁ *
        (word.map fun p => scale₀ * scale₁ * atPair M cls₀ cls₁ s p.code p.root₀ p.root₁).prod := by
  induction word generalizing host with
  | nil => simp [attachPairWord]
  | cons probe rest ih =>
      let next := attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁ ((r₀.val, r₁.val), host)
      have nextValid : next.Valid b 0 :=
        attachPair_valid probe.code probe.valid probe.root₀ probe.root₁ bridge₀ bridge₁ host hostValid r₀ r₁
      have step := ih next nextValid (Fin.castAdd probe.code.vertices r₀) (Fin.castAdd probe.code.vertices r₁)
      refine step.trans ?_
      rw [atPair_attachPair M cls₀ cls₁ bridge₀ bridge₁ scale₀ scale₁ read₀ read₁ host hostValid r₀ r₁ probe s]
      simp [mul_assoc]

/-- The graph value is the sum of the pair-restricted values. -/
theorem value_sum_pairs [Fintype I₀] [Fintype I₁] (g : MixedCode) (valid : g.Valid b 0)
    (r₀ r₁ : Fin g.vertices) :
    g.evaluate valid M Fin.elim0 (fun _ => 1) = ∑ s : I₀ × I₁, atPair M cls₀ cls₁ s g r₀ r₁ := by
  rw [evaluate_eq_sum_binaryWeight]
  unfold atPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro colour _
  symm
  rw [Finset.sum_eq_single (cls₀ (colour r₀), cls₁ (colour r₁))]
  · exact ite_eq_left ⟨rfl, rfl⟩
  · intro s _ different
    refine ite_eq_right fun h => different ?_
    exact Prod.ext h.1.symm h.2.symm
  · simp

include read₀ read₁ in
/-- **The total values of a host with probe words are the moments of its
pinned values at the pairs of root classes.** -/
theorem evaluate_attachPairWord_eq_pairMoments [Fintype I₀] [Fintype I₁] (word : List (PairProbe b))
    (host : MixedCode) (hostValid : host.Valid b 0) (r₀ r₁ : Fin host.vertices) :
    totalEvaluation M Fin.elim0 (fun _ => 1) (attachPairWord word bridge₀ bridge₁ ((r₀.val, r₁.val), host)) =
      ∑ s : I₀ × I₁, atPair M cls₀ cls₁ s host r₀ r₁ *
        (word.map fun p => scale₀ * scale₁ * atPair M cls₀ cls₁ s p.code p.root₀ p.root₁).prod := by
  have valid := attachPairWord_valid word bridge₀ bridge₁ host hostValid r₀ r₁
  rw [totalEvaluation_valid _ _ _ _ valid,
    value_sum_pairs M cls₀ cls₁ _ valid
      ⟨r₀.val, r₀.isLt.trans_le (attachPairWord_vertices_ge word bridge₀ bridge₁ _ host)⟩
      ⟨r₁.val, r₁.isLt.trans_le (attachPairWord_vertices_ge word bridge₀ bridge₁ _ host)⟩]
  apply Finset.sum_congr rfl
  intro s _
  exact atPair_attachPairWord M cls₀ cls₁ bridge₀ bridge₁ scale₀ scale₁ read₀ read₁ word host hostValid r₀ r₁ s

end SymPlGH.MixedRootedPair
