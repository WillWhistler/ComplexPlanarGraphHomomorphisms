module

public import SymPlGH.Structure.Tools.Specialization
public import SymPlGH.Problem.Source.SourceDomainProductWord
public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch
public import SymPlGH.Problem.Source.SourceTypedTransposeGramBatch
public import SymPlGH.Problem.Flat.FlatGramUnitLevel
public import SymPlGH.Problem.Actual.ActualNeutralSchurUnary
public import PlanarHom.PlanarFaces
public import SymPlGH.Problem.Source.SourceDomainUnaryProductBatch
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

@[expose] public section

attribute [local simp] Function.swap

/-!
# Available labels of a paid typed language

Section 18: a finite list of available labels, built in
finitely many steps from a paid typed language, each step an oracle
reduction retaining the previous labels. `PaidLabels` is one such list
with its paid query; `Extends` says that every label (with its placement)
is retained; `Holds L N s t` says that `N` is a label of `L` placed from
domain tag `s` to domain tag `t`.

The steps, each returning an extension that holds the new label:

* `exists_spec`: a zero-preserving specialization (Section 18);
* `exists_mul`: the entrywise product of two labels at one placement;
* `exists_transpose`: the transpose, at the exchanged placement;
* `exists_path`: the two-edge path through a private vertex of tag `t`;
* `exists_mask`: the mask of the entries equal to one of a label with
  real entries in `[0, 1]` (Section 18, last operation);
* `exists_cap`: the column sum of a label over tag `t`, as a binary
  constant in its second argument;
* `isZeroPreservingSpecialization_of_complexHom`: a table whose complex
  image is the image of a label under a multiplicative map of `ℂ`
  fixing `0` is a zero-preserving specialization of it.
-/

noncomputable section

namespace SymPlGH.Structure.Rectangular

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Tools
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases PlanarHom.TypedGadgetAppend
open PlanarHom.ProductCompatibility PlanarHom.TypedBipartiteContext
open scoped BigOperators Classical Matrix

/-- A table whose complex image is the image of `A` under a
multiplicative map of `ℂ` fixing zero is a zero-preserving
specialization of `A`. -/
theorem isZeroPreservingSpecialization_of_complexHom {I K : Type} [Fintype I] [Field K]
    (ι : K →+* ℂ) (f : ℂ →*₀ ℂ) (A N : I → K) (hN : ∀ i, ι (N i) = f (ι (A i))) :
    IsZeroPreservingSpecialization A N := by
  refine ⟨fun i h => ι.injective (by rw [hN, h, map_zero, map_zero]), ?_⟩
  intro m n _ same
  apply ι.injective
  have read (k : I → ℕ) : ι (∏ i, N i ^ k i) = f (ι (∏ i, A i ^ k i)) := by
    simp only [map_prod, map_pow, hN]
  rw [read, read, same]

variable {hostColours q dt : ℕ} (P : Presentation hostColours) (F : ExactFieldPresentation)
  (D : Fin dt → Set (Fin q))

/-- A paid typed language: its binary and unary labels with placements
and the paid query to the public problem of `P`. -/
structure PaidLabels where
  b : ℕ
  M : Fin b → Matrix (Fin q) (Fin q) F.K
  Bp : Fin b → Fin dt → Fin dt → Prop
  u : ℕ
  U : Fin u → Fin q → F.K
  T : Fin u → Fin dt → Prop
  query : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D Bp T
    publicInputBits.toFinEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
    (value P)

variable {P F D}

namespace PaidLabels

/-- `N` is a label of `L` placed from tag `s` to tag `t`. -/
def Holds (L : PaidLabels P F D) (N : Matrix (Fin q) (Fin q) F.K) (s t : Fin dt) : Prop :=
  ∃ i, L.M i = N ∧ L.Bp i s t

/-- Every label of `L` is a label of `L'` with at least its placements. -/
def Extends (L L' : PaidLabels P F D) : Prop :=
  ∀ i, ∃ j, L'.M j = L.M i ∧ ∀ s t, L.Bp i s t → L'.Bp j s t

/-- Every paid label language extends itself. -/
theorem Extends.refl (L : PaidLabels P F D) : L.Extends L :=
  fun i => ⟨i, rfl, fun _ _ h => h⟩

/-- Extension of paid label languages is transitive. -/
theorem Extends.trans {L L' L'' : PaidLabels P F D} (h : L.Extends L') (h' : L'.Extends L'') :
    L.Extends L'' := by
  intro i
  obtain ⟨j, hj, pj⟩ := h i
  obtain ⟨k, hk, pk⟩ := h' j
  exact ⟨k, hk.trans hj, fun s t hp => pk s t (pj s t hp)⟩

/-- A label fact that holds in a language holds in every extension. -/
theorem Holds.mono {L L' : PaidLabels P F D} (h : L.Extends L') {N : Matrix (Fin q) (Fin q) F.K}
    {s t : Fin dt} (hN : L.Holds N s t) : L'.Holds N s t := by
  obtain ⟨i, rfl, hp⟩ := hN
  obtain ⟨j, hj, pj⟩ := h i
  exact ⟨j, hj, pj s t hp⟩

/-- Adding one label. -/
def append (L : PaidLabels P F D) (N : Matrix (Fin q) (Fin q) F.K)
    (allowed : Fin dt → Fin dt → Prop)
    (query : DomainProductQuery F.planarHomBasis (appendOne L.M N) L.U (fun _ => 1) D
      (appendOne L.Bp allowed) L.T publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)) :
    PaidLabels P F D :=
  ⟨L.b + 1, appendOne L.M N, appendOne L.Bp allowed, L.u, L.U, L.T, query⟩

/-- Appending a label extends the language. -/
theorem extends_append (L : PaidLabels P F D) (N : Matrix (Fin q) (Fin q) F.K)
    (allowed : Fin dt → Fin dt → Prop) (query) : L.Extends (L.append N allowed query) :=
  fun i => ⟨Fin.castAdd 1 i, appendOne_old _ _ _, fun s t h => by
    change appendOne L.Bp allowed (Fin.castAdd 1 i) s t
    rw [appendOne_old]; exact h⟩

/-- An appended paid label holds at allowed domains. -/
theorem holds_append (L : PaidLabels P F D) (N : Matrix (Fin q) (Fin q) F.K)
    (allowed : Fin dt → Fin dt → Prop) (query) {s t : Fin dt} (h : allowed s t) :
    (L.append N allowed query).Holds N s t :=
  ⟨Fin.last L.b, appendOne_aux _ _, by
    change appendOne L.Bp allowed (Fin.last L.b) s t
    rw [appendOne_aux]; exact h⟩

/-- Lemma 18.2: a zero-preserving specialization of a label is available at
the same placement. -/
theorem exists_spec (L : PaidLabels P F D) {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}
    (h : L.Holds N s t) (N' : Matrix (Fin q) (Fin q) F.K)
    (special : IsZeroPreservingSpecialization (fun p : Fin q × Fin q => N p.1 p.2)
      (fun p => N' p.1 p.2)) :
    ∃ L' : PaidLabels P F D, L.Extends L' ∧ L'.Holds N' s t := by
  obtain ⟨i, rfl, hp⟩ := h
  have query := domainAppendSpecializedProductStructuredFiniteQuery F.planarHomBasis L.M L.U
    (fun _ => 1) D L.Bp L.T (fun _ : Fin 1 => N') (fun _ => i) (fun x y => x = s ∧ y = t)
    (fun _ x y h => by rcases h with ⟨rfl, rfl⟩; exact hp)
    (fun _ x y zero => special.1 (x, y) zero)
    (fun _ => hasProductMaps_of_specialization _ _ special) L.query
  have one : (fun x y => ∏ k : Fin 1, (fun _ : Fin 1 => N') k x y) = N' := by
    funext x y
    simp
  rw [one] at query
  exact ⟨L.append N' _ query, L.extends_append _ _ _, L.holds_append _ _ _ ⟨rfl, rfl⟩⟩

/-- The entrywise product of two labels with one placement. -/
theorem exists_mul (L : PaidLabels P F D) {N₁ N₂ : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}
    (h₁ : L.Holds N₁ s t) (h₂ : L.Holds N₂ s t) :
    ∃ L' : PaidLabels P F D, L.Extends L' ∧
      L'.Holds (fun x y => N₁ x y * N₂ x y) s t := by
  obtain ⟨i₁, rfl, hp₁⟩ := h₁
  obtain ⟨i₂, rfl, hp₂⟩ := h₂
  let old : Fin 2 → Fin L.b := ![i₁, i₂]
  have query := domainAppendSpecializedProductStructuredFiniteQuery F.planarHomBasis L.M L.U
    (fun _ => 1) D L.Bp L.T (fun k => L.M (old k)) old (fun x y => x = s ∧ y = t)
    (fun k x y h => by
      rcases h with ⟨rfl, rfl⟩
      fin_cases k
      · exact hp₁
      · exact hp₂)
    (fun _ _ _ zero => zero)
    (fun _ => hasProductMaps_of_specialization _ _ (IsZeroPreservingSpecialization.refl _))
    L.query
  have two : (fun x y => ∏ k : Fin 2, (fun k => L.M (old k)) k x y) =
      fun x y => L.M i₁ x y * L.M i₂ x y := by
    funext x y
    simp [Fin.prod_univ_two, old]
  rw [two] at query
  exact ⟨L.append _ _ query, L.extends_append _ _ _, L.holds_append _ _ _ ⟨rfl, rfl⟩⟩

/-- The transpose of a label, at the exchanged placement. -/
theorem exists_transpose (L : PaidLabels P F D) {N : Matrix (Fin q) (Fin q) F.K}
    {s t : Fin dt} (h : L.Holds N s t) :
    ∃ L' : PaidLabels P F D, L.Extends L' ∧ L'.Holds Nᵀ t s := by
  obtain ⟨i, rfl, hp⟩ := h
  have query := L.query.comp (SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery
    F.planarHomBasis L.M L.U D L.Bp L.T i s)
  exact ⟨L.append _ _ query, L.extends_append _ _ _, L.holds_append _ _ _ hp⟩

/-- The cross Gram path interaction sums the two tables over the leaf domain. -/
theorem coloredDomainInteraction_crossGramPath {K : Type} [Field K] {b : ℕ}
    (M : Fin b → Matrix (Fin q) (Fin q) K) (a c : Fin b) (leaf : Fin dt) (i j : Fin q) :
    coloredDomainInteraction crossGramPath ![a, c] (fun _ : Fin 1 => leaf) M D i j =
      ∑ z, indicator (D leaf) z * (M a i z * M c z j) := by
  unfold coloredDomainInteraction
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q))
  intro η
  simp [crossGramPath, TwoTerminal.reindexInternal,
    MultiGraph.reindex, TwoTerminal.twoEdgePath, TwoTerminal.extend, Fin.prod_univ_succ,
    Equiv.funUnique, Equiv.piUnique, finTwoEquiv, Equiv.ofUnique]

/-- The two-edge path: a label from `s` to `t` followed by a label from
`t` to `s`, summed over the middle colour in the domain of `t`. -/
theorem exists_path (L : PaidLabels P F D) {N₁ N₂ : Matrix (Fin q) (Fin q) F.K}
    {s t : Fin dt} (h₁ : L.Holds N₁ s t) (h₂ : L.Holds N₂ t s) :
    ∃ L' : PaidLabels P F D, L.Extends L' ∧
      L'.Holds (fun i j => ∑ z, indicator (D t) z * (N₁ i z * N₂ z j)) s s := by
  obtain ⟨i₁, rfl, hp₁⟩ := h₁
  obtain ⟨i₂, rfl, hp₂⟩ := h₂
  have query := L.query.comp (coloredAppendStructuredFiniteQuery_on_domains F.planarHomBasis
    crossGramPath ![i₁, i₂] (fun _ => t) crossGramPath_planar L.M L.U D L.Bp L.T
    (fun x y => x = s ∧ y = s) s
    (by
      intro x y h k
      obtain ⟨rfl, rfl⟩ := h
      fin_cases k
      · simpa [crossGramPath, TwoTerminal.reindexInternal, MultiGraph.reindex,
          TwoTerminal.twoEdgePath, TwoTerminal.extend, finTwoEquiv] using hp₁
      · simpa [crossGramPath, TwoTerminal.reindexInternal, MultiGraph.reindex,
          TwoTerminal.twoEdgePath, TwoTerminal.extend, finTwoEquiv] using hp₂)
    (fun i j => ∑ z, indicator (D t) z * (L.M i₁ i z * L.M i₂ z j))
    (fun _ _ _ i _ j _ => coloredDomainInteraction_crossGramPath L.M i₁ i₂ t i j))
  exact ⟨L.append _ _ query, L.extends_append _ _ _, L.holds_append _ _ _ ⟨rfl, rfl⟩⟩

/-- Lemma 18.3, the mask of the entries equal to one, for a label whose
complex entries are real in `[0, 1]`. -/
theorem exists_mask (L : PaidLabels P F D) {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}
    (h : L.Holds N s t)
    (range : ∀ p : Fin q × Fin q, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      F.complexEmbedding (N p.1 p.2) = (r : ℂ)) :
    ∃ L' : PaidLabels P F D, L.Extends L' ∧
      L'.Holds (fun x y => SymPlGH.TwoSorted.unitValueMask (N x y)) s t := by
  obtain ⟨i, rfl, hp⟩ := h
  have query := L.query.comp (domainBinaryAppendProductStructuredFiniteQuery F.planarHomBasis
    L.M L.U (fun _ => 1) D L.Bp L.T (fun x y => x = s ∧ y = t)
    (fun x y => SymPlGH.TwoSorted.unitValueMask (L.M i x y)) i
    (fun x y h => by rcases h with ⟨rfl, rfl⟩; exact hp)
    (fun x y zero => by simp only [zero, SymPlGH.TwoSorted.unitValueMask_zero])
    (SymPlGH.TwoSorted.unitValueMask_hasProductMaps F.complexEmbedding
      (fun p : Fin q × Fin q => L.M i p.1 p.2) range))
  exact ⟨L.append _ _ query, L.extends_append _ _ _, L.holds_append _ _ _ ⟨rfl, rfl⟩⟩

/-- One edge from the root to a private vertex. -/
def rootEdge : PlanarHom.MultiGraph (Unit ⊕ Fin 1) (Fin 1) where
  src _ := .inl ()
  dst _ := .inr 0

private def rootEdgeVertex : Bool ⊕ Empty ≃ Unit ⊕ Fin 1 where
  toFun
    | .inl false => .inl ()
    | .inl true => .inr 0
    | .inr v => v.elim
  invFun
    | .inl _ => .inl false
    | .inr _ => .inl true
  left_inv := by
    rintro ((_ | _) | v)
    · rfl
    · rfl
    · exact v.elim
  right_inv := by
    rintro (_ | i)
    · rfl
    · rw [Subsingleton.elim i 0]

/-- The root edge is planar. -/
theorem rootEdge_planar : rootEdge.Planar := by
  let iso : MultiGraph.IncidenceEquiv (TwoTerminal.singleEdge : TwoTerminal Empty PUnit.{1})
      rootEdge :=
    { vertex := rootEdgeVertex
      edge := Equiv.ofUnique _ _
      src_eq := fun _ => rfl
      dst_eq := fun _ => rfl }
  exact iso.planar_iff.mp TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget.planar

/-- `f` is a unary label of `L` placed at tag `s`. -/
def HoldsU (L : PaidLabels P F D) (f : Fin q → F.K) (s : Fin dt) : Prop :=
  ∃ j, L.U j = f ∧ L.T j s

/-- The cap of the second end of a label over the domain of `t`: the
column sum is a new unary label at tag `s`, and a binary label at
placement `(s, s)` constant in its second argument. -/
theorem exists_cap (L : PaidLabels P F D) {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}
    (h : L.Holds N s t) [Nonempty (D s)] :
    ∃ L' : PaidLabels P F D, L.Extends L' ∧
      L'.Holds (fun x _ => ∑ y, indicator (D t) y * N x y) s s ∧
      L'.HoldsU (fun x => ∑ y, indicator (D t) y * N x y) s := by
  obtain ⟨i, rfl, hp⟩ := h
  have query := SymPlGH.TwoSorted.rootedDomainUnaryAppendStructuredFiniteQuery
    F.planarHomBasis rootEdge (fun _ => i) (fun _ => t) rootEdge_planar L.M L.U D L.Bp L.T s
    (fun _ => hp) L.query
  have value : SymPlGH.TwoSorted.rootedDomainUnary rootEdge (fun _ => i) (fun _ => t) L.M D =
      fun x => ∑ y, indicator (D t) y * L.M i x y := by
    funext x
    unfold SymPlGH.TwoSorted.rootedDomainUnary
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)) _ _ fun η => by
      simp [rootEdge, Equiv.funUnique]
  rw [value] at query
  let L' : PaidLabels P F D := ⟨L.b + 1, _, _, L.u + 1, _, _, query⟩
  refine ⟨L', fun j => ⟨Fin.castAdd 1 j, appendOne_old _ _ _, fun s' t' h => ?_⟩,
    ⟨Fin.last L.b, appendOne_aux _ _, ?_⟩, ⟨Fin.last L.u, appendOne_aux _ _, ?_⟩⟩
  · change appendOne L.Bp _ (Fin.castAdd 1 j) s' t'
    rw [appendOne_old]; exact h
  · change appendOne L.Bp (fun x y => x = s ∧ y = s) (Fin.last L.b) s s
    rw [appendOne_aux]; exact ⟨rfl, rfl⟩
  · change appendOne L.T (· = s) (Fin.last L.u) s
    rw [appendOne_aux]

/-- Lemma 18.2 for a unary label: a zero-preserving specialization of a
unary label is a unary label at the same tag. -/
theorem exists_specU (L : PaidLabels P F D) {f : Fin q → F.K} {s : Fin dt} (h : L.HoldsU f s)
    (f' : Fin q → F.K) (special : IsZeroPreservingSpecialization f f') :
    ∃ L' : PaidLabels P F D, L.Extends L' ∧ L'.HoldsU f' s := by
  obtain ⟨j, rfl, hp⟩ := h
  have query := L.query.comp (domainUnaryAppendProductStructuredFiniteQuery F.planarHomBasis
    L.M L.U (fun _ => 1) D L.Bp L.T (· = s) f' j (fun tag h => h ▸ hp) special.1
    (hasProductMaps_of_specialization _ _ special))
  let L' : PaidLabels P F D := ⟨L.b, L.M, L.Bp, L.u + 1, _, _, query⟩
  refine ⟨L', fun i => ⟨i, rfl, fun _ _ h => h⟩, ⟨Fin.last L.u, appendOne_aux _ _, ?_⟩⟩
  change appendOne L.T (· = s) (Fin.last L.u) s
  rw [appendOne_aux]

end PaidLabels

end SymPlGH.Structure.Rectangular
