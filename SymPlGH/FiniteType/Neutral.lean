module

public import SymPlGH.FiniteType.Basic
public import SymPlGH.FiniteType.Overlap
public import SymPlGH.Problem.Binary.BinaryFiniteType
public import SymPlGH.Problem.NumberFieldRoots
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphParity
public import PlanarHom.RankOne

/-!
# The single boundary criterion for physical finite raw type

See Section 7.

The criterion compares FRT of a physical sheet with flatness of its
two-mark tables at **connected, cofacial, distinct marks of the chosen
shore, each of degree exactly `h`** (`OrdinaryExactFlat`,
`SortedExactFlat`; in sorted mode the chosen shore is the row shore
`0`, transpose the edge to choose the other). Flatness means torsion
ratios of nonzero entries (`SymPlGH.HasTorsionRatios`).

The array part is proved here completely:

* `hasTorsionRatios_of_finite_powerRays`: finitely many rays of the
  positive entrywise powers give torsion ratios (parallel powers).
* `rays_of_encoding`: if every tensor at a boundary is one of finitely
  many fixed linear images of degree-one word tensors, and the two
  binary readings at every cap of every comparison of two such words
  are actual exact-degree tables up to a complex scalar, then flatness of
  the exact-degree tables gives finitely many rays, with the cardinality
  bound of Corollary 7.12.

The plane constructions of Sections 6 and 7 enter as three explicitly
stated propositions: `OrdinaryPowers`/`SortedPowers` (parallel copies at
the two marks), `OrdinaryEncoding`/`SortedEncoding` (the two injective
maps of Lemma 7.6 composed with the class pullback of Section 6, written with a
linear left inverse), and `OrdinaryReadings`/`SortedReadings` (both
readings of each cap of a comparison are actual neutral tables of
connected graphs with marks of degree exactly `h`, after the bundle
join and the reset of Lemma 7.5). Neither nonhardness nor an evaluator is
used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped Classical Matrix

section Graph

/-- Every two vertices are joined by a chain of edge occurrences. -/
def GraphConnected {V E : Type} [Fintype V] (G : MultiGraph V E) : Prop :=
  ∀ u v, Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep G.src G.dst) u v

end Graph

section Tables

variable {C L R K : Type} [Fintype C] [Fintype L] [Fintype R] [Field K]

/-- Ordinary two-mark tables of connected graphs with two distinct
ordered cofacial marks, each of degree exactly `h`. -/
def ordinaryExactTables (M : Matrix C C K) (h : ℕ) : Set (Matrix C C K) :=
  {t | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ GraphConnected G ∧ (∀ i, G.degree (.inl i) = h) ∧
      t = Matrix.of fun x y => boundaryGraphValue G (fun _ => M) (fun _ => 1) ![x, y]}

/-- Sorted two-mark tables at two distinct row-shore marks, each of
degree exactly `h`, read on row colours. -/
def sortedExactTables (B : Matrix L R K) (h : ℕ) : Set (Matrix L L K) :=
  {t | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ GraphConnected G ∧ (∀ i, G.degree (.inl i) = h) ∧
      ∃ sort : V → Fin 2, t = Matrix.of fun x y =>
        typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
          (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y]}

/-- Flatness at connected, cofacial, distinct marks of degree exactly `h`. -/
def OrdinaryExactFlat (M : Matrix C C K) (h : ℕ) : Prop :=
  ∀ t ∈ ordinaryExactTables M h, HasTorsionRatios (fun p : C × C => t p.1 p.2)

/-- Flatness at connected, cofacial, distinct row-shore marks of degree exactly `h`. -/
def SortedExactFlat (B : Matrix L R K) (h : ℕ) : Prop :=
  ∀ t ∈ sortedExactTables B h, HasTorsionRatios (fun p : L × L => t p.1 p.2)

/-- Ordinary tensors at `w` distinct marks of degree one. -/
def ordinaryDegreeOneTensors (M : Matrix C C K) (w : ℕ) : Set ((Fin w → C) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin w ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) = 1) ∧
      f = boundaryGraphValue G (fun _ => M) (fun _ => 1)}

/-- Sorted tensors at `w` distinct row-shore marks of degree one, read on row colours. -/
def sortedDegreeOneTensors (B : Matrix L R K) (w : ℕ) : Set ((Fin w → L) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin w ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) = 1) ∧
      ∃ sort : V → Fin 2, f = fun x =>
        typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
          (Sum.elim (fun _ => 0) sort) (fun i => Sum.inl (x i))}

/-- Restriction of a sorted tensor to row colours at every slot. -/
def restrictRows {n : ℕ} : ((Fin n → L ⊕ R) → K) →ₗ[K] ((Fin n → L) → K) where
  toFun f x := f fun i => Sum.inl (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Tables

section Arrays

variable {K : Type} [Field K]

/-- Parallel powers: finitely many rays of the positive entrywise
powers of one array give torsion ratios of its nonzero entries. -/
theorem hasTorsionRatios_of_finite_powerRays {ι : Type*} (f : ι → K)
    (hfin : (projectiveRay K '' Set.range (fun j : ℕ => fun x => f x ^ (j + 1))).Finite) :
    HasTorsionRatios f := by
  let g : ℕ → {r // r ∈ projectiveRay K '' Set.range (fun j : ℕ => fun x => f x ^ (j + 1))} :=
    fun n => ⟨projectiveRay K (fun x => f x ^ (n + 1)), ⟨_, ⟨n, rfl⟩, rfl⟩⟩
  have : Finite {r // r ∈ projectiveRay K '' Set.range (fun j : ℕ => fun x => f x ^ (j + 1))} :=
    hfin.to_subtype
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have key : ∀ i j : ℕ, i < j → projectiveRay K (fun x => f x ^ (i + 1)) =
      projectiveRay K (fun x => f x ^ (j + 1)) → HasTorsionRatios f := by
    intro i j hij hray a b ha hb
    obtain ⟨c, hc⟩ := (projectiveRay_eq_iff K _ _).mp hray
    have hcx : ∀ x, f x ≠ 0 → (c : K) = f x ^ (j - i) := by
      intro x hx
      have h := congrFun hc x
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at h
      have hj : f x ^ (j + 1) = f x ^ (i + 1) * f x ^ (j - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hj] at h
      exact mul_left_cancel₀ (pow_ne_zero _ hx) (by rw [mul_comm]; exact h)
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨j - i, by omega, ?_⟩
    rw [div_pow, ← hcx a ha, ← hcx b hb, div_self c.ne_zero]
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key m n h (congrArg Subtype.val heq)
  · exact key n m h (congrArg Subtype.val heq).symm

/-- Parallel powers of every table of a family inside a set with
finitely many rays make every table of the family flat. -/
theorem exactFlat_of_powers {Cl : Type} (Ex : Set (Matrix Cl Cl K))
    (P : Set ((Fin 2 → Cl) → K)) (hP : (projectiveRay K '' P).Finite)
    (powers : ∀ t ∈ Ex, ∀ j : ℕ, (fun x : Fin 2 → Cl => t (x 0) (x 1) ^ (j + 1)) ∈ P) :
    ∀ t ∈ Ex, HasTorsionRatios (fun p : Cl × Cl => t p.1 p.2) := by
  intro t ht
  have hf : HasTorsionRatios (fun x : Fin 2 → Cl => t (x 0) (x 1)) := by
    apply hasTorsionRatios_of_finite_powerRays
    apply hP.subset
    rintro r ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, powers t ht j, rfl⟩
  intro p p' hp hp'
  exact hf ![p.1, p.2] ![p'.1, p'.2] hp hp'

/-- An array realized by an actual table up to a complex scalar. -/
def RealizedBy {Cl : Type} (ι : K →+* ℂ) (Ex : Set (Matrix Cl Cl K)) (T : Matrix Cl Cl ℂ) :
    Prop :=
  ∃ t ∈ Ex, ∃ c : ℂ, T = c • t.map ι

/-- The roots of unity of a field, as complex numbers. -/
def complexRoots (ι : K →+* ℂ) : Set ℂ := ι '' {z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1}

/-- The bound of Corollary 7.12 for one word length `w`, `q` colours on
the chosen shore and `l` roots of unity. -/
def wordBound (q l w : ℕ) : ℕ := (1 + (2 ^ (q ^ 2) * (1 + l) ^ (q ^ 2)) ^ w) ^ ((q ^ w) ^ 2)

/-- The word bound is monotone in the word length. -/
theorem wordBound_mono {q l w w' : ℕ} (hq : 0 < q) (hw : w ≤ w') :
    wordBound q l w ≤ wordBound q l w' := by
  unfold wordBound
  have hC : 1 ≤ 2 ^ (q ^ 2) * (1 + l) ^ (q ^ 2) :=
    Nat.mul_le_mul (Nat.one_le_two_pow) (Nat.one_le_pow _ _ (by omega))
  calc (1 + (2 ^ (q ^ 2) * (1 + l) ^ (q ^ 2)) ^ w) ^ ((q ^ w) ^ 2)
      ≤ (1 + (2 ^ (q ^ 2) * (1 + l) ^ (q ^ 2)) ^ w') ^ ((q ^ w) ^ 2) :=
        Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.pow_le_pow_right hC hw) 1) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right hq hw) 2)

variable [NumberField K]

omit [NumberField K] in
/-- Realised tables have ratios among the complex roots. -/
theorem ratiosIn_of_realizedBy {Cl : Type} [Fintype Cl] (ι : K →+* ℂ)
    (Ex : Set (Matrix Cl Cl K)) (flat : ∀ t ∈ Ex, HasTorsionRatios (fun p : Cl × Cl => t p.1 p.2))
    (T : Matrix Cl Cl ℂ) (hT : RealizedBy ι Ex T) : RatiosIn (complexRoots ι) T := by
  obtain ⟨t, ht, c, rfl⟩ := hT
  intro x y x' y' h1 h2
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h1 h2 ⊢
  have hc : c ≠ 0 := left_ne_zero_of_mul h1
  have ht1 : t x y ≠ 0 := fun h => h1 (by rw [h, map_zero, mul_zero])
  have ht2 : t x' y' ≠ 0 := fun h => h2 (by rw [h, map_zero, mul_zero])
  obtain ⟨n, hn, hp⟩ := (flat t ht (x, y) (x', y') ht1 ht2).exists_pow_eq_one
  refine ⟨t x y / t x' y', ⟨n, hn, hp⟩, ?_⟩
  rw [map_div₀]
  field_simp

/-- **The comparison argument** (Section 7 and Corollary 7.12). Let
every tensor of `T` be one of `k` fixed linear images of degree-one word
tensors, and let both readings at every cap of every comparison of two
word tensors of the same length be realized by tables of `Ex` up to a
complex scalar. If every table of `Ex` is flat, `T` has finitely many
rays, at most the sum of `wordBound q l (len i)`, with `q` colours on the
chosen shore and `l` roots of unity in `K`. -/
theorem rays_of_encoding (ι : K →+* ℂ) {Cl : Type} [Fintype Cl] {Y : Type}
    [AddCommGroup Y] [Module K Y] (T : Set Y) (S : (w : ℕ) → Set ((Fin w → Cl) → K))
    (Ex : Set (Matrix Cl Cl K)) (flat : ∀ t ∈ Ex, HasTorsionRatios (fun p : Cl × Cl => t p.1 p.2))
    (k : ℕ) (len : Fin k → ℕ) (Λ : (i : Fin k) → ((Fin (len i) → Cl) → K) →ₗ[K] Y)
    (encode : ∀ f ∈ T, ∃ i, ∃ s ∈ S (len i), f = Λ i s)
    (readings : ∀ i, ∀ F ∈ S (len i), ∀ G ∈ S (len i),
      ReadingsIn (RealizedBy ι Ex) (len i) (pairDisk (fun x => ι (F x)) (fun x => ι (G x)))) :
    (projectiveRay K '' T).Finite ∧
      (projectiveRay K '' T).ncard ≤
        ∑ i, wordBound (Fintype.card Cl)
          ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard (len i) := by
  let Rts : Set K := {z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1}
  have hRts : Rts.Finite := SymPlGH.Problem.finite_roots_of_unity_in_number_field K
  have hU : (complexRoots ι).Finite := hRts.image ι
  have hUroots : ∀ u ∈ complexRoots ι, IsOfFinOrder u := by
    rintro _ ⟨z, ⟨n, hn, hz⟩, rfl⟩
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hz, map_one]⟩
  have hUcard : (complexRoots ι).ncard ≤ Rts.ncard := Set.ncard_image_le hRts
  -- each word length
  have hword : ∀ i, (projectiveRay K '' S (len i)).Finite ∧
      (projectiveRay K '' S (len i)).ncard ≤ wordBound (Fintype.card Cl) Rts.ncard (len i) := by
    intro i
    let S' : Set ((Fin (len i) → Cl) → ℂ) := (fun F x => ι (F x)) '' S (len i)
    have hflat : ∀ F ∈ S', ∀ G ∈ S', FlatReadings (complexRoots ι) (len i) (pairDisk F G) := by
      rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
      exact ReadingsIn.mono (ratiosIn_of_realizedBy ι Ex flat) _ _ (readings i F hF G hG)
    obtain ⟨hfin, hcard⟩ := finite_rays_of_flatReadings S' (complexRoots ι) hU hUroots hflat
    refine ⟨(finite_projectiveRay_map_iff ι _).mp hfin, ?_⟩
    rw [← ncard_projectiveRay_map ι]
    refine hcard.trans ?_
    unfold wordBound
    apply Nat.pow_le_pow_left
    apply Nat.add_le_add_left
    apply Nat.pow_le_pow_left
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  -- linear images
  have himage : ∀ i, (projectiveRay K '' (Λ i '' S (len i))).Finite ∧
      (projectiveRay K '' (Λ i '' S (len i))).ncard ≤
        wordBound (Fintype.card Cl) Rts.ncard (len i) := by
    intro i
    have heq : projectiveRay K '' (Λ i '' S (len i)) =
        (fun r => r.map (Λ i)) '' (projectiveRay K '' S (len i)) := by
      rw [Set.image_image, Set.image_image]
      congr 1
      funext x
      exact (projectiveRay_map K (Λ i) x).symm
    rw [heq]
    exact ⟨(hword i).1.image _, (Set.ncard_image_le (hword i).1).trans (hword i).2⟩
  have hsub : projectiveRay K '' T ⊆ ⋃ i, projectiveRay K '' (Λ i '' S (len i)) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨i, s, hs, rfl⟩ := encode f hf
    exact Set.mem_iUnion.mpr ⟨i, _, ⟨s, hs, rfl⟩, rfl⟩
  have hU' : (⋃ i, projectiveRay K '' (Λ i '' S (len i))).Finite :=
    Set.finite_iUnion fun i => (himage i).1
  refine ⟨hU'.subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub hU').trans ?_
  refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
  exact Finset.sum_le_sum fun i _ => (himage i).2

/-- The uniform form of the bound of Corollary 7.12: with at
most `N` encodings, each of length at most `W`, there are at most
`N * wordBound q l W` rays. -/
theorem rays_of_encoding_bound (ι : K →+* ℂ) {Cl : Type} [Fintype Cl] [Nonempty Cl] {Y : Type}
    [AddCommGroup Y] [Module K Y] (T : Set Y) (S : (w : ℕ) → Set ((Fin w → Cl) → K))
    (Ex : Set (Matrix Cl Cl K)) (flat : ∀ t ∈ Ex, HasTorsionRatios (fun p : Cl × Cl => t p.1 p.2))
    (k : ℕ) (len : Fin k → ℕ) (Λ : (i : Fin k) → ((Fin (len i) → Cl) → K) →ₗ[K] Y)
    (encode : ∀ f ∈ T, ∃ i, ∃ s ∈ S (len i), f = Λ i s)
    (readings : ∀ i, ∀ F ∈ S (len i), ∀ G ∈ S (len i),
      ReadingsIn (RealizedBy ι Ex) (len i) (pairDisk (fun x => ι (F x)) (fun x => ι (G x))))
    (N W : ℕ) (hk : k ≤ N) (hlen : ∀ i, len i ≤ W) :
    (projectiveRay K '' T).Finite ∧
      (projectiveRay K '' T).ncard ≤
        N * wordBound (Fintype.card Cl)
          ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard W := by
  obtain ⟨hfin, hcard⟩ := rays_of_encoding ι T S Ex flat k len Λ encode readings
  refine ⟨hfin, hcard.trans ?_⟩
  calc ∑ i, wordBound (Fintype.card Cl) _ (len i)
      ≤ ∑ _i : Fin k, wordBound (Fintype.card Cl)
          ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard W :=
        Finset.sum_le_sum fun i _ => wordBound_mono Fintype.card_pos (hlen i)
    _ = k * _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hk

end Arrays

section Criterion

variable {C L R K : Type} [Fintype C] [Fintype L] [Fintype R] [Field K]

/-- Remaining plane construction (Corollary 7.4: under finite type, parallel
powers at these two marks force flatness): parallel copies of an
exact-degree graph at its two marks. -/
def OrdinaryPowers (M : Matrix C C K) (h : ℕ) : Prop :=
  ∀ t ∈ ordinaryExactTables M h, ∀ j : ℕ,
    (fun x : Fin 2 → C => t (x 0) (x 1) ^ (j + 1)) ∈ ordinaryMarkedTensors M 2

/-- The powers of every sorted exact table lie, as two-letter tensors, in the restricted rows of
    the sorted marked tables. -/
def SortedPowers (B : Matrix L R K) (h : ℕ) : Prop :=
  ∀ t ∈ sortedExactTables B h, ∀ j : ℕ,
    (fun x : Fin 2 → L => t (x 0) (x 1) ^ (j + 1)) ∈
      restrictRows '' sortedMarkedTensors B (fun _ : Fin 2 => 0)

/-- Remaining plane construction (Section 6 and Lemma 7.6): at `m` distinct marks, every tensor is one of at
most `h^m` fixed linear images of degree-one word tensors of length at most `h*m`.
The linear maps are the class pullback with terminal phases composed
with a left inverse of the injective path and edge encodings. -/
def OrdinaryEncoding (M : Matrix C C K) (h : ℕ) : Prop :=
  ∀ m : ℕ, ∃ (k : ℕ) (len : Fin k → ℕ)
    (Λ : (i : Fin k) → ((Fin (len i) → C) → K) →ₗ[K] ((Fin m → C) → K)),
    k ≤ h ^ m ∧ (∀ i, len i ≤ h * m) ∧
      ∀ f ∈ ordinaryMarkedTensors M m, ∃ i, ∃ s ∈ ordinaryDegreeOneTensors M (len i), f = Λ i s

/-- Every two-sorted word has a finite encoding through linear maps on the sorted tables. -/
def SortedEncoding (B : Matrix L R K) (h : ℕ) : Prop :=
  ∀ (m : ℕ) (word : Fin m → Fin 2), ∃ (k : ℕ) (len : Fin k → ℕ)
    (Λ : (i : Fin k) → ((Fin (len i) → L) → K) →ₗ[K] ((Fin m → L ⊕ R) → K)),
    k ≤ h ^ m ∧ (∀ i, len i ≤ h * m) ∧
      ∀ f ∈ sortedMarkedTensors B word, ∃ i, ∃ s ∈ sortedDegreeOneTensors B (len i), f = Λ i s

/-- Remaining plane construction (Lemma 7.9):
both readings at every cap of the comparison of two degree-one words
are actual exact-degree tables up to a complex scalar, after the
bundle join of components and the reset of degrees to `h`. -/
def OrdinaryReadings (M : Matrix C C K) (h : ℕ) (ι : K →+* ℂ) : Prop :=
  ∀ w, ∀ F ∈ ordinaryDegreeOneTensors M w, ∀ G ∈ ordinaryDegreeOneTensors M w,
    ReadingsIn (RealizedBy ι (ordinaryExactTables M h)) w
      (pairDisk (fun x => ι (F x)) (fun x => ι (G x)))

/-- Every reading of two sorted degree-one tensors is realized by the sorted exact tables under the
    embedding `ι`. -/
def SortedReadings (B : Matrix L R K) (h : ℕ) (ι : K →+* ℂ) : Prop :=
  ∀ w, ∀ F ∈ sortedDegreeOneTensors B w, ∀ G ∈ sortedDegreeOneTensors B w,
    ReadingsIn (RealizedBy ι (sortedExactTables B h)) w
      (pairDisk (fun x => ι (F x)) (fun x => ι (G x)))

/-- The ordinary finite-rank condition gives exact flatness. -/
theorem ordinaryExactFlat_of_frt (M : Matrix C C K) (h : ℕ) (powers : OrdinaryPowers M h)
    (frt : OrdinaryFRT M) : OrdinaryExactFlat M h :=
  exactFlat_of_powers _ _ ((ordinaryFRT_iff_distinct M).mp frt 2) powers

/-- The sorted finite-rank condition gives exact flatness. -/
theorem sortedExactFlat_of_frt (B : Matrix L R K) (h : ℕ) (powers : SortedPowers B h)
    (frt : SortedFRT B) : SortedExactFlat B h :=
  exactFlat_of_powers _ _
    (finite_projectiveRay_image K restrictRows _ ((sortedFRT_iff_distinct B).mp frt 2 _)) powers

variable [NumberField K]

/-- Flatness at exact degree gives FRT, with the bound of Corollary 7.12
at every arity: at most `h^m * wordBound q l (h*m)` rays at `m`
distinct marks. -/
theorem ordinaryFRT_of_exactFlat [Nonempty C] (M : Matrix C C K) (h : ℕ) (ι : K →+* ℂ)
    (encoding : OrdinaryEncoding M h) (readings : OrdinaryReadings M h ι)
    (flat : OrdinaryExactFlat M h) :
    OrdinaryFRT M ∧ ∀ m, (projectiveRay K '' ordinaryMarkedTensors M m).ncard ≤
      h ^ m * wordBound (Fintype.card C)
        ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard (h * m) := by
  have key : ∀ m, (projectiveRay K '' ordinaryMarkedTensors M m).Finite ∧
      (projectiveRay K '' ordinaryMarkedTensors M m).ncard ≤
        h ^ m * wordBound (Fintype.card C)
          ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard (h * m) := by
    intro m
    obtain ⟨k, len, Λ, hk, hlen, henc⟩ := encoding m
    exact rays_of_encoding_bound ι _ (ordinaryDegreeOneTensors M) _ flat k len Λ henc
      (fun i => readings (len i)) _ _ hk hlen
  exact ⟨(ordinaryFRT_iff_distinct M).mpr fun m => (key m).1, fun m => (key m).2⟩

/-- Exact flatness gives `SortedFRT B`, and for each colour word of length `m` at most `h ^ m *
    wordBound (card L) r (h * m)` projective rays of sorted marked tensors, where `r` is the number
    of roots of unity in `K`. -/
theorem sortedFRT_of_exactFlat [Nonempty L] (B : Matrix L R K) (h : ℕ) (ι : K →+* ℂ)
    (encoding : SortedEncoding B h) (readings : SortedReadings B h ι)
    (flat : SortedExactFlat B h) :
    SortedFRT B ∧ ∀ m (word : Fin m → Fin 2),
      (projectiveRay K '' sortedMarkedTensors B word).ncard ≤
        h ^ m * wordBound (Fintype.card L)
          ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard (h * m) := by
  have key : ∀ m (word : Fin m → Fin 2), (projectiveRay K '' sortedMarkedTensors B word).Finite ∧
      (projectiveRay K '' sortedMarkedTensors B word).ncard ≤
        h ^ m * wordBound (Fintype.card L)
          ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard (h * m) := by
    intro m word
    obtain ⟨k, len, Λ, hk, hlen, henc⟩ := encoding m word
    exact rays_of_encoding_bound ι _ (sortedDegreeOneTensors B) _ flat k len Λ henc
      (fun i => readings (len i)) _ _ hk hlen
  exact ⟨(sortedFRT_iff_distinct B).mpr fun m word => (key m word).1,
    fun m word => (key m word).2⟩

end Criterion

end SymPlGH.FiniteType
