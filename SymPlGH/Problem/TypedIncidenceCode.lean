module

public import PlanarHom.EndpointUnaryDecoration
public import PlanarHom.HomogeneousSourceOrientationComponents

/-!
# Typed endpoint marking for a binary replacement

The compiler reads the reserved domain record of each endpoint, and
uses that tag to choose its unary label. It keeps the vertex set,
ordered edge endpoints, old unary marks, and all intrinsic domain
records. Each occurrence of the replaced binary label supplies
exactly two new unary marks.
-/

@[expose] public section

namespace SymPlGH.TypedIncidence

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.EndpointUnaryDecoration
open PlanarHom.FiniteLabelLookupMachines

/-- The ordinary marks of a typed word precede its reserved labels. -/
def ordinaryMarks (u : ℕ) (g : MixedCode) : List (ℕ × ℕ) :=
  g.unaries.filter (fun mark => decide (mark.2 < u))

/-- Keep only the intrinsic domain records, with their original offsets. -/
def domainCode (u : ℕ) (g : MixedCode) : MixedCode :=
  { g with unaries := g.unaries.filter (fun mark => decide (u ≤ mark.2)) }

/-- Decode an intrinsic tag independently of any ordinary mark at the vertex. -/
def intrinsicTag (u : ℕ) (g : MixedCode) (v : ℕ) : ℕ :=
  HomogeneousSourceOrientation.tagAt (domainCode u g) v - u

/-- Add one mark at each ordered endpoint of the selected edge occurrence. -/
def endpointMarks (newLabel : ℕ) (label : ℕ → ℕ) (e : Edge) : List (ℕ × ℕ) :=
  if e.2.2 = newLabel then [(e.1, label e.1), (e.2.1, label e.2.1)] else []

/-- Relabel a selected binary and keep all unary marks with reserved
domain records still at the end of the word. -/
def query {u dt : ℕ} (newLabel oldLabel : ℕ) (select : Fin dt → Fin u)
    (g : MixedCode) : MixedCode :=
  ⟨g.vertices, g.edges.map (rewriteEdge newLabel oldLabel),
    ordinaryMarks u g ++
      g.edges.flatMap (endpointMarks newLabel (fun v => lookup (finTable select) (intrinsicTag u g v))) ++
      (domainCode u g).unaries⟩

/-- The effect on an ordinary marked graph when the domain assignment is known. -/
abbrev rawQuery (newLabel oldLabel : ℕ) (label : ℕ → ℕ) (g : MixedCode) : MixedCode :=
  ⟨g.vertices, g.edges.map (rewriteEdge newLabel oldLabel),
    g.unaries ++ g.edges.flatMap (endpointMarks newLabel label)⟩

/-- For valid vertices, this is the label obtained by the tag lookup. -/
def rawLabel {u dt : ℕ} {g : MixedCode} (select : Fin dt → Fin u)
    (δ : Fin g.vertices → Fin dt) (v : ℕ) : ℕ :=
  if h : v < g.vertices then (select (δ ⟨v, h⟩)).val else 0

/-- The raw query keeps the underlying code. -/
@[simp] theorem rawQuery_underlying (new old : ℕ) (label : ℕ → ℕ) (g : MixedCode) :
    (rawQuery new old label g).underlying = g.underlying := by
  simp [MixedCode.underlying, List.map_map, rewriteEdge]

/-- The query keeps the underlying code. -/
@[simp] theorem query_underlying {u dt : ℕ} (new old : ℕ) (select : Fin dt → Fin u)
    (g : MixedCode) : (query new old select g).underlying = g.underlying := by
  simp [query, MixedCode.underlying, List.map_map, rewriteEdge]

private theorem ordinaryMarks_withDomains {b u dt : ℕ}
    (g : MixedCode) (hg : g.Valid b u) (δ : Fin g.vertices → Fin dt) :
    ordinaryMarks u (withDomains (unaryTypes := u) g δ) = g.unaries := by
  have h₁ : (g.unaries.filter (fun m => decide (m.2 < u))) = g.unaries :=
    List.filter_eq_self.mpr (fun m hm => decide_eq_true ((hg.2 m hm).2))
  have h₂ : ((domainOccurrences (unaryTypes := u) g δ).filter
      (fun m => decide (m.2 < u))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hm
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hm
    simp [show ¬u + (δ v).val < u by omega]
  simp only [ordinaryMarks, withDomains, List.filter_append, h₁, h₂, List.append_nil]

private theorem domainCode_withDomains {b u dt : ℕ}
    (g : MixedCode) (hg : g.Valid b u) (δ : Fin g.vertices → Fin dt) :
    (domainCode u (withDomains (unaryTypes := u) g δ)).unaries =
      domainOccurrences (unaryTypes := u) g δ := by
  have h₁ : (g.unaries.filter (fun m => decide (u ≤ m.2))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hm
    simp [Nat.not_le.mpr (hg.2 m hm).2]
  have h₂ : ((domainOccurrences (unaryTypes := u) g δ).filter
      (fun m => decide (u ≤ m.2))) = domainOccurrences (unaryTypes := u) g δ := by
    apply List.filter_eq_self.mpr
    intro m hm
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hm
    exact decide_eq_true (Nat.le_add_right _ _)
  simp only [domainCode, withDomains, List.filter_append, h₁, h₂, List.nil_append]

private theorem filter_domainOccurrences {u dt : ℕ} (g : MixedCode)
    (δ : Fin g.vertices → Fin dt) (v : Fin g.vertices) :
    ((domainOccurrences (unaryTypes := u) g δ).filter (fun m => decide (m.1 = v.val))) =
      [(v.val, u + (δ v).val)] := by
  have hnd : (domainOccurrences (unaryTypes := u) g δ).Nodup := by
    apply List.nodup_ofFn.mpr
    intro a b h
    exact Fin.ext (congrArg Prod.fst h)
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup (hnd.filter _) (List.nodup_singleton _)).mpr
  intro m
  simp only [List.mem_filter, domainOccurrences, List.mem_ofFn, List.mem_singleton]
  constructor
  · rintro ⟨⟨w, rfl⟩, he⟩
    have hw : w = v := Fin.ext (of_decide_eq_true he)
    subst w
    rfl
  · rintro rfl
    exact ⟨⟨v, rfl⟩, decide_eq_true rfl⟩

/-- The numerical tag reader agrees with the assignment in a checked word. -/
theorem intrinsicTag_withDomains {b u dt : ℕ} (g : MixedCode) (hg : g.Valid b u)
    (δ : Fin g.vertices → Fin dt) (v : Fin g.vertices) :
    intrinsicTag u (withDomains (unaryTypes := u) g δ) v.val = (δ v).val := by
  rw [intrinsicTag, HomogeneousSourceOrientation.tagAt, domainCode_withDomains g hg δ,
    filter_domainOccurrences]
  change u + (δ v).val - u = (δ v).val
  omega

/-- The checked writer changes precisely the binary occurrences and
places the corresponding ordinary marks before the unchanged domain suffix. -/
theorem query_withDomains {b u dt : ℕ} (old : Fin b) (select : Fin dt → Fin u)
    (g : MixedCode) (hg : g.Valid (b + 1) u) (δ : Fin g.vertices → Fin dt) :
    query b old.val select (withDomains (unaryTypes := u) g δ) =
      withDomains (unaryTypes := u) (rawQuery b old.val (rawLabel select δ) g) δ := by
  have hl (v : ℕ) (hv : v < g.vertices) :
      lookup (finTable select) (intrinsicTag u (withDomains (unaryTypes := u) g δ) v) =
        rawLabel select δ v := by
    rw [intrinsicTag_withDomains g hg δ ⟨v, hv⟩, lookup_finTable]
    simp [rawLabel, hv]
  have he : g.edges.flatMap (endpointMarks b (fun v =>
      lookup (finTable select) (intrinsicTag u (withDomains (unaryTypes := u) g δ) v))) =
      g.edges.flatMap (endpointMarks b (rawLabel select δ)) := by
    apply List.flatMap_congr
    intro e hm
    have hb := hg.1 e hm
    simp only [endpointMarks, hl e.1 hb.1, hl e.2.1 hb.2.1]
  simp only [query, ordinaryMarks_withDomains g hg δ, domainCode_withDomains g hg δ]
  change MixedCode.mk g.vertices (g.edges.map (rewriteEdge b old.val))
    (g.unaries ++ g.edges.flatMap (endpointMarks b (fun v =>
      lookup (finTable select) (intrinsicTag u (withDomains (unaryTypes := u) g δ) v))) ++
      domainOccurrences g δ) =
    MixedCode.mk g.vertices (g.edges.map (rewriteEdge b old.val))
      (g.unaries ++ g.edges.flatMap (endpointMarks b (rawLabel select δ)) ++
        domainOccurrences g δ)
  rw [he]

/-- The raw query of a valid code is valid. -/
theorem rawQuery_valid {b u dt : ℕ} (old : Fin b) (select : Fin dt → Fin u)
    (g : MixedCode) (hg : g.Valid (b + 1) u) (δ : Fin g.vertices → Fin dt) :
    (rawQuery b old.val (rawLabel select δ) g).Valid b u := by
  constructor
  · intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact rewriteEdge_bound old g hg d hd
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hg.2 m hm
    · obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hm
      have hb := hg.1 e he
      by_cases hl : e.2.2 = b
      · simp only [endpointMarks, hl, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact ⟨hb.1, by simp [rawLabel, hb.1]⟩
        · exact ⟨hb.2.1, by simp [rawLabel, hb.2.1]⟩
      · simp [endpointMarks, hl] at hm

/-- Relabeling the binary leaves its original ordered placement
allowed, and every inserted mark has exactly its chosen domain. -/
theorem rawQuery_typed {b u dt : ℕ}
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (select : Fin dt → Fin u) (hT : ∀ tag, T (select tag) tag)
    (g : MixedCode) (hg : g.Valid (b + 1) u)
    (δ : Fin g.vertices → Fin dt) (ht : Typed (appendOne B (B old)) T g hg δ) :
    Typed B T (rawQuery b old.val (rawLabel select δ) g)
      (rawQuery_valid old select g hg δ) δ := by
  constructor
  · intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    have h := ht.1 d hd
    have hb := hg.1 d hd
    have hw := rewriteEdge_bound old g hg d hd
    by_cases hl : d.2.2 = b
    · have heq : (⟨d.2.2, hb.2.2⟩ : Fin (b + 1)) = Fin.last b := Fin.ext hl
      rw [heq, appendOne_aux] at h
      have lab : (⟨(rewriteEdge b old.val d).2.2, hw.2.2⟩ : Fin b) = old :=
        Fin.ext (by simp [rewriteEdge, hl])
      change B ⟨(rewriteEdge b old.val d).2.2, hw.2.2⟩
        (δ ⟨d.1, hb.1⟩) (δ ⟨d.2.1, hb.2.1⟩)
      rwa [lab]
    · have hlt : d.2.2 < b := by omega
      have heq : (⟨d.2.2, hb.2.2⟩ : Fin (b + 1)) = Fin.castAdd 1 ⟨d.2.2, hlt⟩ := rfl
      rw [heq, appendOne_old] at h
      have lab : (⟨(rewriteEdge b old.val d).2.2, hw.2.2⟩ : Fin b) = ⟨d.2.2, hlt⟩ :=
        Fin.ext (by simp [rewriteEdge, hl])
      change B ⟨(rewriteEdge b old.val d).2.2, hw.2.2⟩
        (δ ⟨d.1, hb.1⟩) (δ ⟨d.2.1, hb.2.1⟩)
      rwa [lab]
  · intro m hm
    rcases List.mem_append.mp hm with hm' | hm'
    · exact ht.2 m hm'
    · obtain ⟨e, he, hm'⟩ := List.mem_flatMap.mp hm'
      have hb := hg.1 e he
      by_cases hl : e.2.2 = b
      · simp only [endpointMarks, hl, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with rfl | rfl
        · have eq (h : rawLabel select δ e.1 < u) :
              (⟨rawLabel select δ e.1, h⟩ : Fin u) = select (δ ⟨e.1, hb.1⟩) :=
            Fin.ext (dite_eq_left hb.1)
          rw [eq]
          exact hT (δ ⟨e.1, hb.1⟩)
        · have eq (h : rawLabel select δ e.2.1 < u) :
              (⟨rawLabel select δ e.2.1, h⟩ : Fin u) = select (δ ⟨e.2.1, hb.2.1⟩) :=
            Fin.ext (dite_eq_left hb.2.1)
          rw [eq]
          exact hT (δ ⟨e.2.1, hb.2.1⟩)
      · simp [endpointMarks, hl] at hm'

/-- The transformed word retains the planar embedding and the original
domain assignment. -/
theorem query_encodedGraph {b u dt : ℕ}
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (select : Fin dt → Fin u) (hT : ∀ tag, T (select tag) tag)
    (g : MixedCode) (hg : EncodedGraph (appendOne B (B old)) T g) :
    EncodedGraph B T (query b old.val select g) := by
  obtain ⟨raw, hv, δ, ht, hp, he⟩ := hg
  rw [encoding.decode_encode] at he
  obtain rfl := Option.some.inj he
  rw [query_withDomains old select raw hv δ]
  apply encodedInput_encode_withDomains (rawQuery_typed B T old select hT raw hv δ ht)
  simpa only [rawQuery_underlying] using hp

end SymPlGH.TypedIncidence
