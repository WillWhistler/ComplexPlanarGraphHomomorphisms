/-
Adapted the typed attachment proofs from PlanarHom's
`TypedGadgetAppendTyping.lean` and `TypedGadgetAppendCompiler.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Marked.MarkedSubstitutionSample
public import PlanarHom.TypedGadgetAppendCompiler

/-!
# Typed substitution with private template marks

A fixed two-port template may contain ordinary marks at private
vertices in addition to one reserved tag at each such vertex. Each
attachment retains the old tags and marks and introduces the new
typed rows. The stable partition puts the entire tag list last.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open PlanarHom.TypedGadgetAppend (domains attachTags attachTags_old attachTags_remap
  domains_attach totalTag Tagged)
open scoped Classical

variable {b u : ℕ}

def ordinaryMarkRow (row : ℕ × ℕ) : Bool :=
  decide (row.2 < u)

variable (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)

/-- All ordinary template marks are private, and every private
vertex has its own reserved tag. -/
structure MarkedTemplateTyping (t : Template) (tag : ℕ → Fin 2) : Prop where
  valid : t.code.Valid b (u+2)
  reserved : t.unaries.filter (fun row => !(ordinaryMarkRow (u := u) row)) =
    (List.range t.privateCount).map (fun j => (t.boundary+j,u+(tag (t.boundary+j)).val))
  edges : ∀ e (mem : e ∈ t.edges),
    B ⟨e.2.2,(valid.1 e mem).2.2⟩ (tag e.1) (tag e.2.1)
  marks : ∀ row ∈ t.unaries, ∀ below : row.2 < u,
    t.boundary ≤ row.1 ∧ T ⟨row.2,below⟩ (tag row.1)

/-- The reserved tag roster is exact, before stable partition of the ordinary
marks. Attachments extend this proof on their literal intermediate graph. -/
structure MarkedTagged (g : MixedCode) (tag : ℕ → Fin 2) : Prop where
  valid : g.Valid b (u+2)
  reserved : g.unaries.filter (fun row => !(ordinaryMarkRow (u := u) row)) =
    domains u g.vertices tag
  edges : ∀ e (mem : e ∈ g.edges), B ⟨e.2.2,(valid.1 e mem).2.2⟩ (tag e.1) (tag e.2.1)
  marks : ∀ row ∈ g.unaries, ∀ below : row.2 < u, T ⟨row.2,below⟩ (tag row.1)

variable {B T}

/-- Attaching a template to a marked tagged code gives a marked tagged code. -/
theorem MarkedTagged.attach {g : MixedCode} {old : ℕ → Fin 2} (base : MarkedTagged B T g old)
    {t : Template} {fresh : ℕ → Fin 2} (template : MarkedTemplateTyping B T t fresh)
    (ports : List ℕ) (number : ports.length = t.boundary) (present : ∀ v ∈ ports, v < g.vertices)
    (boundary : ∀ v, v < t.boundary → old (ports.getD v 0) = fresh v) :
    MarkedTagged B T (attachTemplate t g ports) (attachTags g t old fresh) := by
  refine ⟨attachTemplate_valid t g ports template.valid base.valid number present, ?_, ?_, ?_⟩
  · change ((g.unaries ++ t.unaries.map (remapUnary t g.vertices ports)).filter
        (fun row => !(ordinaryMarkRow (u := u) row))) =
      domains u (g.vertices+t.privateCount) (attachTags g t old fresh)
    rw [List.filter_append, List.filter_map]
    change g.unaries.filter (fun row => !(ordinaryMarkRow (u := u) row)) ++
      (t.unaries.filter (fun row => !(ordinaryMarkRow (u := u) row))).map
        (remapUnary t g.vertices ports) = _
    rw [base.reserved, template.reserved, domains_attach, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [remapUnary, remapVertex]
  · intro e mem
    rcases List.mem_append.mp mem with oldEdge | newEdge
    · have bounds := base.valid.1 e oldEdge
      rw [attachTags_old _ _ _ _ _ bounds.1, attachTags_old _ _ _ _ _ bounds.2.1]
      exact base.edges e oldEdge
    · obtain ⟨e,member,rfl⟩ := List.mem_map.mp newEdge
      have bounds := template.valid.1 e member
      change B ⟨e.2.2,_⟩ (attachTags g t old fresh (remapVertex t g.vertices ports e.1))
        (attachTags g t old fresh (remapVertex t g.vertices ports e.2.1))
      rw [attachTags_remap _ _ _ _ ports number present boundary _ bounds.1,
        attachTags_remap _ _ _ _ ports number present boundary _ bounds.2.1]
      exact template.edges e member
  · intro row mem below
    rcases List.mem_append.mp mem with oldMark | newMark
    · rw [attachTags_old _ _ _ _ _ (base.valid.2 row oldMark).1]
      exact base.marks row oldMark below
    · obtain ⟨mark,member,rfl⟩ := List.mem_map.mp newMark
      change T ⟨mark.2,below⟩ (attachTags g t old fresh (remapVertex t g.vertices ports mark.1))
      rw [attachTags_remap _ _ _ _ ports number present boundary _ (template.valid.2 mark member).1]
      exact (template.marks mark member below).2

/-- A plane marked tagged code is encoded. -/
theorem MarkedTagged.encoded {g : MixedCode} {tag : ℕ → Fin 2} (data : MarkedTagged B T g tag)
    (plane : g.underlying.PlanarValid) : EncodedGraph B T (normalizeMarkedBody u g) := by
  let marks := g.unaries.filter (ordinaryMarkRow (u := u))
  have norm : Tagged B T marks (normalizeMarkedBody u g) tag := by
    refine ⟨⟨data.valid.1, ?_⟩, ?_, data.edges, ?_, ?_⟩
    · intro row mem
      have old : row ∈ g.unaries := by
        rcases List.mem_append.mp mem with ordinary | reserved
        · exact List.mem_of_mem_filter ordinary
        · exact List.mem_of_mem_filter reserved
      exact data.valid.2 row old
    · change marks ++ g.unaries.filter (fun row => !(ordinaryMarkRow (u := u) row)) =
        marks ++ domains u g.vertices tag
      rw [data.reserved]
    · intro row mem
      obtain ⟨old,below⟩ := List.mem_filter.mp mem
      exact ⟨(data.valid.2 row old).1, of_decide_eq_true below⟩
    · intro row mem
      obtain ⟨old,below⟩ := List.mem_filter.mp mem
      exact data.marks row old (of_decide_eq_true below)
  exact norm.encodedGraph plane

/-- The canonical intrinsic rows give this same invariant, with all original
ordinary marks before their reserved labels. -/
theorem MarkedTagged.withDomains (g : MixedCode) (valid : g.Valid b u) (δ : Fin g.vertices → Fin 2)
    (typed : Typed B T g valid δ) (fallback : Fin 2) :
    MarkedTagged B T (withDomains (unaryTypes := u) g δ) (totalTag δ fallback) := by
  refine ⟨withDomains_valid g valid δ, ?_, ?_, ?_⟩
  · change ((g.unaries ++ domainOccurrences (unaryTypes := u) g δ).filter
        (fun row => !(ordinaryMarkRow (u := u) row))) = domains u g.vertices (totalTag δ fallback)
    rw [List.filter_append]
    have old : g.unaries.filter (fun row => !(ordinaryMarkRow (u := u) row)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro row hit
      simp [ordinaryMarkRow, (valid.2 row hit).2]
    have reserved : (domainOccurrences (unaryTypes := u) g δ).filter
        (fun row => !(ordinaryMarkRow (u := u) row)) = domainOccurrences (unaryTypes := u) g δ := by
      apply List.filter_eq_self.mpr
      intro row hit
      obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hit
      simp [ordinaryMarkRow]
    rw [old,reserved,List.nil_append]
    apply List.ext_getElem
    · simp [domainOccurrences, domains]
    · intro i h j
      have hi : i < g.vertices := by simpa [domainOccurrences] using h
      simp [domainOccurrences, domains, totalTag, hi]
  · intro e mem
    have bounds := valid.1 e mem
    simpa only [totalTag,dite_eq_left bounds.1,dite_eq_left bounds.2.1] using typed.1 e mem
  · intro row mem below
    rcases List.mem_append.mp mem with old | reserved
    · simpa only [totalTag,dite_eq_left (valid.2 row old).1] using typed.2 row old
    · obtain ⟨v,rfl⟩ := List.mem_ofFn.mp reserved
      change u + (δ v).val < u at below
      omega

private theorem retain_compile_tags (ts : List Template) (shared : ℕ) (initial : ℕ → Fin 2)
    (gates : List Gate) (g : MixedCode) (tag : ℕ → Fin 2)
    (base : MarkedTagged B T g tag) (bound : shared ≤ g.vertices)
    (retained : ∀ v, v < shared → tag v = initial v)
    (legalGates : ∀ a ∈ gates, a.Valid ts shared)
    (typedGates : ∀ a ∈ gates, ∃ fresh, MarkedTemplateTyping B T (gateTemplate ts a) fresh ∧
      ∀ v, v < (gateTemplate ts a).boundary → initial (a.2.getD v 0) = fresh v) :
    ∃ final, MarkedTagged B T (compile ts ⟨g,gates⟩) final ∧
      ∀ v, v < shared → final v = initial v := by
  induction gates generalizing g tag with
  | nil => exact ⟨tag,base,retained⟩
  | cons a gates ih =>
    have legal := legalGates a (by simp)
    obtain ⟨fresh,template,actualPorts⟩ := typedGates a (by simp)
    let next := attachTags g (gateTemplate ts a) tag fresh
    have attached : MarkedTagged B T (compileStep ts g a) next := by
      apply base.attach template a.2 legal.2.1 (fun v mem => (legal.2.2 v mem).trans_le bound)
      intro i inBoundary
      have below : i < a.2.length := legal.2.1.symm ▸ inBoundary
      have mem : a.2.getD i 0 ∈ a.2 := by
        rw [List.getD_eq_getElem _ _ below]
        exact List.getElem_mem below
      rw [retained _ (legal.2.2 _ mem), actualPorts i inBoundary]
    have keep : ∀ v, v < shared → next v = initial v := by
      intro v hv
      exact (attachTags_old _ _ _ _ _ (hv.trans_le bound)).trans (retained v hv)
    exact ih (compileStep ts g a) next attached (bound.trans (Nat.le_add_right _ _)) keep
      (fun b mem => legalGates b (by simp [mem])) (fun b mem => typedGates b (by simp [mem]))

open PlanarHom.PrescribedDomains in
/-- Parallel samples with private fields have a typed marked body after
the fixed two-port substitution. The templates preserve the shared
vertices and carry a tag and ordinary mark list for every private
vertex. -/
theorem substituteMarked_encodedGraph (ts : List Template)
    (sourcePolicy : Fin ts.length → Fin 2 → Fin 2 → Prop)
    (ht : ∀ t ∈ ts, t.code.Valid b (u+2)) (hb : ∀ t ∈ ts, t.boundary = 2)
    (hp : ∀ t (mem : t ∈ ts), PlanarHom.TwoTerminal.PlanarEdgeGadget (t.edgeGadget (hb t mem) (ht t mem)))
    (family : ∀ label left right, sourcePolicy label left right →
      ∃ tag, MarkedTemplateTyping B T (ts.get label) tag ∧ tag 0 = left ∧ tag 1 = right)
    {g : MixedCode} (source : EncodedGraph sourcePolicy T g) :
    EncodedGraph B T (normalizeMarkedBody u (substitute ts g)) := by
  obtain ⟨raw,valid,δ,typed,plane,decode⟩ := source
  rw [encoding.decode_encode] at decode
  have code : g = withDomains (unaryTypes := u) raw δ := Option.some.inj decode
  subst g
  let source := withDomains (unaryTypes := u) raw δ
  let tag := totalTag δ 0
  have sourceValid : source.Valid ts.length (u+2) := withDomains_valid raw valid δ
  have net := network_valid ts ht hb source sourceValid
  have base : MarkedTagged B T (network source).base tag := by
    have census := MarkedTagged.withDomains raw valid δ typed 0
    exact ⟨net.1, census.reserved, by simp [network], census.marks⟩
  have gates : ∀ a ∈ (network source).gates, ∃ fresh, MarkedTemplateTyping B T (gateTemplate ts a) fresh ∧
      ∀ v, v < (gateTemplate ts a).boundary → tag (a.2.getD v 0) = fresh v := by
    intro a mem
    obtain ⟨e,hit,rfl⟩ := List.mem_map.mp mem
    have bounds := valid.1 e hit
    let label : Fin ts.length := ⟨e.2.2,bounds.2.2⟩
    obtain ⟨fresh,marking,src,dst⟩ := family label (δ ⟨e.1,bounds.1⟩)
      (δ ⟨e.2.1,bounds.2.1⟩) (typed.1 e hit)
    have pick : gateTemplate ts (gate e) = ts.get label :=
      List.getD_eq_getElem ts emptyTemplate bounds.2.2
    refine ⟨fresh, by rwa [pick], ?_⟩
    intro v below
    have two : (gateTemplate ts (gate e)).boundary = 2 := by
      rw [pick]
      exact hb _ (List.get_mem _ _)
    have ordinal : v = 0 ∨ v = 1 := by omega
    rcases ordinal with rfl | rfl
    · simpa only [gate,List.getD_cons_zero,tag,totalTag,dite_eq_left bounds.1] using src.symm
    · simpa only [gate,List.getD_cons_succ,List.getD_cons_zero,tag,totalTag,dite_eq_left bounds.2.1] using dst.symm
  obtain ⟨_,out,_⟩ := retain_compile_tags ts raw.vertices tag (network source).gates
    (network source).base tag base (by rfl) (by intros; rfl) net.2.2 gates
  exact out.encoded (substitute_planarValid ts ht hb hp source ⟨sourceValid,plane⟩).2

end SymPlGH.TwoSorted
