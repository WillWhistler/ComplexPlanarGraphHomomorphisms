module

public import SymPlGH.Problem.Source.SourcePendantUnaryBatch
public import PlanarHom.TypedGadgetAppendCompiler

/-!
# Pendant substitution with prescribed domains

An occurrence of the final ordinary unary label is replaced by a
pendant edge rooted at that occurrence's vertex. Companion unary
occurrences and all original vertex domains are retained. Each fresh
leaf carries the prescribed leaf domain.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TypedPendant

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.FixedGadgetNetwork
open PlanarHom.TypedGadgetAppend

/-- Discard the consumed unary label and lower the reserved domain
labels by one. All original edges and vertices are retained. -/
def baseCode (u : ℕ) (g : MixedCode) : MixedCode :=
  { g with unaries :=
      (g.unaries.filter (fun mark => decide (mark.2 < u))) ++
      ((g.unaries.filter (fun mark => decide (u < mark.2))).map
        (fun mark => (mark.1, mark.2 - 1))) }

/-- Each occurrence of the consumed label prints its root, with
multiplicity and in the input order. -/
def roots (u : ℕ) (g : MixedCode) : List ℕ :=
  (g.unaries.filter (fun mark => decide (mark.2 = u))).map Prod.fst

/-- Complete the ordinary word by retaining only the companion
unary occurrences. -/
def companionCode (u : ℕ) (g : MixedCode) : MixedCode :=
  { g with unaries := g.unaries.filter (fun mark => decide (mark.2 < u)) }

/-- The companion code of a valid code with one extra unary type is valid. -/
theorem companionCode_valid {b u : ℕ} (g : MixedCode) (hg : g.Valid b (u + 1)) :
    (companionCode u g).Valid b u := by
  refine ⟨hg.1, ?_⟩
  intro mark hm
  obtain ⟨hm, hlabel⟩ := List.mem_filter.mp hm
  exact ⟨(hg.2 mark hm).1, of_decide_eq_true hlabel⟩

/-- Taking the base code commutes with attaching domains. -/
theorem baseCode_withDomains {b u dt : ℕ} (g : MixedCode)
    (hg : g.Valid b (u + 1)) (tag : Fin g.vertices → Fin dt) :
    baseCode u (withDomains (unaryTypes := u + 1) g tag) =
      withDomains (unaryTypes := u) (companionCode u g) tag := by
  have ordinary_hi :
      (g.unaries.filter (fun mark => decide (u < mark.2))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro mark hm
    have hv := (hg.2 mark hm).2
    simp [show ¬u < mark.2 by omega]
  have domain_lo :
      ((domainOccurrences (unaryTypes := u + 1) g tag).filter
        (fun mark => decide (mark.2 < u))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro mark hm
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hm
    simp [show ¬u + 1 + (tag v).val < u by omega]
  have domain_hi :
      ((domainOccurrences (unaryTypes := u + 1) g tag).filter
        (fun mark => decide (u < mark.2))) = domainOccurrences (unaryTypes := u + 1) g tag := by
    apply List.filter_eq_self.mpr
    intro mark hm
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hm
    simp [show u < u + 1 + (tag v).val by omega]
  have domain_shift :
      (domainOccurrences (unaryTypes := u + 1) g tag).map
        (fun mark => (mark.1, mark.2 - 1)) =
        domainOccurrences (unaryTypes := u) (companionCode u g) tag := by
    simp only [domainOccurrences, List.map_ofFn]
    apply congrArg List.ofFn
    funext v
    change (v.val, u + 1 + (tag v).val - 1) = (v.val, u + (tag v).val)
    congr 1
    omega
  simp only [baseCode, withDomains, companionCode, List.filter_append]
  rw [ordinary_hi, domain_lo, domain_hi, List.append_nil, List.nil_append, domain_shift]
  rfl

/-- Attaching domains does not change the roots. -/
theorem roots_withDomains {u dt : ℕ} (g : MixedCode)
    (tag : Fin g.vertices → Fin dt) :
    roots u (withDomains (unaryTypes := u + 1) g tag) = roots u g := by
  have h :
      ((domainOccurrences (unaryTypes := u + 1) g tag).filter
        (fun mark => decide (mark.2 = u))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro mark hm
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hm
    simp [show u + 1 + (tag v).val ≠ u by omega]
  simp [roots, withDomains, h]

/-- Every root carries the last unary type. -/
theorem mem_unary_of_mem_roots {u : ℕ} {g : MixedCode} {v : ℕ}
    (hv : v ∈ roots u g) : (v, u) ∈ g.unaries := by
  obtain ⟨mark, hm, rfl⟩ := List.mem_map.mp hv
  obtain ⟨hm, hlabel⟩ := List.mem_filter.mp hm
  have hlabel := of_decide_eq_true hlabel
  simpa only [← hlabel] using hm

/-- One private leaf, with its intrinsic domain indicator. -/
def template {b dt : ℕ} (u : ℕ) (selected : Fin b) (leafTag : Fin dt) : Template :=
  { selectedPendantTemplate selected with unaries := [(1, u + leafTag.val)] }

/-- The typed pendant template is valid. -/
theorem template_valid {b u dt : ℕ} (selected : Fin b) (leafTag : Fin dt) :
    (template u selected leafTag).code.Valid b (u + dt) := by
  constructor
  · exact (selectedPendantTemplate_valid selected).1
  · intro mark hm
    simp only [template, selectedPendantTemplate, Template.code,
      List.mem_singleton] at hm
    subst mark
    exact ⟨by change 1 < 2; decide, Nat.add_lt_add_left leafTag.isLt u⟩

private def pendantTag {dt : ℕ} (rootTag leafTag : Fin dt) (v : ℕ) : Fin dt :=
  if v = 0 then rootTag else leafTag

private theorem template_typed {b u dt : ℕ}
    (B : Fin b → Fin dt → Fin dt → Prop) (selected : Fin b)
    (rootTag leafTag : Fin dt) (hB : B selected rootTag leafTag) :
    TemplateTyping (ut := u) B (template u selected leafTag) (pendantTag rootTag leafTag) := by
  refine ⟨template_valid selected leafTag, ?_, ?_⟩
  · simp [template, selectedPendantTemplate, pendantTag, List.range_succ]
  · intro e he
    simp only [template, selectedPendantTemplate, List.mem_singleton] at he
    subst e
    simpa [pendantTag] using hB

private theorem compile_planar {b u dt : ℕ}
    (selected : Fin b) (leafTag : Fin dt)
    (g : MixedCode) (vs : List ℕ) (hg : g.PlanarValid b (u + dt))
    (hvs : ∀ v ∈ vs, v < g.vertices) :
    (compile [template u selected leafTag] (pendantNetwork g vs)).PlanarValid b (u + dt) := by
  induction vs generalizing g with
  | nil => exact hg
  | cons root rest ih =>
    have hroot : root < g.vertices := hvs root List.mem_cons_self
    let t := template u selected leafTag
    let next := attachTemplate t g [root]
    have hv : next.Valid b (u + dt) :=
      attachTemplate_valid t g [root] (template_valid selected leafTag) hg.1
        rfl (fun _ hm => by simpa only [List.mem_singleton.mp hm] using hroot)
    have hp : next.underlying.PlanarValid := by
      change (attachTemplate (selectedPendantTemplate selected) g [root]).underlying.PlanarValid
      rw [attachSelectedPendantTemplate_eq_rooted selected g root]
      exact (RootedCodeMachines.attach_planarValid RootedGraph.singlePendant
        RootedGraph.singlePendant_planar selected.val g hg
        ⟨root, hroot⟩ selected.isLt).2
    have hrest : ∀ v ∈ rest, v < next.vertices := by
      intro v hv
      have hv' := hvs v (List.mem_cons_of_mem root hv)
      change v < g.vertices + 1
      omega
    change (compile [t] (pendantNetwork next rest)).PlanarValid b (u + dt)
    exact ih next ⟨hv, hp⟩ hrest

/-- Attach the selected physical pendant once per consumed unary. -/
def query {b dt : ℕ} (u : ℕ) (selected : Fin b) (leafTag : Fin dt) (g : MixedCode) : MixedCode :=
  compile [template u selected leafTag] (pendantNetwork (baseCode u g) (roots u g))

/-- The rooted leaf writer respects the binary endpoint rule,
consumes exactly the tagged unary label, and retains every intrinsic
domain and ordinary companion. -/
theorem query_encodedGraph {b u dt : ℕ}
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (selected : Fin b) (rootTag leafTag : Fin dt) (hB : B selected rootTag leafTag)
    (g : MixedCode) (hg : EncodedGraph B (appendOne T (· = rootTag)) g) :
    EncodedGraph B T (query u selected leafTag g) := by
  obtain ⟨raw, hv, δ, htyped, hp, hdecode⟩ := hg
  rw [encoding.decode_encode] at hdecode
  obtain rfl := Option.some.inj hdecode
  let base := companionCode u raw
  let marked := withDomains (unaryTypes := u) base δ
  let tag := totalTag δ rootTag
  let t := template u selected leafTag
  have hvBase := companionCode_valid raw hv
  have hbase : Tagged B T base.unaries marked tag := by
    refine ⟨withDomains_valid base hvBase δ, ?_, ?_, hvBase.2, ?_⟩
    · change base.unaries ++ domainOccurrences base δ =
        base.unaries ++ domains u base.vertices tag
      congr 1
      apply List.ext_getElem
      · simp [domainOccurrences, domains]
      · intro i hi hj
        have hi' : i < raw.vertices := by simpa [domainOccurrences, base, companionCode] using hi
        simp [domainOccurrences, domains, tag, totalTag, base, companionCode, hi']
    · intro e he
      have h := htyped.1 e he
      simpa only [tag, totalTag, dite_eq_left (hv.1 e he).1, dite_eq_left (hv.1 e he).2.1] using h
    · intro mark hm
      obtain ⟨hold, hlt⟩ := List.mem_filter.mp hm
      have h := htyped.2 mark hold
      have hlabel : (⟨mark.2, (hv.2 mark hold).2⟩ : Fin (u + 1)) =
          Fin.castAdd 1 ⟨mark.2, of_decide_eq_true hlt⟩ := rfl
      simpa only [hlabel, appendOne_old, tag, totalTag, dite_eq_left (hv.2 mark hold).1] using h
  have root_bound (v : ℕ) (hv' : v ∈ roots u raw) : v < marked.vertices :=
    (hv.2 (v, u) (mem_unary_of_mem_roots hv')).1
  have root_type (v : ℕ) (hv' : v ∈ roots u raw) : tag v = rootTag := by
    have hm := mem_unary_of_mem_roots hv'
    have h := htyped.2 (v, u) hm
    have hlabel : (⟨u, (hv.2 (v, u) hm).2⟩ : Fin (u + 1)) = Fin.last u := rfl
    simpa only [hlabel, appendOne_aux, tag, totalTag, dite_eq_left (hv.2 (v, u) hm).1] using h
  let gates := (pendantNetwork marked (roots u raw)).gates
  have hgate (a : Gate) (ha : a ∈ gates) : a.Valid [t] marked.vertices := by
    obtain ⟨v, hm, rfl⟩ := List.mem_map.mp ha
    simp [Gate.Valid, gateTemplate, t, template, selectedPendantTemplate, root_bound v hm]
  have htags (a : Gate) (ha : a ∈ gates) :
      ∃ fresh, TemplateTyping (ut := u) B (gateTemplate [t] a) fresh ∧
        ∀ v, v < (gateTemplate [t] a).boundary → tag (a.2.getD v 0) = fresh v := by
    obtain ⟨v, hm, rfl⟩ := List.mem_map.mp ha
    refine ⟨pendantTag rootTag leafTag, template_typed B selected rootTag leafTag hB, ?_⟩
    intro j hj
    change j < 1 at hj
    have hj' : j = 0 := by omega
    subst j
    simpa [pendantTag] using root_type v hm
  obtain ⟨_, hout, _⟩ := compile_tagged [t] B T base.unaries marked.vertices tag
    gates hgate htags marked tag hbase le_rfl (by intro _ _; rfl)
  unfold query
  rw [baseCode_withDomains raw hv δ, roots_withDomains]
  apply hout.encodedGraph
  exact (compile_planar selected leafTag marked (roots u raw)
    ⟨hbase.valid, hp⟩ root_bound).2

end SymPlGH.TypedPendant
