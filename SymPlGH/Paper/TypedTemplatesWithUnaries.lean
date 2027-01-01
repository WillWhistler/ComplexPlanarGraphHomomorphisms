module

public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import PlanarHom.BinarySubtractionMachine

/-!
# Typed edge templates whose vertices carry unaries of the list

The typed substitution of the library (`familyStructuredFiniteQuery`) replaces every designated
edge of an input graph with prescribed domains by a fixed planar two-terminal template; its
templates carry no unary of the list, only the one domain indicator of each private vertex. Here
a template may also carry unaries of the list at any of its vertices, terminals included, as
long as each such unary is permitted on the domain of its vertex.

The substituted code then has its unary occurrences out of the canonical order (the unaries of
the list first, the domain indicators after them, in the order of the vertices). The query
reorders them (`normalize`), which changes neither the value nor the underlying graph.

* `TemplateTypingU`, `FamilyTypingU`: the typing of such templates;
* `normalize_substitute_encodedGraph`: the reordered substituted code is a typed input;
* `familyStructuredFiniteQueryU`, `appendStructuredFiniteQueryU`: the queries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.TypedUnaries

open Classical
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution PlanarHom.TypedGadgetAppend
open PlanarHom.FiniteLanguageAliases PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact

variable {bt ut dt : ℕ}

/-- A unary occurrence is one of the list (not a domain indicator). -/
def isOrd (ut : ℕ) (u : ℕ × ℕ) : Bool := decide (u.2 < ut)

/-- The unary occurrences of the list first, then the domain indicators, each in its order. -/
def normalize (ut : ℕ) (g : MixedCode) : MixedCode :=
  ⟨g.vertices, g.edges, g.unaries.filter (isOrd ut) ++ g.unaries.filter (fun u => !isOrd ut u)⟩

theorem mem_normalize_unaries (g : MixedCode) (u : ℕ × ℕ) :
    u ∈ (normalize ut g).unaries ↔ u ∈ g.unaries := by
  simp only [normalize, List.mem_append, List.mem_filter]
  cases isOrd ut u <;> simp

/-- The typing of a template whose vertices may carry unaries of the list: the domain
indicators, read in order, are one per private vertex; the edges are permitted between the
domains of their ends; every unary of the list is permitted on the domain of its vertex. -/
structure TemplateTypingU (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (t : Template) (tag : ℕ → Fin dt) : Prop where
  valid : t.code.Valid bt (ut + dt)
  domains : t.unaries.filter (fun u => !isOrd ut u) = (List.range t.privateCount).map
    (fun j => (t.boundary + j, ut + (tag (t.boundary + j)).val))
  edges : ∀ e (he : e ∈ t.edges), B ⟨e.2.2, (valid.1 e he).2.2⟩ (tag e.1) (tag e.2.1)
  ordinary : ∀ u ∈ t.unaries, ∀ h : u.2 < ut, T ⟨u.2, h⟩ (tag u.1)

/-- A template of the library is typed in this sense. -/
theorem TemplateTyping.to_u {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    {t : Template} {tag : ℕ → Fin dt} (h : TemplateTyping (ut := ut) B t tag) :
    TemplateTypingU B T t tag := by
  refine ⟨h.valid, ?_, h.edges, ?_⟩
  · rw [h.domains, List.filter_eq_self.mpr]
    intro u hu
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
    simp [isOrd]
  · intro u hu hlt
    rw [h.domains] at hu
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
    simp at hlt

/-- An intermediate code: domain indicators in canonical order among the indicators, all
occurrences typed. -/
structure TaggedU (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (g : MixedCode) (tag : ℕ → Fin dt) : Prop where
  valid : g.Valid bt (ut + dt)
  domains : g.unaries.filter (fun u => !isOrd ut u) = TypedGadgetAppend.domains ut g.vertices tag
  edges : ∀ e (he : e ∈ g.edges), B ⟨e.2.2, (valid.1 e he).2.2⟩ (tag e.1) (tag e.2.1)
  ordinary : ∀ u ∈ g.unaries, ∀ h : u.2 < ut, T ⟨u.2, h⟩ (tag u.1)

theorem TaggedU.attach {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    {g : MixedCode} {old : ℕ → Fin dt} (hg : TaggedU B T g old)
    {t : Template} {fresh : ℕ → Fin dt} (ht : TemplateTypingU B T t fresh)
    (ports : List ℕ) (hp : ports.length = t.boundary) (hr : ∀ v ∈ ports, v < g.vertices)
    (hboundary : ∀ v, v < t.boundary → old (ports.getD v 0) = fresh v) :
    TaggedU B T (attachTemplate t g ports) (attachTags g t old fresh) := by
  refine ⟨attachTemplate_valid t g ports ht.valid hg.valid hp hr, ?_, ?_, ?_⟩
  · change (g.unaries ++ t.unaries.map (remapUnary t g.vertices ports)).filter _ = _
    have hmap : (t.unaries.map (remapUnary t g.vertices ports)).filter
        (fun u => !isOrd ut u) =
        (t.unaries.filter (fun u => !isOrd ut u)).map (remapUnary t g.vertices ports) := by
      rw [List.filter_map]
      rfl
    rw [List.filter_append, hmap, hg.domains, ht.domains, List.map_map]
    rw [show (attachTemplate t g ports).vertices = g.vertices + t.privateCount from rfl,
      domains_attach]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [remapUnary, remapVertex]
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rw [attachTags_old _ _ _ _ _ (hg.valid.1 e he).1,
        attachTags_old _ _ _ _ _ (hg.valid.1 e he).2.1]
      exact hg.edges e he
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      have hav := ht.valid.1 a ha
      change B _ (attachTags g t old fresh (remapVertex t g.vertices ports a.1))
        (attachTags g t old fresh (remapVertex t g.vertices ports a.2.1))
      rw [attachTags_remap g t old fresh ports hp hr hboundary a.1 hav.1,
        attachTags_remap g t old fresh ports hp hr hboundary a.2.1 hav.2.1]
      exact ht.edges a ha
  · intro u hu hlt
    rcases List.mem_append.mp hu with hu | hu
    · rw [attachTags_old _ _ _ _ _ (hg.valid.2 u hu).1]
      exact hg.ordinary u hu hlt
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      have hav := ht.valid.2 a ha
      change T _ (attachTags g t old fresh (remapVertex t g.vertices ports a.1))
      rw [attachTags_remap g t old fresh ports hp hr hboundary a.1 hav.1]
      exact ht.ordinary a ha hlt

theorem compile_taggedU (ts : List Template)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (shared : ℕ) (initial : ℕ → Fin dt) (as : List Gate)
    (hgates : ∀ a ∈ as, a.Valid ts shared)
    (htags : ∀ a ∈ as, ∃ fresh, TemplateTypingU B T (gateTemplate ts a) fresh ∧
      ∀ v, v < (gateTemplate ts a).boundary → initial (a.2.getD v 0) = fresh v)
    (g : MixedCode) (tag : ℕ → Fin dt) (hg : TaggedU B T g tag)
    (hshared : shared ≤ g.vertices) (hretain : ∀ v, v < shared → tag v = initial v) :
    ∃ finalTag, TaggedU B T (compile ts ⟨g, as⟩) finalTag ∧
      ∀ v, v < shared → finalTag v = initial v := by
  induction as generalizing g tag with
  | nil => exact ⟨tag, hg, hretain⟩
  | cons a as ih =>
    have ha := hgates a (by simp)
    obtain ⟨fresh, ht, hports⟩ := htags a (by simp)
    let next := attachTags g (gateTemplate ts a) tag fresh
    have hn : TaggedU B T (compileStep ts g a) next := by
      apply hg.attach ht a.2 ha.2.1 (fun v hv => (ha.2.2 v hv).trans_le hshared)
      intro v hv
      have hv' : v < a.2.length := by rw [ha.2.1]; exact hv
      have hm : a.2.getD v 0 ∈ a.2 := by
        rw [List.getD_eq_getElem _ _ hv']
        exact List.getElem_mem hv'
      rw [hretain _ (ha.2.2 _ hm), hports v hv]
    have hnretain : ∀ v, v < shared → next v = initial v := by
      intro v hv
      rw [show next v = tag v from attachTags_old _ _ _ _ _ (hv.trans_le hshared)]
      exact hretain v hv
    obtain ⟨out, hout, hkeep⟩ := ih (fun b hb => hgates b (by simp [hb]))
      (fun b hb => htags b (by simp [hb])) (compileStep ts g a) next hn
      (hshared.trans (Nat.le_add_right _ _)) hnretain
    exact ⟨out, hout, hkeep⟩

/-- Reordering the unaries of a typed intermediate code gives a code of the library's form. -/
theorem TaggedU.toTagged {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    {g : MixedCode} {tag : ℕ → Fin dt} (hg : TaggedU B T g tag) :
    Tagged B T (g.unaries.filter (isOrd ut)) (normalize ut g) tag := by
  have hvalid : (normalize ut g).Valid bt (ut + dt) :=
    ⟨hg.valid.1, fun u hu => hg.valid.2 u ((mem_normalize_unaries g u).mp hu)⟩
  refine ⟨hvalid, ?_, hg.edges, ?_, ?_⟩
  · change g.unaries.filter (isOrd ut) ++ g.unaries.filter (fun u => !isOrd ut u) = _
    rw [hg.domains]
    rfl
  · intro u hu
    obtain ⟨hu, hlt⟩ := List.mem_filter.mp hu
    exact ⟨(hg.valid.2 u hu).1, of_decide_eq_true hlt⟩
  · intro u hu
    obtain ⟨hu', hlt⟩ := List.mem_filter.mp hu
    exact hg.ordinary u hu' _

/-- The typing of a family of templates with unaries, for every permitted pair of domains. -/
def FamilyTypingU (ts : List Template) (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) (BT : Fin ts.length → Fin dt → Fin dt → Prop) : Prop :=
  ∀ l x y, BT l x y → ∃ tag, TemplateTypingU B T (ts.get l) tag ∧ tag 0 = x ∧ tag 1 = y

theorem normalize_substitute_encodedGraph (ts : List Template)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (BT : Fin ts.length → Fin dt → Fin dt → Prop) (fallback : Fin dt)
    (ht : ∀ t ∈ ts, t.code.Valid bt (ut + dt)) (hb : ∀ t ∈ ts, t.boundary = 2)
    (hp : ∀ t (h : t ∈ ts), TwoTerminal.PlanarEdgeGadget (t.edgeGadget (hb t h) (ht t h)))
    (hfamily : FamilyTypingU ts B T BT)
    {g : MixedCode} (hg : EncodedGraph BT T g) :
    EncodedGraph B T (normalize ut (substitute ts g)) := by
  obtain ⟨original, hvalid, δ, htyped, hplanar, hdecode⟩ := hg
  rw [MixedCode.encoding.decode_encode] at hdecode
  have he : g = withDomains (unaryTypes := ut) original δ := Option.some.inj hdecode
  subst g
  let H := withDomains (unaryTypes := ut) original δ
  let tag := totalTag δ fallback
  have hv : H.Valid ts.length (ut + dt) := withDomains_valid original hvalid δ
  have hn := network_valid ts ht hb H hv
  have hdom : domainOccurrences (unaryTypes := ut) original δ = TypedGadgetAppend.domains ut original.vertices tag := by
    apply List.ext_getElem
    · simp [domainOccurrences, TypedGadgetAppend.domains]
    · intro i hi hj
      have hi' : i < original.vertices := by simpa [domainOccurrences] using hi
      simp [domainOccurrences, TypedGadgetAppend.domains, tag, totalTag, hi']
  have hbase : TaggedU B T (network H).base tag := by
    refine ⟨hn.1, ?_, ?_, ?_⟩
    · change (original.unaries ++ domainOccurrences (unaryTypes := ut) original δ).filter _ = _
      have h1 : original.unaries.filter (fun u => !isOrd ut u) = [] :=
        List.filter_eq_nil_iff.mpr fun u hu => by simp [isOrd, (hvalid.2 u hu).2]
      have h2 : (TypedGadgetAppend.domains ut original.vertices tag).filter
          (fun u => !isOrd ut u) = TypedGadgetAppend.domains ut original.vertices tag :=
        List.filter_eq_self.mpr fun u hu => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
          simp [isOrd]
      rw [List.filter_append, hdom, h1, h2, List.nil_append]
      rfl
    · simp [network]
    · intro u hu hlt
      change u ∈ original.unaries ++ domainOccurrences (unaryTypes := ut) original δ at hu
      rcases List.mem_append.mp hu with hu | hu
      · simpa only [tag, totalTag, (hvalid.2 u hu).1, ↓reduceDIte] using htyped.2 u hu
      · rw [hdom] at hu
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
        simp at hlt
  have htags : ∀ a ∈ (network H).gates, ∃ fresh,
      TemplateTypingU B T (gateTemplate ts a) fresh ∧
        ∀ v, v < (gateTemplate ts a).boundary → tag (a.2.getD v 0) = fresh v := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hev := hvalid.1 e he
    let l : Fin ts.length := ⟨e.2.2, hev.2.2⟩
    obtain ⟨fresh, hfresh, hs, hd⟩ := hfamily l (δ ⟨e.1, hev.1⟩) (δ ⟨e.2.1, hev.2.1⟩)
      (htyped.1 e he)
    have hget : gateTemplate ts (gate e) = ts.get l :=
      List.getD_eq_getElem ts emptyTemplate hev.2.2
    refine ⟨fresh, by rwa [hget], ?_⟩
    intro v hv'
    have htwo : (gateTemplate ts (gate e)).boundary = 2 := by
      rw [hget]
      exact hb _ (List.get_mem _ _)
    have hv2 : v = 0 ∨ v = 1 := by omega
    rcases hv2 with rfl | rfl
    · simpa only [gate, List.getD_cons_zero, tag, totalTag, hev.1, ↓reduceDIte] using hs.symm
    · simpa only [gate, List.getD_cons_succ, List.getD_cons_zero, tag, totalTag,
        hev.2.1, ↓reduceDIte] using hd.symm
  obtain ⟨out, hout, _⟩ := compile_taggedU ts B T original.vertices tag
    (network H).gates hn.2.2 htags (network H).base tag hbase (by rfl) (by intros; rfl)
  exact hout.toTagged.encodedGraph (substitute_planarValid ts ht hb hp H ⟨hv, hplanar⟩).2

/-- Reordering the unaries does not change the value. -/
theorem evaluate_normalize {C R : Type} [Fintype C] [CommSemiring R] {b u : ℕ} (g : MixedCode)
    (hg : g.Valid b u) (hn : (normalize ut g).Valid b u) (M : Fin b → Matrix C C R)
    (U : Fin u → C → R) (w : C → R) :
    (normalize ut g).evaluate hn M U w = g.evaluate hg M U w := by
  unfold MixedCode.evaluate
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  exact ((List.filter_append_perm (isOrd ut) g.unaries).map _).prod_eq

theorem fp_normalize (ut : ℕ) : FP encoding encoding (normalize ut) := by
  let item := BitEncoding.nat.prod BitEncoding.nat
  have hlt : FP item BitEncoding.bool (isOrd ut) :=
    ((fp_snd BitEncoding.nat BitEncoding.nat).pair (fp_const item BitEncoding.nat ut)).comp
      BinaryArithmetic.fp_comparison
  have hnot : FP item BitEncoding.bool (fun u => !isOrd ut u) :=
    hlt.comp (ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool Bool.not)
  have f1 := fp_unaries.comp (ListFilterMachines.fp_filter item _ hlt)
  have f2 := fp_unaries.comp (ListFilterMachines.fp_filter item _ hnot)
  have unaries := (f1.pair f2).comp (ListMutationMachines.fp_append item)
  exact (fp_vertices.pair (fp_edges.pair unaries)).transportOutput (fun _ => rfl)

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension a : ℕ}

theorem normalize_substitute_valid (ts : List Template)
    (ht : ∀ t ∈ ts, t.code.Valid bt (ut + dt)) (hb : ∀ t ∈ ts, t.boundary = 2) (g : MixedCode)
    (hg : g.Valid ts.length (ut + dt)) :
    (normalize ut (substitute ts g)).Valid bt (ut + dt) :=
  ⟨(substitute_valid ts ht hb g hg).1,
    fun u hu => (substitute_valid ts ht hb g hg).2 u ((mem_normalize_unaries _ u).mp hu)⟩

/-- **Substitution of typed templates whose vertices carry unaries of the list.** -/
def familyStructuredFiniteQueryU
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ts : List Template)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (BT : Fin ts.length → Fin dt → Fin dt → Prop)
    (fallback : Fin dt)
    (ht : ∀ t ∈ ts, t.code.Valid bt (ut + dt))
    (hb : ∀ t ∈ ts, t.boundary = 2)
    (hp : ∀ t (h : t ∈ ts),
      TwoTerminal.PlanarEdgeGadget (t.edgeGadget (hb t h) (ht t h)))
    (hfamily : FamilyTypingU ts B T BT) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BT T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph BT T g} =>
        totalEvaluation (interactions ts M (extendedUnaries U D))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let queries : MixedCode → List MixedCode := fun g => [normalize ut (substitute ts g)]
  let hqueries : FP encoding encoding.list queries :=
    (((fp_substitute ts).comp (fp_normalize ut)).pair (fp_const encoding encoding.list [])).comp
      (PlanarHom.ListMutationMachines.fp_cons encoding)
  let hrecover : FP (encoding.prod (numberFieldEncoding basis).list)
      (numberFieldEncoding basis)
      (fun pair : MixedCode × List K => pair.2.sum) :=
    (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph BT T) (EncodedGraph B T)
    (totalEvaluation (interactions ts M (extendedUnaries U D))
      (extendedUnaries U D) (fun _ => 1))
    (totalEvaluation M (extendedUnaries U D) (fun _ => 1))
    queries (fun _ answers => answers.sum) hqueries hrecover
  · intro g hg query hq
    obtain rfl := List.mem_singleton.mp hq
    exact normalize_substitute_encodedGraph ts B T BT fallback ht hb hp hfamily hg
  · intro g hg
    have hv := (hg.planarValid BT T).1
    simp only [queries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M (extendedUnaries U D) (fun _ => 1)
      (normalize ut (substitute ts g)) (normalize_substitute_valid ts ht hb g hv),
      evaluate_normalize (substitute ts g) (substitute_valid ts ht hb g hv)]
    rw [totalEvaluation_valid
      (interactions ts M (extendedUnaries U D))
      (extendedUnaries U D) (fun _ => 1) g hv]
    exact evaluate_substitute ts ht hb g hv M (extendedUnaries U D)

def indexedFamilyStructuredFiniteQueryU
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ts : Fin a → Template)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (BT : Fin a → Fin dt → Fin dt → Prop)
    (fallback : Fin dt)
    (ht : ∀ l, (ts l).code.Valid bt (ut + dt))
    (hb : ∀ l, (ts l).boundary = 2)
    (hp : ∀ l, TwoTerminal.PlanarEdgeGadget
      ((ts l).edgeGadget (hb l) (ht l)))
    (hfamily : ∀ l x y, BT l x y → ∃ tag,
      TemplateTypingU B T (ts l) tag ∧ tag 0 = x ∧ tag 1 = y) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BT T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph BT T g} =>
        totalEvaluation (fun l => templateInteraction (ts l) M (extendedUnaries U D))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let xs := List.ofFn ts
  let cast : Fin a ≃ Fin xs.length := (finCongr (by simp [xs])).symm
  let BX := BT ∘ cast.symm
  have hget (l : Fin xs.length) : xs.get l = ts (cast.symm l) := by
    simp only [xs, List.get_eq_getElem, List.getElem_ofFn]
    congr 1
  have hx : ∀ t ∈ xs, t.code.Valid bt (ut + dt) := by
    intro t hm
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hm
    exact ht l
  have hxb : ∀ t ∈ xs, t.boundary = 2 := by
    intro t hm
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hm
    exact hb l
  have hxp : ∀ t (h : t ∈ xs), TwoTerminal.PlanarEdgeGadget
      (t.edgeGadget (hxb t h) (hx t h)) := by
    intro t hm
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hm
    exact hp l
  have hxf : FamilyTypingU xs B T BX := by
    intro l x y h
    rw [hget]
    exact hfamily (cast.symm l) x y h
  have hv : interactions xs M (extendedUnaries U D) ∘ cast =
      fun l => templateInteraction (ts l) M (extendedUnaries U D) := by
    funext l i j
    change templateInteraction (xs.get (cast l)) M (extendedUnaries U D) i j = _
    rw [hget, Equiv.symm_apply_apply]
  have relabel := domainBinaryRelabelStructuredFiniteQuery basis cast
    (interactions xs M (extendedUnaries U D)) U (fun _ => 1)
    D BT BX T (by
      intro l x y h
      simpa only [BX, Function.comp_apply, Equiv.symm_apply_apply] using h)
  rw [hv] at relabel
  exact (familyStructuredFiniteQueryU basis xs M U D B T BX fallback
    hx hxb hxp hxf).comp relabel


def appendStructuredFiniteQueryU
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (A : Fin dt → Fin dt → Prop)
    (fallback : Fin dt)
    (t : Template)
    (ht : t.code.Valid bt (ut + dt))
    (hb : t.boundary = 2)
    (hp : TwoTerminal.PlanarEdgeGadget (t.edgeGadget hb ht))
    (hnew : ∀ x y, A x y → ∃ tag,
      TemplateTypingU B T t tag ∧ tag 0 = x ∧ tag 1 = y) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B A) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B A) T g} =>
        totalEvaluation
          (appendOne M (templateInteraction t M (extendedUnaries U D)))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let ts : Fin (bt + 1) → Template := appendOne identityTemplate t
  have hvalid : ∀ l, (ts l).code.Valid bt (ut + dt) := by
    intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa only [ts, appendOne, Fin.addCases_left, identityTemplate] using
        (ofColoredTwoTerminal_valid (ut:=ut+dt) singleFinEdge (fun _ => l))
    · simpa only [ts, appendOne, Fin.addCases_right] using ht
  have hboundary : ∀ l, (ts l).boundary = 2 := by
    intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [ts, appendOne, Fin.addCases_left,
        identityTemplate, ofColoredTwoTerminal_boundary]
    · simpa only [ts, appendOne, Fin.addCases_right] using hb
  have hplanar : ∀ l, TwoTerminal.PlanarEdgeGadget
      ((ts l).edgeGadget (hboundary l) (hvalid l)) := by
    have transfer (s z : Template)
        (hs : s.code.Valid bt (ut + dt))
        (hz : z.code.Valid bt (ut + dt))
        (bs : s.boundary = 2) (bz : z.boundary = 2)
        (he : s = z)
        (h : TwoTerminal.PlanarEdgeGadget (z.edgeGadget bz hz)) :
        TwoTerminal.PlanarEdgeGadget (s.edgeGadget bs hs) := by
      subst z
      exact h
    intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · exact transfer _ _ _
        (ofColoredTwoTerminal_valid singleFinEdge (fun _ => l))
        _ rfl
        (by simp only [ts, appendOne, Fin.addCases_left, identityTemplate])
        (ofColoredTwoTerminal_planar singleFinEdge
          (fun _ => l) singleFinEdge_planar)
    · exact transfer _ _ _ ht _ hb
        (by simp only [ts, appendOne, Fin.addCases_right]) hp
  have hfamily : ∀ l x y, appendOne B A l x y →
      ∃ tag, TemplateTypingU B T (ts l) tag ∧
        tag 0 = x ∧ tag 1 = y := by
    intro l
    refine Fin.addCases (fun l x y h => ?_) (fun l x y h => ?_) l
    · simp only [appendOne, Fin.addCases_left] at h
      obtain ⟨tag, htag, h0, h1⟩ := identityTemplate_typed (ut:=ut) B l x y h
      exact ⟨tag, by simpa only [ts, appendOne, Fin.addCases_left] using TemplateTyping.to_u (T := T) htag, h0, h1⟩
    · simp only [appendOne, Fin.addCases_right] at h
      simpa only [ts, appendOne, Fin.addCases_right] using hnew x y h
  have he : (fun l => templateInteraction (ts l) M (extendedUnaries U D)) =
      appendOne M (templateInteraction t M (extendedUnaries U D)) := by
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa only [ts, appendOne, Fin.addCases_left, identityTemplate] using
        (identityTemplate_signature l M (extendedUnaries U D))
    · simp only [ts, appendOne, Fin.addCases_right]
  have r := indexedFamilyStructuredFiniteQueryU basis ts M U D B T
    (appendOne B A) fallback hvalid hboundary hplanar hfamily
  rw [he] at r
  exact r



end SymPlGH.Paper.TypedUnaries
