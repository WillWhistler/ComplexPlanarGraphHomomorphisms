module

public import SymPlGH.Paper.FormHardnessRestrict

/-!
# Pinning over an insertable list, for any set of colours

The general form of pinning at one root (Lemma 18.6). A rooted
typed plane graph is a typed plane input with at least one vertex, read with
vertex `0` as its root; it need not be connected. Its rooted value at a
colour `c` is its value with the colour of the root fixed to `c`. For every
fixed set `C` of colours, with no closure hypothesis on `C`, the sum of the
rooted value over the colours of `C` is computed by one costed finite query
of the same typed language with its full domains. The colours outside the
domain of the root tag contribute nothing, so on a root of tag `s` the sum
runs over the colours of `D s ∩ C` (`rootedSum_eq_of_rootTag`).

The probes are the language's own rooted inputs, glued at the root; the
recovery row is the fixed interpolation row of the component moments, with
the indicator of `C` as weight. Classes of colours that no probe tells apart
are averaged over, since every pinned value is constant on them. The probes
and the coefficients depend on the language and on `C`, not on the input.

The bipartite problem of a matrix and the lists insertable for it are the
case of a typed language whose tags are the two sides: the root then lies
on a prescribed side, and the domain of its tag consists of the colours of
that side.

* `pinQuery`: the query into the language's own typed plane problem.
* `pinQueryOf`, `pinning_over_list`: composed with any costed finite query
  of the language.
* `PaidLabels.pin`, `PaidLabels.pinning_over_list`: the form for an
  insertable list, into the public problem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FormHardness.Pinning

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open SymPlGH.Paper.FormHardness
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

variable {bt ut dt q : ℕ} {K : Type} [Field K]

/-! ### Rooted inputs and rooted sums -/

/-- A rooted typed plane graph: a typed plane input with at least one
vertex, its vertex `0` being the root. -/
def PinInput (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (g : MixedCode) : Prop :=
  EncodedGraph B T g ∧ 0 < g.vertices

/-- The sum of the rooted value of a typed code over the colours of `C`:
the rooted value at `c` is the value with the colour of vertex `0` fixed to
`c`. -/
def rootedSum (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (D : Fin dt → Set (Fin q)) (C : Set (Fin q)) (g : MixedCode) : K :=
  ∑ c ∈ Finset.univ.filter (· ∈ C), pinnedValues M U D g c

theorem rootedSum_eq_codePinned (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (D : Fin dt → Set (Fin q)) (C : Set (Fin q)) (g : MixedCode) :
    rootedSum M U D C g = codePinned g M U D (fun a => if a ∈ C then 1 else 0) := by
  rw [codePinned_eq_sum, rootedSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  split <;> simp [pinnedValues]

theorem pinInput_unpack {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    {g : MixedCode} (h : PinInput B T g) :
    ∃ (g₀ : MixedCode) (hg : g₀.Valid bt ut) (_ : 0 < g₀.vertices) (δ : Fin g₀.vertices → Fin dt),
      PrescribedDomains.Typed B T g₀ hg δ ∧ g₀.underlying.PlanarValid ∧
        g = withDomains (unaryTypes := ut) g₀ δ := by
  obtain ⟨encoded, hn⟩ := h
  obtain ⟨g₀, hg, δ, ht, plane, rfl⟩ := encodedGraph_unpack encoded
  exact ⟨g₀, hg, hn, δ, ht, plane, rfl⟩

/-! ### The probes of one root tag -/

section Tag

variable (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
  (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
  (s : Fin dt)

/-- A rooted typed plane graph whose root has tag `s`. -/
def TagInput (g : MixedCode) : Prop := PinInput B T g ∧ rootTagCode ut g = s.val

theorem tagInput_unpack {g : MixedCode} (h : TagInput B T s g) :
    ∃ (g₀ : MixedCode) (hg : g₀.Valid bt ut) (hn : 0 < g₀.vertices) (δ : Fin g₀.vertices → Fin dt),
      PrescribedDomains.Typed B T g₀ hg δ ∧ g₀.underlying.PlanarValid ∧ δ ⟨0, hn⟩ = s ∧
          g = withDomains (unaryTypes := ut) g₀ δ := by
  obtain ⟨rooted, tag⟩ := h
  obtain ⟨g₀, hg, hn, δ, ht, plane, rfl⟩ := pinInput_unpack rooted
  refine ⟨g₀, hg, hn, δ, ht, plane, Fin.ext ?_, rfl⟩
  rw [← rootTagCode_withDomains g₀ hg hn δ]
  exact tag

/-- The pairs of colours whose rooted values differ on some rooted input
with root tag `s`. -/
abbrev Separated : Type :=
  {pr : Fin q × Fin q // ∃ g : {g // TagInput B T s g},
    pinnedValues M U D g.val pr.1 ≠ pinnedValues M U D g.val pr.2}

instance : Fintype (Separated B T M U D s) := Fintype.ofFinite _

theorem exists_separatingProbe (pr : Separated B T M U D s) :
    ∃ P : Probe bt ut dt, P.Typed B T ∧ P.rootTag = s ∧
      ∀ c, indicator (D s) c * P.rootedValue M U D c =
        pinnedValues M U D (Classical.choose pr.property).val c := by
  obtain ⟨g₀, hg, hn, δ, ht, plane, root, same⟩ :=
    tagInput_unpack B T s (Classical.choose pr.property).property
  obtain ⟨P, typed, tag, value⟩ := exists_probe M U D g₀ hg hn δ ht plane
  refine ⟨P, typed, tag.trans root, fun c => ?_⟩
  calc indicator (D s) c * P.rootedValue M U D c
      = Probe.pinned g₀ hn M U D δ (fun a => if a = c then 1 else 0) := by rw [← root]; exact value c
    _ = _ := by rw [pinnedValues, same, codePinned_withDomains g₀ hg hn]

/-- A probe chosen for a separated pair: a rooted input of root tag `s` on
which the rooted values of the pair differ. -/
def separatingProbe (pr : Separated B T M U D s) : Probe bt ut dt :=
  Classical.choose (exists_separatingProbe B T M U D s pr)

theorem separatingProbe_spec (pr : Separated B T M U D s) :
    (separatingProbe B T M U D s pr).Typed B T ∧ (separatingProbe B T M U D s pr).rootTag = s ∧
      ∀ c, indicator (D s) c * (separatingProbe B T M U D s pr).rootedValue M U D c =
        pinnedValues M U D (Classical.choose pr.property).val c :=
  Classical.choose_spec (exists_separatingProbe B T M U D s pr)

/-- The profile of a colour: its rooted values under the separating
probes, with the domain indicator of tag `s`. -/
def profile (c : Fin q) (pr : Separated B T M U D s) : K :=
  indicator (D s) c * (separatingProbe B T M U D s pr).rootedValue M U D c

/-- Colours with equal profiles have equal rooted values on every rooted
input of root tag `s`. -/
theorem pinnedValues_eq_of_profile (g : MixedCode) (hg : TagInput B T s g) (i j : Fin q)
    (same : profile B T M U D s j = profile B T M U D s i) :
    pinnedValues M U D g j = pinnedValues M U D g i := by
  by_contra different
  let pr : Separated B T M U D s := ⟨(j, i), ⟨g, hg⟩, different⟩
  have read := congrFun same pr
  unfold profile at read
  rw [(separatingProbe_spec B T M U D s pr).2.2, (separatingProbe_spec B T M U D s pr).2.2] at read
  exact Classical.choose_spec pr.property read

/-- The sample grid of the moment interpolation. -/
abbrev Grid := SymPlGH.GHStatement.ComponentMomentGrid (Fin q) (Separated B T M U D s)

/-- The word of probes of one sample: every separating probe as often as
the sample says. -/
def sampleWord (t : Grid B T M U D s) : List (Probe bt ut dt) :=
  (List.ofFn fun j : Fin (Fintype.card (Separated B T M U D s)) =>
    let pr := (Fintype.equivFin (Separated B T M U D s)).symm j
    List.replicate (t pr).val (separatingProbe B T M U D s pr)).flatten

theorem sampleWord_mem (t : Grid B T M U D s) (P : Probe bt ut dt)
    (member : P ∈ sampleWord B T M U D s t) :
    ∃ pr, P = separatingProbe B T M U D s pr := by
  unfold sampleWord at member
  obtain ⟨copies, inList, inside⟩ := List.mem_flatten.mp member
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp inList
  exact ⟨_, (List.mem_replicate.mp inside).2⟩

theorem sampleWord_product (t : Grid B T M U D s) (c : Fin q) :
    ((sampleWord B T M U D s t).map fun P => P.rootedValue M U D c).prod =
      ∏ pr : Separated B T M U D s,
        (separatingProbe B T M U D s pr).rootedValue M U D c ^ (t pr).val := by
  unfold sampleWord
  simp only [List.map_flatten, List.prod_flatten, List.map_ofFn, List.prod_ofFn]
  refine Fintype.prod_equiv (Fintype.equivFin (Separated B T M U D s)).symm _ _ ?_
  intro index
  simp only [Function.comp_apply, List.map_replicate, List.prod_replicate]

/-- The rooted value of a rooted input of root tag `s` vanishes at the
colours outside the domain of `s`. -/
theorem pinnedValues_eq_zero {g : MixedCode} (hg : TagInput B T s g) (c : Fin q)
    (hc : c ∉ D s) : pinnedValues M U D g c = 0 := by
  obtain ⟨g₀, valid, hn, δ, _, _, root, rfl⟩ := tagInput_unpack B T s hg
  rw [pinnedValues, codePinned_withDomains g₀ valid hn]
  unfold Probe.pinned
  apply Finset.sum_eq_zero
  intro σ _
  by_cases h : σ ⟨0, hn⟩ = c
  · have : ¬Allowed D δ σ := fun allowed => hc (h ▸ root ▸ allowed ⟨0, hn⟩)
    simp [Probe.term, this]
  · simp [h]

/-- **The moment of one sample.** Gluing the word of a sample at the root of
a rooted input of root tag `s` gives the component moment of its rooted
values with the profiles. -/
theorem total_glueWord (g : MixedCode) (hg : TagInput B T s g) (t : Grid B T M U D s) :
    totalEvaluation M (extendedUnaries U D) (fun _ => 1) (glueWord (sampleWord B T M U D s t) g) =
      SymPlGH.GHStatement.componentProbeMoment (profile B T M U D s) (pinnedValues M U D g) t := by
  have zero := pinnedValues_eq_zero B T M U D s hg
  obtain ⟨g₀, valid, hn, δ, _, _, root, rfl⟩ := tagInput_unpack B T s hg
  let w := sampleWord B T M U D s t
  have hn' : 0 < (glueRawWord w g₀).vertices := hn.trans_le (glueRawWord_vertices w g₀)
  have valid' := glueRawWord_valid w g₀ valid hn
  rw [glueWord_withDomains, totalEvaluation_valid _ _ _ _ (withDomains_valid _ valid' _),
    evaluate_withDomains _ valid', Probe.evaluateRestricted_eq_pinned _ valid' hn',
    pinned_glueRawWord w g₀ valid hn hn', ← codePinned_withDomains g₀ valid hn, codePinned_eq_sum]
  unfold SymPlGH.GHStatement.componentProbeMoment
  apply Finset.sum_congr rfl
  intro c _
  rw [one_mul, sampleWord_product, mul_comm]
  change pinnedValues M U D _ c * _ = _
  by_cases hc : c ∈ D s
  · congr 1
    apply Finset.prod_congr rfl
    intro pr _
    simp [profile, indicator, hc]
  · rw [zero c hc, zero_mul, zero_mul]

variable [CharZero K]

/-- The order of the samples. -/
def sampleOrder : Fin (Fintype.card (Grid B T M U D s)) ≃ Grid B T M U D s :=
  (Fintype.equivFin (Grid B T M U D s)).symm

/-- The queries for a rooted input of root tag `s`: one glued word per
sample. -/
def tagQueries (g : MixedCode) : List MixedCode :=
  List.ofFn fun k => glueWord (sampleWord B T M U D s (sampleOrder B T M U D s k)) g

/-- The fixed recovery row for root tag `s` and the set `C`. -/
def tagRecover (C : Set (Fin q)) (answers : List K) : K :=
  SymPlGH.Hardness.Ordinary.BlockRestriction.weightedMomentRecover (profile B T M U D s)
    (partWeight C) (sampleOrder B T M U D s) answers

theorem tagRecover_correct (C : Set (Fin q)) (g : MixedCode) (hg : TagInput B T s g) :
    tagRecover B T M U D s C
        ((tagQueries B T M U D s g).map
          (totalEvaluation M (extendedUnaries U D) (fun _ => 1))) =
      rootedSum M U D C g := by
  have samples : (tagQueries B T M U D s g).map
      (totalEvaluation M (extendedUnaries U D) (fun _ => 1)) =
      List.ofFn (fun k => SymPlGH.GHStatement.componentProbeMoment (profile B T M U D s)
        (pinnedValues M U D g) (sampleOrder B T M U D s k)) := by
    simp only [tagQueries, List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => total_glueWord B T M U D s g hg _)
  rw [samples, tagRecover, SymPlGH.Hardness.Ordinary.BlockRestriction.weightedMomentRecover_ofFn
    _ _ _ _ (fun i j same => pinnedValues_eq_of_profile B T M U D s g hg i j same),
    rootedSum_eq_codePinned, codePinned_eq_sum]
  rfl

end Tag

/-- On a rooted input whose root has tag `s`, the rooted sum over `C` runs
over the colours of `D s ∩ C`. -/
theorem rootedSum_eq_of_rootTag {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (C : Set (Fin q)) {s : Fin dt} {g : MixedCode} (hg : PinInput B T g)
    (tag : rootTagCode ut g = s.val) :
    rootedSum M U D C g = ∑ c ∈ Finset.univ.filter (· ∈ D s ∩ C), pinnedValues M U D g c := by
  have zero := pinnedValues_eq_zero B T M U D s ⟨hg, tag⟩
  unfold rootedSum
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c ∈ D s
  · simp [hc]
  · simp [hc, zero c hc]

/-! ### The query -/

section Query

variable {dimension : ℕ} [Algebra ℚ K]

/-- **Pinning at one root, for any set of colours.** For every fixed set
`C` of colours, the sum over the colours of `C` of the rooted value of a
rooted typed plane graph is computed by one costed finite query of the same
typed language with its full domains. -/
def pinQuery (basis : Module.Basis (Fin dimension) ℚ K)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (C : Set (Fin q)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (PinInput B T))
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // PinInput B T g} => rootedSum M U D C g.val)
      (fun g : {g // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  let F := numberFieldEncoding basis
  let queries := pickTag (rootTagCode ut) (fun s => tagQueries B T M U D s) [] (List.finRange dt)
  let recover : MixedCode → List K → K := fun g answers =>
    pickTag (fun pair : MixedCode × List K => rootTagCode ut pair.1)
      (fun s pair => tagRecover B T M U D s C pair.2) 0 (List.finRange dt) (g, answers)
  have hq : FP MixedCode.encoding MixedCode.encoding.list queries := by
    apply fp_pickTag _ _ _ (fp_rootTagCode ut)
    intro s
    have assembled := FixedVectorMachines.fp_assemble MixedCode.encoding MixedCode.encoding _
      (fun g k => glueWord (sampleWord B T M U D s (sampleOrder B T M U D s k)) g)
      (fun k => fp_glueWord _)
    exact assembled.transportOutput (fun _ => rfl)
  have hr : FP (MixedCode.encoding.prod F.list) F (fun pair => recover pair.1 pair.2) := by
    apply fp_pickTag _ _ _ ((fp_fst MixedCode.encoding F.list).comp (fp_rootTagCode ut))
    intro s
    exact (fp_snd MixedCode.encoding F.list).comp
      (SymPlGH.Hardness.Ordinary.BlockRestriction.fp_weightedMomentRecover basis _ _ _)
  have tagOf (g : MixedCode) (hg : PinInput B T g) :
      ∃ s : Fin dt, TagInput B T s g := by
    obtain ⟨g₀, valid, hn, δ, _, _, same⟩ := pinInput_unpack hg
    refine ⟨δ ⟨0, hn⟩, hg, ?_⟩
    rw [same, rootTagCode_withDomains g₀ valid hn δ]
  apply sourceCertifiedBatchFiniteQuery MixedCode.encoding MixedCode.encoding F F
    (PinInput B T) (EncodedGraph B T) (rootedSum M U D C)
    (totalEvaluation M (extendedUnaries U D) (fun _ => 1)) queries recover hq hr
  · intro g hg query member
    obtain ⟨s, hs⟩ := tagOf g hg
    have pick : queries g = tagQueries B T M U D s g :=
      pickTag_eq (rootTagCode ut) (fun s => tagQueries B T M U D s) [] g s hs.2 _
        (List.mem_finRange s)
    rw [pick] at member
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp member
    obtain ⟨g₀, valid, hn, δ, ht, plane, root, rfl⟩ := tagInput_unpack B T s hs
    apply encodedGraph_glueWord _ g₀ valid hn δ ht plane
    intro P member
    obtain ⟨pr, rfl⟩ := sampleWord_mem B T M U D s _ P member
    have spec := separatingProbe_spec B T M U D s pr
    exact ⟨spec.1, spec.2.1.trans root.symm⟩
  · intro g hg
    obtain ⟨s, hs⟩ := tagOf g hg
    have pickQ : queries g = tagQueries B T M U D s g :=
      pickTag_eq (rootTagCode ut) (fun s => tagQueries B T M U D s) [] g s hs.2 _
        (List.mem_finRange s)
    have pickR : recover g ((queries g).map (totalEvaluation M (extendedUnaries U D)
      (fun _ => 1))) =
        tagRecover B T M U D s C
          ((queries g).map (totalEvaluation M (extendedUnaries U D) (fun _ => 1))) :=
      pickTag_eq (fun pair : MixedCode × List K => rootTagCode ut pair.1)
        (fun s pair => tagRecover B T M U D s C pair.2) 0 (g, _) s hs.2 _ (List.mem_finRange s)
    rw [pickR, pickQ, tagRecover_correct B T M U D s C g hs]

variable {Q W : Type} {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W}
  {oracle : Q → W}

/-- **Pinning over a list.** If a typed language has a costed finite query
to an oracle, then for every fixed set `C` of colours, the sum over `C` of
the rooted value of a rooted typed plane graph of the language has one
too. -/
def pinQueryOf (basis : Module.Basis (Fin dimension) ℚ K)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (C : Set (Fin q))
    (available : MixedCode.DomainProductQuery basis M U (fun _ => 1) D B T qbits wbits oracle) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (PinInput B T))
      qbits (numberFieldEncoding basis).toFinEncoding wbits
      (fun g : {g // PinInput B T g} => rootedSum M U D C g.val) oracle :=
  available.comp (pinQuery basis B T M U D C)

/-- **Pinning over a list**, as a statement: under a costed finite query of
the typed language, the rooted sums over any fixed set of colours have
one. -/
theorem pinning_over_list (basis : Module.Basis (Fin dimension) ℚ K)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (C : Set (Fin q))
    (available : MixedCode.DomainProductQuery basis M U (fun _ => 1) D B T qbits wbits oracle) :
    Nonempty (StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (PinInput B T))
      qbits (numberFieldEncoding basis).toFinEncoding wbits
      (fun g : {g // PinInput B T g} => rootedSum M U D C g.val) oracle) :=
  ⟨pinQueryOf basis B T M U D C available⟩

end Query

end SymPlGH.Paper.FormHardness.Pinning

namespace SymPlGH.Structure.Rectangular.PaidLabels

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Reduction.Exact SymPlGH.Structure.Rectangular SymPlGH.Paper.FormHardness.Pinning

variable {hostColours q dt : ℕ} {P : Presentation hostColours} {F : ExactFieldPresentation}
  {D : Fin dt → Set (Fin q)}

/-- **Pinning over an insertable list.** For an insertable list `L` and any
fixed set `C` of colours, the sum over the colours of `C` of the rooted
value of a rooted typed plane graph over `L` is computed by a costed finite
query of the public problem of `P`. -/
def pin (L : PaidLabels P F D) (C : Set (Fin q)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (PinInput L.Bp L.T))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g // PinInput L.Bp L.T g} => rootedSum L.M L.U D C g.val)
      (value P) :=
  pinQueryOf F.planarHomBasis L.Bp L.T L.M L.U D C L.query

/-- **Pinning over an insertable list**, as a statement. -/
theorem pinning_over_list (L : PaidLabels P F D) (C : Set (Fin q)) :
    Nonempty (StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (PinInput L.Bp L.T))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g // PinInput L.Bp L.T g} => rootedSum L.M L.U D C g.val)
      (value P)) :=
  ⟨L.pin C⟩

end SymPlGH.Structure.Rectangular.PaidLabels
