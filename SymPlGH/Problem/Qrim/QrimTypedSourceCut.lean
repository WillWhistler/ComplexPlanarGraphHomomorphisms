module

public import SymPlGH.Problem.Qrim.QrimSourceShoreRead
public import SymPlGH.Problem.Qrim.QrimNumberedQueryTyping

/-!
# The measured Q-rim cut from an actual typed source code

Original marked packages determine which binary occurrences bear
returns and which cross the two shores. The numeric side list is
read directly from the standard encoded source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph
open PlanarHom.PrescribedDomains PlanarHom.TypedGadgetAppend
open SymPlGH.Complexity.Structured
open scoped Classical


/-- Keep the paid palette policy, using the return label on the row
shore and ordinary cross occurrences on opposite shores. -/
def QrimSourcePolicy {b : ℕ} (B : Fin b → Fin 2 → Fin 2 → Prop)
    (returnLabel : Fin b) (tag : Fin 2) (label : Fin b) (s t : Fin 2) : Prop :=
  B label s t ∧ if label = returnLabel then s = tag ∧ t = tag else s ≠ t

theorem qrimSourceShoreRows_atVertex {u : ℕ} (g : MixedCode) (δ : Fin g.vertices → Fin 2)
    (tag : Fin 2) (v : Fin g.vertices) :
    (qrimSourceShoreRows (u+(1-tag).val) (withDomains (unaryTypes := u) g δ)).getD v.val false =
      decide (δ v = 1-tag) := by
  have inside : v.val < (List.ofFn (fun i => decide (δ i = 1-tag))).length :=
    List.length_ofFn.symm ▸ v.isLt
  rw [qrimSourceShoreRows_withDomains,List.getD_eq_getElem _ _ inside,List.getElem_ofFn]

private def oldTag (g : MixedCode) (δ : Fin g.vertices → Fin 2) (tag : Fin 2) (j : ℕ) : Fin 2 :=
  if h : j < g.vertices then δ ⟨j,h⟩ else tag

private theorem oldTag_atVertex (g : MixedCode) (δ : Fin g.vertices → Fin 2)
    (tag : Fin 2) (v : Fin g.vertices) : oldTag g δ tag v.val = δ v := dite_eq_left v.isLt

private theorem qrim_typed_base {b u : ℕ} (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (g : MixedCode) (valid : g.Valid b u) (δ : Fin g.vertices → Fin 2)
    (ret : Fin b) (tag : Fin 2) (typed : Typed (QrimSourcePolicy B ret tag) T g valid δ) :
    Tagged B T g.unaries (withDomains (unaryTypes := u) g δ) (oldTag g δ tag) := by
  refine ⟨withDomains_valid g valid δ,?_,?_,valid.2,?_⟩
  · change g.unaries ++ domainOccurrences (unaryTypes := u) g δ =
      g.unaries ++ TypedGadgetAppend.domains u g.vertices (oldTag g δ tag)
    apply congrArg (g.unaries ++ ·)
    apply List.ext_getElem
    · simp [domainOccurrences,TypedGadgetAppend.domains]
    · intro i hi hj
      have fits : i < g.vertices := by simpa [domainOccurrences] using hi
      simp only [domainOccurrences,TypedGadgetAppend.domains,List.getElem_ofFn,List.getElem_map,List.getElem_range]
      exact congrArg (fun t : Fin 2 => (i,u+t.val)) (oldTag_atVertex g δ tag ⟨i,fits⟩).symm
  · intro e seen
    have evidence := (typed.1 e seen).1
    have fits := valid.1 e seen
    rw [show oldTag g δ tag e.1 = δ ⟨e.1,fits.1⟩ from dite_eq_left fits.1,
      show oldTag g δ tag e.2.1 = δ ⟨e.2.1,fits.2.1⟩ from dite_eq_left fits.2.1]
    exact evidence
  · intro j seen
    have fits := valid.2 j seen
    rw [show oldTag g δ tag j.1 = δ ⟨j.1,fits.1⟩ from dite_eq_left fits.1]
    exact typed.2 j seen

private theorem sourceTag_matches {u : ℕ} (g : MixedCode) (δ : Fin g.vertices → Fin 2)
    (tag : Fin 2) (v : Fin g.vertices) :
    oldTag g δ tag v.val = QrimPlacedRows.qrimOldTag
      (fun v : Fin g.vertices =>
        (qrimSourceShoreRows (u+(1-tag).val) (withDomains (unaryTypes := u) g δ)).getD v.val false) tag v := by
  rw [oldTag_atVertex, QrimPlacedRows.qrimOldTag,qrimSourceShoreRows_atVertex]
  generalize δ v = siteTag
  fin_cases tag <;> fin_cases siteTag <;> decide

private theorem other_ends (tag s t : Fin 2) (different : s ≠ t) :
    (decide (s = 1-tag) = false ∧ decide (t = 1-tag) = true) ∨
    (decide (s = 1-tag) = true ∧ decide (t = 1-tag) = false) := by
  fin_cases tag <;> fin_cases s <;> fin_cases t <;> simp_all

/-- The actual reserved shore reader yields both exact incidence
rules of the geometric Q-rim placer. -/
theorem qrimSourceCut_incidence {b u : ℕ} (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (g : MixedCode) (valid : g.Valid b u) (δ : Fin g.vertices → Fin 2)
    (ret : Fin b) (tag : Fin 2) (typed : Typed (QrimSourcePolicy B ret tag) T g valid δ) :
    let w := withDomains (unaryTypes := u) g δ
    let H := w.toMultiGraph (withDomains_valid g valid δ)
    let sides := qrimSourceShoreRows (u+(1-tag).val) w
    let R := qrimMixedReturnOccurrences ret.val w
    (∀ e ∈ R, sides.getD (H.src e).val false = false ∧ sides.getD (H.dst e).val false = false) ∧
      (∀ e ∉ R, (sides.getD (H.src e).val false = false ∧ sides.getD (H.dst e).val false = true) ∨
        (sides.getD (H.src e).val false = true ∧ sides.getD (H.dst e).val false = false)) := by
  intro w H sides R
  have read (v : Fin w.vertices) : sides.getD v.val false = decide (δ v = 1-tag) :=
    qrimSourceShoreRows_atVertex g δ tag v
  have allowed (e : Fin g.edges.length) :
      let label : Fin b := ⟨g.edges[e.val].2.2,(valid.1 _ (List.getElem_mem e.isLt)).2.2⟩
      if label = ret then δ (H.src e) = tag ∧ δ (H.dst e) = tag else δ (H.src e) ≠ δ (H.dst e) :=
    (typed.1 _ (List.getElem_mem e.isLt)).2
  constructor
  · intro e member
    have same : (⟨g.edges[e.val].2.2,(valid.1 _ (List.getElem_mem e.isLt)).2.2⟩ : Fin b) = ret :=
      Fin.ext (Finset.mem_filter.mp member).2
    have ends := allowed e
    dsimp only at ends
    rw [ite_eq_left same] at ends
    simp only [read (H.src e),read (H.dst e),ends.1,ends.2]
    fin_cases tag <;> decide
  · intro e absent
    have different : (⟨g.edges[e.val].2.2,(valid.1 _ (List.getElem_mem e.isLt)).2.2⟩ : Fin b) ≠ ret := by
      intro same
      exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Fin.val same⟩)
    have ends := allowed e
    dsimp only at ends
    rw [ite_eq_right different] at ends
    simp only [read (H.src e),read (H.dst e)]
    exact other_ends tag (δ (H.src e)) (δ (H.dst e)) ends

/-- The actual costed query lands in the common paid palette from
the same ordered source marks used to place the rim. -/
theorem numberedPaidQrimSourceQuery_encoded {b u : ℕ}
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (cross maskP maskQ paidP ret : Fin b) (tag : Fin 2) (h : ℕ)
    (crossAt : B cross tag (1-tag)) (rowAt : B maskP tag tag)
    (columnAt : B maskQ (1-tag) (1-tag)) (paidAt : B paidP tag tag)
    (g : MixedCode) (source : EncodedGraph (QrimSourcePolicy B ret tag) T g)
    (connected : (GraphComponentCode.support g).Connected) (edgeful : 0 < g.edges.length) :
    EncodedGraph B T ((numberedPaidQrimQueryProgram cross maskP maskQ paidP tag h u ret.val).run
      ((numberedQrimSourceInputProgram u tag).run g)) := by
  obtain ⟨raw,valid,δ,typed,planeRaw,written⟩ := source
  have same : g = withDomains (unaryTypes := u) raw δ :=
    Option.some.inj ((MixedCode.encoding.decode_encode g).symm.trans written)
  subst g
  let w := withDomains (unaryTypes := u) raw δ
  have plane : w.PlanarValid b (u+2) := ⟨withDomains_valid raw valid δ,planeRaw⟩
  let sides := qrimSourceShoreRows (u+(1-tag).val) w
  obtain ⟨rowEdge,crossEdge⟩ := qrimSourceCut_incidence B T raw valid δ ret tag typed
  obtain ⟨_,_,C,_,component,read⟩ := exists_numberedQrimDrawing_ofMixedCode w plane connected edgeful
    ret.val sides h rowEdge crossEdge
  let input := (numberedQrimMixedInputProgram ret.val).run (w,sides)
  rw [numberedQrimSourceInputProgram_run,numberedPaidQrimQueryProgram_run]
  exact C.actualQrimCompile_encoded input (component := component) read (qrim_typed_base B T raw valid δ ret tag typed)
    cross maskP maskQ paidP tag h crossAt rowAt columnAt paidAt (sourceTag_matches (u := u) raw δ tag)

end SymPlGH.TwoSorted
