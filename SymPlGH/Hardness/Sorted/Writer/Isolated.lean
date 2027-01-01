module

public import SymPlGH.Hardness.Sorted.Writer.Graph
public import PlanarHom.GraphDegreeMachines
public import PlanarHom.UnaryNatConversionMachine

/-!
# The number of isolated vertices, computed

The isolated vertices of the graph are those of degree zero
(`isoCount_eq_isoNat`); their number is computed in polynomial time from
the degree list (`fp_isoNat`). It is the exponent of the factor `q` of
the recovery of the graph writer (Lemma 21.5).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Writer

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.GraphDegreeMachines
open SymPlGH.Medial PlanarHom.RadialPotts.Assembly
open scoped Classical

/-- The number of vertices of degree zero. -/
def isoNat (g : MixedCode) : ℕ := ((degrees g).filter (fun k => decide (k = 0))).length

/-- The number of isolated vertices is polynomial-time computable in unary. -/
theorem fp_isoNat : FP encoding BitEncoding.unaryNat isoNat := by
  have hconv := PlanarHom.ListMapMachines.fp_map BitEncoding.unaryNat BitEncoding.nat id
    PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hpair := (fp_degrees.comp hconv).pair (fp_const encoding BitEncoding.nat 0)
  exact (hpair.comp fp_count).congr (fun g => by simp [isoNat])

variable (g : MixedCode) {b : ℕ} (hg : g.Valid b 0)

/-- A vertex is an endpoint exactly when some edge has it as an end. -/
theorem mem_endpoints_iff (v : ℕ) :
    v ∈ endpoints g.edges ↔ ∃ e : Fin g.edges.length, (g.edges.get e).1 = v ∨ (g.edges.get e).2.1 = v := by
  simp only [endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨e, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨e, by rcases h with h | h <;> simp [h]⟩
  · rintro ⟨e, h⟩
    exact ⟨g.edges.get e, List.get_mem _ _, by rcases h with h | h <;> simp [← h]⟩

/-- A vertex has degree zero exactly when it is not an endpoint of an edge. -/
theorem degree_eq_zero_iff (v : ℕ) : degree g v = 0 ↔ v ∉ endpoints g.edges := by
  simp only [degree, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  exact ⟨fun h hv => h v hv rfl, fun h x hx hxv => h (hxv ▸ hx)⟩

/-- A vertex hosts some dart exactly when it is an endpoint. -/
theorem mem_range_hostOf_iff (v : Fin g.vertices) :
    v ∈ Set.range (hostOf g hg) ↔ v.val ∈ endpoints g.edges := by
  rw [mem_endpoints_iff]
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨⟨e, s⟩, rfl⟩ := (dartIndexEquiv g.edges.length).surjective d
    refine ⟨e, ?_⟩
    cases s
    · right
      change _ = (computedRotationDartHost g hg (dartIndexEquiv _ (e, false))).val
      rw [computedRotationDartHost_first]; rfl
    · left
      change _ = (computedRotationDartHost g hg (dartIndexEquiv _ (e, true))).val
      rw [computedRotationDartHost_second]; rfl
  · rintro ⟨e, h | h⟩
    · refine ⟨dartIndexEquiv _ (e, true), Fin.ext ?_⟩
      change (computedRotationDartHost g hg (dartIndexEquiv _ (e, true))).val = _
      rw [computedRotationDartHost_second]; exact h
    · refine ⟨dartIndexEquiv _ (e, false), Fin.ext ?_⟩
      change (computedRotationDartHost g hg (dartIndexEquiv _ (e, false))).val = _
      rw [computedRotationDartHost_first]; exact h

/-- The number of isolated vertices equals its computed value. -/
theorem isoCount_eq_isoNat : isoCount g hg = isoNat g := by
  unfold isoCount isoNat degrees
  rw [List.filter_map, List.length_map, List.filter_reverse, List.length_reverse]
  rw [Fintype.card_subtype]
  have hset : (Finset.univ.filter fun v : Fin g.vertices => v ∉ Set.range (hostOf g hg)) =
      (Finset.univ.filter fun v : Fin g.vertices => degree g v.val = 0) := by
    ext v
    simp [mem_range_hostOf_iff g hg, degree_eq_zero_iff]
  rw [hset, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  congr 1
  ext k
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, List.mem_toFinset, List.mem_filter, List.mem_range,
    Function.comp_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.isLt, hv⟩
  · rintro ⟨hk, hv⟩
    exact ⟨⟨k, hk⟩, hv, rfl⟩

end SymPlGH.Hardness.Sorted.Writer
