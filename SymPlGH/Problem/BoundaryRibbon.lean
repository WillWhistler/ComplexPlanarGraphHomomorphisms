module

public import SymPlGH.Problem.BoundaryPolygonalization
public import PlanarHom.PlanarRibbonExistence

/-!
# Parallel copies with fixed boundary order

Thin ribbons of a polygonal upper-half-plane drawing can be kept
inside the half-plane. Original vertices stay fixed, and every slice
of a ribbon has its edge interior above the boundary axis.
-/

@[expose] public section

noncomputable section

open Filter Set unitInterval
open scoped Topology

namespace PlanarHom.MultiGraph

open Polygonal

private def mix (t : I) (a b : ℝ) : ℝ :=
  (1 - (t : ℝ)) * a + (t : ℝ) * b

private theorem mix_nonneg (t : I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix t a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) ha) (mul_nonneg t.property.1 hb)

private theorem mix_pos_of_left (t : I) {a b : ℝ}
    (ht : (t : ℝ) < 1) (ha : 0 < a) (hb : 0 ≤ b) : 0 < mix t a b :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) ha) (mul_nonneg t.property.1 hb)

private theorem mix_pos_of_right (t : I) {a b : ℝ}
    (ht : 0 < (t : ℝ)) (ha : 0 ≤ a) (hb : 0 < b) : 0 < mix t a b :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) ha) (mul_pos ht hb)

private theorem mix_pos (t : I) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < mix t a b := by
  by_cases h : (t : ℝ) < 1
  · exact mix_pos_of_left t h ha hb.le
  · exact mix_pos_of_right t (by linarith) ha.le hb

variable {V E : Type*} [Finite V] [Finite E] {G : MultiGraph V E}

namespace PolygonalDrawing

private theorem strip_height (a b aShift bShift : Plane) (u s : I) :
    (stripMap a b aShift bShift (u,s)).2 =
      mix u (mix s a.2 (a + aShift).2) (mix s b.2 (b + bShift).2) := by
  change a.2 + (u : ℝ) * (b.2 - a.2) +
    (s : ℝ) * (aShift.2 + (u : ℝ) * (bShift.2 - aShift.2)) =
      mix u (mix s a.2 (a.2 + aShift.2)) (mix s b.2 (b.2 + bShift.2))
  unfold mix
  ring

private theorem exists_posRibbon (d : PolygonalDrawing G)
    (point : ∀ v, 0 ≤ (d.drawing.point v).2)
    (inside : ∀ e t, Inside t → 0 < (d.drawing.curve e t).2) :
    ∃ ribbon : RibbonDrawing G, ribbon.point = d.drawing.point ∧
      ∀ e p, Inside p.1 → 0 < (ribbon.band e p).2 := by
  classical
  let q := d.refineSingle
  let H := q.hostSet
  let S := q.segmentFinset
  have hS : (S : Set (Plane × Plane)) = q.segmentSet := q.coe_segmentFinset
  have hcorner : TwoValentCorners (S : Set (Plane × Plane)) H := hS ▸ q.twoValentCorners
  have hpair : EndpointIntersections (S : Set (Plane × Plane)) := hS ▸ q.endpointIntersections
  have hne : ∀ edge ∈ S, edge.1 ≠ edge.2 := fun e he => q.segment_ne ((q.mem_segmentFinset e).mp he)
  have hvertex : HostEndpointOnly (S : Set (Plane × Plane)) H := by
    intro e he x hx contact
    rcases q.host_segment_contact ((q.mem_segmentFinset e).mp he) hx contact with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hfree : ∀ a b, (a,b) ∈ S → a ∉ H ∨ b ∉ H := by
    intro a b hab
    apply d.refined_segment_has_nonhost_endpoint
    rw [← hS]
    exact hab
  have hostHeight (x : Plane) (hx : x ∈ H) : 0 ≤ x.2 := by
    obtain ⟨v, rfl⟩ := hx
    exact point v
  have endpointHeight (edge : Plane × Plane) (he : edge ∈ S) (x : Plane)
      (hx : edge.1 = x ∨ edge.2 = x) (away : x ∉ H) : 0 < x.2 := by
    obtain ⟨e, hchain⟩ := (q.mem_segmentFinset edge).mp he
    have hs := q.endpoint_mem_chain_support hchain hx
    rw [← Chain.range_strictPath] at hs
    obtain ⟨t, rfl⟩ := hs
    have ht : Inside t := PlaneDrawing.inside_of_ne_endpoints
      (by intro zero; apply away; exact ⟨G.src e, by simp [zero]⟩)
      (by intro one; apply away; exact ⟨G.dst e, by simp [one]⟩)
    have eq := congrArg (fun f : C(I, Plane) => f t) (q.curve_eq e)
    change q.drawing.curve e t = (q.chain e).strictPath t at eq
    rw [← eq]
    exact inside e t ht
  obtain ⟨N, zero, out, inn⟩ := exists_normal_assignment (S : Set (Plane × Plane)) H hcorner
  let stable (x : Plane) (ε : ℝ) :=
    0 ≤ (x + ε • N x).2 ∧ (x ∉ H → 0 < (x + ε • N x).2)
  have stableEndpoint (edge : Plane × Plane) (he : edge ∈ S) (x : Plane)
      (hx : edge.1 = x ∨ edge.2 = x) : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi 0] 0, stable x ε := by
    by_cases host : x ∈ H
    · exact Filter.Eventually.of_forall (fun ε => ⟨by simpa [zero x host] using hostHeight x host,
        fun away => (away host).elim⟩)
    · have isOpen : IsOpen {ε : ℝ | 0 < (x + ε • N x).2} :=
        isOpen_lt continuous_const (by fun_prop)
      have mem : (0 : ℝ) ∈ {ε : ℝ | 0 < (x + ε • N x).2} := by
        simpa using endpointHeight edge he x hx host
      have stays : ∀ᶠ ε : ℝ in 𝓝 0, 0 < (x + ε • N x).2 := isOpen.mem_nhds mem
      exact (stays.filter_mono nhdsWithin_le_nhds).mono (fun _ h => ⟨h.le, fun _ => h⟩)
  have endpoints : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi 0] 0, ∀ edge ∈ S,
      stable edge.1 ε ∧ stable edge.2 ε := (Filter.eventually_all_finset S).mpr
    (fun e he => (stableEndpoint e he e.1 (Or.inl rfl)).and (stableEndpoint e he e.2 (Or.inr rfl)))
  have good := eventually_good_strip_width S H q.finite_hostSet N hcorner hpair hne
    hvertex zero out inn hfree
  obtain ⟨ε, hε, positive⟩ := (good.and endpoints).exists
  let ribbon := q.ribbonOfGoodWidth S (fun e p h => q.chain_segment_mem_finset e h) N ε zero hε
  refine ⟨ribbon, rfl, ?_⟩
  rintro e ⟨t,s⟩ ht
  obtain ⟨a,b,hab,u,centre,band⟩ := (q.chain e).vertexBand_offset_joint_strip
    (q.chain_length_ne_zero e) N ε t
  have hmem := q.chain_segment_mem_finset e hab
  obtain ⟨pa,pb⟩ := positive (a,b) hmem
  have nonnegative (x : Plane) (hx : a = x ∨ b = x) : 0 ≤ x.2 := by
    by_cases host : x ∈ H
    · exact hostHeight x host
    · exact (endpointHeight (a,b) hmem x hx host).le
  have leftHeight := mix_nonneg s (nonnegative a (Or.inl rfl)) pa.1
  have rightHeight := mix_nonneg s (nonnegative b (Or.inr rfl)) pb.1
  change 0 < ((q.chain e).vertexBand (fun v => v + ε • N v) (t,s)).2
  rw [band s, strip_height]
  have centreAway : (q.chain e).strictPath t ∉ H := by
    rintro ⟨v,hv⟩
    exact q.drawing.interior_avoids e t ht v ((congrArg (fun f : C(I, Plane) => f t) (q.curve_eq e)).trans hv.symm)
  by_cases aHost : a ∈ H
  · have bAway := (hfree a b hmem).resolve_left (not_not_intro aHost)
    have uPos : 0 < (u : ℝ) := by
      by_contra hn
      have uZero : (u : ℝ) = 0 := le_antisymm (le_of_not_gt hn) u.property.1
      exact centreAway (by simpa [centre,uZero] using aHost)
    exact mix_pos_of_right u uPos leftHeight
      (mix_pos s (endpointHeight (a,b) hmem b (Or.inr rfl) bAway) (pb.2 bAway))
  · by_cases uRight : (u : ℝ) < 1
    · exact mix_pos_of_left u uRight
        (mix_pos s (endpointHeight (a,b) hmem a (Or.inl rfl) aHost) (pa.2 aHost)) rightHeight
    · have uOne : (u : ℝ) = 1 := le_antisymm u.property.2 (le_of_not_gt uRight)
      have bAway : b ∉ H := by
        intro h
        exact centreAway (by simpa [centre,uOne] using h)
      exact mix_pos_of_right u (by rw [uOne]; exact zero_lt_one) leftHeight
        (mix_pos s (endpointHeight (a,b) hmem b (Or.inr rfl) bAway) (pb.2 bAway))

end PolygonalDrawing

/-- A drawing in the upper half-plane has ribbons with the same
vertices and strictly positive height on every band interior. -/
theorem PlaneDrawing.exists_ribbonDrawing_upperHalfPlane (d : PlaneDrawing G)
    (point : ∀ v, 0 ≤ (d.point v).2) (inside : ∀ e t, Inside t → 0 < (d.curve e t).2) :
    ∃ ribbon : RibbonDrawing G, ribbon.point = d.point ∧
      ∀ e p, Inside p.1 → 0 < (ribbon.band e p).2 := by
  obtain ⟨p, same, upper⟩ := d.exists_polygonalDrawing_upperHalfPlane point inside
  have nonnegative : ∀ v, 0 ≤ (p.drawing.point v).2 := fun v => by rw [same]; exact point v
  obtain ⟨ribbon, keep, strict⟩ := p.exists_posRibbon nonnegative upper
  exact ⟨ribbon, keep.trans same, strict⟩

/-- Retain the original boundary order while making any finite number
of parallel copies of each occurrence. -/
theorem PlaneDrawing.exists_replicateDrawing_upperHalfPlane (d : PlaneDrawing G)
    (point : ∀ v, 0 ≤ (d.point v).2) (inside : ∀ e t, Inside t → 0 < (d.curve e t).2)
    (count : E → ℕ) :
    ∃ out : PlaneDrawing (G.replicateOccurrences count), out.point = d.point ∧
      ∀ e t, Inside t → 0 < (out.curve e t).2 := by
  obtain ⟨ribbon, keep, strict⟩ := d.exists_ribbonDrawing_upperHalfPlane point inside
  refine ⟨ribbon.replicateDrawing count, keep, ?_⟩
  exact fun e t ht => strict e.1 (t,RibbonDrawing.level e.2) ht

end PlanarHom.MultiGraph
