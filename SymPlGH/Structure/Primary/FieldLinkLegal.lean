module

public import SymPlGH.Structure.Primary.FieldLinkNetwork

/-!
# The residue law of the palette network of a field network

Lemma 10.3: the row has the required degree modulo `h_F` and needs residue
`±ej` modulo `h_T`, and all old inner vertices are neutral by the signed
condition. The edges of the palette network are the half-edges and the corner links away
from the apex (`linkEdgeEquiv`). The weighted degree of an old vertex is the sum of the
exponents of its half-edges, that of a midpoint the sum of the exponents of its two
half-edges and of the ends of its links (`linkNetwork_degree_old`, `linkNetwork_degree_mid`),
and the residue law is a congruence on these sums (`linkNetwork_legal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open scoped Classical BigOperators

namespace FieldNetwork

variable {n : ℕ} (N : FieldNetwork n) {l r : ℕ} (P : Presentation l r)

/-- The corner links with both ends away from the apex. -/
abbrev InnerLink := {a : N.centres.Spoke // N.linkGraph.src (.inr a) ≠ none ∧ N.linkGraph.dst (.inr a) ≠ none}

instance : DecidableEq N.InnerLink := fun _ _ => Classical.propDecidable _

/-- Half-edges do not start at the apex. -/
theorem half_src_ne (h : N.H) : N.linkGraph.src (.inl (.inr h)) ≠ none := by
  change some _ ≠ none
  simp

/-- Half-edges do not end at the apex. -/
theorem half_dst_ne (h : N.H) : N.linkGraph.dst (.inl (.inr h)) ≠ none := by
  change some _ ≠ none
  simp

/-- The edges of the palette network: half-edges and inner corner links. -/
def linkEdgeEquiv : N.LinkEdge ≃ N.H ⊕ N.InnerLink where
  toFun e := match e with
    | ⟨.inl (.inl _), h⟩ => absurd rfl h.1
    | ⟨.inl (.inr h), _⟩ => .inl h
    | ⟨.inr a, h⟩ => .inr ⟨a, h⟩
  invFun
    | .inl h => ⟨.inl (.inr h), N.half_src_ne h, N.half_dst_ne h⟩
    | .inr a => ⟨.inr a.val, a.property⟩
  left_inv := by
    rintro ⟨(i | h) | a, hp⟩
    · exact absurd rfl hp.1
    · rfl
    · rfl
  right_inv := by
    rintro (h | a) <;> rfl

/-- A half edge of the link network starts at its middle. -/
theorem half_src (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (h : N.H) :
    (N.linkNetwork P bexp cexp mark).src (N.linkEdgeEquiv.symm (.inl h)) = .inr (.inr (N.mid h)) :=
  Option.some_injective _ ((SymPlGH.ApexCut.some_unwrap (N.half_src_ne h)).trans rfl)

/-- A half edge of the link network ends at its half destination. -/
theorem half_dst (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (h : N.H) :
    (N.linkNetwork P bexp cexp mark).dst (N.linkEdgeEquiv.symm (.inl h)) = halfDst (M := N.M) N.old h :=
  Option.some_injective _ ((SymPlGH.ApexCut.some_unwrap (N.half_dst_ne h)).trans rfl)

/-- Link edges start at midpoints. -/
theorem link_src_mid (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (a : N.InnerLink) :
    ∃ μ, (N.linkNetwork P bexp cexp mark).src (N.linkEdgeEquiv.symm (.inr a)) = .inr (.inr μ) := by
  obtain ⟨μ, hμ⟩ := N.link_src a.val a.property.1
  exact ⟨μ, Option.some_injective _ ((SymPlGH.ApexCut.some_unwrap a.property.1).trans hμ)⟩

/-- Link edges end at midpoints. -/
theorem link_dst_mid (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (a : N.InnerLink) :
    ∃ μ, (N.linkNetwork P bexp cexp mark).dst (N.linkEdgeEquiv.symm (.inr a)) = .inr (.inr μ) := by
  obtain ⟨μ, hμ⟩ := N.link_dst a.val a.property.2
  exact ⟨μ, Option.some_injective _ ((SymPlGH.ApexCut.some_unwrap a.property.2).trans hμ)⟩

/-- A half edge of the link network is direct with its exponent. -/
theorem half_kind (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (h : N.H) :
    (N.linkNetwork P bexp cexp mark).kind (N.linkEdgeEquiv.symm (.inl h)) = .direct (bexp h) := rfl

/-- An inner link of the link network is a path with its two exponents. -/
theorem link_kind (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (a : N.InnerLink) :
    (N.linkNetwork P bexp cexp mark).kind (N.linkEdgeEquiv.symm (.inr a)) =
      .path (cexp a.val).1 (cexp a.val).2 := rfl

/-- The weighted degree of the palette network as a sum over half-edges and inner links. -/
theorem linkNetwork_degree (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (u : Fin n ⊕ (N.V ⊕ N.M)) :
    (N.linkNetwork P bexp cexp mark).weightedDegree u =
      (∑ h : N.H, ((if (Sum.inr (Sum.inr (N.mid h)) : Fin n ⊕ (N.V ⊕ N.M)) = u then bexp h else 0) +
        (if halfDst (M := N.M) N.old h = u then bexp h else 0))) +
      ∑ a : N.InnerLink,
        ((if (N.linkNetwork P bexp cexp mark).src (N.linkEdgeEquiv.symm (.inr a)) = u then (cexp a.val).1 else 0) +
          (if (N.linkNetwork P bexp cexp mark).dst (N.linkEdgeEquiv.symm (.inr a)) = u then (cexp a.val).2 else 0)) := by
  unfold PlaneNetwork.weightedDegree
  erw [← N.linkEdgeEquiv.symm.sum_comp]
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [half_src, half_dst, half_kind]
    simp only [EdgeKind.ends]
    congr 1 <;> split_ifs <;> rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [link_kind]
    simp only [EdgeKind.ends]
    congr 1 <;> split_ifs <;> rfl

/-- The weighted degree of a private old vertex: the exponents of its half-edges. -/
theorem linkNetwork_degree_old (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (v : N.V) :
    (N.linkNetwork P bexp cexp mark).weightedDegree (.inr (.inl v)) =
      ∑ h : N.H, if halfDst (M := N.M) N.old h = .inr (.inl v) then bexp h else 0 := by
  rw [linkNetwork_degree]
  have links : ∑ a : N.InnerLink,
      ((if (N.linkNetwork P bexp cexp mark).src (N.linkEdgeEquiv.symm (.inr a)) = .inr (.inl v)
          then (cexp a.val).1 else 0) +
        (if (N.linkNetwork P bexp cexp mark).dst (N.linkEdgeEquiv.symm (.inr a)) = .inr (.inl v)
          then (cexp a.val).2 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    obtain ⟨μ, hμ⟩ := N.link_src_mid P bexp cexp mark a
    obtain ⟨ν, hν⟩ := N.link_dst_mid P bexp cexp mark a
    rw [hμ, hν]
    simp
  rw [links, add_zero]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp

/-- **The residue law of the palette network** from congruences on the half-edge exponents
at the old vertices, on the weighted degrees at the midpoints and on the link exponents. -/
theorem linkNetwork_legal (R : ResiduePalette P) (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length))
    (hold : ∀ v : N.V, (∑ h : N.H, if halfDst (M := N.M) N.old h = .inr (.inl v) then bexp h else 0) %
      R.rightOrder = 0)
    (hmid : ∀ μ : N.M, PlaneNetwork.markGrade R false (mark μ) % R.leftOrder =
      (N.linkNetwork P bexp cexp mark).weightedDegree (.inr (.inr μ)) % R.leftOrder)
    (hpath : ∀ a : N.InnerLink, ((cexp a.val).1 + (cexp a.val).2) % R.rightOrder = 0) :
    (N.linkNetwork P bexp cexp mark).Legal R := by
  constructor
  · rintro (v | μ)
    · change PlaneNetwork.markGrade R true [] % R.rightOrder = _ % R.rightOrder
      rw [linkNetwork_degree_old, hold v]
      rfl
    · exact hmid μ
  · intro e α β hk
    obtain ⟨e', rfl⟩ := N.linkEdgeEquiv.symm.surjective e
    rcases e' with h | a
    · rw [half_kind] at hk
      cases hk
    · rw [link_kind] at hk
      obtain ⟨rfl, rfl⟩ : (cexp a.val).1 = α ∧ (cexp a.val).2 = β := by
        cases hk
        exact ⟨rfl, rfl⟩
      obtain ⟨μ, hμ⟩ := N.link_src_mid P bexp cexp mark a
      change (_ + _) % R.shoreOrder (!N.linkSide ((N.linkNetwork P bexp cexp mark).src _)) = 0
      rw [hμ]
      exact hpath a

end FieldNetwork

end SymPlGH.Structure.Primary
