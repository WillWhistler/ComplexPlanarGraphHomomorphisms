module

public import PlanarHom.PlaneDrawingLayeredMonotone

/-!
# A rooted-depth graph with padded boundary legs

Every named port is attached to a host vertex by a path advancing one depth
line at a time. All ports occupy one chosen boundary line. The graph retains
every original tree edge occurrence and every port-leg occurrence separately.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

variable {B V E : Type*}

/-- Interior vertices of the path from a host to its named boundary port. -/
def paddedLegNode (host : B → V) (depth : V → ℕ)
    (boundary : ℕ) : Type _ :=
  {pk : B × ℕ // depth (host pk.1) < pk.2 ∧ pk.2 < boundary}

/-- One edge for every integer depth from the host to the boundary. -/
def paddedLegEdge (host : B → V) (depth : V → ℕ)
    (boundary : ℕ) : Type _ :=
  {pk : B × ℕ // depth (host pk.1) ≤ pk.2 ∧ pk.2 < boundary}

/-- The original graph, with an edge-disjoint padded leg to every port. -/
def paddedTreePorts (T : MultiGraph V E) (host : B → V)
    (depth : V → ℕ) (boundary : ℕ) :
    MultiGraph (B ⊕ (V ⊕ paddedLegNode host depth boundary))
      (E ⊕ paddedLegEdge host depth boundary) where
  src
    | .inl e => .inr (.inl (T.src e))
    | .inr ⟨(p, k), hk⟩ =>
        if hs : k = depth (host p) then .inr (.inl (host p))
        else .inr (.inr ⟨(p, k), by
          change depth (host p) ≤ k ∧ k < boundary at hk
          change depth (host p) < k ∧ k < boundary
          omega⟩)
  dst
    | .inl e => .inr (.inl (T.dst e))
    | .inr ⟨(p, k), hk⟩ =>
        if hd : k + 1 = boundary then .inl p
        else .inr (.inr ⟨(p, k + 1), by
          change depth (host p) ≤ k ∧ k < boundary at hk
          change depth (host p) < k + 1 ∧ k + 1 < boundary
          omega⟩)

/-- Integer x-coordinate of every vertex in the padded graph. -/
def paddedTreeDepth (host : B → V) (depth : V → ℕ)
    (boundary : ℕ) :
    B ⊕ (V ⊕ paddedLegNode host depth boundary) → ℕ
  | .inl _ => boundary
  | .inr (.inl v) => depth v
  | .inr (.inr pk) => pk.val.2

@[simp] theorem paddedTreeDepth_port (host : B → V) (depth : V → ℕ)
    (boundary : ℕ) (p : B) :
    paddedTreeDepth host depth boundary (.inl p) = boundary := rfl

@[simp] theorem paddedTreeDepth_original (host : B → V) (depth : V → ℕ)
    (boundary : ℕ) (v : V) :
    paddedTreeDepth host depth boundary (.inr (.inl v)) = depth v := rfl

@[simp] theorem paddedTreeDepth_legNode (host : B → V) (depth : V → ℕ)
    (boundary : ℕ) (pk : paddedLegNode host depth boundary) :
    paddedTreeDepth host depth boundary (.inr (.inr pk)) = pk.val.2 := rfl

/-- Every padded edge advances exactly one integer depth line. -/
theorem paddedTreePorts_step (T : MultiGraph V E) (host : B → V)
    (depth : V → ℕ) (boundary : ℕ)
    (hstep : ∀ e, depth (T.dst e) = depth (T.src e) + 1)
    (e : E ⊕ paddedLegEdge host depth boundary) :
    paddedTreeDepth host depth boundary
        ((paddedTreePorts T host depth boundary).dst e) =
      paddedTreeDepth host depth boundary
        ((paddedTreePorts T host depth boundary).src e) + 1 := by
  cases e with
  | inl e => exact hstep e
  | inr pk =>
      rcases pk with ⟨⟨p, k⟩, hk⟩
      by_cases hs : k = depth (host p)
      · subst k
        by_cases hd : depth (host p) + 1 = boundary
        · simp [paddedTreePorts, paddedTreeDepth, hd]
        · simp [paddedTreePorts, paddedTreeDepth, hd]
      · by_cases hd : k + 1 = boundary
        · simp [paddedTreePorts, paddedTreeDepth, hs, hd]
        · simp [paddedTreePorts, paddedTreeDepth, hs, hd]

/-- All padded edges finish at or before the boundary when the original
vertices stay strictly inside it. -/
theorem paddedTreePorts_edge_bound (T : MultiGraph V E) (host : B → V)
    (depth : V → ℕ) (boundary : ℕ)
    (hinside : ∀ v, depth v < boundary)
    (e : E ⊕ paddedLegEdge host depth boundary) :
    paddedTreeDepth host depth boundary
      ((paddedTreePorts T host depth boundary).dst e) ≤ boundary := by
  cases e with
  | inl e =>
      exact (hinside (T.dst e)).le
  | inr pk =>
      rcases pk with ⟨⟨p, k⟩, hk⟩
      by_cases hd : k + 1 = boundary
      · simp [paddedTreePorts, paddedTreeDepth, hd]
      · simp [paddedTreePorts, paddedTreeDepth, hd]
        omega

/-- Every private vertex is strictly left of the port boundary. -/
theorem paddedTreePorts_private_depth (host : B → V)
    (depth : V → ℕ) (boundary : ℕ)
    (hinside : ∀ v, depth v < boundary)
    (w : V ⊕ paddedLegNode host depth boundary) :
    paddedTreeDepth host depth boundary (.inr w) < boundary := by
  cases w with
  | inl v => exact hinside v
  | inr pk => exact pk.property.2

/-- A padded leg has its own destination at every depth. Thus destination
uniqueness of the original tree lifts to the full padded graph. -/
theorem paddedTreePorts_dst_injective (T : MultiGraph V E)
    (host : B → V) (depth : V → ℕ) (boundary : ℕ)
    (hT : Function.Injective T.dst) :
    Function.Injective (paddedTreePorts T host depth boundary).dst := by
  intro e f h
  cases e with
  | inl e =>
      cases f with
      | inl f =>
          have hv : T.dst e = T.dst f := by
            simpa [paddedTreePorts] using h
          exact congrArg Sum.inl (hT hv)
      | inr fk =>
          rcases fk with ⟨⟨q, l⟩, hfk⟩
          by_cases hdl : l + 1 = boundary
          · simp [paddedTreePorts, hdl] at h
          · simp [paddedTreePorts, hdl] at h
  | inr ek =>
      rcases ek with ⟨⟨p, k⟩, hek⟩
      cases f with
      | inl f =>
          by_cases hdk : k + 1 = boundary
          · simp [paddedTreePorts, hdk] at h
          · simp [paddedTreePorts, hdk] at h
      | inr fk =>
          rcases fk with ⟨⟨q, l⟩, hfk⟩
          by_cases hdk : k + 1 = boundary
          · by_cases hdl : l + 1 = boundary
            · have hp : p = q := by
                simpa [paddedTreePorts, hdk, hdl] using h
              have hk : k = l := by omega
              exact congrArg Sum.inr (Subtype.ext (Prod.ext hp hk))
            · simp [paddedTreePorts, hdk, hdl] at h
          · by_cases hdl : l + 1 = boundary
            · simp [paddedTreePorts, hdk, hdl] at h
            · have hpair : (p, k + 1) = (q, l + 1) := by
                have h' := congrArg
                  (fun x : B ⊕ (V ⊕ paddedLegNode host depth boundary) =>
                    match x with
                    | .inr (.inr pk) => pk.val
                    | _ => (p, k + 1)) h
                simpa [paddedTreePorts, hdk, hdl] using h'
              have hp : p = q := congrArg Prod.fst hpair
              have hk : k = l := by
                have hh := congrArg Prod.snd hpair
                omega
              exact congrArg Sum.inr (Subtype.ext (Prod.ext hp hk))

end PlanarHom.MultiGraph
