module

public import SymPlGH.Even.Direct.Seed.SeedVertexValue

/-!
# The seed drawing: vertex gadgets, corners and edge coupons

Lemmas 14.3 and 14.21 (the network `N(G)`) after Lemma 14.20,
in the form of the state of Lemma 14.23. A **seed plan**
lists the vertices of the input (shore, normalized state, black darts in rotation order), the host
ribbon read by the corner of every black dart, and the edges of `E_-` (the two dropped letters each
edge coupon joins). The drawing has:

* the vertex gadget of every vertex (`gadgetNodes`), with the corner of its first black dart;
* the corner of every other black dart;
* the edge coupon of every edge of `E_-`.

`SeedPlan.nodes`, `SeedPlan.ribbons`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- A vertex of the seed: its shore, the index of its normalized state, its first black dart and
its other black darts in rotation order. -/
structure SeedVertex where
  shore : Bool
  state : ℕ
  first : ℕ
  rest : List ℕ

/-- The black darts of a vertex. -/
def SeedVertex.darts (v : SeedVertex) : List ℕ := v.first :: v.rest

/-- The seed plan: the vertices, the host ribbon read by the corner of every black dart, and the
edges of `E_-`, each with the black dart before its white angle at its end on the shore R and at its end on the
shore L. -/
structure SeedPlan where
  verts : List SeedVertex
  hin : ℕ → ℕ
  edges : List (ℕ × ℕ)

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

namespace SeedPlan

variable (S : SeedPlan)

/-- The corner of a black dart that is not the first of its vertex. -/
def otherCorner (s : Bool) (i : ℕ) : MacroVertex := cornerNode (T.L.corner s) (nm 4 i) (S.hin i) (nm 8 i)

/-- The edge coupon on the two dropped letters of an edge of `E_-`, read as stored. -/
def edgeNode (E : EntranceCoupons T ι block field) (e : ℕ × ℕ) : MacroVertex := (.inr E.edge,[(e.1,false),(e.2,false)])

/-- The nodes of the vertex gadgets. -/
def gadgets : List MacroVertex := S.verts.flatMap fun v => gadgetNodes T E nm v.shore v.state v.first v.rest (S.hin v.first)

/-- The corners of the other black darts. -/
def others : List MacroVertex := S.verts.flatMap fun v => v.rest.map (S.otherCorner T nm v.shore)

/-- The last black dart of a vertex. -/
def lastDart (v : SeedVertex) : ℕ := (v.rest.getLast?).getD v.first

/-- The dropped letter at the white angle after a black dart: the last piece of string after the
last dart of its vertex, the dropped letter of a junction otherwise. -/
def dropOf (d : ℕ) : ℕ := if S.verts.any (fun v => lastDart v == d) then nm 0 d else nm 1 d

/-- The edge coupons. -/
def edgeNodes : List MacroVertex := S.edges.map fun e => edgeNode T E (S.dropOf nm e.1,S.dropOf nm e.2)

/-- All nodes of the seed drawing. -/
def nodes : List MacroVertex := S.gadgets T E nm ++ (S.others T nm ++ S.edgeNodes T E nm)

/-- The ribbons summed inside the vertex gadgets. -/
def internals : List ℕ := S.verts.flatMap fun v => gadgetInternal nm v.first v.rest

/-- The legs of the other black darts. -/
def legs : List ℕ := S.verts.flatMap fun v => v.rest.map (nm 4)

/-- The host ribbon written after the corner of a black dart (after the fringe leaf for the first
dart of a vertex). -/
def hostsOut : List ℕ := S.verts.flatMap fun v => nm 7 v.first :: v.rest.map (nm 8)

/-- The dropped letters. -/
def drops : List ℕ := S.verts.flatMap fun v => tailDrops nm v.first v.rest

/-- The ribbons shared between the gadgets and the other nodes. -/
def shared : List ℕ := S.legs nm ++ (S.hostsOut nm ++ S.drops nm)

/-- All ribbons of the seed drawing. -/
def ribbons : List ℕ := S.shared nm ++ S.internals nm

end SeedPlan

/-- The ports of a vertex gadget are the host ribbon read by its first corner and ribbons named by
its darts. -/
theorem mem_gadgetPorts (s : Bool) (n i0 : ℕ) (ds : List ℕ) (hin r : ℕ)
    (h : r ∈ nodePorts (gadgetNodes T E nm s n i0 ds hin)) : r = hin ∨ ∃ t < 9, ∃ d ∈ i0 :: ds, r = nm t d := by
  simp only [gadgetNodes,nodePorts,List.flatMap_cons,cornerNode,decoderNode,vstateNode,copyNode,List.map_cons,
    List.map_nil,List.map_map,Function.comp_def,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map] at h
  have i0mem : i0 ∈ i0 :: ds := List.mem_cons_self
  rcases h with (h | h | h) | (h | h | h) | (h | h) | (h | h) | (h | ⟨d,hd,h⟩) | h
  · exact Or.inr ⟨4,by omega,i0,i0mem,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨8,by omega,i0,i0mem,h⟩
  · exact Or.inr ⟨5,by omega,i0,i0mem,h⟩
  · exact Or.inr ⟨8,by omega,i0,i0mem,h⟩
  · exact Or.inr ⟨7,by omega,i0,i0mem,h⟩
  · exact Or.inr ⟨6,by omega,i0,i0mem,h⟩
  · exact Or.inr ⟨5,by omega,i0,i0mem,h⟩
  · exact Or.inr ⟨0,by omega,i0,i0mem,h⟩
  · exact Or.inr ⟨6,by omega,i0,i0mem,h⟩
  · exact Or.inr ⟨4,by omega,i0,i0mem,h⟩
  · exact Or.inr ⟨3,by omega,d,List.mem_cons_of_mem i0 hd,h.symm⟩
  · rcases mem_tailPorts T E s nm _ i0 ds r h with h | h | ⟨t,ht,e,he,h⟩
    · exact Or.inr ⟨0,by omega,i0,i0mem,h⟩
    · exact Or.inr ⟨1,by omega,i0,i0mem,h⟩
    · exact Or.inr ⟨t,by omega,e,List.mem_cons_of_mem i0 he,h⟩

/-- The ribbons summed inside a vertex gadget are named by its darts, never with the tags `1` and
`7`, with the tags `4`, `5`, `6`, `8` only at the first dart, and with the tag `0` only inside the
tail. -/
theorem mem_gadgetInternal (i0 : ℕ) (ds : List ℕ) (r : ℕ) (h : r ∈ gadgetInternal nm i0 ds) :
    ∃ t < 9, ∃ d ∈ i0 :: ds, r = nm t d ∧ t ≠ 1 ∧ t ≠ 7 ∧ ((t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 8) → d = i0) ∧
      (t = 0 → r ∈ tailInternal nm i0 ds) := by
  simp only [gadgetInternal,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at h
  have i0mem : i0 ∈ i0 :: ds := List.mem_cons_self
  rcases h with h | ⟨d,hd,h⟩ | h | h | h | h
  · exact ⟨4,by omega,i0,i0mem,h,by omega,by omega,fun _ => rfl,by omega⟩
  · exact ⟨3,by omega,d,List.mem_cons_of_mem i0 hd,h.symm,by omega,by omega,by omega,by omega⟩
  · exact ⟨8,by omega,i0,i0mem,h,by omega,by omega,fun _ => rfl,by omega⟩
  · exact ⟨5,by omega,i0,i0mem,h,by omega,by omega,fun _ => rfl,by omega⟩
  · have hr := h
    rcases mem_tailInternal nm i0 ds r h with ⟨h,_⟩ | ⟨e,he,h | ⟨h,_⟩⟩
    · exact ⟨0,by omega,i0,i0mem,h,by omega,by omega,by omega,fun _ => hr⟩
    · exact ⟨2,by omega,e,List.mem_cons_of_mem i0 he,h,by omega,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,e,List.mem_cons_of_mem i0 he,h,by omega,by omega,by omega,fun _ => hr⟩
  · exact ⟨6,by omega,i0,i0mem,h,by omega,by omega,fun _ => rfl,by omega⟩

/-- The summed ribbons and the drops of a tail are apart. -/
theorem tailInternal_drops_apart (inj : NamesInj nm) : ∀ (d : ℕ) (ds : List ℕ), (d :: ds).Nodup →
    ∀ r ∈ tailInternal nm d ds, r ∉ tailDrops nm d ds
  | _, [], _ => by simp [tailInternal]
  | d, e :: rest, nd => by
      intro r hr hd
      have dOut : d ∉ e :: rest := (List.nodup_cons.mp nd).1
      have dropNames : ∀ r' ∈ tailDrops nm e rest, ∃ d' ∈ e :: rest, r' = nm 0 d' ∨ r' = nm 1 d' := by
        have aux : ∀ (d : ℕ) (es : List ℕ), ∀ r ∈ tailDrops nm d es, ∃ d' ∈ d :: es, r = nm 0 d' ∨ r = nm 1 d' := by
          intro d es
          induction es generalizing d with
          | nil => intro r hr; simp [tailDrops] at hr; exact ⟨d,List.mem_cons_self,Or.inl hr⟩
          | cons e es ih =>
              intro r hr
              simp only [tailDrops,List.mem_cons] at hr
              rcases hr with hr | hr
              · exact ⟨d,List.mem_cons_self,Or.inr hr⟩
              · obtain ⟨d',hd',h⟩ := ih e r hr
                exact ⟨d',List.mem_cons_of_mem d hd',h⟩
        exact aux e rest
      simp only [tailInternal,tailDrops,List.mem_cons] at hr hd
      rcases hd with hd | hd
      · rcases hr with hr | hr | hr
        · exact absurd (inj 0 d 1 d (by omega) (by omega) (hr ▸ hd)).1 (by omega)
        · exact absurd (inj 2 e 1 d (by omega) (by omega) (hr ▸ hd)).1 (by omega)
        · rcases mem_tailInternal nm e rest r hr with ⟨h,_⟩ | ⟨e',he',h | ⟨h,_⟩⟩
          · exact dOut ((inj 1 d 0 e (by omega) (by omega) (hd ▸ h)).2.symm ▸ List.mem_cons_self) |>.elim
          · exact absurd (inj 1 d 2 e' (by omega) (by omega) (hd ▸ h)).1 (by omega)
          · exact absurd (inj 1 d 0 e' (by omega) (by omega) (hd ▸ h)).1 (by omega)
      · obtain ⟨d',hd',h⟩ := dropNames r hd
        rcases hr with hr | hr | hr
        · rcases h with h | h
          · exact dOut ((inj 0 d 0 d' (by omega) (by omega) (hr ▸ h)).2 ▸ hd')
          · exact absurd (inj 0 d 1 d' (by omega) (by omega) (hr ▸ h)).1 (by omega)
        · rcases h with h | h
          · exact absurd (inj 2 e 0 d' (by omega) (by omega) (hr ▸ h)).1 (by omega)
          · exact absurd (inj 2 e 1 d' (by omega) (by omega) (hr ▸ h)).1 (by omega)
        · exact tailInternal_drops_apart inj e rest (List.nodup_cons.mp nd).2 r hr hd

end SymPlGH.Record.Direct
