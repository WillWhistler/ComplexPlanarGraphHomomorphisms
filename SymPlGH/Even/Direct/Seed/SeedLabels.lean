module

public import SymPlGH.Even.Direct.Seed.SeedPlanar
public import SymPlGH.Even.Direct.DrawingLabels
public import SymPlGH.Even.Direct.LabelSteps
public import SymPlGH.Even.Direct.Seed.SeedProgramValue

/-!
# The labelled ports of the seed drawing

Lemmas 14.23 and 14.13: every ribbon of the seed drawing has two ends, labelled
`false` and `true`: a corner reads its host ribbon (`false`) and writes the next one (`true`), its
leg is `false` and the COPY or strip end `true`; the dropped letters are `false` at the gadget and
`true` at the edge coupon (`gadgetLabels`, `SeedPlan.labels`). The labels are the ports' names
(`SeedPlan.labels_names`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows

/-- The labels of the tail after the dart `d`: a junction and a strip for every further dart. -/
def tailLabels (nm : ℕ → ℕ → ℕ) : ℕ → List ℕ → List (List (ℕ × Bool))
  | _, [] => []
  | d, e :: rest => [(nm 0 d,true),(nm 1 d,false),(nm 2 e,false)] ::
      [(nm 3 e,false),(nm 2 e,true),(nm 4 e,true),(nm 0 e,false)] :: tailLabels nm e rest

/-- The labels of the gadget of a vertex with black darts `i0 :: ds`, its first corner reading
`hin`. -/
def gadgetLabels (nm : ℕ → ℕ → ℕ) (i0 : ℕ) (ds : List ℕ) (hin : ℕ) : List (List (ℕ × Bool)) :=
  [(nm 4 i0,false),(hin,false),(nm 8 i0,true)] :: [(nm 5 i0,false),(nm 8 i0,false),(nm 7 i0,true)] ::
    [(nm 6 i0,false),(nm 5 i0,true)] :: [(nm 0 i0,false),(nm 6 i0,true)] ::
      ((nm 4 i0 :: ds.map (nm 3)).map fun r => (r,true)) :: tailLabels nm i0 ds

/-- The labels of the seed drawing of a plan. -/
def SeedPlan.labels (S : SeedPlan) (nm : ℕ → ℕ → ℕ) : List (List (ℕ × Bool)) :=
  S.verts.flatMap (fun v => gadgetLabels nm v.first v.rest (S.hin v.first)) ++
    (S.verts.flatMap (fun v => v.rest.map fun d => [(nm 4 d,false),(S.hin d,false),(nm 8 d,true)]) ++
      S.edges.map fun e => [(S.dropOf nm e.1,true),(S.dropOf nm e.2,true)])

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- The labels of the tail rows are the ports of the tail nodes. -/
theorem tailLabels_names (s : Bool) : ∀ (g d : ℕ) (ds : List ℕ),
    (tailLabels nm d ds).map (List.map Prod.fst) = (tailNodes T E s nm g d ds).map fun v => v.2.map Prod.fst
  | _, _, [] => rfl
  | g, d, e :: rest => by
      simp [tailLabels,tailNodes,junctionNode,stripNode,tailLabels_names s (predGrade E.N g) e rest]

/-- **The labels are the ports' names.** -/
theorem SeedPlan.labels_names (S : SeedPlan) :
    (S.labels nm).map (List.map Prod.fst) = (S.nodes T E nm).map fun v => v.2.map Prod.fst := by
  simp only [SeedPlan.labels,SeedPlan.nodes,SeedPlan.gadgets,SeedPlan.others,SeedPlan.edgeNodes,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def]
  congr 1
  refine List.flatMap_congr fun v _ => ?_
  simp [gadgetLabels,gadgetNodes,cornerNode,decoderNode,vstateNode,copyNode,List.map_map,Function.comp_def]
  exact tailLabels_names T E nm v.shore _ _ _

/-- The two ends of a ribbon. -/
def ends (r : ℕ) : List (ℕ × Bool) := [(r,false),(r,true)]

/-- The ends of a list of ribbons are its unflipped and flipped ports. -/
theorem flatMap_ends (l : List ℕ) :
    (↑(l.flatMap ends) : Multiset (ℕ × Bool)) = ↑(l.map fun r => (r,false)) + ↑(l.map fun r => (r,true)) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
      simp only [List.flatMap_cons,List.map_cons,← Multiset.coe_add] at ih ⊢
      rw [ih]
      simp only [ends,← Multiset.cons_coe,← Multiset.singleton_add,Multiset.coe_nil,add_zero]
      abel

/-- The labels of a tail, with the first drop, are its internal ends and its boundary ports, as
multisets. -/
theorem tailLabels_multiset : ∀ (d : ℕ) (ds : List ℕ),
    (↑(tailLabels nm d ds).flatten : Multiset (ℕ × Bool)) + {(nm 0 d,false)} =
      ↑((tailInternal nm d ds).flatMap ends) + ↑(ds.map fun e => (nm 3 e,false)) +
        ↑(ds.map fun e => (nm 4 e,true)) + ↑((tailDrops nm d ds).map fun r => (r,false))
  | d, [] => by simp [tailLabels,tailInternal,tailDrops]
  | d, e :: rest => by
      have ih := tailLabels_multiset e rest
      calc _ = ({(nm 0 d,true)} + {(nm 1 d,false)} + {(nm 2 e,false)} + {(nm 3 e,false)} + {(nm 2 e,true)} +
            {(nm 4 e,true)} + {(nm 0 d,false)}) +
            ((↑(tailLabels nm e rest).flatten : Multiset (ℕ × Bool)) + {(nm 0 e,false)}) := by
            simp only [tailLabels,List.flatten_cons,← Multiset.coe_add,← Multiset.cons_coe,← Multiset.singleton_add,
              Multiset.coe_nil,add_zero]
            abel
        _ = _ := by
            rw [ih]
            simp only [tailInternal,tailDrops,List.flatMap_cons,List.map_cons,← Multiset.coe_add,
              ← Multiset.cons_coe,← Multiset.singleton_add,ends,Multiset.coe_nil,add_zero]
            abel

/-- The labels of a gadget are its internal ends and its boundary ports, as multisets. -/
theorem gadgetLabels_multiset (i0 : ℕ) (ds : List ℕ) (h : ℕ) :
    (↑(gadgetLabels nm i0 ds h).flatten : Multiset (ℕ × Bool)) =
      ↑((gadgetInternal nm i0 ds).flatMap ends) + {(h,false)} + {(nm 7 i0,true)} +
        ↑(ds.map fun e => (nm 4 e,true)) + ↑((tailDrops nm i0 ds).map fun r => (r,false)) := by
  have tail := tailLabels_multiset nm i0 ds
  rw [flatMap_ends] at tail
  have e1 : (↑(gadgetLabels nm i0 ds h).flatten : Multiset (ℕ × Bool)) =
      (↑(tailLabels nm i0 ds).flatten + {(nm 0 i0,false)}) +
        ({(nm 4 i0,false)} + {(h,false)} + {(nm 8 i0,true)} + {(nm 5 i0,false)} + {(nm 8 i0,false)} +
          {(nm 7 i0,true)} + {(nm 6 i0,false)} + {(nm 5 i0,true)} + {(nm 6 i0,true)} + {(nm 4 i0,true)} +
          ↑(ds.map fun e => (nm 3 e,true))) := by
    simp only [gadgetLabels,List.flatten_cons,List.map_cons,List.map_map,Function.comp_def,← Multiset.coe_add,
      ← Multiset.cons_coe,← Multiset.singleton_add,List.cons_append,Multiset.coe_nil]
    abel
  rw [e1,tail,flatMap_ends]
  simp only [gadgetInternal,List.map_cons,List.map_append,List.map_map,Function.comp_def,← Multiset.coe_add,
    ← Multiset.cons_coe,← Multiset.singleton_add,List.map_nil]
  abel

end SymPlGH.Record.Direct
