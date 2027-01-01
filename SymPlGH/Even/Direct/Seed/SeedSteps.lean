module

public import SymPlGH.Even.Direct.Seed.SeedLabels

/-!
# Contracting a vertex gadget of the seed

Lemmas 14.23 and 14.13: the gadget of a vertex (corners, fringe leaf, decoder, state,
COPY, junctions and strips) with the corners of its further darts contracts, row by row, to one row:
for every black dart in rotation order the host ribbon it reads, the host ribbon it writes and its
dropped letter (`gadget_steps`). Each strip closes one cycle with the COPY; it becomes a loop whose
two ends are consecutive, and is deleted.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- The exchange of the two ends of a ribbon. -/
def flipEnd (l : ℕ × Bool) : ℕ × Bool := (l.1,!l.2)

/-- Moving the last entry to the front is a rotation. -/
theorem rotated_last {α : Type} (l : List α) (x : α) : (l ++ [x]).IsRotated (x :: l) :=
  List.isRotated_append (l := l) (l' := [x])

/-- Moving the first entry to the end is a rotation. -/
theorem rotated_first {α : Type} (l : List α) (x : α) : (x :: l).IsRotated (l ++ [x]) :=
  List.isRotated_append (l := [x]) (l' := l)

variable (nm : ℕ → ℕ → ℕ) (h : ℕ → ℕ)

/-- The row of the corner of a further dart. -/
def cornerRow (d : ℕ) : List (ℕ × Bool) := [(nm 4 d,false),(h d,false),(nm 8 d,true)]

/-- The ports gathered along the tail after `prev`: for every further dart the dropped letter of the
previous dart, the host ribbon the dart reads and the one it writes. -/
def tailAcc : ℕ → List ℕ → List (ℕ × Bool)
  | _, [] => []
  | prev, e :: rest => [(nm 1 prev,false),(h e,false),(nm 8 e,true)] ++ tailAcc e rest

/-- **The tail of a gadget contracts**: the junction and strip of every further dart, with its corner,
join the row of the vertex. -/
theorem tail_steps : ∀ (prev : ℕ) (ds : List ℕ) (acc : List (ℕ × Bool)) (rest : List (List (ℕ × Bool))),
    LabelSteps flipEnd
      (((nm 0 prev,false) :: ((ds.map fun e => (nm 3 e,true)) ++ acc)) ::
        (tailLabels nm prev ds ++ (ds.map (cornerRow nm h) ++ rest)))
      (((nm 0 ((ds.getLast?).getD prev),false) :: (acc ++ tailAcc nm h prev ds)) :: rest)
  | prev, [], acc, rest => by simpa [tailLabels,tailAcc] using LabelSteps.refl _
  | prev, e :: ds, acc, rest => by
      have ih := tail_steps e ds (acc ++ [(nm 1 prev,false),(h e,false),(nm 8 e,true)]) rest
      -- the junction
      refine LabelSteps.contract (nm 0 prev,false) ((nm 3 e,true) :: ((ds.map fun e => (nm 3 e,true)) ++ acc))
        [(nm 1 prev,false),(nm 2 e,false)] _ _ ?_
      -- the strip, rotated to its `Y` ribbon
      refine LabelSteps.rotate _ ((nm 2 e,false) :: ((nm 3 e,true) :: ((ds.map fun e => (nm 3 e,true)) ++ acc ++
        [(nm 1 prev,false)]))) _ _ ?_ ?_
      · have := rotated_last ((nm 3 e,true) :: ((ds.map fun e => (nm 3 e,true)) ++ acc ++ [(nm 1 prev,false)]))
          (nm 2 e,false)
        simpa [List.append_assoc] using this
      refine LabelSteps.rotate_second (row' := (nm 2 e,true) :: [(nm 4 e,true),(nm 0 e,false),(nm 3 e,false)])
        (rotated_first _ _) ?_
      refine LabelSteps.contract (nm 2 e,false) _ [(nm 4 e,true),(nm 0 e,false),(nm 3 e,false)] _ _ ?_
      -- the cycle through the COPY: a loop with consecutive ends
      refine LabelSteps.rotate _ ((nm 3 e,false) :: (nm 3 e,true) :: (((ds.map fun e => (nm 3 e,true)) ++ acc ++
        [(nm 1 prev,false)]) ++ [(nm 4 e,true),(nm 0 e,false)])) _ _ ?_ ?_
      · have := rotated_last ((nm 3 e,true) :: (((ds.map fun e => (nm 3 e,true)) ++ acc ++
          [(nm 1 prev,false)]) ++ [(nm 4 e,true),(nm 0 e,false)])) (nm 3 e,false)
        simpa [List.append_assoc] using this
      refine LabelSteps.loop (nm 3 e,false) _ _ _ ?_
      -- the corner of `e`
      refine LabelSteps.rotate _ ((nm 4 e,true) :: (nm 0 e,false) :: ((ds.map fun e => (nm 3 e,true)) ++ acc ++
        [(nm 1 prev,false)])) _ _ ?_ ?_
      · have := List.isRotated_append (l := ((ds.map fun e => (nm 3 e,true)) ++ acc ++ [(nm 1 prev,false)]))
          (l' := [(nm 4 e,true),(nm 0 e,false)])
        simpa [List.append_assoc] using this
      refine LabelSteps.perm _ (((nm 4 e,true) :: (nm 0 e,false) :: ((ds.map fun e => (nm 3 e,true)) ++ acc ++
        [(nm 1 prev,false)])) :: cornerRow nm h e :: (tailLabels nm e ds ++ (ds.map (cornerRow nm h) ++ rest))) _ ?_ ?_
      · refine List.Perm.cons _ ?_
        exact List.perm_middle
      refine LabelSteps.contract (nm 4 e,true) _ [(h e,false),(nm 8 e,true)] _ _ ?_
      simpa [List.append_assoc,tailAcc,List.getLast?_cons] using ih

/-- **A vertex gadget contracts to the row of its vertex** (with the corners of its further darts). -/
theorem gadget_steps (i0 : ℕ) (ds : List ℕ) (hin : ℕ) (rest : List (List (ℕ × Bool))) :
    LabelSteps flipEnd (gadgetLabels nm i0 ds hin ++ (ds.map (cornerRow nm h) ++ rest))
      (((nm 0 ((ds.getLast?).getD i0),false) :: ([(hin,false),(nm 7 i0,true)] ++ tailAcc nm h i0 ds)) :: rest) := by
  have tail := tail_steps nm h i0 ds [(hin,false),(nm 7 i0,true)] rest
  set Rs := ds.map fun e => (nm 3 e,true)
  set T := tailLabels nm i0 ds ++ (ds.map (cornerRow nm h) ++ rest)
  -- the leg of the first corner, to the COPY
  refine LabelSteps.perm _ ([(nm 4 i0,false),(hin,false),(nm 8 i0,true)] :: ((nm 4 i0,true) :: Rs) ::
    [(nm 5 i0,false),(nm 8 i0,false),(nm 7 i0,true)] :: [(nm 6 i0,false),(nm 5 i0,true)] ::
      [(nm 0 i0,false),(nm 6 i0,true)] :: T) _ ?_ ?_
  · simp only [gadgetLabels,List.cons_append,List.map_cons,List.map_map,Function.comp_def,T,Rs]
    refine List.Perm.cons _ ?_
    exact List.perm_middle (l₁ := [_,_,_])
  refine LabelSteps.contract (nm 4 i0,false) [(hin,false),(nm 8 i0,true)] Rs _ _ ?_
  -- the host ribbon to the fringe corner
  refine LabelSteps.rotate _ ((nm 8 i0,true) :: (Rs ++ [(hin,false)])) _ _ ?_ ?_
  · have := List.isRotated_append (l := [(hin,false)]) (l' := (nm 8 i0,true) :: Rs)
    simpa using this
  refine LabelSteps.rotate_second (row' := (nm 8 i0,false) :: [(nm 7 i0,true),(nm 5 i0,false)])
    (rotated_first _ _) ?_
  refine LabelSteps.contract (nm 8 i0,true) _ [(nm 7 i0,true),(nm 5 i0,false)] _ _ ?_
  -- the leg of the fringe corner, to the decoder
  refine LabelSteps.rotate _ ((nm 5 i0,false) :: (Rs ++ [(hin,false)] ++ [(nm 7 i0,true)])) _ _ ?_ ?_
  · have := rotated_last (Rs ++ [(hin,false)] ++ [(nm 7 i0,true)]) (nm 5 i0,false)
    simpa [List.append_assoc] using this
  refine LabelSteps.rotate_second (row' := (nm 5 i0,true) :: [(nm 6 i0,false)]) (rotated_first _ _) ?_
  refine LabelSteps.contract (nm 5 i0,false) _ [(nm 6 i0,false)] _ _ ?_
  -- the input of the decoder, to the state
  refine LabelSteps.rotate _ ((nm 6 i0,false) :: (Rs ++ [(hin,false)] ++ [(nm 7 i0,true)])) _ _ ?_ ?_
  · exact rotated_last _ _
  refine LabelSteps.rotate_second (row' := (nm 6 i0,true) :: [(nm 0 i0,false)]) (rotated_first _ _) ?_
  refine LabelSteps.contract (nm 6 i0,false) _ [(nm 0 i0,false)] _ _ ?_
  -- the tail
  refine LabelSteps.rotate _ ((nm 0 i0,false) :: (Rs ++ [(hin,false),(nm 7 i0,true)])) _ _ ?_ ?_
  · have := rotated_last (Rs ++ [(hin,false),(nm 7 i0,true)]) (nm 0 i0,false)
    simpa [List.append_assoc] using this
  exact tail

end SymPlGH.Record.Direct
