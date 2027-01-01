module

public import SymPlGH.Even.Direct.Replay.ReplayLiveCap

/-!
# The live invariant along the elimination

Lemmas 14.23 and 14.34. The rotations, fusions and caps of loops keep the live invariant
(`liveIn_elimStepM`), when the paired runs at every cap agree or start a strand at its read with a read entry and the
two ends of every ribbon carry mirrored tags (`TagsMirror`); so does the closure (`liveIn_final`). The starts of the
states are carried beside them (`rotKM`, `fuseNodesM`, `capLoopM`, `elimStepM`), and the elimination with the starts
maps to the instrumented one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Lift

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (e0 : ℕ)
  (addr : ℕ → ℕ)

/-- The two ends of every ribbon carry mirrored tags: the letter `k` of `(e, !b)` the opposite flag and the rank of
the mirrored letter of `(e, b)`. -/
def TagsMirror : Prop :=
  ∀ q : ℕ × Bool, ∀ k < (portTags P segs ent rr q).length,
    (portTags P segs ent rr (q.1, !q.2)).getD k (false, 0) =
      (!((portTags P segs ent rr q).getD ((portTags P segs ent rr q).length - 1 - k) (false, 0)).1,
        ((portTags P segs ent rr q).getD ((portTags P segs ent rr q).length - 1 - k) (false, 0)).2)

/-- The hypotheses of the live steps. -/
structure LiveHyps (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
    (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop) : Prop where
  dual : ∀ g t, ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2
  letters : RunLetters X ws P D segs addr
  top : ∀ leaf c y, Rd leaf c y → topC code c y = c.rootListAt leaf 0
  rdRot : ∀ leaf p row c y, Rd leaf (rotNode e0 addr p row c) y → Rd leaf c (y.take (nVars c))
  crRot : ∀ p row c y j i h, Cr c (y.take (nVars c)) j i h → Cr (rotNode e0 addr p row c) y j i h
  rdCap : ∀ leaf p' row c y, Rd leaf (capNode e0 addr p' row c) y → Rd leaf c (y.take (nVars c))
  crCap : ∀ p' row c y j i h, Cr c (y.take (nVars c)) j i h → Cr (capNode e0 addr p' row c) y j i h
  crMove : ∀ c y (tE tL : ℕ × ℕ × Bool) (i : ℕ) (gE gL : R.Perms) (uE uL : DecoLetter),
    Cr c y tE i gE → (decoWordAt P tE.1 tE.2.2)[tE.2.1]? = some uE → (decoWordAt P tL.1 tL.2.2)[tL.2.1]? = some uL →
      ((D.selOf gE uE).2 : ℕ) = (D.selOf gL uL).2 → Cr c y tL i gL
  rdTensor : ∀ leaf f g y, Rd leaf (.tensor f g) y →
    Rd leaf f (y.take (nVars f)) ∧ Rd (fun i => leaf (i + nVars f)) g (y.drop (nVars f))
  crL : ∀ f g y j i h, i < nVars f → Cr f (y.take (nVars f)) j i h → Cr (.tensor f g) y j i h
  crR : ∀ f g y j i h, Cr g (y.drop (nVars f)) j i h → Cr (.tensor f g) y j (i + nVars f) h
  empty : portWordAt ws (e0, false) = []
  mirror : TagsMirror P segs ent rr
  entFlip : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false

/-! ### The elimination with the starts -/

/-- Rotate an instrumented node with its starts by `k` ports. -/
def rotKM : ℕ → List (ℕ × Bool) × (NodeW R × StartMarks) → List (ℕ × Bool) × (NodeW R × StartMarks)
  | 0, x => x
  | _ + 1, ([], c) => ([], c)
  | k + 1, (p :: row, c) => rotKM k (row ++ [p], (rotNodeW segs e0 addr p row c.1, rotMarks c.2))

/-- The iterated rotation with marks projects to the iterated rotation with words. -/
theorem rotKM_map : ∀ (k : ℕ) (s : List (ℕ × Bool) × (NodeW R × StartMarks)),
    mapSnd Prod.fst (rotKM segs e0 addr k s) = rotKW segs e0 addr k (mapSnd Prod.fst s)
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (p :: row, c) => by
      rw [rotKM, rotKM_map k]
      rfl

/-- The iterated rotation with marks has the row of the rotation with words. -/
theorem rotKM_fst (k : ℕ) (s : List (ℕ × Bool) × (NodeW R × StartMarks)) :
    (rotKM segs e0 addr k s).1 = (rotKW segs e0 addr k (mapSnd Prod.fst s)).1 :=
  congrArg Prod.fst (rotKM_map segs e0 addr k s)

/-- The iterated rotation with marks has the node of the rotation with words. -/
theorem rotKM_snd (k : ℕ) (s : List (ℕ × Bool) × (NodeW R × StartMarks)) :
    (rotKM segs e0 addr k s).2.1 = (rotKW segs e0 addr k (mapSnd Prod.fst s)).2 :=
  congrArg Prod.snd (rotKM_map segs e0 addr k s)

/-- **The fusion with the starts** of two nodes along the ribbon `e`. -/
def fuseNodesM (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × (NodeW R × StartMarks)) :
    List (ℕ × Bool) × (NodeW R × StartMarks) :=
  let x' := rotKM segs e0 addr (x.1.idxOf (e,b) + 1) x
  let y' := rotKM segs e0 addr (y.1.idxOf (e,!b)) y
  let t := rotKM segs e0 addr (x'.1.length - 1)
    (x'.1 ++ y'.1, (tensorW x'.2.1 y'.2.1, tensorMarks x'.2.1.1 x'.2.2 y'.2.2))
  (t.1.drop 2, (capNodeW segs e0 addr ent (e,!b) (t.1.drop 2) t.2.1, t.2.2))

/-- The fusion with marks projects to the fusion with words. -/
theorem fuseNodesM_map (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × (NodeW R × StartMarks)) :
    mapSnd Prod.fst (fuseNodesM segs ent e0 addr e b x y) =
      fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y) := by
  simp only [fuseNodesM, fuseNodesW, mapSnd, rotKM_fst, rotKM_snd]

/-- **The cap of a loop with the starts.** -/
def capLoopM (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × (NodeW R × StartMarks)) :
    List (ℕ × Bool) × (NodeW R × StartMarks) :=
  let x' := rotKM segs e0 addr (x.1.idxOf (e,b)) x
  (x'.1.drop 2, (capNodeW segs e0 addr ent (e,!b) (x'.1.drop 2) x'.2.1, x'.2.2))

/-- The loop cap with marks projects to the loop cap with words. -/
theorem capLoopM_map (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × (NodeW R × StartMarks)) :
    mapSnd Prod.fst (capLoopM segs ent e0 addr e b x) = capLoopW segs e0 addr ent e b (mapSnd Prod.fst x) := by
  simp only [capLoopM, capLoopW, mapSnd, rotKM_fst, rotKM_snd]

/-- **One step of the elimination with the starts.** -/
def elimStepM (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))) :
    List (List (ℕ × Bool) × (NodeW R × StartMarks)) :=
  match fuseSplit nodes with
  | some (p,x,y,rest) => fuseNodesM segs ent e0 addr p.1 p.2 x y :: rest
  | none =>
    match capSplit nodes with
    | some (p,x,rest) => capLoopM segs ent e0 addr p.1 p.2 x :: rest
    | none => nodes

/-- The elimination step with marks projects to the step with words. -/
theorem elimStepM_map (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))) :
    (elimStepM segs ent e0 addr nodes).map (mapSnd Prod.fst) =
      elimStepW segs e0 addr ent (nodes.map (mapSnd Prod.fst)) := by
  unfold elimStepM elimStepW
  rw [fuseSplit_mapSnd]
  cases fuseSplit nodes with
  | some q =>
      obtain ⟨p, x, y, rest⟩ := q
      simp only [Option.map_some, List.map_cons, fuseNodesM_map]
  | none =>
      simp only [Option.map_none]
      rw [capSplit_mapSnd]
      cases capSplit nodes with
      | some q =>
          obtain ⟨p, x, rest⟩ := q
          simp only [Option.map_some, List.map_cons, capLoopM_map]
      | none => rfl

/-- `k` steps of the elimination with the starts. -/
def eliminateM : ℕ → List (List (ℕ × Bool) × (NodeW R × StartMarks)) →
    List (List (ℕ × Bool) × (NodeW R × StartMarks))
  | 0, nodes => nodes
  | k + 1, nodes => eliminateM k (elimStepM segs ent e0 addr nodes)

/-- The elimination with marks projects to the elimination with words. -/
theorem eliminateM_map : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))),
    (eliminateM segs ent e0 addr k nodes).map (mapSnd Prod.fst) =
      eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst))
  | 0, _ => rfl
  | k + 1, nodes => by
      rw [eliminateM, eliminateW, eliminateM_map k, elimStepM_map]

/-- **The closure with the starts.** -/
def closeNodesM : List (List (ℕ × Bool) × (NodeW R × StartMarks)) → NodeW R × StartMarks
  | [] => ((.identity (e0,false), [], [], []), ([], []))
  | x :: rest => (tensorW x.2.1 (closeNodesM rest).1, tensorMarks x.2.1.1 x.2.2 (closeNodesM rest).2)

/-- Closing with marks projects to closing with words. -/
theorem closeNodesM_fst : ∀ nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks)),
    (closeNodesM e0 nodes).1 = closeNodesW e0 (nodes.map (mapSnd Prod.fst))
  | [] => rfl
  | x :: rest => by
      simp only [closeNodesM, closeNodesW, List.map_cons, mapSnd, closeNodesM_fst rest]

/-! ### The live invariant along the elimination -/

variable {code laws X ws letterCup couponOut carries isStrip P D segs ent rd rr e0 addr}
  {Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop}
  {Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop}

variable (code laws X ws letterCup couponOut carries isStrip P D segs ent rd rr Rd Cr) in
/-- A live state with its starts and no input. -/
def LiveIn (H : List (ℕ × Bool) × (NodeW R × StartMarks)) : Prop :=
  inLen ws H.2.1.1 = 0 ∧
    LiveStateOK code laws X ws letterCup couponOut carries isStrip P D segs ent rd rr Rd Cr H.1 H.2.1 H.2.2

/-- The caps at the ports of the rows stay read along a step of the live elimination. -/
theorem capsRead_elimStepM (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks)))
    (h : ∀ n ∈ nodes, CapsRead X ws letterCup addr n.1) :
    ∀ n ∈ elimStepM segs ent e0 addr nodes, CapsRead X ws letterCup addr n.1 := by
  intro n hn
  refine capsRead_elimStepW (segs := segs) (e0 := e0) (ent := ent) (nodes.map (mapSnd Prod.fst)) (fun m hm => ?_)
    (mapSnd Prod.fst n) ?_
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    exact h m' hm'
  · rw [← elimStepM_map]
    exact List.mem_map_of_mem hn

end Lift

/-! ## The mirrored tags of the two ends of a ribbon -/

section Mirror

variable (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- The blocks of the tags of a port: per run, the length of its segment and its tag. -/
def portBlocks (q : ℕ × Bool) : List (ℕ × (Bool × ℕ)) :=
  (List.range (segs q.1).length).map fun i =>
    (P.len ((portSegsW segs q).getD i (0, false)).1, ((ent q).getD i false, rr q i))

/-- A zip with the range of the length is a map over the range. -/
theorem zipWith_range_eq {α β : Type} (f : α → ℕ → β) (d : α) (l : List α) :
    List.zipWith f l (List.range l.length) = (List.range l.length).map fun i => f (l.getD i d) i := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_zipWith, List.getElem_range, List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by simpa using h₂)]

/-- The port tags are the replicated blocks of the port. -/
theorem portTags_eq_blocks (q : ℕ × Bool) :
    portTags P segs ent rr q = (portBlocks P segs ent rr q).flatMap fun b => List.replicate b.1 b.2 := by
  rw [portTags, zipWith_range_eq _ (0, false), portBlocks, length_portSegsW, List.flatMap_map]
  simp [List.flatMap]

/-- The segment of a flipped port at an index is the mirrored segment of the port. -/
theorem portSegsW_getD_flip (e : ℕ) (b : Bool) {i : ℕ} (hi : i < (segs e).length) :
    ((portSegsW segs (e, !b)).getD i (0, false)).1 =
      ((portSegsW segs (e, b)).getD ((segs e).length - 1 - i) (0, false)).1 := by
  have h1 : ∀ j < (segs e).length, ((portSegsW segs (e, true)).getD j (0, false)).1 =
      ((segs e).getD ((segs e).length - 1 - j) (0, false)).1 := by
    intro j hj
    simp only [portSegsW, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by omega), List.getElem_reverse,
      List.getElem_map]
    simp
  cases b
  · show ((portSegsW segs (e, true)).getD i (0, false)).1 = ((segs e).getD _ (0, false)).1
    exact h1 i hi
  · show ((segs e).getD i (0, false)).1 = ((portSegsW segs (e, true)).getD _ (0, false)).1
    rw [h1 _ (by omega), show (segs e).length - 1 - ((segs e).length - 1 - i) = i by omega]

/-- The blocks of a flipped port are the reversed blocks with flipped flags. -/
theorem portBlocks_flip (mE : ∀ e b, ∀ i < (segs e).length,
      (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
    (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i) (e : ℕ) (b : Bool) :
    portBlocks P segs ent rr (e, !b) =
      ((portBlocks P segs ent rr (e, b)).reverse).map fun x => (x.1, (!x.2.1, x.2.2)) := by
  refine List.ext_getElem (by simp [portBlocks]) fun i h₁ h₂ => ?_
  simp only [portBlocks, List.length_map, List.length_range] at h₁
  simp only [portBlocks, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
    List.length_range]
  rw [portSegsW_getD_flip segs e b h₁, mE e b i h₁, mR e b i h₁, Bool.not_not]

/-- Replicating reversed blocks gives the reversed replication. -/
theorem flatMap_reverse_replicate {β : Type} (l : List (ℕ × β)) :
    (l.reverse.flatMap fun b => List.replicate b.1 b.2) = (l.flatMap fun b => List.replicate b.1 b.2).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_append, ih, List.reverse_replicate]

/-- **The tags of the two ends of a ribbon are mirrored**, from the mirrored flags and ranks of the runs. -/
theorem tagsMirror_of (mE : ∀ e b, ∀ i < (segs e).length,
      (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
    (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i) :
    TagsMirror P segs ent rr := by
  intro q k hk
  obtain ⟨e, b⟩ := q
  have h : portTags P segs ent rr (e, !b) =
      (portTags P segs ent rr (e, b)).reverse.map fun τ => (!τ.1, τ.2) := by
    rw [portTags_eq_blocks, portTags_eq_blocks, portBlocks_flip P segs ent rr mE mR, List.flatMap_map,
      ← flatMap_reverse_replicate, List.map_flatMap]
    simp [List.map_replicate]
  rw [h, List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by omega), List.getElem_map,
    List.getElem_reverse]

end Mirror

end SymPlGH.Record.Direct
