module

public import SymPlGH.Even.Direct.Elim.ElimFrameTyping
public import SymPlGH.Even.Direct.NodeTurnsRank
public import SymPlGH.Even.Direct.Elim.ElimMergeTyping

/-!
# The lifts of the elimination depend only on the rows, and the start readers of the initial nodes

Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.37).

The lifts of the elimination (`elimLift`) are pulled back along the steps from the rows of the nodes alone: the
splits of a step, the rotations, the fusions and the caps read the rows, so two lists of nodes with the same rows and
expressions have the same lifts (`elimLift_congr`). Along an elimination of marked nodes in order that empties every
row, the start variables of every initial node read the start readers of their labels at the lift of the node when
those of the closure do at the lift one (`readsAtL_frameTwist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Rows

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- **One step of the lifts pulled back reads the nodes only through their rows and expressions.** -/
theorem stepLiftBack_congr (lam : List (ℕ × Bool) → H) {A B : List (List (ℕ × Bool) × NodeW R₀)}
    (h : A.map (mapSnd Prod.fst) = B.map (mapSnd Prod.fst)) :
    stepLiftBack T X ws segs e0 addr ent lam A = stepLiftBack T X ws segs e0 addr ent lam B := by
  have hf := fuseSplit_mapSnd Prod.fst A
  rw [h, fuseSplit_mapSnd] at hf
  have hc := capSplit_mapSnd Prod.fst A
  rw [h, capSplit_mapSnd] at hc
  unfold stepLiftBack
  rcases hA : fuseSplit A with _ | ⟨pa, xa, ya, ra⟩ <;> rcases hB : fuseSplit B with _ | ⟨pb, xb, yb, rb⟩ <;>
    rw [hA, hB] at hf <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at hf
  · rcases hA' : capSplit A with _ | ⟨pa, xa, ra⟩ <;> rcases hB' : capSplit B with _ | ⟨pb, xb, rb⟩ <;>
      rw [hA', hB'] at hc <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨hp, hx, -⟩ := hc
      have hx1 : xb.1 = xa.1 := hx.1
      have hxm : mapSnd Prod.fst xb = mapSnd Prod.fst xa := Prod.ext hx.1 hx.2
      have hcap : (capLoopW segs e0 addr ent pa.1 pa.2 xb).1 = (capLoopW segs e0 addr ent pa.1 pa.2 xa).1 := by
        have h1 : (capLoopW segs e0 addr ent pa.1 pa.2 xb).1 =
            (capLoop e0 addr pa.1 pa.2 (mapSnd Prod.fst xb)).1 :=
          congrArg Prod.fst (capLoopW_map (segs := segs) (e0 := e0) (addr := addr) (ent := ent) pa.1 pa.2 xb)
        have h2 : (capLoopW segs e0 addr ent pa.1 pa.2 xa).1 =
            (capLoop e0 addr pa.1 pa.2 (mapSnd Prod.fst xa)).1 :=
          congrArg Prod.fst (capLoopW_map (segs := segs) (e0 := e0) (addr := addr) (ent := ent) pa.1 pa.2 xa)
        rw [h1, h2, hxm]
      simp only [hcap, hx1, hp]
  · simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨hp, hx, hy, -⟩ := hf
    have hx1 : xb.1 = xa.1 := hx.1
    have hy1 : yb.1 = ya.1 := hy.1
    have hxm : mapSnd Prod.fst xb = mapSnd Prod.fst xa := Prod.ext hx.1 hx.2
    have hym : mapSnd Prod.fst yb = mapSnd Prod.fst ya := Prod.ext hy.1 hy.2
    have hrot : ∀ (k : ℕ) (z z' : List (ℕ × Bool) × NodeW R₀), mapSnd Prod.fst z = mapSnd Prod.fst z' →
        (rotKW segs e0 addr k z).1 = (rotKW segs e0 addr k z').1 := by
      intro k z z' hz
      have h1 : (rotKW segs e0 addr k z).1 = (rotK e0 addr k (mapSnd Prod.fst z)).1 :=
        congrArg Prod.fst (rotKW_map (segs := segs) (e0 := e0) (addr := addr) k z)
      have h2 : (rotKW segs e0 addr k z').1 = (rotK e0 addr k (mapSnd Prod.fst z')).1 :=
        congrArg Prod.fst (rotKW_map (segs := segs) (e0 := e0) (addr := addr) k z')
      rw [h1, h2, hz]
    have hfuse : (fuseNodesW segs e0 addr ent pa.1 pa.2 xb yb).1 = (fuseNodesW segs e0 addr ent pa.1 pa.2 xa ya).1 := by
      have h1 : (fuseNodesW segs e0 addr ent pa.1 pa.2 xb yb).1 =
          (fuseNodes e0 addr pa.1 pa.2 (mapSnd Prod.fst xb) (mapSnd Prod.fst yb)).1 :=
        congrArg Prod.fst (fuseNodesW_map (segs := segs) (e0 := e0) (addr := addr) (ent := ent) pa.1 pa.2 xb yb)
      have h2 : (fuseNodesW segs e0 addr ent pa.1 pa.2 xa ya).1 =
          (fuseNodes e0 addr pa.1 pa.2 (mapSnd Prod.fst xa) (mapSnd Prod.fst ya)).1 :=
        congrArg Prod.fst (fuseNodesW_map (segs := segs) (e0 := e0) (addr := addr) (ent := ent) pa.1 pa.2 xa ya)
      rw [h1, h2, hxm, hym]
    subst hp
    simp only [fuseLiftBack, hfuse, hrot _ xb xa hxm, hrot _ yb ya hym, hx1, hy1]

/-- **The lifts of the elimination read the nodes only through their rows and expressions** Lemma 13.25. -/
theorem elimLift_congr : ∀ (k : ℕ) {A B : List (List (ℕ × Bool) × NodeW R₀)},
    A.map (mapSnd Prod.fst) = B.map (mapSnd Prod.fst) →
      elimLift T X ws segs e0 addr ent k A = elimLift T X ws segs e0 addr ent k B
  | 0, _, _, _ => rfl
  | k + 1, A, B, h => by
      have h' : (elimStepW segs e0 addr ent A).map (mapSnd Prod.fst) =
          (elimStepW segs e0 addr ent B).map (mapSnd Prod.fst) := by
        rw [elimStepW_map, elimStepW_map, h]
      show stepLiftBack T X ws segs e0 addr ent (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent A)) A =
        stepLiftBack T X ws segs e0 addr ent (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent B)) B
      rw [elimLift_congr k h']
      exact stepLiftBack_congr T X ws segs e0 addr ent _ h

end Rows

section Reads

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {wp : CExpr R₀.signature → List ℕ}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)}
  {e0 : ℕ} {addr : ℕ → ℕ} {ent : ℕ × Bool → List Bool} {rr : ℕ × Bool → ℕ → ℕ}
  (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
  (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
  (empty : ws.word e0 = [])
  (rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ)
  (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)

include hmate hseg empty mE mR entLen in
/-- **The start variables of the initial nodes read the start readers of their labels at the lifts of the
elimination** Lemmas 13.25, 14.34 and 14.37: along an elimination of ranked marked nodes in order, with
distinct ports, that empties every row, when the start variables of the closure read the start readers of their
labels at the lift one. -/
theorem readsAtL_frameTwist (K : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)))
    (hN : NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)))
    (hI : ∀ s ∈ nodes, ElimInv T X ws wp st tw P segs addr ent rr s) (hpn : (nodes.flatMap Prod.fst).Nodup)
    (hrows : ∀ s ∈ eliminateM segs ent e0 addr K nodes, s.1 = [])
    (hreads : ReadsAt T X ws st (closeNodesM e0 (eliminateM segs ent e0 addr K nodes)).2
      (closeNodesM e0 (eliminateM segs ent e0 addr K nodes)).1.1 1) (N : ℕ)
    (hNb : ∀ j ∈ allFrames ent (nodes.map (mapSnd Prod.fst)), rankOf j < N) :
    ∀ s ∈ nodes, ReadsAt T X ws st s.2.2 s.2.1.1
      (elimLift T X ws segs e0 addr ent K (nodes.map (mapSnd Prod.fst)) s.1) := by
  have hfin := elimInv_eliminateM hmate hseg empty rd rankOf mE mR entLen K nodes hN hI
  have hR := readsAt_close empty _ (fun s hs => (hfin s hs).1) hrows hreads
  intro s hs
  exact ((portsTypedL_eliminateM hmate hseg empty rd rankOf mE mR entLen _ K nodes hN hI hpn
    (fun s hs => ⟨hrows s hs, hR s hs⟩)
    (elimFrameTwistV_solves ent rd rankOf rr segs e0 addr mE mR entLen _ K _ hN N hNb)).1 s hs).2

end Reads

section Members

/-- Two lists related letter by letter are related at every index of the first. -/
theorem forall₂_getD_both {α β : Type} {Rel : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ → ∀ (d₁ : α) (d₂ : β) {k : ℕ}, k < l₁.length →
      Rel (l₁.getD k d₁) (l₂.getD k d₂)
  | _, _, .nil, _, _, _, hk => absurd hk (by simp)
  | _ :: _, _ :: _, .cons h _, _, _, 0, _ => h
  | _ :: _, _ :: _, .cons _ t, d₁, d₂, k + 1, hk =>
      forall₂_getD_both t d₁ d₂ (by simp only [List.length_cons] at hk; omega)

/-- **The members of the runs with their frames moved**: the member of a run of the moved members is the moved member
of the run. -/
theorem getD_map_shiftFrame (b : ℕ) (L : List (List AccTerm)) (k i : ℕ) :
    ((L.map (List.map (AccTerm.shiftFrame b))).getD k []).getD i .one =
      AccTerm.shiftFrame b ((L.getD k []).getD i .one) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[k]? with
  | none => simp [AccTerm.shiftFrame]
  | some l =>
      simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      cases l[i]? with
      | none => simp [AccTerm.shiftFrame]
      | some a => simp

/-- The runs of a port keep their number when their frames are moved. -/
theorem length_getD_map_shiftFrame (b : ℕ) (L : List (List AccTerm)) (k : ℕ) :
    ((L.map (List.map (AccTerm.shiftFrame b))).getD k []).length = (L.getD k []).length := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[k]? with
  | none => simp
  | some l => simp

/-- **A starting run carries the unit** (Lemma 14.34): a leaving run whose member is the unit, or an entering run
flagged as a read. -/
theorem enterFrames_one_of_start (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool)
    (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) {k : ℕ} {q : ℕ × Bool} {i : ℕ}
    {s : ℕ × Bool × Bool × ℕ} (hl : List.Forall₂ (fun q m => m.length = (segsQ q).length) row mss)
    (hq : row[k]? = some q) (hs : (segsQ q)[i]? = some s)
    (hstart : (s.2.2.1 = true ∧ (mss.getD k []).getD i .one = .one) ∨
      (s.2.2.1 = false ∧ (rd q).getD i false = true)) :
    ((enterFrames segsQ rd base row mss).getD k []).getD i .one = .one := by
  rw [enterFrames_getD segsQ rd base row mss k q i s hl hq hs]
  rcases hstart with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, ↓reduceIte, h2]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]

end Members

section RailStarts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The start readers of the route read the sorts of the summed letters of a program at every lift** (the
hypothesis `hrailSt` of `hstart_terminal`, at the default letters of the labels): when no start carries a label of a
summed letter, the letter nodes of one label carry one letter up to the dual, a summed letter and its dual have the
sort of the letter at all lifts, and the summed letters are marked by `q` at every lift. -/
theorem hrailSt_routeStart (c : CExpr R₀.signature) (mk : StartMarks) (P : DecoProgram) (q : Fin RT.letters → Bool)
    (rail : Letter → Bool)
    (hα : ∀ s ∈ mk.1, ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt P j b, ∀ m : H,
      q (T.lo m (X.letterOf u.1)) = true → s.1 ≠ u.2.1)
    (hLL : ∀ l l' : Letter × (ℕ × ℕ), DecoNode.letter l ∈ P → DecoNode.letter l' ∈ P → l.2 = l'.2 →
      l'.1 = l.1 ∨ l'.1 = dualLetter l.1)
    (hpt : ∀ (m : H) (x : Letter), q (T.lo m (X.letterOf x)) = true → ∀ v : H,
      RT.letterSort (T.lo v (X.letterOf x)) = RT.letterSort (T.lo m (X.letterOf x)) ∧
        RT.letterSort (T.lo v (X.letterOf (dualLetter x))) = RT.letterSort (T.lo m (X.letterOf x)))
    (hrs : ∀ (m : H) (x : Letter), rail x = true → q (T.lo m (X.letterOf x)) = true) :
    ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt P j b, rail u.1 = true → ∀ m w : H,
      RT.letterSort (T.lo w (routeStart T X ws c mk (labelDefault X P) u.2.1).2) =
        RT.letterSort (T.lo m (X.letterOf u.1)) :=
  fun j b u hu hr m w => routeStart_railSorts T X ws c mk P q hα hLL hpt j b u hu m (hrs m u.1 hr) w

end RailStarts

end SymPlGH.Record.Direct
