module

public import SymPlGH.Even.Direct.Elim.ElimTypedSteps

/-!
# The elimination keeps the nodes in order for the typing

Lemma 14.37, on the
elimination of Lemmas 14.23, 14.34 and 14.37.

A fusion rotates the two nodes, takes their tensor product, rotates it and caps the two ends of the ribbon; a cap of a
loop rotates the node and caps. Every move keeps the marked states in order for the typing (`ElimTypedSteps`), the
ranks of the runs bookkept as for the agreement of the paired runs (`agree_fuse`, `agree_capLoop`). So every step of the
elimination, every elimination and the closure keep the nodes in order (`stOK_elimStepM`, `stOK_eliminateM`,
`stOK_closeNodesM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Elim

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {wp : CExpr R₀.signature → List ℕ}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)}
  {e0 : ℕ} {addr : ℕ → ℕ} {ent rd : ℕ × Bool → List Bool} {rankOf : ℕ → ℕ} {rr : ℕ × Bool → ℕ → ℕ}

variable (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
  (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
  (empty : ws.word e0 = [])
  (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)

include hmate hseg empty mE mR entLen in
/-- **The cap of a rotated ranked state whose first two ports are the two ends of a ribbon keeps it in order.** -/
theorem stOK_capRotated {e : ℕ} {b : Bool} {t : List (ℕ × Bool) × (NodeW R₀ × StartMarks)}
    (hrow : t.1 = (e, b) :: (e, !b) :: t.1.drop 2) (ht : StOK T X ws wp st tw P segs addr ent rr t)
    (hrk : RankInv ent rd rankOf rr t.1 t.2.1) :
    StOK T X ws wp st tw P segs addr ent rr
      (t.1.drop 2, (capNodeW segs e0 addr ent (e, !b) (t.1.drop 2) t.2.1, t.2.2)) := by
  have hrow' : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [Bool.not_not]
    exact hrow
  obtain ⟨tr, tx, tm⟩ := t
  simp only at hrow' ht hrk ⊢
  have hl := ht.2.2.2.2.1
  unfold Lens at hl
  rw [hrow'] at hl hrk
  have hl0 : (tx.2.1.headD []).length = (segs e).length := by
    cases h' : tx.2.1 with
    | nil => rw [h'] at hl; cases hl
    | cons a u => rw [h'] at hl; cases hl with | cons c _ => exact c
  have ht' : StOK T X ws wp st tw P segs addr ent rr (((e, !b).1, !(e, !b).2) :: (e, !b) :: tr.drop 2, (tx, tm)) := by
    rw [← hrow']
    exact ht
  refine stOK_cap hmate hseg empty rd rankOf ht' hrk (by rw [entLen, hl0]) (fun i hi => ?_) (fun i hi => ?_)
  · rw [hl0] at hi ⊢
    exact mE e (!b) i hi
  · rw [hl0] at hi ⊢
    exact mR e (!b) i hi

/-- The rows and states of a rotated marked state are those of the rotated state. -/
theorem rotKM_fst' (k : ℕ) (s : List (ℕ × Bool) × (NodeW R₀ × StartMarks)) :
    (rotKM segs e0 addr k s).1 = s.1.rotate k := by
  rw [rotKM_fst, rotKW_fst]

/-- Iterated rotation keeps the rank invariant. -/
theorem rankInv_rotKM (k : ℕ) (s : List (ℕ × Bool) × (NodeW R₀ × StartMarks)) (hl : Lens segs (mapSnd Prod.fst s))
    (hr : RankInv ent rd rankOf rr s.1 s.2.1) :
    RankInv ent rd rankOf rr (rotKM segs e0 addr k s).1 (rotKM segs e0 addr k s).2.1 ∧
      ∀ j ∈ rowFrames ent (rotKM segs e0 addr k s).1 (rotKM segs e0 addr k s).2.1.2.1,
        j ∈ rowFrames ent s.1 s.2.1.2.1 := by
  obtain ⟨r1, -, r3⟩ := rank_rotKW ent rd rankOf rr segs e0 addr k (mapSnd Prod.fst s) hl.length_eq hr
  rw [rotKM_fst, rotKM_snd]
  exact ⟨r1, r3⟩

include hmate hseg empty mE mR entLen in
/-- **A fusion keeps ranked marked states with disjoint entering frames in order for the typing.** -/
theorem stOK_fuseNodesM (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × (NodeW R₀ × StartMarks)}
    (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1)
    (rx : RankInv ent rd rankOf rr x.1 x.2.1) (ry : RankInv ent rd rankOf rr y.1 y.2.1)
    (dj : ∀ j ∈ rowFrames ent x.1 x.2.1.2.1, j ∉ rowFrames ent y.1 y.2.1.2.1)
    (hx : StOK T X ws wp st tw P segs addr ent rr x) (hy : StOK T X ws wp st tw P segs addr ent rr y) :
    StOK T X ws wp st tw P segs addr ent rr (fuseNodesM segs ent e0 addr e b x y) := by
  set x' := rotKM segs e0 addr (x.1.idxOf (e, b) + 1) x with hx'
  set y' := rotKM segs e0 addr (y.1.idxOf (e, !b)) y with hy'
  set u : List (ℕ × Bool) × (NodeW R₀ × StartMarks) :=
    (x'.1 ++ y'.1, (tensorW x'.2.1 y'.2.1, tensorMarks x'.2.1.1 x'.2.2 y'.2.2)) with hu
  set t := rotKM segs e0 addr (x'.1.length - 1) u with ht
  have sx' := stOK_rotKM hmate hseg empty (x.1.idxOf (e, b) + 1) x hx
  have sy' := stOK_rotKM hmate hseg empty (y.1.idxOf (e, !b)) y hy
  have su := stOK_tensor sx' sy'
  have stt := stOK_rotKM hmate hseg empty (x'.1.length - 1) u su
  obtain ⟨rx', fx'⟩ := rankInv_rotKM (x.1.idxOf (e, b) + 1) x hx.2.2.2.2.1 rx
  obtain ⟨ry', fy'⟩ := rankInv_rotKM (y.1.idxOf (e, !b)) y hy.2.2.2.2.1 ry
  have ru : RankInv ent rd rankOf rr u.1 u.2.1 :=
    rankInv_tensorW ent rd rankOf rr rx' ry' fun a ha hb => dj a (fx' a ha) (fy' a hb)
  obtain ⟨rt, -⟩ := rankInv_rotKM (x'.1.length - 1) u su.2.2.2.2.1 ru
  have hrow0 : t.1 = (e, b) :: (e, !b) :: ((y.1.drop (y.1.idxOf (e, !b) + 1) ++ y.1.take (y.1.idxOf (e, !b))) ++
      (x.1.drop (x.1.idxOf (e, b) + 1) ++ x.1.take (x.1.idxOf (e, b)))) := by
    rw [ht, rotKM_fst', hu, hx', hy', rotKM_fst', rotKM_fst']
    exact fuse_row hex hey
  have hrow : t.1 = (e, b) :: (e, !b) :: t.1.drop 2 := by
    rw [hrow0]
    rfl
  exact stOK_capRotated hmate hseg empty mE mR entLen hrow stt rt

include hmate hseg empty mE mR entLen in
/-- **The cap of a loop keeps a ranked marked state in order for the typing.** -/
theorem stOK_capLoopM (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × (NodeW R₀ × StartMarks)} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest) (rx : RankInv ent rd rankOf rr x.1 x.2.1)
    (hx : StOK T X ws wp st tw P segs addr ent rr x) :
    StOK T X ws wp st tw P segs addr ent rr (capLoopM segs ent e0 addr e b x) := by
  set t := rotKM segs e0 addr (x.1.idxOf (e, b)) x with ht
  have stt := stOK_rotKM hmate hseg empty (x.1.idxOf (e, b)) x hx
  obtain ⟨rt, -⟩ := rankInv_rotKM (x.1.idxOf (e, b)) x hx.2.2.2.2.1 rx
  have hrow : t.1 = (e, b) :: (e, !b) :: t.1.drop 2 := by
    rw [ht, rotKM_fst', hadj]
    rfl
  exact stOK_capRotated hmate hseg empty mE mR entLen hrow stt rt

include hmate hseg empty mE mR entLen in
/-- **One step of the elimination keeps ranked nodes in order for the typing.** -/
theorem stOK_elimStepM (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)))
    (hN : NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)))
    (hS : ∀ s ∈ nodes, StOK T X ws wp st tw P segs addr ent rr s) :
    ∀ s ∈ elimStepM segs ent e0 addr nodes, StOK T X ws wp st tw P segs addr ent rr s := by
  obtain ⟨hn, hnd⟩ := hN
  have hrank : ∀ s ∈ nodes, RankInv ent rd rankOf rr s.1 s.2.1 := fun s hs =>
    (hn (mapSnd Prod.fst s) (List.mem_map_of_mem hs)).2
  unfold elimStepM
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact hS
    · obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact stOK_capLoopM hmate hseg empty mE mR entLen p.1 p.2 hR' (hrank x hxm) (hS x hxm)
      · exact hS s (perm.symm.subset (List.mem_cons_of_mem _ hs))
  · obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
    have hym : y ∈ nodes := perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have perm' := perm.map (mapSnd Prod.fst)
    have hnd' : (allFrames ent ((x :: y :: rest).map (mapSnd Prod.fst))).Nodup :=
      (List.Perm.flatMap_right (fun s : List (ℕ × Bool) × NodeW R₀ => rowFrames ent s.1 s.2.2.1) perm').nodup_iff.mp
        hnd
    simp only [allFrames, List.map_cons, List.flatMap_cons] at hnd'
    have dxy : ∀ j ∈ rowFrames ent x.1 x.2.1.2.1, j ∉ rowFrames ent y.1 y.2.1.2.1 := fun j hj hj' =>
      (List.nodup_append.mp hnd').2.2 j hj j (List.mem_append_left _ hj') rfl
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact stOK_fuseNodesM hmate hseg empty mE mR entLen p.1 p.2 hp hq (hrank x hxm) (hrank y hym) dxy
        (hS x hxm) (hS y hym)
    · exact hS s (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))

include hmate hseg empty mE mR entLen in
/-- **The elimination keeps ranked nodes in order for the typing.** -/
theorem stOK_eliminateM : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks))),
    NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)) →
    (∀ s ∈ nodes, StOK T X ws wp st tw P segs addr ent rr s) →
      ∀ s ∈ eliminateM segs ent e0 addr k nodes, StOK T X ws wp st tw P segs addr ent rr s
  | 0, _, _, hS => hS
  | k + 1, nodes, hN, hS => by
      have hN' : NInv ent rd rankOf rr segs ((elimStepM segs ent e0 addr nodes).map (mapSnd Prod.fst)) := by
        rw [elimStepM_map]
        exact (nInv_elimStepW ent rd rankOf rr segs e0 addr mE mR entLen _ hN).2
      exact stOK_eliminateM k _ hN' (stOK_elimStepM hmate hseg empty mE mR entLen nodes hN hS)

include empty in
/-- **The closure keeps nodes in order for the typing**, the row of the closure the rows of the nodes. -/
theorem stOK_closeNodesM : ∀ nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)),
    (∀ s ∈ nodes, StOK T X ws wp st tw P segs addr ent rr s) →
      StOK T X ws wp st tw P segs addr ent rr (nodes.flatMap Prod.fst, closeNodesM e0 nodes)
  | [], _ => by
      refine ⟨fun ρ leaf fr _ _ => ⟨fun k i h => absurd h.1 (by simp), fun r _ k i h => absurd h.1 (by simp),
        fun _ t ht => absurd ht (by simp [closeNodesM])⟩, fun ρ leaf fr _ => ?_, ?_, ⟨by simp [closeNodesM], by
          simp [closeNodesM]⟩, .nil, fun q hq => absurd hq (by simp), fun t ht => absurd ht (by simp [closeNodesM])⟩
      · simp [closeNodesM, rootTerm, AccTerm.eval, rowWordLetters, rowWord]
      · show outLettersC X ws (.identity (e0, false)) = rowWordLetters X ws addr []
        simp [outLettersC, portWordAt, empty, rowWordLetters, rowWord]
  | x :: rest, hS => by
      rw [List.flatMap_cons]
      exact stOK_tensor (hS x List.mem_cons_self)
        (stOK_closeNodesM rest fun s hs => hS s (List.mem_cons_of_mem _ hs))

include hmate hseg empty mE mR entLen in
/-- **Every oracle value of the closure of an elimination of ranked nodes in order is typed** Lemma 14.37
when every row is eliminated: at every right lift, every reading of the leaves at the twists of their occurrences and
every value of the frames at which the start variables of the closure are the start readers of their labels, the
value of every word node is typed at the lifts of its turn coordinates. -/
theorem typedTurns_closeNodesM (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)))
    (hN : NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)))
    (hS : ∀ s ∈ nodes, StOK T X ws wp st tw P segs addr ent rr s)
    (hrows : ∀ s ∈ eliminateM segs ent e0 addr k nodes, s.1 = [])
    {ρ : H} {leaf fr : ℕ → H}
    (hleaf : LeafAt T X ws (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.1 ρ leaf)
    (hrd : ReadsAt T X ws st (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).2
      (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.1 ρ) :
    ∀ t ∈ (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.2.2.1,
      TypedSelLH T X.letterOf st tw P (t.2.map fun a => a.eval leaf fr)
        (slotLift T X ws wp (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1 ρ t.1) := by
  have hall := stOK_eliminateM hmate hseg empty mE mR entLen k nodes hN hS
  have hc := stOK_closeNodesM empty _ hall
  have hnil : (eliminateM segs ent e0 addr k nodes).flatMap Prod.fst = [] :=
    List.flatMap_eq_nil_iff.mpr hrows
  rw [hnil] at hc
  exact (hc.1 ρ leaf fr hleaf hrd).2.2 fun k i h => absurd h.1 (by simp)

end Elim

end SymPlGH.Record.Direct
