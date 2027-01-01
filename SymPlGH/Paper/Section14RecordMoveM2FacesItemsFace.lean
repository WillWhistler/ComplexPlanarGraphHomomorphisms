module

public import SymPlGH.Paper.Section14RecordMoveM2FacesItems
public import SymPlGH.Paper.Section14RecordMoveM2InvRotView

/-!
# The readings of the faces after the contraction, item by item (Lemma 14.8)

The view of a face (`Record.m2View`) is read off its surviving darts, `L b` reading also the items of `z` and of
`R (L z)` (`Record.m2OldAt`, `M2Run.view_darts`). So the reading of a face after the contraction reads blocks of the
legs of its view (`M2Run.faceItems_noRa`), and at the face of `ra` the view is cut at the letter position of the cups
(`M2Run.faceItems_ra`, `M2Run.faceItems_dead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The old items read at a surviving dart**: at `L b` its own and those of `z` and of `R (L z)`. -/
def Record.m2OldAt (r : Record) (d : ℕ) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  if i = r.graph.L (r.graph.R (r.m2z d)) then
    faceItems f i ++ faceItems f (r.m2z d) ++ faceItems f (r.graph.R (r.graph.L (r.m2z d)))
  else faceItems f i

theorem LegBlocks.flatMap {ws : WordProgram} {N : Naming} {E' : ℕ → List RItem} {O : ℕ → List (List ℕ)} :
    ∀ l : List ℕ, (∀ i ∈ l, LegBlocks ws N (E' i) (O i)) → LegBlocks ws N (l.flatMap E') (l.flatMap O)
  | [], _ => LegBlocks.nil
  | i :: l, h => by
    simp only [List.flatMap_cons]
    exact (h i List.mem_cons_self).append (LegBlocks.flatMap l fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem faceReading_m2Face_darts (r : Record) (d : ℕ) (f : List ℕ × List (List RItem) × ℕ) :
    Record.faceReading (r.m2Face d f) = (f.1.filter (r.graph.m2Keep (r.m2z d))).reverse.flatMap (r.m2FaceE d f) := by
  unfold Record.faceReading Record.m2Face
  simp only
  rw [← List.map_reverse, List.flatMap_def]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The view of a face from its surviving darts.** -/
theorem M2Run.view_darts (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    r.m2View d f = (f.1.filter (r.graph.m2Keep (r.m2z d))).reverse.flatMap (r.m2OldAt d f) := by
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have hlen := hI.facesNodup.2.2 f hf
  by_cases hzf : r.m2z d ∈ f.1
  · obtain ⟨A, B, hfilt, hndV, hmemV, hview⟩ := R.W_normal hu hI hf hzf
    have hc : (r.m2Wrap d = true ∧ r.m2z d ∈ f.1) ↔ r.m2Wrap d = true := ⟨fun h => h.1, fun h => ⟨h, hzf⟩⟩
    unfold Record.m2View
    simp only [hc]
    rw [hview, hfilt]
    have h := List.nodup_append.mp hndV
    have h2 := List.nodup_cons.mp h.2.1
    have h3 := List.nodup_cons.mp h2.2
    have h4 := List.nodup_cons.mp h3.2
    have hA : ∀ i ∈ A, r.m2OldAt d f i = faceItems f i := fun i hi => by
      unfold Record.m2OldAt
      rw [if_neg (fun (e : i = r.graph.L (r.graph.R (r.m2z d))) => h.2.2 i hi _ (by simp) e)]
    have hB : ∀ i ∈ B, r.m2OldAt d f i = faceItems f i := fun i hi => by
      unfold Record.m2OldAt
      rw [if_neg (fun (e : i = r.graph.L (r.graph.R (r.m2z d))) => h4.1 (e ▸ hi))]
    have hLb : r.m2OldAt d f (r.graph.L (r.graph.R (r.m2z d))) = faceItems f (r.graph.L (r.graph.R (r.m2z d))) ++
        faceItems f (r.m2z d) ++ faceItems f (r.graph.R (r.graph.L (r.m2z d))) := by
      unfold Record.m2OldAt; rw [if_pos rfl]
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    rw [List.flatMap_congr fun i hi => (hB i (List.mem_reverse.mp hi)).symm,
      List.flatMap_congr fun i hi => (hA i (List.mem_reverse.mp hi)).symm, hLb]
    simp only [List.append_assoc]
  · have hc : ¬ (r.m2Wrap d = true ∧ r.m2z d ∈ f.1) := fun h => hzf h.2
    unfold Record.m2View
    rw [if_neg hc]
    have hLb : r.graph.L (r.graph.R (r.m2z d)) ∉ f.1 := by
      intro h
      obtain ⟨W, hW, hzW, -, hLbW⟩ := R.W_face hu hI
      exact hzf (face_of_dart hI hW hf hLbW h ▸ hzW)
    rw [List.filter_eq_self.mpr fun i hi => R.other_keep hu hI hf hLb hi, faceReading_eq_darts f hnd hlen,
      ← List.map_reverse, ← List.flatMap_def]
    refine List.flatMap_congr fun i hi => ?_
    unfold Record.m2OldAt
    rw [if_neg (fun (e : i = r.graph.L (r.graph.R (r.m2z d))) => hLb (e ▸ List.mem_reverse.mp hi))]

theorem map_flatMap_legs (ws : WordProgram) (N : Naming) (l : List ℕ) (g : ℕ → List RItem) :
    (l.flatMap g).map (RItem.legs ws N) = l.flatMap fun i => (g i).map (RItem.legs ws N) := by
  simp [List.map_flatMap]

/-- **A surviving dart other than `ra` reads blocks of its old items.** -/
theorem M2Run.dart_blocks (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hps0 : intervalPieces (r.m2Fz d) = [] → r.m2OldLegs nm d = [])
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ}
    (hi : i ∈ f.1.filter (r.graph.m2Keep (r.m2z d))) (hra : i ≠ r.m2Ra d)
    (hnd : i = r.graph.L (r.graph.R (r.m2z d)) → r.m2Tx d ≠ .equality .nil ∨ intervalPieces (r.m2Fz d) = []) :
    LegBlocks (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f i)
      ((r.m2OldAt d f i).map (RItem.legs r.program nm)) := by
  obtain ⟨hif, hk⟩ := List.mem_filter.mp hi
  by_cases hLb : i = r.graph.L (r.graph.R (r.m2z d))
  · have hnd' := hnd hLb
    subst hLb
    unfold Record.m2OldAt
    rw [if_pos rfl]
    exact R.items_Lb hu hI hD yf ys hnd' hf hif (Ne.symm (fun e => hra e.symm)) hYo hps0
  · unfold Record.m2OldAt
    rw [if_neg hLb]
    exact R.items_other hu hI hD yf ys hf hif hk hra hLb

/-- **A face not holding `ra` reads, after the contraction, blocks of the legs of its view.** -/
theorem M2Run.faceItems_noRa (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hps0 : intervalPieces (r.m2Fz d) = [] → r.m2OldLegs nm d = [])
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∉ f.1) :
    LegBlocks (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (Record.faceReading (r.m2Face d f))
      ((r.m2View d f).map (RItem.legs r.program nm)) := by
  rw [R.view_darts hu hI hf, faceReading_m2Face_darts, map_flatMap_legs]
  refine LegBlocks.flatMap _ fun i hi => ?_
  have hi' := List.mem_reverse.mp hi
  have hif := (List.mem_filter.mp hi').1
  refine R.dart_blocks hu hI hD yf ys hYo hps0 hf hi' (fun e => hra (e ▸ hif)) fun hLb => ?_
  left
  intro htx
  -- a leg ending nowhere at the first neighbour puts `ra` at `L b`, which is on the face
  have heq := (R.x_deg2 hu (by rw [htx]; rfl)).2
  exact hra (heq ▸ hLb ▸ hif)

/-- **The face of `ra` reads, after the contraction, blocks of the legs of its view cut at the letter position of the
cups, the moved interval and the strip legs reversed inserted at the cut.** -/
theorem M2Run.faceItems_ra (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ)
    (hnd : r.m2Tx d ≠ .equality .nil ∨ intervalPieces (r.m2Fz d) = [])
    (hYs : intervalPieces (r.m2Fz d) ≠ [] → ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = ys.length)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hps0 : intervalPieces (r.m2Fz d) = [] → r.m2OldLegs nm d = [])
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) :
    ∃ A B, r.m2View d f = A ++ B ∧ (readingLegs r.program nm A).length = r.m2Pos d ∧
      LegBlocks (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (Record.faceReading (r.m2Face d f))
        (A.map (RItem.legs r.program nm) ++
          (intervalItems (r.m2Fz d)).map (RItem.legs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys)) ++
          (if intervalPieces (r.m2Fz d) = [] then [] else [ys.reverse]) ++ B.map (RItem.legs r.program nm)) := by
  set keep := r.graph.m2Keep (r.m2z d) with hkeep
  set Q := f.1.filter keep with hQ
  set O := r.m2OldAt d f with hO
  set E := faceItems f (r.m2Ra d) with hE
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set ws' := (r.m2Nf d).2.1.1 with hws'
  set nm' := r.m2Naming nm d yf ys with hnm'
  set X := (intervalItems (r.m2Fz d)).map (RItem.legs ws' nm') ++
    (if intervalPieces (r.m2Fz d) = [] then [] else [ys.reverse]) with hX
  have hnd0 : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have hQnd : Q.Nodup := List.Nodup.filter _ hnd0
  have hraQ : r.m2Ra d ∈ Q := List.mem_filter.mpr ⟨hra, R.ra_keep hu⟩
  obtain ⟨Qa, Qb, hQab⟩ := List.append_of_mem hraQ
  have hQnd' := hQnd
  rw [hQab] at hQnd'
  have hraQa : r.m2Ra d ∉ Qa := fun h => (List.nodup_append.mp hQnd').2.2 _ h _ List.mem_cons_self rfl
  have hraQb : r.m2Ra d ∉ Qb := (List.nodup_cons.mp (List.nodup_append.mp hQnd').2.1).1
  have hle : na ≤ E.length := (R.ra_prefix hu hI hD hf hra).1
  have hOt : (O (r.m2Ra d)).take na = E.take na := by
    simp only [hO]; unfold Record.m2OldAt
    split_ifs
    · rw [List.append_assoc, List.take_append_of_le_length hle]
    · rfl
  -- the darts other than `ra`
  have hdart : ∀ i ∈ Qa ++ Qb, LegBlocks ws' nm' (r.m2FaceE d f i) ((O i).map (RItem.legs r.program nm)) := by
    intro i hi
    have hiQ : i ∈ Q := by rw [hQab]; rcases List.mem_append.mp hi with h | h <;> simp [h]
    have hne : i ≠ r.m2Ra d := by
      rintro rfl; rcases List.mem_append.mp hi with h | h
      · exact hraQa h
      · exact hraQb h
    exact R.dart_blocks hu hI hD yf ys hYo hps0 hf hiQ hne fun _ => hnd
  -- the dart `ra`
  have hdra : LegBlocks ws' nm' (r.m2FaceE d f (r.m2Ra d))
      ((E.take na).map (RItem.legs r.program nm) ++ X ++ ((O (r.m2Ra d)).drop na).map (RItem.legs r.program nm)) := by
    by_cases heq : r.m2Ra d = r.graph.L (r.graph.R (r.m2z d))
    · have hOd : (O (r.m2Ra d)).drop na = E.drop na ++ faceItems f (r.m2z d) ++
          faceItems f (r.graph.R (r.graph.L (r.m2z d))) := by
        simp only [hO]; unfold Record.m2OldAt
        rw [if_pos heq, List.append_assoc, List.drop_append_of_le_length hle, List.append_assoc]
      rw [hOd, hX, ← List.append_assoc]
      exact R.items_raLb hu hI hD yf ys hnd hf hra heq hYs hYo hps0
    · have hOd : (O (r.m2Ra d)).drop na = E.drop na := by
        simp only [hO]; unfold Record.m2OldAt; rw [if_neg heq]
      rw [hOd, hX, ← List.append_assoc]
      exact R.items_ra hu hI hD yf ys hnd hf hra heq hYs
  refine ⟨Qb.reverse.flatMap O ++ E.take na, (O (r.m2Ra d)).drop na ++ Qa.reverse.flatMap O, ?_, ?_, ?_⟩
  · rw [R.view_darts hu hI hf, ← hO, ← hQ, hQab]
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    conv_lhs => rw [show O (r.m2Ra d) = (O (r.m2Ra d)).take na ++ (O (r.m2Ra d)).drop na from
      (List.take_append_drop _ _).symm, hOt]
    simp [List.append_assoc]
  · have hpos := R.m2Pos_gen hu hI hD nm' hf hra
    rw [← hQ, hQab, drop_after_mid hQnd'] at hpos
    rw [hpos, readingLegs_app_fuse, List.length_append, readingLegs_flatMap_darts]
    congr 1
    simp only [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [(hdart i (List.mem_append_right _ (List.mem_reverse.mp hi))).readingLegs_eq]
    unfold readingLegs
    rw [List.flatMap_def]
  · rw [faceReading_m2Face_darts, ← hQ, hQab]
    have hb := ((LegBlocks.flatMap Qb.reverse fun i hi => hdart i (List.mem_append_right _ (List.mem_reverse.mp hi))).append
      hdra).append (LegBlocks.flatMap Qa.reverse fun i hi => hdart i (List.mem_append_left _ (List.mem_reverse.mp hi)))
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at hb ⊢
    rw [List.map_append, List.map_append, map_flatMap_legs, map_flatMap_legs]
    simpa only [List.append_assoc, hX] using hb

/-- **The face of `ra` after the contraction at a first neighbour that is a leg ending nowhere**: its view is cut at
the letter position of the cups before the old items of `z` and of the stretch of `c`, which give way to the moved
interval. -/
theorem M2Run.faceItems_dead (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) (htx : r.m2Tx d = .equality .nil)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hps0 : intervalPieces (r.m2Fz d) = [] → r.m2OldLegs nm d = [])
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) :
    ∃ A B₁, r.m2View d f = A ++ (faceItems f (r.m2z d) ++ (faceItems f (r.graph.R (r.graph.L (r.m2z d)))).take
        (r.stretchItems (r.graph.L (r.m2z d))).length) ++ B₁ ∧
      (readingLegs r.program nm A).length = r.m2Pos d ∧
      LegBlocks (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (Record.faceReading (r.m2Face d f))
        (A.map (RItem.legs r.program nm) ++
          (intervalItems (r.m2Fz d)).map (RItem.legs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys)) ++
          B₁.map (RItem.legs r.program nm)) := by
  set keep := r.graph.m2Keep (r.m2z d) with hkeep
  set Q := f.1.filter keep with hQ
  set O := r.m2OldAt d f with hO
  set E := faceItems f (r.m2Ra d) with hE
  set Ez := faceItems f (r.m2z d) with hEz
  set Erc := faceItems f (r.graph.R (r.graph.L (r.m2z d))) with hErc
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set nc := (r.stretchItems (r.graph.L (r.m2z d))).length with hnc
  set ws' := (r.m2Nf d).2.1.1 with hws'
  set nm' := r.m2Naming nm d yf ys with hnm'
  obtain ⟨heq, hdra⟩ := R.items_dead hu hI hD yf ys htx hf hra
  have hnd0 : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have hQnd : Q.Nodup := List.Nodup.filter _ hnd0
  have hraQ : r.m2Ra d ∈ Q := List.mem_filter.mpr ⟨hra, R.ra_keep hu⟩
  obtain ⟨Qa, Qb, hQab⟩ := List.append_of_mem hraQ
  have hQnd' := hQnd
  rw [hQab] at hQnd'
  have hraQa : r.m2Ra d ∉ Qa := fun h => (List.nodup_append.mp hQnd').2.2 _ h _ List.mem_cons_self rfl
  have hraQb : r.m2Ra d ∉ Qb := (List.nodup_cons.mp (List.nodup_append.mp hQnd').2.1).1
  have hE0 : E = E.take na := by
    conv_lhs => rw [← List.take_append_drop na E]
    rw [hE, hna, R.dead_drop hu hI hD htx hf hra, List.append_nil]
  have hOra : O (r.m2Ra d) = E.take na ++ (Ez ++ Erc.take nc) ++ Erc.drop nc := by
    simp only [hO]; unfold Record.m2OldAt
    rw [if_pos heq, ← hE, ← hEz, ← hErc]
    conv_lhs => rw [hE0, ← List.take_append_drop nc Erc]
    simp [List.append_assoc]
  have hdart : ∀ i ∈ Qa ++ Qb, LegBlocks ws' nm' (r.m2FaceE d f i) ((O i).map (RItem.legs r.program nm)) := by
    intro i hi
    have hiQ : i ∈ Q := by rw [hQab]; rcases List.mem_append.mp hi with h | h <;> simp [h]
    have hne : i ≠ r.m2Ra d := by
      rintro rfl; rcases List.mem_append.mp hi with h | h
      · exact hraQa h
      · exact hraQb h
    exact R.dart_blocks hu hI hD yf ys hYo hps0 hf hiQ hne fun hLb => absurd (hLb.trans heq.symm) hne
  refine ⟨Qb.reverse.flatMap O ++ E.take na, Erc.drop nc ++ Qa.reverse.flatMap O, ?_, ?_, ?_⟩
  · rw [R.view_darts hu hI hf, ← hO, ← hQ, hQab]
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [hOra]
    simp [List.append_assoc]
    rw [← List.append_assoc, List.take_append_drop]
  · have hpos := R.m2Pos_gen hu hI hD nm' hf hra
    rw [← hQ, hQab, drop_after_mid hQnd'] at hpos
    rw [hpos, readingLegs_app_fuse, List.length_append, readingLegs_flatMap_darts]
    congr 1
    simp only [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [(hdart i (List.mem_append_right _ (List.mem_reverse.mp hi))).readingLegs_eq]
    unfold readingLegs
    rw [List.flatMap_def]
  · rw [faceReading_m2Face_darts, ← hQ, hQab]
    have hb := ((LegBlocks.flatMap Qb.reverse fun i hi => hdart i (List.mem_append_right _ (List.mem_reverse.mp hi))).append
      hdra).append (LegBlocks.flatMap Qa.reverse fun i hi => hdart i (List.mem_append_left _ (List.mem_reverse.mp hi)))
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at hb ⊢
    rw [List.map_append, List.map_append, map_flatMap_legs, map_flatMap_legs]
    simpa only [List.append_assoc] using hb

end SymPlGH.Paper.Section14Record
