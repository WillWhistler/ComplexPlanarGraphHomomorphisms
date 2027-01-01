module

public import SymPlGH.Paper.Section14RecordMoveM2FacesWhole

/-!
# The entry of `ra` after the contraction starts with the items of the stretch of `a` (Lemma 14.8)

The steps for the items leave the re-labelled items of the stretch of `a` at the start of the entry of `ra`
(`M2Run.ra_prefix`): the step acts only on the items of the new crossing and on the items of the tree of `x` after
the stretch, which are other items of the same entry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem readingLegs_flatMap_darts (ws : WordProgram) (nm : Naming) (l : List ℕ) (g : ℕ → List RItem) :
    readingLegs ws nm (l.flatMap g) = l.flatMap fun i => readingLegs ws nm (g i) := by
  simp [readingLegs, List.flatMap_assoc]

/-- Steps that leave a list leave it in front of any list. -/
theorem fuseSteps_prefix : ∀ (steps : List NormStep) (T Rest : List RItem), (∀ x ∈ steps, x.Keeps T) →
    fuseSteps steps (T ++ Rest) = T ++ fuseSteps steps Rest
  | [], _, _, _ => rfl
  | x :: steps, T, Rest, h => by
    simp only [fuseSteps, List.foldl_cons]
    rw [x.fuse_app, NormStep.fuse_keeps (h x List.mem_cons_self)]
    exact fuseSteps_prefix steps T (x.fuse Rest) fun y hy => h y (List.mem_cons_of_mem _ hy)

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The entry of `ra` after the contraction starts with the re-labelled items of the stretch of `a`.** -/
theorem M2Run.ra_prefix (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hra : r.m2Ra d ∈ f.1) :
    (r.stretchItems (r.graph.R (r.m2Ra d))).length ≤ (faceItems f (r.m2Ra d)).length ∧
    ∃ X, r.m2FaceE d f (r.m2Ra d) =
      ((faceItems f (r.m2Ra d)).map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys))).take
        (r.stretchItems (r.graph.R (r.m2Ra d))).length ++ X := by
  set E := faceItems f (r.m2Ra d) with hE
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  obtain ⟨hN, -, hlen⟩ := hI.facesNodup
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp hN).1 f hf
  have hpre := entry_starts hI.entriesStart hf hra hnd (hlen f hf)
  have hle : na ≤ E.length := hpre.length_le
  refine ⟨hle, ?_⟩
  set T := (E.map relab).take na with hT
  have hEnd : E.Nodup := faceItems_nodup hI hf hra
  -- the items of the stretch differ in key or side from the items after it
  have hsame : ∀ a ∈ E.take na, ∀ g ∈ E.drop na, (relab a).ks ≠ (relab g).ks := by
    intro a ha g hg
    exact relabel_ks_ne hI _ hf hf hra hra (List.mem_of_mem_drop hg) (List.mem_of_mem_take ha)
      (fun _ e => List.disjoint_take_drop hEnd (le_refl na) ha (e ▸ hg))
  have hTk : ∀ it ∈ T, it.key < 2 * r.keyBound := by
    intro it hit
    rw [hT, ← List.map_take] at hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf (List.mem_of_mem_take ha))
  -- the entry before the steps
  have hentry : ∃ Rest, m2Entry (fun j => (faceItems f j).map relab) (r.graph.L (r.graph.R (r.m2z d)))
      (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d) na (r.stretchItems (r.graph.L (r.m2z d))).length
      (intervalItems (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Ra d) = T ++ Rest := by
    by_cases hLb : r.m2Ra d = r.graph.L (r.graph.R (r.m2z d))
    · rw [m2Entry_raLb _ _ _ _ _ _ _ _ _ hLb (by rw [← hLb]; simpa using hle)]
      rw [← hLb]
      exact ⟨intervalItems (r.m2Fz d) ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ++
        ((E.map relab).drop na ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++
          ((faceItems f (r.graph.R (r.graph.L (r.m2z d)))).map relab).drop
            (r.stretchItems (r.graph.L (r.m2z d))).length), by simp only [List.append_assoc, hT, hE]⟩
    · rw [m2Entry_ra _ _ _ _ _ _ _ _ _ hLb]
      exact ⟨intervalItems (r.m2Fz d) ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ++ (E.map relab).drop na,
        by simp only [List.append_assoc, hT, hE]⟩
  obtain ⟨Rest, hRest⟩ := hentry
  -- the step leaves the stretch
  have hkeep : ∀ x ∈ r.m2St d, x.Keeps T := by
    intro x hx
    rcases R.m2St_cases hu hI with ⟨-, h⟩ | ⟨-, -, h⟩ |
      ⟨hps, -, h | ⟨k₂, p₂, inv₂, c₂, htx, h⟩ | ⟨kr, k, z, dd, htx, h⟩⟩
    · rw [h, List.mem_singleton] at hx; subst hx
      exact NormStep.keeps_stub fun it hit _ => by have := hTk it hit; omega
    · rw [h, List.mem_singleton] at hx; subst hx
      exact NormStep.keeps_stub fun it hit _ => by have := hTk it hit; omega
    · rw [h] at hx; exact absurd hx List.not_mem_nil
    · rw [h, List.mem_singleton] at hx; subst hx
      refine NormStep.keeps_merge fun it hit hs => ⟨by have := hTk it hit; omega, fun hk2 => ?_⟩
      rw [hT, ← List.map_take] at hit
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      rcases hside : (relab a).side with _ | s
      · rw [hside] at hs; simp at hs
      · cases s
        · obtain ⟨R', hR'⟩ := R.ra_head hu hI hD hf hra htx
          obtain ⟨g₀, rest, hd₀, hg₀, -⟩ := List.map_eq_cons_iff.mp hR'
          exact hsame a ha g₀ (hd₀ ▸ List.mem_cons_self) (by simp only [hrelab] at hg₀ ⊢; rw [hg₀]; exact Prod.ext hk2 hside)
        · obtain ⟨g, hg, hLbg⟩ := R.face_of_Lb hu
          obtain ⟨M, hM⟩ := R.Lb_last hu hI hD hg hLbg htx
          have hfar : (⟨k₂, some true, p₂⟩ : RItem) ∈ ((faceItems g (r.graph.L (r.graph.R (r.m2z d)))).drop
              (r.stretchItems (r.graph.R (r.graph.L (r.graph.R (r.m2z d))))).length).map relab := by
            rw [hM]; simp
          obtain ⟨g₁, hg₁d, hg₁⟩ := List.mem_map.mp hfar
          by_cases hLb : r.m2Ra d = r.graph.L (r.graph.R (r.m2z d))
          · have e := face_of_dart hI hf hg hra (hLb ▸ hLbg)
            subst e
            rw [← hLb] at hg₁d
            exact hsame a ha g₁ hg₁d (by simp only [hrelab] at hg₁ ⊢; rw [hg₁]; exact Prod.ext hk2 hside)
          · exact (R.merge_excl hu hI hD htx f hf _ hra a (List.mem_of_mem_take ha)).2 hLb
              (Prod.ext hk2 hside)
    · rw [h, List.mem_singleton] at hx; subst hx
      refine NormStep.keeps_absorb fun it hit => ⟨fun _ => by have := hTk it hit; omega, fun hs hk => ?_⟩
      rw [hT, ← List.map_take] at hit
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      obtain ⟨-, hR'⟩ := R.ra_absorb hu hI hD hf hra htx
      obtain ⟨g₀, rest, hd₀, hg₀, -⟩ := List.map_eq_cons_iff.mp hR'
      exact hsame a ha g₀ (hd₀ ▸ List.mem_cons_self) (by simp only [hrelab] at hg₀ ⊢; rw [hg₀]; exact Prod.ext hk hs)
  unfold Record.m2FaceE
  rw [hRest, fuseSteps_prefix _ T Rest hkeep]
  exact ⟨_, rfl⟩

/-- **The letter position of the cups in the face of `ra`**: the letters of the legs of the darts after `ra`, then
those of the stretch of `a`, when `L b` is not on that face. -/
theorem M2Run.m2Pos_eq (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hra : r.m2Ra d ∈ f.1) (hLb : r.graph.L (r.graph.R (r.m2z d)) ∉ f.1) :
    r.m2Pos d = ((f.1.drop (f.1.idxOf (r.m2Ra d) + 1)).reverse.flatMap fun i =>
        readingLegs r.program nm (faceItems f i)).length +
      (readingLegs r.program nm ((faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length)).length := by
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set ws' := (r.m2Nf d).2.1.1 with hws'
  have hcf := m2CupFace_eq hI hf hra
  have hE : r.m2CupE d = r.m2FaceE d f := by
    funext i; unfold Record.m2CupE Record.m2FaceE; rw [hcf]
  have hfilt : f.1.filter (r.graph.m2Keep (r.m2z d)) = f.1 :=
    List.filter_eq_self.mpr fun i hi => R.other_keep hu hI hf hLb hi
  unfold Record.m2Pos m2CupPos
  rw [hcf, hE, hfilt]
  obtain ⟨hle, X, hX⟩ := R.ra_prefix hu hI hD hf hra
  have hT : ((r.m2FaceE d f (r.m2Ra d)).take na) = ((faceItems f (r.m2Ra d)).map relab).take na := by
    rw [hX, List.take_append_of_le_length (by simp [hna, hle]), List.take_take, Nat.min_self]
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have hk : r.graph.m2Keep (r.m2z d) (r.m2Ra d) = true := R.ra_keep hu
  congr 1
  · rw [← length_readingLegs ws' (r.m2Naming nm d [] []), readingLegs_flatMap_darts]
    congr 1
    refine List.flatMap_congr fun i hi => ?_
    have hi' : i ∈ f.1.drop (f.1.idxOf (r.m2Ra d) + 1) := List.mem_reverse.mp hi
    have hif : i ∈ f.1 := List.mem_of_mem_drop hi'
    have hira : i ≠ r.m2Ra d := by
      rintro rfl
      have hlt := List.idxOf_lt_length_of_mem hra
      obtain ⟨k, hk', hk⟩ := List.getElem_of_mem hi'
      rw [List.getElem_drop] at hk
      have := (List.Nodup.getElem_inj_iff hnd).mp (hk.trans (List.getElem_idxOf hlt).symm)
      omega
    exact R.dart_other hu hI hD [] [] hf hif (R.other_keep hu hI hf hLb hif) hira (fun e => hLb (e ▸ hif))
  · rw [hT, ← length_readingLegs ws' (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) [] []),
      ← List.map_take]
    rw [R.relab_legs hu hI hD [] [] hf hra (fun _ h => List.mem_of_mem_take h)
      fun it h => ((M2IntervalItemsAt hu hI hD R hf).1 _ hra hk it (List.mem_of_mem_take h)).1]

open Classical in
/-- **The reading of the face of `ra` after the contraction, when `L b` is not on it**: the old legs with `yf` and
`ys` reversed inserted at the letter position of the cups. -/
theorem M2Run.whole_ra (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) (hlive : r.m2Tx d ≠ .equality .nil)
    (hYs : intervalPieces (r.m2Fz d) ≠ [] → ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = ys.length)
    (hmov : readingLegs (r.m2Nf d).2.1.1 (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys)
      (intervalItems (r.m2Fz d)) = yf)
    (hps0 : intervalPieces (r.m2Fz d) = [] → ys = [])
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1)
    (hLb : r.graph.L (r.graph.R (r.m2z d)) ∉ f.1) :
    ∃ P S, readingLegs r.program nm (Record.faceReading f) = P ++ S ∧
      readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (Record.faceReading (r.m2Face d f)) =
        P ++ (yf ++ ys.reverse) ++ S ∧ P.length = r.m2Pos d := by
  set L : ℕ → List ℕ := fun i => readingLegs r.program nm (faceItems f i) with hL
  set L' : ℕ → List ℕ := fun i => readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f i) with hL'
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have hlen := hI.facesNodup.2.2 f hf
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hra
  have hnd1 := hnd
  rw [hAB] at hnd1
  have hraA : r.m2Ra d ∉ A := fun h => (List.nodup_append.mp hnd1).2.2 _ h _ List.mem_cons_self rfl
  have hraB : r.m2Ra d ∉ B := (List.nodup_cons.mp (List.nodup_append.mp hnd1).2.1).1
  have hidx : f.1.idxOf (r.m2Ra d) = A.length := by
    rw [hAB, List.idxOf_append, if_neg hraA, List.idxOf_cons_self]; simp
  have hdrop : f.1.drop (f.1.idxOf (r.m2Ra d) + 1) = B := by
    rw [hidx, hAB, List.drop_append]; simp
  have hother : ∀ i ∈ A ++ B, L' i = L i := by
    intro i hi
    have hif : i ∈ f.1 := by rw [hAB]; rcases List.mem_append.mp hi with h | h <;> simp [h]
    have hne : i ≠ r.m2Ra d := by
      rintro rfl; rcases List.mem_append.mp hi with h | h
      · exact hraA h
      · exact hraB h
    exact R.dart_other hu hI hD yf ys hf hif (R.other_keep hu hI hf hLb hif) hne (fun e => hLb (e ▸ hif))
  have hne : r.m2Ra d ≠ r.graph.L (r.graph.R (r.m2z d)) := fun e => hLb (e ▸ hra)
  have hif : (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else ys.reverse) = ys.reverse := by
    split_ifs with hs
    · rw [hps0 ((R.stub_iff hu hI hlive).mp hs)]; rfl
    · rfl
  have hra' : L' (r.m2Ra d) = readingLegs r.program nm ((faceItems f (r.m2Ra d)).take na) ++ (yf ++ ys.reverse) ++
      readingLegs r.program nm ((faceItems f (r.m2Ra d)).drop na) := by
    have h := R.dart_ra hu hI hD yf ys hf hra hne
      (fun hn => hYs (fun hp => hn ((R.stub_iff hu hI hlive).mpr hp)))
    rw [hif, hmov] at h
    show readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f (r.m2Ra d)) = _
    rw [h]; simp only [List.append_assoc, hna]
  refine ⟨B.reverse.flatMap L ++ readingLegs r.program nm ((faceItems f (r.m2Ra d)).take na),
    readingLegs r.program nm ((faceItems f (r.m2Ra d)).drop na) ++ A.reverse.flatMap L, ?_, ?_, ?_⟩
  · rw [faceReading_eq_darts f hnd hlen, readingLegs_darts, hAB]
    show (A ++ r.m2Ra d :: B).reverse.flatMap L = _
    have hsplit : L (r.m2Ra d) = readingLegs r.program nm ((faceItems f (r.m2Ra d)).take na) ++
        readingLegs r.program nm ((faceItems f (r.m2Ra d)).drop na) := by
      simp only [hL]; rw [← readingLegs_app_fuse, List.take_append_drop]
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hsplit, List.append_assoc]
  · rw [readingLegs_m2Face, List.filter_eq_self.mpr fun i hi => R.other_keep hu hI hf hLb hi, hAB]
    show (A ++ r.m2Ra d :: B).reverse.flatMap L' = _
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [List.flatMap_congr fun i hi => hother i (List.mem_append_right _ (List.mem_reverse.mp hi)),
      List.flatMap_congr fun i hi => hother i (List.mem_append_left _ (List.mem_reverse.mp hi)), hra']
    simp only [List.append_assoc]
  · rw [R.m2Pos_eq hu hI hD hf hra hLb, hdrop, List.length_append]

/-- **The letter position of the cups in the face of `ra`**, from the legs after the contraction: the legs of the
surviving darts after `ra`, then those of the stretch of `a`. -/
theorem M2Run.m2Pos_gen (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (N' : Naming) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) :
    r.m2Pos d = (((f.1.filter (r.graph.m2Keep (r.m2z d))).drop
        ((f.1.filter (r.graph.m2Keep (r.m2z d))).idxOf (r.m2Ra d) + 1)).reverse.flatMap fun i =>
          readingLegs (r.m2Nf d).2.1.1 N' (r.m2FaceE d f i)).length +
      (readingLegs r.program nm ((faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length)).length := by
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set ws' := (r.m2Nf d).2.1.1 with hws'
  have hcf := m2CupFace_eq hI hf hra
  have hE : r.m2CupE d = r.m2FaceE d f := by
    funext i; unfold Record.m2CupE Record.m2FaceE; rw [hcf]
  unfold Record.m2Pos m2CupPos
  rw [hcf, hE]
  obtain ⟨hle, X, hX⟩ := R.ra_prefix hu hI hD hf hra
  have hT : ((r.m2FaceE d f (r.m2Ra d)).take na) = ((faceItems f (r.m2Ra d)).map relab).take na := by
    rw [hX, List.take_append_of_le_length (by simp [hna, hle]), List.take_take, Nat.min_self]
  have hk : r.graph.m2Keep (r.m2z d) (r.m2Ra d) = true := R.ra_keep hu
  congr 1
  · rw [← length_readingLegs ws' N', readingLegs_flatMap_darts]
  · rw [hT, ← length_readingLegs ws' (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) [] []),
      ← List.map_take]
    rw [R.relab_legs hu hI hD [] [] hf hra (fun _ h => List.mem_of_mem_take h)
      fun it h => ((M2IntervalItemsAt hu hI hD R hf).1 _ hra hk it (List.mem_of_mem_take h)).1]

end SymPlGH.Paper.Section14Record
