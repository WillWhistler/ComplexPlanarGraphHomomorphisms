module

public import SymPlGH.Paper.Section14RecordMoveM2FacesWRa

/-!
# The letter position of the cups, read off the face of `ra` (Lemma 14.8)

The letter position of the cups is the number of letters of the items of the darts after `ra` in the face of `ra`,
read against the walk, and of the stretch of `a` at the start of the entry of `ra`: for the white face around `z`
the darts are read as `A ++ R (L z) :: z :: L b :: B` (`M2Run.cutPos_W`), for another face as listed
(`M2Run.cutPos_other`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

open Classical in
/-- **The letter position of the cups in the white face around `z`, when `ra` lies on it.** -/
theorem M2Run.cutPos_W (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hps0 : intervalPieces (r.m2Fz d) = [] → r.m2OldLegs nm d = [])
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) (hzf : r.m2z d ∈ f.1)
    {A B : List ℕ} (hfilt : f.1.filter (r.graph.m2Keep (r.m2z d)) = A ++ r.graph.L (r.graph.R (r.m2z d)) :: B)
    (hndV : (A ++ r.graph.R (r.graph.L (r.m2z d)) :: r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: B).Nodup)
    (hmemV : ∀ i, i ∈ A ++ r.graph.R (r.graph.L (r.m2z d)) :: r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: B ↔
      i ∈ f.1) :
    itemLetters r.program
      (((A ++ r.graph.R (r.graph.L (r.m2z d)) :: r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: B).drop
        ((A ++ r.graph.R (r.graph.L (r.m2z d)) :: r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: B).idxOf
          (r.m2Ra d) + 1)).reverse.flatMap (faceItems f) ++
        (faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length) = r.m2Pos d := by
  have hL : ∀ l : List ℕ, readingLegs r.program nm (l.flatMap (faceItems f)) =
      l.flatMap fun i => readingLegs r.program nm (faceItems f i) := fun l => readingLegs_flatMap_darts _ _ l _
  rw [← length_readingLegs r.program nm, readingLegs_app_fuse, List.length_append, hL,
    R.m2Pos_gen hu hI hD (r.m2Naming nm d [] []) hf hra, hfilt]
  congr 1
  have hraQ : r.m2Ra d ∈ A ++ r.graph.L (r.graph.R (r.m2z d)) :: B := by
    rw [← hfilt]; exact List.mem_filter.mpr ⟨hra, R.ra_keep hu⟩
  have hmemQ : ∀ i ∈ A ++ B, i ∈ f.1.filter (r.graph.m2Keep (r.m2z d)) := fun i hi => by
    rw [hfilt]; rcases List.mem_append.mp hi with h | h <;> simp [h]
  have hneLb : ∀ i ∈ A ++ B, i ≠ r.graph.L (r.graph.R (r.m2z d)) := by
    intro i hi e
    subst e
    have h := List.nodup_append.mp hndV
    rcases List.mem_append.mp hi with h' | h'
    · exact h.2.2 _ h' _ (by simp) rfl
    · have h2 := List.nodup_cons.mp h.2.1
      have h3 := List.nodup_cons.mp h2.2
      exact (List.nodup_cons.mp h3.2).1 h'
  refine (after_len hndV hraQ (fun i hi hne => R.dart_other hu hI hD [] [] hf
    (List.mem_of_mem_filter (hmemQ i hi)) (List.mem_filter.mp (hmemQ i hi)).2 hne (hneLb i hi))
    (fun hne => ?_)).symm
  have hlive : r.m2Tx d ≠ .equality .nil := by
    intro htx
    exact hne (R.x_deg2 hu (by rw [htx]; rfl)).2
  have hLbW : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1 := (hmemV _).mp (by simp)
  have hif2 : (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else r.m2OldLegs nm d) =
      r.m2OldLegs nm d := by
    split_ifs with hs
    · exact (hps0 ((R.stub_iff hu hI hlive).mp hs)).symm
    · rfl
  have h1 := R.dart_Lb hu hI hD [] [] hf hLbW (Ne.symm hne)
    (fun hn => hYo (fun hp => hn ((R.stub_iff hu hI hlive).mpr hp)))
  rw [hif2] at h1
  rw [h1, List.append_assoc, R.oldLegs_W hu hI hf hzf]
  simp only [List.length_append]

/-- **The letter position of the cups in a face of `ra` other than the white face around `z`.** -/
theorem M2Run.cutPos_other (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) (hzf : r.m2z d ∉ f.1) :
    itemLetters r.program ((f.1.drop (f.1.idxOf (r.m2Ra d) + 1)).reverse.flatMap (faceItems f) ++
        (faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length) = r.m2Pos d := by
  have hL : ∀ l : List ℕ, readingLegs r.program nm (l.flatMap (faceItems f)) =
      l.flatMap fun i => readingLegs r.program nm (faceItems f i) := fun l => readingLegs_flatMap_darts _ _ l _
  have hLb : r.graph.L (r.graph.R (r.m2z d)) ∉ f.1 := by
    intro h
    obtain ⟨W, hW, hzW, -, hLbW⟩ := R.W_face hu hI
    exact hzf (face_of_dart hI hW hf hLbW h ▸ hzW)
  rw [← length_readingLegs r.program nm, readingLegs_app_fuse, List.length_append, hL,
    R.m2Pos_eq hu hI hD hf hra hLb]

end SymPlGH.Paper.Section14Record
