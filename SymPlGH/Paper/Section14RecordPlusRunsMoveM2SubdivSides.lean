module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivFields
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupMatch

/-!
# The two sides of the crossing `K₀` after the subdivision of the contraction (proof of Lemma 14.8)

When the tree of `x` is a leg that ends nowhere and the moved interval has a piece, the dart `ra` is `L b` and its
entry holds no item after the stretch of `a`. The subdivision of the contraction (`m2Subdiv`) then writes, at the dart
`ra`, the items of the stretch of `a`, the moved interval, the near side and the far side of `K₀`, then the items of
`rc` after the stretch of `c`; so in the face of `ra`, whose content is the top of the cups and no other face has, the
near side is read just before the far side, after items of `m2CloseAt` letters (`m2Subdiv_stubSides_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- A face holding a dart is the face that `find?` gives, when the darts of the faces are distinct. -/
theorem find?_face_eq {faces : List (List ℕ × List (List RItem) × ℕ)} (hnd : (faces.flatMap Prod.fst).Nodup)
    {a : ℕ} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ faces) (ha : a ∈ f.1) :
    (faces.find? fun g => decide (a ∈ g.1)) = some f := by
  induction faces with
  | nil => exact absurd hf List.not_mem_nil
  | cons g faces ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rw [List.find?_cons]
    rcases List.mem_cons.mp hf with rfl | hf'
    · simp [ha]
    · have hag : a ∉ g.1 := fun h => hnd.2.2 a h a (List.mem_flatMap.mpr ⟨f, hf', ha⟩) rfl
      simp only [hag, decide_false]
      exact ih hnd.2.1 hf'

/-- Two faces holding the same dart are the same face, when the darts of the faces are distinct. -/
theorem face_idx_unique {faces : List (List ℕ × List (List RItem) × ℕ)} (hnd : (faces.flatMap Prod.fst).Nodup)
    {a i j : ℕ} (hi : i < faces.length) (hj : j < faces.length) (hai : a ∈ (faces[i]).1)
    (haj : a ∈ (faces[j]).1) : i = j := by
  rw [List.flatMap_def, List.nodup_flatten] at hnd
  have hp := List.pairwise_iff_getElem.mp hnd.2
  by_contra hij
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have := hp i j (by simpa using hi) (by simpa using hj) hlt
    simp only [List.getElem_map] at this
    exact List.disjoint_left.mp this hai haj
  · have := hp j i (by simpa using hj) (by simpa using hi) hlt
    simp only [List.getElem_map] at this
    exact List.disjoint_left.mp this haj hai

/-- **The two sides of `K₀` after the subdivision, at a leg that ends nowhere**: in the face of `ra`, whose content is
the top of the cups and no other face has, the near side and then the far side of `K₀`, after items of `m2CloseAt`
letters. -/
theorem m2Subdiv_stubSides_of {r rs : Record} {d : ℕ} (hs : m2Subdiv r d = some rs)
    (hnd : (r.faces.flatMap Prod.fst).Nodup) (hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length)
    {f₀ : ℕ} (hf₀ : f₀ < r.faces.length) (hra : r.m2Ra d ∈ (r.faces[f₀]).1)
    (hkeep : r.graph.m2Keep (r.m2z d) (r.m2Ra d) = true)
    (hLb : r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)))
    (hna : (faceItems r.faces[f₀] (r.m2Ra d)).length = (r.stretchItems (r.graph.R (r.m2Ra d))).length)
    (hst : r.m2St d = [.stub (2 * r.keyBound) (r.m2Wy d).2 false]) (hpn : r.m2Pn d ≠ [])
    (hold : ∀ g (hg : g < r.faces.length), ∀ j, ∀ it ∈ r.m2Old d r.faces[g] j, it.key ≠ 2 * r.keyBound)
    (hmoved : ∀ it ∈ intervalItems (r.m2Fz d), it.key ≠ 2 * r.keyBound)
    (hY : itemLetters (r.m2Nf d).2.1.1 (intervalItems (r.m2Fz d)) =
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length) :
    Record.StubSides rs (2 * r.keyBound) (r.m2Wy d).2 (r.m2CupTop d) (r.m2CloseAt d) := by
  have hF : r.faces[f₀] ∈ r.faces := List.getElem_mem hf₀
  have hcf : r.m2CupFace d = r.faces[f₀] := by
    unfold Record.m2CupFace; rw [find?_face_eq hnd hF hra]; rfl
  have hps : intervalPieces (r.m2Fz d) ≠ [] := by
    intro e; apply hpn; simp [Record.m2Pn, e, pieceNodes]
  have hfaces := m2Subdiv_faces hs
  set f := r.faces[f₀] with hfdef
  set B := r.keyBound with hB
  set old : ℕ → List RItem := r.m2Old d f with hold'
  set ra := r.m2Ra d with hraD
  set Lb := r.graph.L (r.graph.R (r.m2z d)) with hLbD
  set rc := r.graph.R (r.graph.L (r.m2z d)) with hrcD
  set na := (r.stretchItems (r.graph.R ra)).length with hnaD
  set nc := (r.stretchItems (r.graph.L (r.m2z d))).length with hncD
  set moved := intervalItems (r.m2Fz d) with hmovedD
  set Y := (r.m2Wy d).2 with hYD
  set ws := (r.m2Nf d).2.1.1 with hws
  set keep := r.graph.m2Keep (r.m2z d) with hkeepD
  set E : ℕ → List RItem := m2Entry old Lb rc ra na nc moved (2 * B) Y with hE
  have hSubE : r.m2SubdivE d f = E := by
    funext i; unfold Record.m2SubdivE; rw [if_neg hps]
  have hlenold : (old Lb).length = na := by
    rw [← hLb]; simp only [old, Record.m2Old, List.length_map]; exact hna
  -- the entries of the face of `ra`
  have hraLb : ra = Lb := hLb
  have hEra : E ra = old Lb ++ moved ++ [⟨2 * B, some false, Y⟩, ⟨2 * B, some true, Y⟩] ++
      (old rc).drop nc := by
    have hle : na ≤ (old Lb).length := le_of_eq hlenold.symm
    have hge : (old Lb).length ≤ na := le_of_eq hlenold
    simp only [hE, m2Entry, hraLb, if_true]
    rw [List.append_assoc (old Lb), List.take_append_of_le_length hle, List.drop_append_of_le_length hle,
      List.take_of_length_le hge, List.drop_of_length_le hge]
    simp
  have hEo : ∀ i, i ≠ ra → E i = old i := by
    intro i hi
    have hi' : i ≠ Lb := by rw [← hLb]; exact hi
    simp [hE, m2Entry, hi, hi']
  -- the fused entries that give the cup position
  have hcupE : ∀ i, r.m2CupE d i = m2EntryBare old Lb rc ra na nc moved i := by
    intro i
    unfold Record.m2CupE
    rw [hcf, hst]
    exact fuse_stub_m2Entry (r.m2Wy d).2 false (fun j it hit => hold f₀ hf₀ j it hit) hmoved i
      (fun _ _ => le_of_eq hlenold.symm)
  have hbare_take : (m2EntryBare old Lb rc ra na nc moved ra).take na = old Lb := by
    rw [← hLb] at hlenold ⊢
    simp only [m2EntryBare, if_true]
    rw [List.append_assoc, List.take_append_of_le_length (by simp [hlenold]),
      List.take_append_of_le_length (by simp [hlenold]), List.take_take, Nat.min_self,
      List.take_of_length_le (le_of_eq hlenold)]
  have hbare_o : ∀ i, i ≠ ra → m2EntryBare old Lb rc ra na nc moved i = old i := by
    intro i hi
    have hi' : i ≠ Lb := by rw [← hLb]; exact hi
    simp [m2EntryBare, hi, hi']
  have hdk : ra ∈ f.1.filter keep := List.mem_filter.mpr ⟨hra, hkeep⟩
  have hndf : (f.1.filter keep).Nodup :=
    ((List.nodup_flatMap.mp hnd).1 f hF).filter _
  have hafter : ∀ i ∈ ((f.1.filter keep).drop ((f.1.filter keep).idxOf ra + 1)), i ≠ ra := by
    intro i hi e
    subst e
    have hlt := List.idxOf_lt_length_of_mem hdk
    obtain ⟨k, hk', hk⟩ := List.getElem_of_mem hi
    rw [List.getElem_drop] at hk
    have := (List.Nodup.getElem_inj_iff hndf).mp (hk.trans (List.getElem_idxOf hlt).symm)
    omega
  have hbefore : ∀ i ∈ ((f.1.filter keep).take ((f.1.filter keep).idxOf ra)), i ≠ ra := by
    intro i hi e
    subst e
    obtain ⟨k, hk', hk⟩ := List.getElem_of_mem hi
    rw [List.getElem_take] at hk
    have hlt := List.idxOf_lt_length_of_mem hdk
    have := (List.Nodup.getElem_inj_iff hndf).mp (hk.trans (List.getElem_idxOf hlt).symm)
    simp at hk'
    omega
  have hpos1 : 0 < (r.m2Pn d).length := by
    cases h : r.m2Pn d with
    | nil => exact absurd h hpn
    | cons _ _ => simp
  have htop : r.m2CupTop d = r.exprs.length + (r.m2Pn d).length - 1 := by
    unfold Record.m2CupTop cupChainTop
    rw [if_neg hpn]
  have hlen₀ : f₀ < rs.faces.length := by rw [hfaces]; simpa using hf₀
  have hget : ∀ g (hg : g < r.faces.length), rs.faces.getD g ([], [], 0) = r.m2SubdivFace d (r.faces[g]) := by
    intro g hg
    rw [List.getD_eq_getElem _ _ (by rw [hfaces]; simpa using hg)]
    simp only [hfaces, List.getElem_map]
  have hst0 : ∀ it : RItem, it.key ≠ 2 * B → stubTest (2 * B) it = false := by
    intro it h; simp [stubTest, h]
  refine ⟨f₀, hlen₀, ?_, ?_, ?_, ?_⟩
  · unfold Record.faceContent
    rw [hget f₀ hf₀, ← hfdef]
    unfold Record.m2SubdivFace
    rw [if_pos hra, htop]
    unfold cupChainTop
    rw [if_neg hpn]
  · intro g hg hgc
    unfold Record.faceContent at hgc
    have hg' : g < r.faces.length := by rw [hfaces] at hg; simpa using hg
    rw [hget g hg'] at hgc
    unfold Record.m2SubdivFace at hgc
    by_cases hrag : ra ∈ (r.faces[g]).1
    · exact face_idx_unique hnd hg' hf₀ hrag hra
    · exfalso
      rw [if_neg hrag, htop] at hgc
      have := hcont _ (List.getElem_mem hg')
      simp only at hgc
      omega
  · intro g hgf it hit
    by_cases hg : g < r.faces.length
    · rw [hget g hg] at hit
      unfold Record.m2SubdivFace at hit
      simp only [List.mem_flatten, List.mem_map, List.mem_filter] at hit
      obtain ⟨l, ⟨i, ⟨hi, -⟩, rfl⟩, hil⟩ := hit
      have hira : i ≠ ra := by
        rintro rfl; exact hgf (face_idx_unique hnd hg hf₀ hi hra)
      have hiLb : i ≠ Lb := by rw [← hraLb]; exact hira
      unfold Record.m2SubdivE at hil
      rw [if_neg hps] at hil
      simp only [m2Entry, show i ≠ r.m2Ra d from hira, show i ≠ r.graph.L (r.graph.R (r.m2z d)) from hiLb,
        if_false] at hil
      exact hst0 it (hold g hg i it hil)
    · rw [List.getD_eq_default _ _ (by rw [hfaces]; simpa using hg)] at hit
      simp at hit
  · refine ⟨((f.1.filter keep).drop ((f.1.filter keep).idxOf ra + 1)).reverse.flatMap E ++ old Lb ++ moved,
      (old rc).drop nc ++ ((f.1.filter keep).take ((f.1.filter keep).idxOf ra)).reverse.flatMap E, ?_, ?_, ?_⟩
    · unfold Record.faceReading
      rw [hget f₀ hf₀, ← hfdef]
      unfold Record.m2SubdivFace
      rw [hSubE]
      show ((f.1.filter keep).map E).reverse.flatten = _
      rw [faceReading_cut _ E hdk, hEra]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · have hE' : ∀ i, i ≠ ra → ∀ it ∈ E i, stubTest (2 * B) it = false := fun i hi it hit =>
        hst0 it (hold f₀ hf₀ i it (by rw [hEo i hi] at hit; exact hit))
      intro it hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_reverse] at hit
      rcases hit with ((⟨i, hi, hit⟩ | hit) | hit) | (hit | ⟨i, hi, hit⟩)
      · exact hE' i (hafter i hi) it hit
      · exact hst0 it (hold f₀ hf₀ _ it hit)
      · exact hst0 it (hmoved it hit)
      · exact hst0 it (hold f₀ hf₀ _ it (List.mem_of_mem_drop hit))
      · exact hE' i (hbefore i hi) it hit
    · have e1 : (((f.1.filter keep).drop ((f.1.filter keep).idxOf ra + 1)).reverse.flatMap E) =
          (((f.1.filter keep).drop ((f.1.filter keep).idxOf ra + 1)).reverse.flatMap
            (r.m2CupE d)) := by
        refine List.flatMap_congr fun i hi => ?_
        have hi' := hafter i (List.mem_reverse.mp hi)
        rw [hEo i hi', hcupE, hbare_o i hi']
      have hpos : r.m2Pos d = itemLetters ws
          (((f.1.filter keep).drop ((f.1.filter keep).idxOf ra + 1)).reverse.flatMap (r.m2CupE d)) +
          itemLetters ws (old Lb) := by
        unfold Record.m2Pos m2CupPos
        rw [hcf, hcupE ra, hbare_take]
      rw [m2Subdiv_program hs]
      show itemLetters ws (_ ++ old Lb ++ moved) = r.m2CloseAt d
      unfold Record.m2CloseAt
      rw [itemLetters_app, itemLetters_app, e1, hpos, hY]

end SymPlGH.Paper.Section14Record
