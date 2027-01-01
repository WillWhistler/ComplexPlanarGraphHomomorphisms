module

public import SymPlGH.Even.Direct.Replay.ReplayOracleRank
public import SymPlGH.Even.Direct.NodeTurnsData

/-!
# The entering frames of the runs of a row

See Lemma 14.34. The members of the runs of a row (`enterFrames`) are the members given at its leaving
runs, the unit at its read runs and the frame of its run at every other entering run (`enterFrames_terms`); that frame
is an entering frame of the row (`frame_mem_rowFrames_enterFrames`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool) (ent : ℕ × Bool → List Bool)

/-- **The frame of an entering run of a row is an entering frame of the row**, when the entering flags are those of
the segments. -/
theorem frame_mem_rowFrames_enterFrames (hent : ∀ q, ent q = (segsQ q).map fun s => !s.2.2.1) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) (k i : ℕ) (q : ℕ × Bool) (ms : List AccTerm)
      (s : ℕ × Bool × Bool × ℕ), row[k]? = some q → mss[k]? = some ms → ms.length = (segsQ q).length →
      (segsQ q)[i]? = some s → s.2.2.1 = false → (rd q).getD i false = false →
      base + ((row.take k).map fun q => (segsQ q).length).sum + i ∈
        rowFrames ent row (enterFrames segsQ rd base row mss)
  | _, [], _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _, _ :: _, [], _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | base, q' :: row, ms' :: mss, 0, i, q, ms, s, h1, h2, hl, hs, hdir, hrd => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2
      have hi : i < (segsQ q').length := (List.getElem?_eq_some_iff.mp hs).1
      have hsi : (segsQ q')[i] = s := (List.getElem?_eq_some_iff.mp hs).2
      simp only [enterFrames, rowFrames_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      refine List.mem_append_left _ (mem_portFrames ent (i := i)
        (hi := by simp only [List.length_mapIdx, List.length_zip]; omega)
        (he := by rw [hent, List.getD_eq_getElem?_getD, List.getElem?_map, hs]; simp [hdir])
        (hj := by
          have hrd' : (rd q')[i]?.getD false = false := by rw [← List.getD_eq_getElem?_getD]; exact hrd
          simp [List.getElem_mapIdx, List.getElem_zip, hsi, hdir, hrd', frameOf]))
  | base, q' :: row, ms' :: mss, k + 1, i, q, ms, s, h1, h2, hl, hs, hdir, hrd => by
      simp only [List.getElem?_cons_succ] at h1 h2
      have ih := frame_mem_rowFrames_enterFrames hent (base + (segsQ q').length) row mss k i q ms s h1 h2 hl hs hdir hrd
      simp only [enterFrames, rowFrames_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
      refine List.mem_append_right _ ?_
      rwa [show base + ((segsQ q').length + ((row.take k).map fun q => (segsQ q).length).sum) + i =
        base + (segsQ q').length + ((row.take k).map fun q => (segsQ q).length).sum + i by omega]

/-- **The members of the runs of a row** are the members given, the unit, or the frames of entering runs that are not
read runs. -/
theorem enterFrames_terms (Q : AccTerm → Prop) (hone : Q .one) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      (∀ k q i s, row[k]? = some q → (segsQ q)[i]? = some s → s.2.2.1 = false → (rd q).getD i false = false →
        Q (.frame (base + ((row.take k).map fun q => (segsQ q).length).sum + i))) →
      (∀ ms ∈ mss, ∀ m ∈ ms, Q m) → ∀ ms ∈ enterFrames segsQ rd base row mss, ∀ m ∈ ms, Q m
  | _, [], _, _, _, _, h, _, _ => by simp [enterFrames] at h
  | _, _ :: _, [], _, _, _, h, _, _ => by simp [enterFrames] at h
  | base, q :: row, ms :: mss, hfr, hin, ms', hms', m, hm => by
      simp only [enterFrames, List.mem_cons] at hms'
      rcases hms' with rfl | hms'
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hm
        have hi' : i < (segsQ q).length := by simp at hi; omega
        have hi2 : i < ms.length := by simp at hi; omega
        simp only [List.getElem_zip]
        split_ifs with h1 h2
        · exact hin ms List.mem_cons_self _ (List.getElem_mem _)
        · exact hone
        · have := hfr 0 q i ((segsQ q)[i]) rfl (List.getElem?_eq_getElem hi') (by simpa using h1) (by simpa using h2)
          simpa using this
      · refine enterFrames_terms Q hone _ row mss (fun k q' i s h1 h2 h3 h4 => ?_)
          (fun ms0 h => hin ms0 (List.mem_cons_of_mem _ h)) ms' hms' m hm
        have := hfr (k + 1) q' i s (by simpa using h1) h2 h3 h4
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at this
        rwa [show base + (segsQ q).length + ((row.take k).map fun q => (segsQ q).length).sum + i =
          base + ((segsQ q).length + ((row.take k).map fun q => (segsQ q).length).sum) + i by omega]

end SymPlGH.Record.Direct
