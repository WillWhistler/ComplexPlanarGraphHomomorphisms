module

public import SymPlGH.Even.Direct.White.WhiteBigonChordSub
public import SymPlGH.Even.Direct.White.WhiteBigonBareNext

/-!
# The data of the state after the move on a white bigon read as one chord

See Section 14. After the move every corner of the segment carries one
strip of the word `W` on its stem: the stem of a dart of the segment is its old chain, the last leg renamed, followed
by the new strip from the new name of the leg to the leg name (`chordStem`); a fringe leaf of the segment has its chain
followed by the new strip, and its corner reads the new leg (`chordLeaf`). The `Y` ribbon read by the strip of the
`j`-th corner is `w` for the first corner and the ribbon written by the grouping junction of the corner before it
otherwise (`chordYIn`). The unfolded segment is its strips, its junctions and its corners (`unfoldNodes_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- A link of a chain renamed (the renaming of the move fixes its `Y` ribbons and renames the last leg of a stem). -/
def renameLink (σ : ℕ → ℕ) (l : StripLink) : StripLink := (σ l.1,σ l.2.1,σ l.2.2.1,l.2.2.2)

/-- The `Y` ribbon read by the strip of the `j`-th corner of the segment. -/
def chordYIn (base w j : ℕ) : ℕ := if j = 0 then w else chordFresh base (j - 1) 3

/-- The index of the corner of the dart `o` in the segment of the run `run` whose first corner has index `j`. -/
def chordIdx (fringe : ℕ → List FringeLeaf) : ℕ → List ℕ → ℕ → ℕ
  | j, [], _ => j
  | j, o' :: run, o => if o' = o then j else chordIdx fringe (j + 1 + (fringe o').length) run o

/-- The new strip on the stem of the dart `o`, the `j`-th corner of the segment. -/
def chordStemLink (M : LiveMap) (base w j o : ℕ) : StripLink :=
  (chordYIn base w j,chordFresh base j 2,legName (M.name o),true)

/-- A fringe leaf of the segment, the `j`-th corner, with its new strip. -/
def chordLeaf (base w j : ℕ) (f : FringeLeaf) : FringeLeaf :=
  { f with links := f.links ++ [(chordYIn base w j,chordFresh base j 2,chordFresh base j 0,true)] }

/-- The stem of a dart after the move. -/
def chordStem (M : LiveMap) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (σ : ℕ → ℕ)
    (D : List ℕ) (base w o : ℕ) : List StripLink :=
  (stem o).map (renameLink σ) ++ (if o ∈ D then [chordStemLink M base w (chordIdx fringe 0 D o) o] else [])

/-- The fringe leaves of a dart after the move. -/
def chordFringe (fringe : ℕ → List FringeLeaf) (D : List ℕ) (base w o : ℕ) : List FringeLeaf :=
  if o ∈ D then (fringe o).zipIdx.map fun p => chordLeaf base w (chordIdx fringe 0 D o + 1 + p.2) p.1 else fringe o

/-- The strips of an unfolded segment. -/
def unfoldStrips {K : Type} [Field K] [StarRing K] (T : ReplayTable K) : ℕ → List SegTerm → List MacroVertex
  | _, [] => []
  | yIn, t :: ts => stripNode (T.strip t.shore) t.r yIn t.yo t.ℓ :: unfoldStrips T t.y ts

/-- The grouping junctions of an unfolded segment. -/
def unfoldJunctions (e₀ aW yOut : ℕ) : List SegTerm → List MacroVertex
  | [] => []
  | [t] => [bundleNode e₀ aW t.yo [(yOut,false)]]
  | t :: t' :: ts => bundleNode e₀ aW t.yo [(t.y,false)] :: unfoldJunctions e₀ aW yOut (t' :: ts)

/-- The corners of an unfolded segment. -/
def unfoldCorners (L : PhysicalLabels) (b : ℕ) : ℕ → List SegTerm → List MacroVertex
  | _, [] => []
  | h, [t] => [cornerNode (L.corner t.shore) t.ℓ h b]
  | h, t :: t' :: ts => cornerNode (L.corner t.shore) t.ℓ h t.x :: unfoldCorners L b t.x (t' :: ts)

/-- **The unfolded segment is its strips, its grouping junctions and its corners.** -/
theorem unfoldNodes_perm {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (e₀ aW : ℕ) :
    ∀ (h yIn b yOut : ℕ) (ts : List SegTerm),
      (T.unfoldNodes e₀ aW h yIn b yOut ts).Perm
        (unfoldStrips T yIn ts ++ unfoldJunctions e₀ aW yOut ts ++ unfoldCorners T.L b h ts)
  | _, _, _, _, [] => by simp [ReplayTable.unfoldNodes,unfoldStrips,unfoldJunctions,unfoldCorners]
  | h, yIn, b, yOut, [t] => by
      simp only [ReplayTable.unfoldNodes,unfoldStrips,unfoldJunctions,unfoldCorners]
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil]
      omega
  | h, yIn, b, yOut, t :: t' :: ts => by
      have ih := unfoldNodes_perm T e₀ aW t.x t.y b yOut (t' :: ts)
      simp only [ReplayTable.unfoldNodes,unfoldStrips,unfoldJunctions,unfoldCorners] at ih ⊢
      rw [List.perm_iff_count] at ih ⊢; intro v
      have := ih v
      simp only [List.count_append,List.count_cons,List.count_nil] at this ⊢
      omega


/-- An indexed list with a first entry: the first entry, then the rest with the indices shifted. -/
theorem zipIdx_map_cons {α β : Type} (g : α × ℕ → β) (a : α) (l : List α) (i : ℕ) :
    ((a :: l).zipIdx i).map g = g (a,i) :: (l.zipIdx i).map fun p => g (p.1,p.2 + 1) := by
  rw [List.zipIdx_cons,List.map_cons,List.zipIdx_succ,List.map_map]
  congr 1

section Blocks

variable (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base w : ℕ)

/-- The chord index of the head of the run is the start index. -/
theorem chordIdx_head (j o : ℕ) (run : List ℕ) : chordIdx fringe j (o :: run) o = j := by
  simp [chordIdx]

/-- The chord index in a cons is the index in the tail after the head and its fringe. -/
theorem chordIdx_tail (j o o' : ℕ) (run : List ℕ) (ne : o ≠ o') :
    chordIdx fringe j (o :: run) o' = chordIdx fringe (j + 1 + (fringe o).length) run o' := by
  simp [chordIdx,ne]

/-- The pair of the leg of a dart of the segment carries the index of its corner. -/
theorem chordLegPairs_idx : ∀ (j : ℕ) (run : List ℕ), run.Nodup → ∀ o ∈ run,
    (legName (M.name o),chordFresh base (chordIdx fringe j run o) 4) ∈ chordLegPairs M fringe base j run
  | _, [], _, o, h => absurd h List.not_mem_nil
  | j, o' :: run, nd, o, h => by
      rcases List.mem_cons.mp h with rfl | h
      · rw [chordIdx_head]; exact List.mem_cons_self
      · have ne : o' ≠ o := fun e => (List.nodup_cons.mp nd).1 (e ▸ h)
        rw [chordIdx_tail fringe j o' o run ne]
        exact List.mem_cons_of_mem _ (chordLegPairs_idx _ run (List.nodup_cons.mp nd).2 o h)

/-- Unfolding strips ignores the output change. -/
theorem unfoldStrips_xOut {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ (yIn : ℕ) (ts : List SegTerm), unfoldStrips T yIn (ts.map SegTerm.xOut) = unfoldStrips T yIn ts
  | _, [] => rfl
  | yIn, t :: ts => by
      simp only [List.map_cons,unfoldStrips,SegTerm.xOut]
      rw [unfoldStrips_xOut T t.y ts]

/-- The strip of the corner of a live dart of the segment. -/
def liveStrip {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (j o : ℕ) : MacroVertex :=
  stripNode (T.strip (M.shore o)) (chordFresh base j 4) (chordYIn base w j) (chordFresh base j 2) (legName (M.name o))

/-- The strip of the corner of a fringe leaf of the segment. -/
def leafStrip {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (j : ℕ) (f : FringeLeaf) : MacroVertex :=
  stripNode (T.strip f.shore) (linkEnd f.leg f.links) (chordYIn base w j) (chordFresh base j 2) (chordFresh base j 0)

/-- Unfolding the strips of fringe terms followed by more terms gives the leaf strips of the
    leaves, at consecutive indices from `j`, followed by the unfolded strips of the remaining
    terms. -/
theorem unfoldStrips_fringeTerms {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ (j : ℕ) (fs : List FringeLeaf) (more : List SegTerm), 0 < j →
      unfoldStrips T (chordYIn base w j) (fringeTerms base j fs ++ more) =
        (fs.zipIdx.map fun p => leafStrip base w T (j + p.2) p.1) ++
          unfoldStrips T (chordYIn base w (j + fs.length)) more
  | j, [], more, _ => by simp [fringeTerms]
  | j, f :: fs, more, hj => by
      have ih := unfoldStrips_fringeTerms T (j+1) fs more (by omega)
      have e : chordYIn base w (j + 1) = chordFresh base j 3 := by simp [chordYIn]
      simp only [fringeTerms,List.cons_append,unfoldStrips,fringeTerm]
      rw [← e,ih,zipIdx_map_cons]
      simp only [leafStrip,List.cons_append,List.length_cons,Nat.add_zero]
      congr 1
      congr 1
      · exact List.map_congr_left fun p _ => by rw [show j + (p.2 + 1) = j + 1 + p.2 by omega]
      · rw [show j + (fs.length + 1) = j + 1 + fs.length by omega]

/-- **The strips of the unfolded segment, dart by dart** (Theorem 14.10). -/
theorem unfoldStrips_chordTerms {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ (j : ℕ) (run : List ℕ), run.Nodup →
      unfoldStrips T (chordYIn base w j) (chordTerms M fringe base j run) =
        run.flatMap fun o => liveStrip M base w T (chordIdx fringe j run o) o ::
          (fringe o).zipIdx.map fun p => leafStrip base w T (chordIdx fringe j run o + 1 + p.2) p.1
  | _, [], _ => rfl
  | j, o :: run, nd => by
      have oRun : o ∉ run := (List.nodup_cons.mp nd).1
      have ih := unfoldStrips_chordTerms T (j + 1 + (fringe o).length) run (List.nodup_cons.mp nd).2
      have e : chordYIn base w (j + 1) = chordFresh base j 3 := by simp [chordYIn]
      simp only [chordTerms,unfoldStrips,liveTerm,List.flatMap_cons]
      rw [← e,unfoldStrips_fringeTerms base w T (j+1) (fringe o) _ (by omega),ih,chordIdx_head]
      simp only [liveStrip,List.cons_append]
      congr 1
      congr 1
      refine List.flatMap_congr fun o' ho' => ?_
      have ne : o ≠ o' := fun h => oRun (h ▸ ho')
      rw [chordIdx_tail fringe j o o' run ne]


/-- The corner of a fringe leaf of the segment after the unfolding: it reads the new leg. -/
def leafCorner (L : PhysicalLabels) (j : ℕ) (f : FringeLeaf) : MacroVertex :=
  cornerNode (L.corner f.shore) (chordFresh base j 0) f.hostIn f.hostOut

/-- Unfolding the corners of a list with at least two terms and changed outputs starts with the
    corner node of the first term, followed by the unfolded corners of the rest from its output. -/
theorem unfoldCorners_cons_xOut (L : PhysicalLabels) (b h : ℕ) (t : SegTerm) (ts : List SegTerm) (ne : ts ≠ []) :
    unfoldCorners L b h ((t :: ts).map SegTerm.xOut) =
      cornerNode (L.corner t.shore) t.ℓ h t.out :: unfoldCorners L b t.out (ts.map SegTerm.xOut) := by
  cases ts with
  | nil => exact absurd rfl ne
  | cons t' ts => simp [unfoldCorners,SegTerm.xOut]

/-- Unfolding the corners of a single term with changed output. -/
theorem unfoldCorners_single_xOut (L : PhysicalLabels) (b h : ℕ) (t : SegTerm) :
    unfoldCorners L b h ([t].map SegTerm.xOut) = [cornerNode (L.corner t.shore) t.ℓ h b] := by
  simp [unfoldCorners,SegTerm.xOut]

/-- **The corners of the unfolded fringe leaves on a host path** read the new legs and keep their host ribbons. -/
theorem unfoldCorners_fringeTerms (L : PhysicalLabels) : ∀ (j : ℕ) (start finish b : ℕ) (fs : List FringeLeaf)
    (more : List SegTerm), HostPath start fs finish → more ≠ [] →
    unfoldCorners L b start ((fringeTerms base j fs ++ more).map SegTerm.xOut) =
      (fs.zipIdx.map fun p => leafCorner base L (j + p.2) p.1) ++ unfoldCorners L b finish (more.map SegTerm.xOut)
  | _, start, finish, b, [], more, h, _ => by simp only [HostPath] at h; subst h; simp [fringeTerms]
  | j, start, finish, b, f :: fs, more, h, ne => by
      obtain ⟨hin,hp⟩ := h
      have ih := unfoldCorners_fringeTerms L (j+1) f.hostOut finish b fs more hp ne
      simp only [fringeTerms,List.cons_append]
      rw [unfoldCorners_cons_xOut L b start _ _ (by simp [ne])]
      simp only [fringeTerm]
      rw [ih,zipIdx_map_cons]
      simp only [leafCorner,List.cons_append,Nat.add_zero,hin]
      congr 1
      congr 1
      exact List.map_congr_left fun p _ => by rw [show j + (p.2 + 1) = j + 1 + p.2 by omega]


/-- The corners of unfolded fringe leaves ending a segment: the last writes the end of the host path. -/
theorem unfoldCorners_fringeTerms_last (L : PhysicalLabels) : ∀ (j : ℕ) (start finish : ℕ) (fs : List FringeLeaf),
    HostPath start fs finish → fs ≠ [] →
    unfoldCorners L finish start ((fringeTerms base j fs).map SegTerm.xOut) =
      fs.zipIdx.map fun p => leafCorner base L (j + p.2) p.1
  | _, _, _, [], _, ne => absurd rfl ne
  | j, start, finish, [f], h, _ => by
      obtain ⟨hin,hp⟩ := h
      simp only [HostPath] at hp
      simp [fringeTerms,unfoldCorners,SegTerm.xOut,unfoldCorners_single_xOut,leafCorner,fringeTerm,hin,hp]
  | j, start, finish, f :: f' :: fs, h, _ => by
      obtain ⟨hin,hp⟩ := h
      have ih := unfoldCorners_fringeTerms_last L (j+1) f.hostOut finish (f' :: fs) hp (by simp)
      have e : fringeTerms base j (f :: f' :: fs) = fringeTerm base j f :: fringeTerms base (j+1) (f' :: fs) := rfl
      rw [e,unfoldCorners_cons_xOut L finish start _ _ (by simp [fringeTerms])]
      simp only [fringeTerm]
      rw [ih,zipIdx_map_cons (l := f' :: fs)]
      simp only [leafCorner,Nat.add_zero,hin]
      congr 1
      exact List.map_congr_left fun p _ => by rw [show j + (p.2 + 1) = j + 1 + p.2 by omega]

/-- **The corners of the unfolded segment along a run of a face** (Theorem 14.10): every corner keeps its host ribbons;
the corner of a dart reads its leg name, the corner of a fringe leaf its new leg. -/
theorem unfoldCorners_chordTerms (L : PhysicalLabels) (hostIn : ℕ → ℕ) : ∀ (q j start : ℕ),
    (∀ i < q, HostPath (hostName (M.name (M.face^[i] start))) (fringe (M.face^[i] start))
      (hostIn (M.face (M.face^[i] start)))) →
    ((List.range q).map fun i => M.face^[i] start).Nodup → 0 < q →
    unfoldCorners L (hostIn (M.face^[q] start)) (hostIn start)
        ((chordTerms M fringe base j ((List.range q).map fun i => M.face^[i] start)).map SegTerm.xOut) =
      ((List.range q).map fun i => M.face^[i] start).flatMap fun o =>
        cornerNode (L.corner (M.shore o)) (legName (M.name o)) (hostIn o) (hostName (M.name o)) ::
          (fringe o).zipIdx.map fun p =>
            leafCorner base L (chordIdx fringe j ((List.range q).map fun i => M.face^[i] start) o + 1 + p.2) p.1
  | 0, _, _, _, _, h => absurd h (by omega)
  | q+1, j, start, paths, nd, _ => by
      have split : (List.range (q+1)).map (fun i => M.face^[i] start) =
          start :: (List.range q).map fun i => M.face^[i] (M.face start) := by
        rw [List.range_succ_eq_map,List.map_cons,List.map_map]
        congr 1
      rw [split] at nd ⊢
      have oRun := (List.nodup_cons.mp nd).1
      have p0 := paths 0 (by omega)
      simp only [Function.iterate_zero_apply] at p0
      have fin : M.face^[q+1] start = M.face^[q] (M.face start) := Function.iterate_succ_apply _ _ _
      rw [fin]
      simp only [chordTerms,List.flatMap_cons,chordIdx_head]
      by_cases hq : q = 0
      · subst hq
        simp only [List.range_zero,List.map_nil,chordTerms,List.append_nil,List.flatMap_nil,
          Function.iterate_zero_apply] at p0 ⊢
        by_cases hf : fringe start = []
        · rw [hf] at p0 ⊢
          simp only [HostPath] at p0
          simp [fringeTerms,unfoldCorners,SegTerm.xOut,unfoldCorners_single_xOut,liveTerm,p0]
        · rw [unfoldCorners_cons_xOut L _ _ _ _ (by
            intro h; cases hfs : fringe start with
            | nil => exact hf hfs
            | cons f fs => rw [hfs] at h; simp [fringeTerms] at h)]
          simp only [liveTerm]
          rw [unfoldCorners_fringeTerms_last base L (j+1) _ _ (fringe start) p0 hf]
      · have ih := unfoldCorners_chordTerms L hostIn q (j + 1 + (fringe start).length) (M.face start)
          (fun i hi => by
            have := paths (i+1) (by omega)
            simpa [Function.iterate_succ_apply] using this) (List.nodup_cons.mp nd).2 (by omega)
        have ne : chordTerms M fringe base (j + 1 + (fringe start).length)
            ((List.range q).map fun i => M.face^[i] (M.face start)) ≠ [] := by
          cases hr : (List.range q).map (fun i => M.face^[i] (M.face start)) with
          | nil => simp [hq] at hr
          | cons o run => simp [chordTerms]
        rw [unfoldCorners_cons_xOut L _ _ _ _ (fun h => ne (List.append_eq_nil_iff.mp h).2)]
        simp only [liveTerm]
        rw [unfoldCorners_fringeTerms base L (j+1) _ _ _ (fringe start) _ p0 ne,ih]
        simp only [List.cons_append]
        congr 1
        congr 1
        refine List.flatMap_congr fun o' ho' => ?_
        have ne' : start ≠ o' := fun h => oRun (h ▸ ho')
        rw [chordIdx_tail fringe j start o' _ ne']

end Blocks


section After

/-- The legs of the COPY nodes after the move: the vertices of the bigon lose the roots of the deleted corners, and
every leg is renamed. -/
def chordLegsAfter (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (base d v' : ℕ) :
    List ℕ :=
  (legsW M legs root d v').map (chordRename M fringe base d)

/-- The root of a dart after the move. -/
def chordRootAfter (M : LiveMap) (root : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (base d k : ℕ) : ℕ :=
  chordRename M fringe base d (root ((dartCrosswalk M.count (M.bigonErased d)).getD k 0))

/-- The stem of a dart after the move. -/
def chordStemAfter (M : LiveMap) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (base d w k : ℕ) :
    List StripLink :=
  chordStem M stem fringe (chordRename M fringe base d) (M.chordDarts d) base w
    ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)

/-- The fringe leaves of a dart after the move. -/
def chordFringeAfter (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d w k : ℕ) : List FringeLeaf :=
  chordFringe fringe (M.chordDarts d) base w ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)

/-- The physical material after the move. -/
def chordPhysicalAfter {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (base d w : ℕ) : List MacroVertex :=
  M'.blackDarts.flatMap fun k => linkNodes (T.strip (M'.shore k)) (chordRootAfter M root fringe base d k)
    (chordStemAfter M stem fringe base d w k) ++ (chordFringeAfter M fringe base d w k).flatMap (FringeLeaf.nodes T)

/-- The old nodes after the move: the old nodes of the state but the interior, the interior writing `e₁`, and the
grouping junctions of the unfolded segment. -/
def chordOldAfter (M : LiveMap) (hostIn root : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ)
    (Oold old : List MacroVertex) (base : ℕ) (m : Macro) : List MacroVertex :=
  eraseAll old Oold ++ chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold ++
    unfoldJunctions m.1.length (m.address e₃) e₃ ((chordSeg M fringe base d).map SegTerm.xOut)

end After

end SymPlGH.Record.Direct
