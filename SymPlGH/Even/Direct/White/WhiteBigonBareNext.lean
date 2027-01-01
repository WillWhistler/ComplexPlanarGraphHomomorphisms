module

public import SymPlGH.Even.Direct.White.WhiteBigonCut
public import SymPlGH.Even.Direct.White.WhiteBigonShape
public import SymPlGH.Even.Direct.LiveMap
public import SymPlGH.Even.Direct.WellFormedStep
public import SymPlGH.Even.Direct.DrawingStep
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateMove
/-!
# The written data after the white bigon move on a bare white bigon

See Section 14. After the move of `tag3WriteBare` the drawing
writes the live map after the cut of the bigon (`tag3WriteBare_written`): the surviving black darts keep their
stems and fringe leaves; the surviving corner `pS` reads the host ribbon read by `pD`, and `qS` the one read by
`qD`; the COPY nodes of the two vertices of the bigon lose the legs of `pD` and `qD`; the old nodes are untouched.

* `hostInW`, `legsW`, `physicalW`: the data after the move.
* `bigon_hostInW_face`: the host ribbon read after the face successor after the cut.
* `tag3WriteBare_words`: every port of the new drawing keeps its word.
* `ReplayTable.tag3WriteBare_nodes`, `ReplayTable.tag3WriteBare_written`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The host ribbon read by the corner of a dart after the move on a bare white bigon: `pS` reads the ribbon
read by `pD`, `qS` the one read by `qD`. -/
def hostInW (M : LiveMap) (hostIn : ℕ → ℕ) (d k : ℕ) : ℕ :=
  if (dartCrosswalk M.count (M.bigonErased d)).getD k 0 = M.face (M.bigonQ d) then hostIn (M.bigonP d)
  else if (dartCrosswalk M.count (M.bigonErased d)).getD k 0 = M.face (M.bigonP d) then hostIn (M.bigonQ d)
  else hostIn ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)

/-- The legs of a COPY node at a vertex of the live map before the cut, after the move: the vertices of the
bigon lose the roots of the deleted corners. -/
def legsAt (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (d v : ℕ) : List ℕ :=
  if v = M.vertex (M.bigonP d) then (legs v).erase (root (M.bigonP d))
  else if v = M.vertex (M.bigonQ d) then (legs v).erase (root (M.bigonQ d)) else legs v

/-- The legs of the COPY nodes after the move, read through a surviving dart. -/
def legsW (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (d v' : ℕ) : List ℕ :=
  legsAt M legs root d (M.vertex ((dartCrosswalk M.count (M.bigonErased d)).getD v' 0))

/-- **The host ribbon read after the face successor after the cut** (Theorem 14.10): for a surviving black dart `o`,
the corner after `o` in the merged face reads the host ribbon read by `face o` before the cut. -/
theorem bigon_hostInW_face {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    (hostIn : ℕ → ℕ) {k : ℕ} (hk : k < M'.count) :
    hostInW M hostIn d (M'.face k) = hostIn (M.face ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)) := by
  set S := dartCrosswalk M.count (M.bigonErased d) with hS
  have nd : S.Nodup := dartCrosswalk_nodup _ _
  have oS : S.getD k 0 ∈ S := step.getD_mem k hk
  set o := S.getD k 0 with ho
  have hkk : S.idxOf o = k := step.idxOf_getD nd k hk
  have fc := bigon_cut_face col b step oS
  rw [hkk] at fc
  have flt : M'.face k < M'.count := col'.rotLt _ (col'.pairLt k hk)
  have spS : M.bigonSplice d (M.face o) ∈ S := by
    have := flt; rw [fc,step.count] at this; exact List.idxOf_lt_length_iff.mp this
  have back : S.getD (M'.face k) 0 = M.bigonSplice d (M.face o) := by rw [fc]; exact getD_idxOf spS
  obtain ⟨spP,spQ,spO⟩ := b.splice col sh
  obtain ⟨⟨pB,qB,qSB,pSB⟩,-,nd4,-⟩ := b.byShore col sh
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true] at nd4
  obtain ⟨⟨pq,pqS,ppS⟩,⟨qqS,qpS⟩,qSpS⟩ := nd4
  obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp oS
  have lt : ∀ i ∈ M.blackDarts, i < M.count := fun i hi => ((M.mem_blackDarts i).mp hi).1
  have oP : o ≠ M.bigonP d := fun e => oe ((M.mem_bigonErased d o).mpr (by
    have := (M.bigonPQ_iff d o).mp (Or.inl e); tauto))
  have oQ : o ≠ M.bigonQ d := fun e => oe ((M.mem_bigonErased d o).mpr (by
    have := (M.bigonPQ_iff d o).mp (Or.inr e); tauto))
  unfold hostInW
  rw [back]
  by_cases fP : M.face o = M.bigonP d
  · (first | rw [fP,spP] | (rw [fP]; dsimp only; rw [spP])); simp
  · by_cases fQ : M.face o = M.bigonQ d
    · rw [fQ,spQ]; simp [qSpS]
    · rw [spO _ fP fQ]
      have n₁ : M.face o ≠ M.face (M.bigonQ d) := fun e => oQ (col.face_inj _ olt _ (lt _ qB) e)
      have n₂ : M.face o ≠ M.face (M.bigonP d) := fun e => oP (col.face_inj _ olt _ (lt _ pB) e)
      simp [n₁,n₂]

/-- Filtering out one element of a duplicate-free list and mapping is erasing its image. -/
theorem map_filter_ne_perm (l : List ℕ) (nd : l.Nodup) (a : ℕ) (ha : a ∈ l) (f : ℕ → ℕ) :
    ((l.filter fun x => decide (x ≠ a)).map f).Perm ((l.map f).erase (f a)) := by
  have e : (l.filter fun x => decide (x ≠ a)) = l.erase a := by
    rw [nd.erase_eq_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases h : x = a <;> simp [h]
  rw [e]
  have p := (List.perm_cons_erase ha).map f
  rw [List.map_cons] at p
  have := p.erase (f a)
  rw [List.erase_cons_head] at this
  exact this.symm

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

namespace ReplayTable

end ReplayTable

end SymPlGH.Record.Direct
