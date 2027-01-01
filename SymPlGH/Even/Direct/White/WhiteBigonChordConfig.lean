module

public import SymPlGH.Even.Direct.White.WhiteBigonChordWrite
public import SymPlGH.Even.Direct.White.WhiteBigonCut
public import SymPlGH.Even.Direct.White.WhiteBigonShape
public import SymPlGH.Even.Direct.LiveMap
public import SymPlGH.Even.Direct.WellFormedStep
public import SymPlGH.Even.Direct.DrawingStep
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateMove
/-!
# The configuration of a white bigon read as one chord, in a written state

See Theorem 14.10. A white bigon `d` of a written state is read as one chord when
the stem of the deleted `P` is one strip of `A_L` read from the root (outer ribbon `e₁`, inner ribbon `u`), the stem
of the deleted `Q` is one strip of `A_R` read from the corner (inner ribbon `w`, outer ribbon `e₃`), the stems of the
two surviving corners are bare, no fringe leaf follows a deleted corner, and the interior is a list of old nodes whose
ports are its own ribbons twice and `u`, `w` once (`ChordAt`). The segment of the merged face runs from the surviving
`P` along the black face of the deleted `Q` up to that corner (`LiveMap.faceRun`): the corner of every dart of the run
and the corners of its fringe leaves, in the order of the face (`chordTerms`). The new names of the move are linear in
the base of the state: the `s`-th name of the `j`-th corner of the segment is `chordFresh base j s`.

* `LiveMap.faceRun`, `LiveMap.faceRun_eq`.
* `pairSwap`: the renaming by disjoint transpositions, an involution (`pairSwap_invol`).
* `chordFresh`, `liveTerm`, `fringeTerm`, `fringeTerms`, `chordTerms`, `chordLegPairs`.
* `segCorners_append`, `segCorners_fringeTerms`: the corners of a segment, block by block.
* `ChordAt`, `written_nodes_split`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The darts of a face from `start` on, before the first `stop`, within `k` steps. -/
def LiveMap.faceRun (M : LiveMap) (start stop : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => if start = stop then [] else start :: M.faceRun (M.face start) stop k

/-- **The run of a face up to `stop`** (Theorem 14.10): if `stop` is first reached after `p` steps and the fuel allows
them, the run is the first `p` darts of the orbit. -/
theorem LiveMap.faceRun_eq (M : LiveMap) (stop : ℕ) : ∀ (p k start : ℕ), p ≤ k → M.face^[p] start = stop →
    (∀ j < p, M.face^[j] start ≠ stop) → M.faceRun start stop k = (List.range p).map fun j => M.face^[j] start
  | 0, k, start, _, hp, _ => by
      cases k with
      | zero => rfl
      | succ k => simp only [Function.iterate_zero_apply] at hp; simp [LiveMap.faceRun,hp]
  | p+1, k+1, start, hk, hp, hmin => by
      have ne : start ≠ stop := by simpa using hmin 0 (by omega)
      have ih := M.faceRun_eq stop p k (M.face start) (by omega)
        (by rw [← Function.iterate_succ_apply]; exact hp)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hmin (j+1) (by omega))
      rw [LiveMap.faceRun,ite_eq_right ne,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
      rfl
  | _+1, 0, _, hk, _, _ => absurd hk (by omega)

/-- The exchange of the two names of every listed pair (the pairs disjoint): a renaming by disjoint
transpositions. -/
def pairSwap (pairs : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  match pairs.lookup e with
  | some b => b
  | none => match (pairs.map Prod.swap).lookup e with
    | some a => a
    | none => e

/-- The pair swap takes the first entry of a pair to the second. -/
theorem pairSwap_fst (pairs : List (ℕ × ℕ)) (nd₁ : (pairs.map Prod.fst).Nodup) {a b : ℕ} (h : (a,b) ∈ pairs) :
    pairSwap pairs a = b := by
  unfold pairSwap
  rw [lookup_of_mem_nodup pairs nd₁ a b h]

/-- The pair swap takes the second entry of a pair to the first. -/
theorem pairSwap_snd (pairs : List (ℕ × ℕ)) (nd₂ : (pairs.map Prod.snd).Nodup)
    (apart : ∀ a ∈ pairs.map Prod.fst, a ∉ pairs.map Prod.snd) {a b : ℕ} (h : (a,b) ∈ pairs) :
    pairSwap pairs b = a := by
  have bOut : b ∉ pairs.map Prod.fst := fun hb => apart b hb (List.mem_map.mpr ⟨(a,b),h,rfl⟩)
  have sw : (b,a) ∈ pairs.map Prod.swap := List.mem_map.mpr ⟨(a,b),h,rfl⟩
  have nd₃ : ((pairs.map Prod.swap).map Prod.fst).Nodup := by simpa [List.map_map,Function.comp_def] using nd₂
  unfold pairSwap
  rw [lookup_eq_none_of_not_mem pairs b bOut]
  simp only
  rw [lookup_of_mem_nodup _ nd₃ b a sw]

/-- The pair swap fixes entries outside the pairs. -/
theorem pairSwap_other (pairs : List (ℕ × ℕ)) {e : ℕ} (h₁ : e ∉ pairs.map Prod.fst)
    (h₂ : e ∉ pairs.map Prod.snd) : pairSwap pairs e = e := by
  have h₃ : e ∉ (pairs.map Prod.swap).map Prod.fst := by simpa [List.map_map,Function.comp_def] using h₂
  unfold pairSwap
  rw [lookup_eq_none_of_not_mem pairs e h₁]
  simp only
  rw [lookup_eq_none_of_not_mem _ e h₃]

/-- **The renaming by disjoint pairs is an involution.** -/
theorem pairSwap_invol (pairs : List (ℕ × ℕ)) (nd₁ : (pairs.map Prod.fst).Nodup) (nd₂ : (pairs.map Prod.snd).Nodup)
    (apart : ∀ a ∈ pairs.map Prod.fst, a ∉ pairs.map Prod.snd) (e : ℕ) : pairSwap pairs (pairSwap pairs e) = e := by
  by_cases h₁ : e ∈ pairs.map Prod.fst
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp h₁
    rw [pairSwap_fst pairs nd₁ hab,pairSwap_snd pairs nd₂ apart hab]
  · by_cases h₂ : e ∈ pairs.map Prod.snd
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp h₂
      rw [pairSwap_snd pairs nd₂ apart hab,pairSwap_fst pairs nd₁ hab]
    · rw [pairSwap_other pairs h₁ h₂,pairSwap_other pairs h₁ h₂]

/-- The pair swap is injective. -/
theorem pairSwap_injective (pairs : List (ℕ × ℕ)) (nd₁ : (pairs.map Prod.fst).Nodup)
    (nd₂ : (pairs.map Prod.snd).Nodup) (apart : ∀ a ∈ pairs.map Prod.fst, a ∉ pairs.map Prod.snd) :
    Function.Injective (pairSwap pairs) := fun a b h => by
  rw [← pairSwap_invol pairs nd₁ nd₂ apart a,h,pairSwap_invol pairs nd₁ nd₂ apart b]

/-- The new names of the move, linear in the base: the `s`-th name of the `j`-th corner of the segment. -/
def chordFresh (base j s : ℕ) : ℕ := base + 3 * (2 + 5 * j + s)

/-- Fresh chord names are injective in the index and slot. -/
theorem chordFresh_inj {base j s j' s' : ℕ} (hs : s < 5) (hs' : s' < 5)
    (h : chordFresh base j s = chordFresh base j' s') : j = j' ∧ s = s' := by
  unfold chordFresh at h
  omega

/-- The `j`-th corner of the segment, the corner of the live dart `o`: it reads its renamed leg (name 4), the unfolded
corner reads the leg name again; then the intermediate host ribbon (name 1), the outer `Y` ribbon of the strip (name 2)
and the ribbon the junction writes (name 3). -/
def liveTerm (M : LiveMap) (base j o : ℕ) : SegTerm :=
  ⟨M.shore o,chordFresh base j 4,hostName (M.name o),legName (M.name o),chordFresh base j 1,chordFresh base j 2,
    chordFresh base j 3⟩

/-- The `j`-th corner of the segment, the corner of the fringe leaf `f`: it keeps its chain end and the unfolded
corner reads a new leg (name 0). -/
def fringeTerm (base j : ℕ) (f : FringeLeaf) : SegTerm :=
  ⟨f.shore,linkEnd f.leg f.links,f.hostOut,chordFresh base j 0,chordFresh base j 1,chordFresh base j 2,
    chordFresh base j 3⟩

/-- The corners of the fringe leaves `fs`, the first being the `j`-th corner of the segment. -/
def fringeTerms (base : ℕ) : ℕ → List FringeLeaf → List SegTerm
  | _, [] => []
  | j, f :: fs => fringeTerm base j f :: fringeTerms base (j+1) fs

/-- **The corners of the segment** of the run `D` (Theorem 14.10), the first being the `j`-th
corner: the corner of every
dart of the run, then the corners of its fringe leaves. -/
def chordTerms (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ) : ℕ → List ℕ → List SegTerm
  | _, [] => []
  | j, o :: D => liveTerm M base j o ::
      (fringeTerms base (j+1) (fringe o) ++ chordTerms M fringe base (j + 1 + (fringe o).length) D)

/-- The renaming of the move: the leg name of the corner of every dart of the run and its name 4 are exchanged. -/
def chordLegPairs (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | j, o :: D => (legName (M.name o),chordFresh base j 4) ::
      chordLegPairs M fringe base (j + 1 + (fringe o).length) D

/-- The segment corners are additive over concatenation. -/
theorem segCorners_append (L : PhysicalLabels) : ∀ (start : ℕ) (l₁ l₂ : List SegTerm),
    segCorners L start (l₁ ++ l₂) = segCorners L start l₁ ++ segCorners L (segFinish start l₁) l₂
  | _, [], _ => by simp [segCorners,segFinish]
  | start, t :: l₁, l₂ => by
      simp only [List.cons_append,segCorners]
      rw [segCorners_append L t.out l₁ l₂]
      cases l₁ with
      | nil => simp [segFinish]
      | cons t' l₁ => rw [segFinish_cons_cons]

/-- The segment of the fringe leaves on a host path ends at the end of the path. -/
theorem segFinish_fringeTerms (base : ℕ) : ∀ (j start finish : ℕ) (fs : List FringeLeaf),
    HostPath start fs finish → segFinish start (fringeTerms base j fs) = finish
  | _, start, finish, [], h => by simp only [HostPath] at h; subst h; simp [fringeTerms,segFinish]
  | j, start, finish, f :: fs, h => by
      obtain ⟨-,hp⟩ := h
      have ih := segFinish_fringeTerms base (j+1) f.hostOut finish fs hp
      cases fs with
      | nil => simp only [HostPath] at hp; simp [fringeTerms,segFinish,fringeTerm,hp]
      | cons f' fs =>
          simp only [fringeTerms] at ih ⊢
          rw [segFinish_cons_cons]
          exact ih

/-- The corner node of a fringe leaf. -/
def fringeCorner (L : PhysicalLabels) (f : FringeLeaf) : MacroVertex :=
  cornerNode (L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut

/-- **The corners of the fringe leaves on a host path** are the corners of their segment, which ends at the end of
the path. -/
theorem segCorners_fringeTerms (L : PhysicalLabels) (base : ℕ) : ∀ (j start finish : ℕ) (fs : List FringeLeaf),
    HostPath start fs finish →
    segCorners L start (fringeTerms base j fs) = fs.map (fringeCorner L) ∧
      segFinish start (fringeTerms base j fs) = finish
  | _, start, finish, [], h => by simp only [HostPath] at h; subst h; simp [fringeTerms,segCorners,segFinish]
  | j, start, finish, f :: fs, h => by
      obtain ⟨hin,hp⟩ := h
      obtain ⟨ih₁,ih₂⟩ := segCorners_fringeTerms L base (j+1) f.hostOut finish fs hp
      refine ⟨?_,?_⟩
      · simp only [fringeTerms,segCorners,List.map_cons,fringeCorner,fringeTerm] at ih₁ ⊢
        rw [ih₁,hin]
      · cases fs with
        | nil => simp only [HostPath] at hp; simp [fringeTerms,segFinish,fringeTerm,hp]
        | cons f' fs =>
            simp only [fringeTerms] at ih₂ ⊢
            rw [segFinish_cons_cons]
            exact ih₂

/-- **A white bigon read as one chord** (Theorem 14.10): the stem of the deleted `P` is one strip of `A_L` read from the
root (outer `Y` ribbon `e₁`, inner `u`), the stem of the deleted `Q` one strip of `A_R` read from the corner (inner
`w`, outer `e₃`), the stems of the surviving corners are bare, no fringe leaf follows a deleted corner, and the
interior is a list of old nodes whose ports are its own ribbons twice and `u`, `w` once. -/
structure ChordAt (M : LiveMap) (old : List MacroVertex) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d : ℕ) (e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) : Prop where
  stemP : stem (M.bigonP d) = [(e₁,u,legName (M.name (M.bigonP d)),true)]
  stemQ : stem (M.bigonQ d) = [(w,e₃,legName (M.name (M.bigonQ d)),false)]
  bareP : stem (M.face (M.bigonQ d)) = []
  bareQ : stem (M.face (M.bigonP d)) = []
  fringeP : fringe (M.bigonP d) = []
  fringeQ : fringe (M.bigonQ d) = []
  interior : Oold.Subperm old
  ports : (portList Oold).Perm (IO ++ (IO ++ [u,w]))

/-- **The nodes of a written state split at a list of black darts** (Section 14): the corners, stems
and fringe leaves of
the listed darts, then those of the other black darts, the COPY nodes and the old nodes. -/
theorem written_nodes_split {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap)
    (nodes : List MacroVertex) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (hn : nodes.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      physical ++ old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (B : List ℕ) (nd : B.Nodup) (inB : ∀ i ∈ B, i ∈ M.blackDarts) :
    nodes.Perm (B.map (M.cornerOf T.L hostIn) ++
      B.flatMap (fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
      ((M.blackDarts.filter fun i => decide (i ∉ B)).map (M.cornerOf T.L hostIn) ++ M.copies T.L legs ++
        (M.blackDarts.filter fun i => decide (i ∉ B)).flatMap (fun i =>
          linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++ old)) := by
  have bSplit := perm_split M.blackDarts B M.blackDarts_nodup nd inB
  have corners : (M.corners T.L hostIn).Perm (B.map (M.cornerOf T.L hostIn) ++
      (M.blackDarts.filter fun i => decide (i ∉ B)).map (M.cornerOf T.L hostIn)) := by
    rw [← List.map_append]; exact bSplit.map _
  have phys : physical.Perm (B.flatMap (fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) ++
      (fringe i).flatMap (FringeLeaf.nodes T)) ++ (M.blackDarts.filter fun i => decide (i ∉ B)).flatMap
        (fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T))) := by
    rw [← List.flatMap_append]; exact hPhys.trans (bSplit.flatMap_right _)
  refine hn.trans ?_
  have big := ((corners.append (List.Perm.refl (M.copies T.L legs))).append
    (List.Perm.refl ([] : List MacroVertex))).append phys |>.append (List.Perm.refl old)
  simp only [List.map_nil,List.append_nil] at big ⊢
  refine big.trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [List.count_append]
  omega

end SymPlGH.Record.Direct
