module

public import SymPlGH.Even.Direct.Bigon.BigonSetup
public import SymPlGH.Even.Direct.PassRegion

/-!
# The strip on the empty word keeps the drawing plane

Lemmas 14.7 and 14.23 and Theorem 14.10. The strip on the empty word inserted at the
leg `ra` of a COPY node (`insertStrip`) refills the region of the COPY node by the COPY node on the new leg `ra'`, the
strip from `ra'` to `ra` and the two junctions closing its wires. On port labels the strip contracts with the two
junctions along its wires and with the COPY node along `ra'`, which leaves the row of the COPY node read from its old
leg: the old region is that row. So the step refills a region by a plane filling of its boundary
(`Macro.isPlanar_of_regionSteps`): `ReplayTable.insertStrip_isPlanar`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The strip on the empty word keeps the drawing plane** (Section 14). -/
theorem insertStrip_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (X : List MacroVertex) (hn : m.2.2.Perm (copyNode T.L (ra :: others) :: X))
    (new : ∀ e ∈ [ra', y, y'], e ∉ m.ribbonNames) (nd : [ra', y, y'].Nodup) (planar : m.toMap.IsPlanar) :
    (T.insertStrip m s ra ra' y y' e₀ others).toMap.IsPlanar := by
  set R' : List MacroVertex := [copyNode T.L (ra' :: others), bundleNode e₀ e₀ y' [], stripNode (T.strip s) ra y y' ra',
    unbundleNode e₀ e₀ y (fun e => e) []] with hR'
  have hn' : (T.insertStrip m s ra ra' y y' e₀ others).2.2.Perm (R' ++ X) :=
    (Macro.replaceRegion_nodes m [copyNode T.L (ra :: others)] R' [] _ X hn).trans List.perm_append_comm
  have raNew : ra' ∉ m.ribbonNames := new ra' (by simp)
  have yNew : y ∉ m.ribbonNames := new y (by simp)
  have y'New : y' ∉ m.ribbonNames := new y' (by simp)
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at nd'
  obtain ⟨⟨ray, ray'⟩, yy', -⟩ := nd'
  refine Macro.isPlanar_of_regionSteps m _ wf [copyNode T.L (ra :: others)] R' X hn hn' ?_ planar
  intro labR labX hR hX ndLab mate
  have portName := labels_portName m wf _ X hn labR labX hR hX
  obtain ⟨row₀, rfl⟩ : ∃ row, labR = [row] := by
    match labR, hR with
    | [row], _ => exact ⟨row, rfl⟩
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ports_copyNode] at hR
  obtain ⟨x, Ls, rfl, hx, hLs⟩ := List.map_eq_cons_iff.mp hR
  -- the new labels
  set a : ℕ × Bool := (ra', false) with ha
  set c : ℕ × Bool := (y, false) with hc
  set d : ℕ × Bool := (y', false) with hd
  obtain ⟨labR', hlabR'⟩ : ∃ l : List (List (ℕ × Bool)), l =
      [a :: Ls, [flipEnd' d], [x, c, flipEnd' a, d], [flipEnd' c]] := ⟨_, rfl⟩
  obtain ⟨Int', hInt'⟩ : ∃ l : List (ℕ × Bool), l = [a, flipEnd' a, c, flipEnd' c, d, flipEnd' d] := ⟨_, rfl⟩
  have pOld : [x :: Ls].flatten.Perm ((Ls ++ [x]) ++ []) := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (List.perm_append_singleton x Ls).symm
  have pNew : labR'.flatten.Perm ((Ls ++ [x]) ++ Int') := by
    rw [List.perm_iff_count]; intro z
    simp only [hlabR', hInt', List.flatten_cons, List.flatten_nil, List.count_append, List.count_cons,
      List.count_nil, List.append_nil]
    omega
  have cInt' : ∀ z ∈ Int', flipEnd' z ∈ Int' := by
    intro z hz
    rw [hInt'] at hz ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with h | h | h | h | h | h <;> rw [h] <;> simp [flipEnd'_flipEnd']
  have ndInt' : Int'.Nodup := by
    rw [hInt']
    simp only [ha, hc, hd, flipEnd', List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, Prod.mk.injEq, Bool.not_false]
    simp [ray, ray', yy', Ne.symm ray, Ne.symm ray', Ne.symm yy']
  have fresh : ∀ z ∈ Int', ∀ v ∈ (Ls ++ [x]) ++ labX.flatten, z.1 ≠ v.1 := by
    intro z hz v hv e
    have inOld : v ∈ ([x :: Ls] ++ labX).flatten := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
        List.mem_cons] at hv ⊢
      rcases hv with (h | h | h) | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact absurd h List.not_mem_nil
      · exact Or.inr h
    have vName := portName v inOld
    rw [hInt'] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h | h | h | h <;> rw [h] at e <;> simp only [ha, hc, hd, flipEnd'] at e <;> rw [← e] at vName
    · exact raNew vName
    · exact raNew vName
    · exact yNew vName
    · exact yNew vName
    · exact y'New vName
    · exact y'New vName
  obtain ⟨nd', mate'⟩ := regionLabels_ok' [x :: Ls] labR' labX (Ls ++ [x]) [] Int' pOld pNew ndLab mate
    (fun z hz => absurd hz List.not_mem_nil) cInt' ndInt' fresh
  refine ⟨labR', Ls ++ [x], ?_, nd', mate', ?_, ?_⟩
  · rw [hlabR']
    simp [hR', ports_copyNode, hLs, hx, bundleNode, unbundleNode, stripNode, flipEnd', ha, hc, hd]
  · exact .rotate _ (Ls ++ [x]) _ _ (List.isRotated_concat x Ls).symm (.refl _)
  · rw [hlabR']
    refine .perm _ ([x, c, flipEnd' a, d] :: [flipEnd' c] :: [flipEnd' d] :: (a :: Ls) :: []) _ ?_ ?_
    · rw [List.perm_iff_count]; intro z
      simp only [List.count_cons, List.count_nil]
      omega
    refine .rotate _ (c :: [flipEnd' a, d, x]) _ _ ?_ ?_
    · have := List.isRotated_append (l := [x]) (l' := [c, flipEnd' a, d])
      simpa using this
    refine .contract c [flipEnd' a, d, x] [] _ _ ?_
    simp only [List.append_nil]
    refine .rotate _ (d :: [x, flipEnd' a]) _ _ ?_ ?_
    · have := List.isRotated_append (l := [flipEnd' a]) (l' := [d, x])
      simpa using this
    refine .contract d [x, flipEnd' a] [] _ _ ?_
    simp only [List.append_nil]
    refine .perm _ ((a :: Ls) :: [x, flipEnd' a] :: []) _ (List.Perm.swap _ _ _) ?_
    refine LabelSteps.rotate_second (row' := flipEnd' a :: [x]) ?_ ?_
    · have := List.isRotated_append (l := [x]) (l' := [flipEnd' a])
      simpa using this
    exact .contract a Ls [x] _ _ (.refl _)

end ReplayTable

end SymPlGH.Record.Direct
