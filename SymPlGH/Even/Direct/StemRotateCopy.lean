module

public import SymPlGH.Even.Direct.StemPassFaces

/-!
# Reading a COPY node of a written drawing from another leg

Lemmas 14.7 and 14.23 (the COPY node is symmetric; its legs are read in the cyclic order
of the vertex). The COPY node of a vertex read from another leg in the same cyclic order (`permCopy` to a rotation of
its legs) keeps the value, the plane drawing and every ribbon with its word; the drawing writes the same live map with the
legs of that vertex rotated (`rotateCopy_written`, `rotateCopy_faces`, `rotateCopy_isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The nodes of a written drawing with the COPY node of one vertex first. -/
theorem WrittenData.copy_layout {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {v : ℕ} (hv : v ∈ M.vertexReps) :
    m.2.2.Perm ([copyNode T.L (legs v)] ++ (M.corners T.L hostIn ++
      (M.vertexReps.filter fun x => decide (x ∉ [v])).map (fun x => copyNode T.L (legs x)) ++ physical ++ old)) := by
  refine W.nodes.trans ?_
  have c := copies_perm M T.L legs hv
  have big := ((((List.Perm.refl (M.corners T.L hostIn)).append c).append
    (List.Perm.refl (([] : List (List ℕ)).map (copyNode T.L)))).append (List.Perm.refl physical)).append
      (List.Perm.refl old)
  refine big.trans ?_
  rw [List.perm_iff_count]; intro z
  simp only [List.map_nil, List.append_nil, List.count_append, List.count_cons, List.singleton_append]
  omega

/-- **Reading a COPY node from another leg** (Section 14): value, the written drawing with the legs
of the vertex rotated,
and the ribbons with their words. -/
theorem rotateCopy_written (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {v : ℕ} (hv : v ∈ M.vertexReps)
    (l' : List ℕ) (rot : (legs v).IsRotated l') :
    let m' := T.permCopy m (legs v) l'
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧
      WrittenData T M m' hostIn (Function.update legs v l') physical old root stem fringe ∧
      m'.2.1 = m.2.1 ∧ (∀ e, macroWord m' e = macroWord m e) ∧ m'.1 = m.1 ∧
      (m.toMap.IsPlanar → m'.toMap.IsPlanar) := by
  intro m'
  have hn := WrittenData.copy_layout T W hv
  obtain ⟨val, wf', n'⟩ := T.permCopy_spec m W.wf (legs v) l' rot.perm _ hn
  have names := T.permCopy_names_eq m (legs v) l'
  have words := T.permCopy_word m (legs v) l'
  refine ⟨val, ?_, names, words, T.permCopy_prog m _ _, fun planar => ?_⟩
  · have chainsEq : ∀ x prev links, ChainWords (macroWord m) T.oldLetters T.letterPath x prev links →
        ChainWords (macroWord m') T.oldLetters T.letterPath x prev links := fun x prev links cw =>
      ⟨fun e he => by rw [words]; exact cw.1 e he, fun l hl => by rw [words, words]; exact cw.2 l hl⟩
    refine {
      wf := wf'
      coloured := W.coloured
      shored := W.shored
      nodes := ?_
      phys := W.phys
      ends := W.ends
      copyLegs := fun u hu => ?_
      copy_rot := fun u hu => ?_
      paths := W.paths
      chains := fun k hk => chainsEq _ _ _ (W.chains k hk)
      leaves := fun k hk f hf => by
        obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := W.leaves k hk f hf
        exact ⟨d₁, d₂, chainsEq _ _ _ d₃, by rw [words]; exact d₄, by rw [words]; exact d₅⟩
      hostWord := fun k hk => by rw [words]; exact W.hostWord k hk
      hostOutWord := fun k hk f hf => by rw [words]; exact W.hostOutWord k hk f hf
      stemOld := W.stemOld
      stemYs := W.stemYs
      stemsApart := W.stemsApart
      leafOlds := W.leafOlds }
    · refine n'.trans ?_
      have c := copies_update_perm M T.L legs hv l'
      have big := ((((List.Perm.refl (M.corners T.L hostIn)).append c).append
        (List.Perm.refl (([] : List (List ℕ)).map (copyNode T.L)))).append (List.Perm.refl physical)).append
          (List.Perm.refl old)
      refine List.Perm.trans ?_ big.symm
      rw [List.perm_iff_count]; intro z
      simp only [List.map_nil, List.append_nil, List.count_append, List.count_cons, List.count_nil]
      omega
    · by_cases e : u = v
      · subst e; rw [Function.update_self]; exact rot.perm.symm.trans (W.copyLegs u hu)
      · rw [Function.update_of_ne e]; exact W.copyLegs u hu
    · obtain ⟨bs, p, l, f⟩ := W.copy_rot u hu
      by_cases e : u = v
      · subst e
        obtain ⟨n, hn⟩ := rot
        have ndb : bs.Nodup := p.nodup_iff.mpr (M.blackDarts_nodup.filter _)
        refine ⟨bs.rotate n, (List.rotate_perm bs n).trans p, ?_, fun i hi => ?_⟩
        · rw [Function.update_self, ← hn, l, List.map_rotate]
        · rw [List.formPerm_rotate _ ndb]; exact f i (List.mem_rotate.mp hi)
      · exact ⟨bs, p, by rw [Function.update_of_ne e]; exact l, f⟩
  · refine Macro.isPlanar_rotateNode m W.wf (copyNode T.L (legs v)) (copyNode T.L l') _ hn ?_ planar
    simp only [copyNode]
    exact rot.map _

/-- The faces after reading a COPY node from another leg are those before. -/
theorem rotateCopy_faces {M : LiveMap} {m : Macro} {old : List MacroVertex} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) (l l' : List ℕ) :
    StemFaces T M (T.permCopy m l l') old stem fringe rf := by
  have names := T.permCopy_names_eq m l l'
  have words := T.permCopy_word m l l'
  refine ⟨fun c e he hold => ?_, F.olds, F.leaves, F.stems⟩
  have he' : e ∈ m.ribbonNames := by
    show e ∈ m.2.1.map Prod.fst
    rw [← names]; exact he
  refine F.darts c e he' ?_
  obtain ⟨a, ha, ho⟩ := hold
  exact ⟨a, by rw [← words]; exact ha, ho⟩

end ReplayTable

end SymPlGH.Record.Direct
