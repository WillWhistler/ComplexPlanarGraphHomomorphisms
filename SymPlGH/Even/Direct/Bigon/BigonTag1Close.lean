module

public import SymPlGH.Even.Direct.Bigon.BigonPrepareState
public import SymPlGH.Even.Direct.Bigon.BigonSweepFrame
public import SymPlGH.Even.Direct.Bigon.BigonCloseTyped

/-!
# The closing of the face in the black bigon move

See Lemma 14.9. After the preparation and the sweep, the two corners of the black
face
are adjacent and carry one strip each; clearing both strips and deleting the face multiplies the value by `q`
(`tag1Close_value`), and the closing keeps the route typing. The other legs of the two COPY nodes keep their strand
words
through the sweep by its frame (`sweep_frame`).

* `sweepEnd_sides`: the sweep changes only the wires of the strips of the two endpoints.
* `tag1Close_value`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The sweep changes only the wires of the strips**: the COPY legs and the bare corners of the endpoints are those of
the start. -/
theorem sweepEnd_sides (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (uOut vIn : ℕ),
    (sweepEnd s base n k fs U V uOut vIn).1.r = U.r ∧ (sweepEnd s base n k fs U V uOut vIn).1.others = U.others ∧
    (sweepEnd s base n k fs U V uOut vIn).2.1.r = V.r ∧ (sweepEnd s base n k fs U V uOut vIn).2.1.others = V.others
  | 0, _, _, _, _, _, _ => ⟨rfl,rfl,rfl,rfl⟩
  | _ + 1, _, [], _, _, _, _ => ⟨rfl,rfl,rfl,rfl⟩
  | n + 1, k, f :: rest, U, V, uOut, vIn => by
      simp only [sweepEnd]
      split_ifs
      · exact sweepEnd_sides s base n (k+1) rest _ V _ vIn
      · exact sweepEnd_sides s base n (k+2) _ U _ uOut _

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The closing of the black face after the preparation and the sweep** (Lemma 14.9): on a written state at a black
bigon, the value of the state is `q⁻¹` times the value of the closed drawing, which is well formed, and every typing of
the route with physical labels of list `1` is kept. -/
theorem tag1Close_value (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := tag1SideX M legs root stem fringe d b
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn
    let mS := T.sweep se b m.1.length n 8 fs (T.tag1Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    macroDenote T.alphabet m = (T.q : K)⁻¹ * macroDenote T.alphabet mC ∧ mC.WellFormed ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m mC := by
  intro se U V fs vIn n E mS mC
  have hU : U = tag1SideY M legs root stem d b := rfl
  have hV : V = tag1SideX M legs root stem fringe d b := rfl
  obtain ⟨val₈,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have Ys := T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have Xs := T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  dsimp only at Ys Xs
  obtain ⟨-,-,-,keep₈,-,words₈,-,-,-,othJ,othNd,-,-,-⟩ := Ys
  obtain ⟨-,wf₆,⟨Z₆,n₆⟩,-,-,words₆,-,-,-,othxJ,othxNd,-,-,-⟩ := Xs
  have valS := (T.sweep_spec se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St).1
  obtain ⟨X',Sf,-⟩ := T.sweep_end se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  obtain ⟨er,eo,vr,vo⟩ := sweepEnd_sides se b n 8 fs U V (hostName (M.name (M.face d))) vIn
  have frame := T.sweep_frame se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  -- the other legs of the COPY nodes
  have oIn : ∀ o ∈ U.others ++ V.others, o ∈ (T.tag1Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst :=
    fun o ho => St.portNames T o (by
      rw [hU,hV] at ho
      rw [portList_append,portList_append,portList_append]
      rcases List.mem_append.mp ho with ho | ho <;> simp [sideNodes,sideNodesV,portList,ports_copyNode,ho])
  have oF : ∀ o ∈ U.others ++ V.others, macroWord mS o =
      macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) o := fun o ho =>
    (frame o (oIn o ho) (St.others o ho)).2
  have ndOU : (E.1.r :: E.1.others).Nodup := by
    rw [er,eo]
    refine List.nodup_cons.mpr ⟨fun h => St.others _ (List.mem_append_left _ h) (by simp [sideNames,hU]),othNd⟩
  have ndOV : (E.2.1.r :: E.2.1.others).Nodup := by
    rw [vr,vo]
    refine List.nodup_cons.mpr ⟨fun h => St.others _ (List.mem_append_right _ h) (by simp [sideNames,hV]),
      (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp othxNd).2).2).2⟩
  have wOU : ∀ o ∈ E.1.others, macroWord mS o = [(T.L.strand se,false)] := by
    rw [eo]
    intro o ho
    rw [oF o (List.mem_append_left _ ho)]
    exact words₈ o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)))
  have wOV : ∀ o ∈ E.2.1.others, macroWord mS o = [(T.L.strand (!se),false)] := by
    rw [vo]
    intro o ho
    rw [oF o (List.mem_append_right _ ho)]
    obtain ⟨j,e⟩ := othxJ o ho
    have o6 : o ∈ _ := wf₆.ports _ (n₆.symm.subset (List.mem_append_left _ List.mem_cons_self)) (o,false)
      (by
        rw [hV] at ho
        simp only [copyNode,List.mem_map,Prod.mk.injEq,and_true,exists_eq_right]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (by simpa [tag1SideX] using ho)))
    have k := keep₈ o o6 (fun h => by
      rcases List.mem_append.mp h with h | h
      · have := hb o (W.stemNames ((blackBigon_darts T m hostIn legs physical old root stem fringe W d bb).2.1
          _ (by simp)) o (List.mem_append_left _ h))
        rw [e] at this; have := sweepName_ge b 3 j; omega
      · rcases List.mem_cons.mp h with h | h
        · rw [e] at h; have := (sweepName_injective b h).1; omega
        · have := hb o (W.stemNames ((blackBigon_darts T m hostIn legs physical old root stem fringe W d bb).2.1
            _ (by simp)) o (List.mem_append_left _ h))
          rw [e] at this; have := sweepName_ge b 3 j; omega)
    have se' := (blackBigon_darts T m hostIn legs physical old root stem fringe W d bb).2.2.2.2.2.2.1
    exact k.2.trans ((words₆ o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)))).trans (by
      show [(T.L.strand (M.shore d),false)] = [(T.L.strand (!M.shore (M.face d)),false)]
      rw [se']; simp))
  have cv := T.closeFace_value mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates
    ndOU ndOV wOU wOV
  refine ⟨val₈.trans (valS.trans cv.1),cv.2,fun R P => ?_⟩
  exact (T.tag1Sweep_typed M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry R P).trans T
    (T.closeFace_typed R P mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates
      ndOU ndOV wOU wOV)

end ReplayTable

end SymPlGH.Record.Direct
