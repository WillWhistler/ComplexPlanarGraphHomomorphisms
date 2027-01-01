module

public import SymPlGH.Even.Direct.Leaf.LeafDigonEvents
public import SymPlGH.Even.Direct.Bigon.BigonTag1Rot
public import SymPlGH.Even.Direct.Leaf.LeafPetalPrepareState

/-!
# The move of a black leaf petal

Lemmas 14.9, 14.11 and 14.23. The state after a black leaf petal
(`tag2State`) is that of the digon (`tag2StateDigon`) when the hub has degree two, that of a hub of degree at least
three (`tag2StateHub`) otherwise. At a hub of degree at least three the legs of the hub read from the root of `e` start
with the roots of `e` and of the bare corner `ay` (`WrittenData.tag2_hry`). The value is kept up to `q` to the power
`tag2Exp`, the drawing is well formed and every typing of the route with physical labels of list `1` is kept
(`tag2State_value`, `tag2State_routeTyped`), and the record clauses are kept (`tag2State_recordAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- **The black darts at the hub of a black leaf petal in the rotation from `e = face d`** (Lemma 14.9), the hub of
degree at least three: `e`, then `ay = rot (rot e)`, then the darts of the other legs; the COPY node of the hub read
from the root of `e` lists their roots. -/
theorem WrittenData.tag2_rotY (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) : ∃ midY : List ℕ,
      (M.face d :: M.rot (M.rot (M.face d)) :: midY).Nodup ∧
      (∀ i ∈ M.face d :: M.rot (M.rot (M.face d)) :: midY,
        (M.face d :: M.rot (M.rot (M.face d)) :: midY).formPerm i = M.rot (M.rot i)) ∧
      (∀ k, k ∈ M.face d :: M.rot (M.rot (M.face d)) :: midY ↔
        k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face d)) ∧
      rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
        (M.face d :: M.rot (M.rot (M.face d)) :: midY).map root ∧
      tag1OthersY M legs root d = midY.map root := by
  obtain ⟨nd3,inB,vay,-,-,-,-,-,vy,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  obtain ⟨bs,pbs,hl,fol⟩ := W.copy_rot (M.vertex (M.face d)) vy
  have hbs : ∀ i ∈ bs, i ∈ M.blackDarts := fun i hi => (List.mem_filter.mp (pbs.subset hi)).1
  have ndbs : bs.Nodup := pbs.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have eIn : M.face d ∈ bs := pbs.symm.subset (List.mem_filter.mpr ⟨inB _ (by simp),by simp⟩)
  have ayIn : M.rot (M.rot (M.face d)) ∈ bs := pbs.symm.subset (List.mem_filter.mpr ⟨inB _ (by simp),by simp [vay]⟩)
  have ne : M.face d ≠ M.rot (M.rot (M.face d)) := by
    have h := (List.nodup_cons.mp (List.nodup_cons.mp nd3).2).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h
  have two : 2 ≤ bs.length := by
    have sub : [M.face d,M.rot (M.rot (M.face d))].Subperm bs :=
      (List.nodup_cons.mpr ⟨by simpa using ne,List.nodup_singleton _⟩).subperm (by
        intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl <;> assumption)
    simpa using sub.length_le
  obtain ⟨rest,hrest⟩ := rotateAt_second ndbs (fun i => M.rot (M.rot i)) fol eIn two
  have rm : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) = (rotateAt (M.face d) bs).map root := by
    rw [hl]; exact rotateAt_map (fun i hi j hj e => W.root_inj (hbs i hi) (hbs j hj) e) eIn
  refine ⟨rest,?_,?_,fun k => ?_,by rw [rm,hrest],?_⟩
  · rw [← hrest]; exact rotateAt_nodup ndbs
  · rw [← hrest]
    intro i hi
    unfold rotateAt at hi ⊢
    rw [List.formPerm_rotate _ ndbs]
    exact fol i (List.mem_rotate.mp hi)
  · rw [← hrest]
    unfold rotateAt
    rw [List.mem_rotate]
    refine ⟨fun hk => ⟨hbs k hk,?_⟩,fun ⟨kB,kv⟩ => pbs.symm.subset (List.mem_filter.mpr ⟨kB,by simpa using kv⟩)⟩
    simpa using (List.mem_filter.mp (pbs.subset hk)).2
  · unfold tag1OthersY
    rw [rm,hrest]
    simp

/-- **The legs of the hub read from the corner of `e` continue with the root of `ay`** (Lemma 14.9),
the hub of degree at
least three: the hypothesis on the legs of the writer of tag 2. -/
theorem WrittenData.tag2_hry (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d := by
  obtain ⟨midY,-,-,-,rl,oy⟩ := W.tag2_rotY bl hub
  rw [rl,oy]
  simp

/-- The exponent of `q` in the factor of a black leaf petal: that of the digon when the hub has degree two; at a hub
of degree at least three, `0` when every leaf of the interval has the shore of the hub and `-1` otherwise. -/
def tag2Exp (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (d b : ℕ) : ℤ :=
  if M.rot (M.rot (M.face d)) = M.face d then tag2DigonExp M hostIn fringe d b
  else if ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) then 0 else -1

namespace ReplayTable

variable (T)

/-- **The replay state after a black leaf petal** (tag 2, Lemmas 14.9, 14.11 and 14.23): that of the digon when the hub
has degree two, that of a hub of degree at least three otherwise. -/
def tag2State (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) : MacroState :=
  if M.rot (M.rot (M.face d)) = M.face d then T.tag2StateDigon M hostIn root stem fringe d s
  else T.tag2StateHub M hostIn legs root stem fringe d s

/-- **The move of a black leaf petal** (tag 2, Lemmas 14.9 and 14.11): on a written state at a black leaf petal, the
value of the state is `q` to the power `tag2Exp` times the value of the state after the move, whose drawing is well
formed, and every typing of the route with physical labels of list `1` is kept. -/
theorem tag2State_value (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet s.1 = (T.q : K) ^ tag2Exp M hostIn fringe d s.freshBase *
        macroDenote T.alphabet (T.tag2State M hostIn legs root stem fringe d s).1 ∧
      (T.tag2State M hostIn legs root stem fringe d s).1.WellFormed ∧
      ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R s.1 (T.tag2State M hostIn legs root stem fringe d s).1 := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  unfold tag2State tag2Exp
  by_cases rr : M.rot (M.rot (M.face d)) = M.face d
  · rw [ite_eq_left rr,ite_eq_left rr]
    exact T.tag2WriteDigon_value M s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase hb mates
  · rw [ite_eq_right rr,ite_eq_right rr]
    have v := T.tag2WriteHub_value M s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase hb mates
      (W.tag2_hry bl rr) T.q_nonzero
    by_cases hall : ∀ f ∈ tag1Interval M hostIn fringe d s.freshBase, f.shore = M.shore (M.face d)
    · rw [ite_eq_left hall,zpow_zero]
      rw [ite_eq_left hall] at v
      exact v
    · rw [ite_eq_right hall,zpow_neg_one]
      rw [ite_eq_right hall] at v
      exact v

/-- **The replay state after a black leaf petal is route typed** (Lemmas 14.9 and 14.34): from a route-typed
written state, for every typing of the route whose physical labels are of list `1`. -/
theorem tag2State_routeTyped (R : RouteTyping) (P : T.PhysicalOne R) (M : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (h : s.RouteTyped T R) :
    (T.tag2State M hostIn legs root stem fringe d s).RouteTyped T R :=
  routeTyped_of_typedStep T R s _ h W.wf
    ((T.tag2State_value M s hostIn legs physical old root stem fringe W d bl mates).2.2 R P)

end ReplayTable

end SymPlGH.Record.Direct
