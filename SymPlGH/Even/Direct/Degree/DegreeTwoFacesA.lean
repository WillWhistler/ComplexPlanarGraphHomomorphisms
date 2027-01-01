module

public import SymPlGH.Even.Direct.Degree.DegreeTwoCutFaces
public import SymPlGH.Even.Direct.Degree.DegreeTwoShapeA
public import SymPlGH.Even.Direct.StemPassFaces
public import SymPlGH.Even.Direct.Bigon.BigonTag1FaceWires
public import SymPlGH.Even.Direct.Bigon.BigonPortFaces
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextALayout
public import SymPlGH.Even.Direct.Degree.DegreeTwoWordsA

/-!
# The face assignment after the degree-two move of case A

See Section 14. In case A the corner of `x` passes the
fringe leaves of `dx` and `dz`, and the stems of `dx` and `dx'` are cleared through the COPY nodes of `x` and `x'`.
Before the cut the ribbons are read on the faces of the live map (`tag0FaceA`): the outer bundle of the pass on the face
after `dx` (the white face through `pair dz`, `rot dz` and `rot dx`), its inner bundle and the renamed old ribbons of
the passed leaves on the face before `dx`, the wires of the two clearings on the faces between consecutive darts of `x`
and of `x'`, every other ribbon on its face before the move (`tag0FaceA_values`, `tag0FaceA_agreeX`). The four face
clauses hold there: the ribbons of old letters lie on white faces (`tag0FaceA_white`); the old nodes, renamed by the
contraction of `z`, and the junctions of the pass and of the two clearings have their ports on one face
(`tag0FaceA_olds`); the fringe leaves after a corner lie on the face of its mate, the shifted leaves on the face before
`dx` (`tag0FaceA_leaves`); the moved strips and the old strips of a stem read their outer ribbons on the face after the
dart and write their inner ribbons on the face before it (`tag0FaceA_stems`). Read at the first surviving dart of each
face, this is the face assignment after the cut (`tag0A_faces`), and the state after the move writes the live map after
the cut (`Shape.tag0StateA_next_of` from the physical data and face assignment of the state, `Shape.tag0StateA_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The face assignment of case A before the cut** (Section 14): the bundles and the renamed
old ribbons of the pass of the corner of `x` as for a corner pass at `dx`, then the wires of the clearings of `x` and
of `x'` as for clearings at `dx` and at `dx'`, the darts `dsx` and `dsx'` of the other legs read in the rotation; every
other ribbon on its face before the move. -/
def tag0FaceA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (rf : ℕ → ℕ) (dsx dsx' : List ℕ) : ℕ → ℕ :=
  clearedFace M (clearedFace M (passedFace M rf (M.pair (M.rot (M.degreeTwoBlack d))) (sweepName b 0 1)
      (sweepName b 0 2) (tag0Rename M hostIn stem fringe d b) (tag0PathA M hostIn stem fringe d))
    root (M.pair (M.rot (M.degreeTwoBlack d))) (sweepName b 2 0) (chainXA M legs root d b) dsx)
    root (M.face (M.degreeTwoBlack d)) (sweepName b 3 0) (chainX'A M legs root d b) dsx'

section Values

variable {M : LiveMap} (col : M.Coloured) (hostIn : ℕ → ℕ) {legs : ℕ → List ℕ} {root : ℕ → ℕ}
  (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) {d b : ℕ} (rf : ℕ → ℕ) {dsx dsx' : List ℕ}

include col in
/-- The faces of the wires of the clearing of `x` are those of the clearing at `dx`. -/
theorem tag0FaceA_agreeX
    (cX' : ChainAt M root (M.face (M.degreeTwoBlack d)) (sweepName b 3 0) (chainX'A M legs root d b) dsx') :
    ∀ x ∈ sweepName b 2 0 :: (chainXA M legs root d b).map (·.2.2),
      tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' x =
        clearedFace M (passedFace M rf (M.pair (M.rot (M.degreeTwoBlack d))) (sweepName b 0 1) (sweepName b 0 2)
          (tag0Rename M hostIn stem fringe d b) (tag0PathA M hostIn stem fringe d)) root
          (M.pair (M.rot (M.degreeTwoBlack d))) (sweepName b 2 0) (chainXA M legs root d b) dsx x := by
  intro x hx
  obtain ⟨j,rfl,-⟩ := clearChain_wires b 2 _ x hx
  exact cX'.off col _ _ (not_mem_stepWires (clearChain_wires b 3 _) (Or.inr ⟨2,j,rfl,Or.inl (by decide)⟩))

include col in
/-- **The faces of case A before the cut** (Section 14): every name below the base keeps its face; the outer
bundle of the pass lies on the face after `dx`, its inner bundle and the renamed old ribbons of the passed leaves on
the face before `dx`. -/
theorem tag0FaceA_values
    (cX : ChainAt M root (M.pair (M.rot (M.degreeTwoBlack d))) (sweepName b 2 0) (chainXA M legs root d b) dsx)
    (cX' : ChainAt M root (M.face (M.degreeTwoBlack d)) (sweepName b 3 0) (chainX'A M legs root d b) dsx') :
    (∀ e < b, tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' e = rf e) ∧
      tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' (sweepName b 0 2) =
        M.pair (M.pair (M.rot (M.degreeTwoBlack d))) ∧
      tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' (sweepName b 0 1) =
        M.rotBefore (M.pair (M.rot (M.degreeTwoBlack d))) ∧
      ∀ x ∈ (tag0PathA M hostIn stem fringe d).flatMap leafOld,
        tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' (tag0Rename M hostIn stem fringe d b x) =
          M.rotBefore (M.pair (M.rot (M.degreeTwoBlack d))) := by
  set dx := M.pair (M.rot (M.degreeTwoBlack d)) with hdx
  set rfP := passedFace M rf dx (sweepName b 0 1) (sweepName b 0 2) (tag0Rename M hostIn stem fringe d b)
    (tag0PathA M hostIn stem fringe d) with hrfP
  have offX : ∀ x, (x < b ∨ ∃ K' j, x = sweepName b K' j ∧ (K' ≠ 2 ∨ j % 2 = 1)) →
      clearedFace M rfP root dx (sweepName b 2 0) (chainXA M legs root d b) dsx x = rfP x := fun x hx =>
    cX.off col rfP x (not_mem_stepWires (clearChain_wires b 2 _) hx)
  have offX' : ∀ x, (x < b ∨ ∃ K' j, x = sweepName b K' j ∧ (K' ≠ 3 ∨ j % 2 = 1)) →
      tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' x =
        clearedFace M rfP root dx (sweepName b 2 0) (chainXA M legs root d b) dsx x := fun x hx =>
    cX'.off col _ x (not_mem_stepWires (clearChain_wires b 3 _) hx)
  have off : ∀ x, (x < b ∨ ∃ j, x = sweepName b 0 j) → tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' x =
      rfP x := by
    rintro x (h | ⟨j,rfl⟩)
    · rw [offX' x (Or.inl h),offX x (Or.inl h)]
    · rw [offX' _ (Or.inr ⟨0,j,rfl,Or.inl (by decide)⟩),offX _ (Or.inr ⟨0,j,rfl,Or.inl (by decide)⟩)]
  have ne : ∀ {j j' : ℕ}, j ≠ j' → sweepName b 0 j ≠ sweepName b 0 j' := fun h e => h (sweepName_injective b e).2
  have σS : ∀ x, ∃ j, tag0Rename M hostIn stem fringe d b x = sweepName b 0 (3 + j) := fun x => ⟨_,rfl⟩
  refine ⟨fun e he => ?_,?_,?_,fun x hx => ?_⟩
  · rw [off e (Or.inl he)]
    have n₁ : e ≠ sweepName b 0 2 := fun h => by have := sweepName_ge b 0 2; omega
    have n₂ : ¬(e = sweepName b 0 1 ∨ e ∈ ((tag0PathA M hostIn stem fringe d).flatMap leafOld).map
        (tag0Rename M hostIn stem fringe d b)) := by
      rintro (h | h)
      · have := sweepName_ge b 0 1; omega
      · obtain ⟨y,-,hy⟩ := List.mem_map.mp h
        obtain ⟨j,hj⟩ := σS y
        have := sweepName_ge b 0 (3 + j)
        rw [← hy,hj] at he
        omega
    simp only [hrfP,passedFace,n₁,n₂,↓reduceIte]
  · rw [off _ (Or.inr ⟨2,rfl⟩)]
    simp [hrfP,passedFace]
  · rw [off _ (Or.inr ⟨1,rfl⟩)]
    simp [hrfP,passedFace,ne (show (1 : ℕ) ≠ 2 by decide)]
  · obtain ⟨j,hj⟩ := σS x
    rw [off _ (Or.inr ⟨_,hj⟩)]
    have n₁ : tag0Rename M hostIn stem fringe d b x ≠ sweepName b 0 2 := by rw [hj]; exact ne (by omega)
    simp only [hrfP,passedFace,n₁,↓reduceIte]
    rw [ite_eq_left (Or.inr (List.mem_map_of_mem hx))]

end Values

section Clauses

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- **The ribbons of old letters lie on white faces before the cut** (Section 14): an old ribbon keeps its face, a
renamed old ribbon or the inner bundle of the pass lies on the face before `dx`, the outer bundle on the face after
`dx`, a wire of a clearing on the face before a black dart. -/
theorem tag0FaceA_white (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (z : M.DegreeTwoAt d) (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1) {b : ℕ}
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {dsx dsx' : List ℕ}
    (cX : ChainAt M root (M.pair (M.rot (M.degreeTwoBlack d))) (sweepName b 2 0) (chainXA M legs root d b) dsx)
    (cX' : ChainAt M root (M.face (M.degreeTwoBlack d)) (sweepName b 3 0) (chainX'A M legs root d b) dsx') :
    ∀ e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).ribbonNames,
      (∃ a ∈ macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) e, a.1 ∈ T.oldLetters) →
      tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' e < M.count ∧
        M.black (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' e) = false := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-⟩ := D
  obtain ⟨vals,vB',vB,vσ⟩ := tag0FaceA_values col hostIn stem fringe rf cX cX'
  obtain ⟨xB,-,xS,-⟩ := cX.faces col _ (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx')
    (tag0FaceA_agreeX col hostIn stem fringe rf cX')
  obtain ⟨yB,-,yS,-⟩ := cX'.faces col _ (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx') fun _ _ => rfl
  have words := T.tag0WriteASwept_words M m hostIn legs physical old root stem fringe W d z
    (W.rotateAt_tail_ne_nil dxB h₁) (W.rotateAt_tail_ne_nil dx'B h₂) b hb
  set G := tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' with hG
  have whiteRB : ∀ k ∈ M.blackDarts, M.rotBefore k < M.count ∧ M.black (M.rotBefore k) = false :=
    fun k hk => col.rotBefore_white hk
  -- the wires of a clearing chain
  have chainW : ∀ {c B : ℕ} {ts : List (ℕ × ℕ × ℕ)} {ds : List ℕ}, ChainAt M root c B ts ds →
      G B = M.rotBefore c → (∀ x ∈ ts.map (·.2.2), ∃ k ∈ ds, G x = M.rotBefore k) →
      ∀ e, (e = B ∨ e = chainOut B ts ∨ e ∈ chainMiddles ts) → G e < M.count ∧ M.black (G e) = false := by
    intro c B ts ds h hB hS e he
    have outs : ∀ x ∈ ts.map (·.2.2), G x < M.count ∧ M.black (G x) = false := fun x hx => by
      obtain ⟨k,hk,e'⟩ := hS x hx
      rw [e']; exact whiteRB k (h.dsB k hk)
    rcases he with rfl | rfl | he
    · rw [hB]; exact whiteRB c h.hc
    · rcases chainOut_mem_out B ts with e' | ⟨t,ht,e'⟩
      · rw [e',hB]; exact whiteRB c h.hc
      · rw [e']; exact outs _ (List.mem_map_of_mem ht)
    · have tsne : ts ≠ [] := by rintro rfl; simp [chainMiddles] at he
      exact outs e (by rw [← chainMiddles_last' ts B tsne]; exact List.mem_append_left _ he)
  intro e he ⟨a,ha,hold⟩
  have he' : e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst := by
    simpa [Macro.ribbonNames] using he
  rcases words.1 e he' with ⟨em,ew⟩ | hF
  · rw [vals e (hb e em)]
    have := F.darts (by have := ((M.mem_blackDarts _).mp dzB).1; omega) e (by simpa [Macro.ribbonNames] using em)
      ⟨a,by rw [← ew]; exact ha,hold⟩
    exact ⟨List.mem_range.mp this.1,this.2⟩
  · rcases hF with ⟨-,⟨e',he₀,rfl,-⟩ | ⟨rfl | rfl,-⟩ | ⟨-,hx,-⟩ | ⟨-,hx,-⟩⟩ | ⟨hw,-⟩
    · rw [vσ e' he₀]; exact whiteRB _ dxB
    · rw [vB]; exact whiteRB _ dxB
    · rw [vB']; exact col.pair_white dxB
    · exact chainW cX xB xS e hx
    · exact chainW cX' yB yS e hx
    · rw [hw,List.mem_singleton] at ha
      rw [ha] at hold
      exact absurd hold (T.strand_notOld _)

/-- **The old nodes after the move of case A have their ports on one face before the cut** (Section 14): an old node
renamed by the contraction of `z` keeps its face, the `Y` ribbons of the stem of `dz` lying on the white face of
`rot dx`; the junctions of the pass have their ports on the faces after and before `dx`, those of the clearing of
`x` (of `x'`) on the faces after and before `dx` (`dx'`). -/
theorem tag0FaceA_olds (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (z : M.DegreeTwoAt d) (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1) {b : ℕ}
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {dsx dsx' : List ℕ}
    (cX : ChainAt M root (M.pair (M.rot (M.degreeTwoBlack d))) (sweepName b 2 0) (chainXA M legs root d b) dsx)
    (cX' : ChainAt M root (M.face (M.degreeTwoBlack d)) (sweepName b 3 0) (chainX'A M legs root d b) dsx')
    (dsxne : dsx ≠ []) (dsx'ne : dsx' ≠ [])
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    PortsOnFaces M (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx')
      (T.oldA M hostIn legs root stem fringe old d b m) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-,-,-,-,-,-,rr,-,-⟩ := D
  obtain ⟨vals,vB',vB,vσ⟩ := tag0FaceA_values col hostIn stem fringe rf cX cX'
  obtain ⟨xB,-,-,xO⟩ := cX.faces col _ (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx')
    (tag0FaceA_agreeX col hostIn stem fringe rf cX')
  obtain ⟨yB,-,-,yO⟩ := cX'.faces col _ (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx') fun _ _ => rfl
  rw [T.oldA_eq M m hostIn legs physical old root stem fringe W d z h₁ h₂ T.matesOn_old b hb]
  set G := tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' with hG
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set ρz := mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) with hρz
  obtain ⟨dzlt,-⟩ := (M.mem_blackDarts dz).mp dzB
  obtain ⟨dxlt,-⟩ := (M.mem_blackDarts dx).mp dxB
  have rzlt := col.rotLt dz dzlt
  have pzlt := col.pairLt dz dzlt
  have pxlt := col.pairLt dx dxlt
  have rdxlt := col.rotLt dx dxlt
  have rbx := (col.rotBefore_white dxB).1
  have px'lt := (col.pair_white dx'B).1
  have rbx' := (col.rotBefore_white dx'B).1
  -- a node whose ports lie on the face of one dart
  have node : ∀ (v : MacroVertex) (A : ℕ), A < M.count → (∀ p ∈ v.2, M.SameFace A (G p.1)) →
      PortsOnFaces M G [v] := fun v A Alt h => portsOnFaces_node fun p hp => ⟨h p hp,(h p hp).symm col Alt⟩
  have refl : ∀ A, M.SameFace A A := fun A => M.sameFace_refl A
  -- old ribbons keep their faces
  have oldF : ∀ e ∈ m.2.1.map Prod.fst, G e = rf e := fun e he => vals e (hb e he)
  have yMem : ∀ j ∈ M.blackDarts, ∀ l ∈ stem j, l.1 ∈ m.2.1.map Prod.fst ∧ l.2.1 ∈ m.2.1.map Prod.fst :=
    fun j hj l hl => ⟨(W.stem_in hj).1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)),
      (W.stem_in hj).1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))⟩
  have outerF : ∀ j ∈ M.blackDarts, ∀ l ∈ stem j, M.SameFace (M.pair j) (G (linkOuter l)) := by
    intro j hj l hl
    have e : G (linkOuter l) = rf (linkOuter l) := by
      rcases linkOuter_mem l with h | h <;> rw [h]
      · exact oldF _ (yMem j hj l hl).1
      · exact oldF _ (yMem j hj l hl).2
    rw [e]; exact (F.anchor col hj hl).1
  have innerF : ∀ j ∈ M.blackDarts, ∀ l ∈ stem j, M.SameFace (M.rotBefore j) (G (linkInner l)) := by
    intro j hj l hl
    have e : G (linkInner l) = rf (linkInner l) := by
      rcases linkInner_mem l with h | h <;> rw [h]
      · exact oldF _ (yMem j hj l hl).1
      · exact oldF _ (yMem j hj l hl).2
    rw [e]; exact (F.anchor col hj hl).2
  have leafF : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ x ∈ leafOld f, M.SameFace (M.pair j) (G x) := by
    intro j hj f hf x hx
    rw [oldF _ ((W.stem_in hj).2 f hf x (leafOld_mem_ribbons f x hx))]
    obtain ⟨a₁,a₂⟩ := F.leaves j hj f hf
    simp only [leafOld,List.mem_cons,List.mem_flatMap] at hx
    rcases hx with rfl | ⟨l,hl,hx⟩
    · exact a₁
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact (a₂ l hl).1
      · exact (a₂ l hl).2
  -- the white face through `pair dz`, `rot dz = pair dx` and `rot dx`
  have s₀ : M.SameFace (M.pair dz) (M.rot dz) := ⟨1,by
    show M.rot (M.pair (M.pair dz)) = _
    rw [col.pairPair _ dzlt]⟩
  have s₁ : M.SameFace (M.pair dz) (M.rot dx) := s₀.trans ⟨1,rfl⟩
  have s₂ : M.SameFace (M.rot dz) (M.rot dx) := ⟨1,rfl⟩
  have pdx : M.pair dx = M.rot dz := col.pairPair _ rzlt
  have pxz : M.SameFace (M.pair dx) (M.pair dz) := by rw [pdx]; exact s₀.symm col pzlt
  have rbz : M.rotBefore dz = M.rot dz := col.rotBefore_eq dz (M.rot dz) rzlt rr
  have onW : ∀ y, (M.SameFace (M.pair dz) y ∨ M.SameFace (M.rot dz) y) → M.SameFace (M.rot dx) y := by
    rintro y (h | h)
    · exact (s₁.symm col pzlt).trans h
    · exact (s₂.symm col rzlt).trans h
  -- a renamed ribbon of old letters is a `Y` ribbon of the stem of `dz`, on the white face of `rot dx`
  have renamed : ∀ e ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) →
      ρz e ∈ m.2.1.map Prod.fst ∧ (ρz e = e ∨ (M.SameFace (M.rot dx) (rf e) ∧ M.SameFace (M.rot dx) (rf (ρz e)))) := by
    intro e em he
    rw [hρz]
    rcases mergeRename_mem (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) e with h₀ | ⟨p,hp,hp2,h₀⟩
    · rw [h₀]; exact ⟨em,Or.inl rfl⟩
    · rw [h₀]
      simp only [stemPairs,List.mem_cons,List.mem_map] at hp
      rcases hp with rfl | ⟨l,hl,rfl⟩
      · exfalso
        dsimp only at hp2
        subst hp2
        have := he (T.L.host,false) (by rw [W.hostWord dz dzB]; exact List.mem_singleton_self _)
        exact T.physicalLetters.2.2 this
      · dsimp only at hp2 ⊢
        subst hp2
        refine ⟨(yMem dz dzB l hl).1,Or.inr ?_⟩
        have a := F.anchor col dzB hl
        rw [rbz] at a
        cases h : l.2.2.2
        · simp only [h,Bool.false_eq_true,↓reduceIte] at a
          exact ⟨onW _ (Or.inr a.2),onW _ (Or.inl a.1)⟩
        · simp only [h,↓reduceIte] at a
          exact ⟨onW _ (Or.inl a.1),onW _ (Or.inr a.2)⟩
  -- the old nodes renamed by the contraction of `z`
  have oldsRen : PortsOnFaces M G (old.map (renameNode ρz)) := by
    intro v hv p hp p' hp'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    simp only [renameNode,List.mem_map] at hp hp'
    obtain ⟨q,hq,rfl⟩ := hp
    obtain ⟨q',hq',rfl⟩ := hp'
    have uIn : u ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hu)
    obtain ⟨r₁,c₁⟩ := renamed q.1 (W.wf.ports u uIn q hq) (oldPorts u hu q hq)
    obtain ⟨r₂,c₂⟩ := renamed q'.1 (W.wf.ports u uIn q' hq') (oldPorts u hu q' hq')
    show M.SameFace (G (ρz q.1)) (G (ρz q'.1))
    rw [oldF _ r₁,oldF _ r₂]
    have f₂ := F.olds u hu q hq q' hq'
    rcases c₁ with e₁ | ⟨a₁,b₁⟩ <;> rcases c₂ with e₂ | ⟨a₂,b₂⟩
    · rw [e₁,e₂]; exact f₂
    · rw [e₁]; exact f₂.trans ((a₂.symm col rdxlt).trans b₂)
    · rw [e₂]; exact ((b₁.symm col rdxlt).trans a₁).trans f₂
    · exact (b₁.symm col rdxlt).trans b₂
  -- the junctions of the pass
  have junP : PortsOnFaces M G (T.junPA M hostIn legs root stem fringe d b m) := by
    unfold junPA
    split_ifs with hfs
    · exact portsOnFaces_nil
    · refine (node _ (M.pair dx) pxlt fun p hp => ?_).append (node _ (M.rotBefore dx) rbx fun p hp => ?_)
      · rcases bundleNode_ports _ _ _ _ p hp with e | e
        · rw [e,vB']; exact refl _
        · have xo := (pathCrossings_perm _).subset e
          rw [tag0PathA_leafOld T M m hostIn legs physical old root stem fringe W d z] at xo
          obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp xo
          rcases List.mem_append.mp hf with hf | hf
          · exact leafF dx dxB f hf _ hx
          · exact pxz.trans (leafF dz dzB f hf _ hx)
      · rcases unbundleNode_ports _ _ _ _ _ p hp with e | ⟨x,hx,e⟩
        · rw [e,vB]; exact refl _
        · rw [e,vσ x ((pathCrossings_perm _).subset hx)]; exact refl _
  -- the junctions of the clearing of `x`
  have junX : PortsOnFaces M G (T.junXA M hostIn legs root stem fringe d b m) := by
    unfold junXA
    split_ifs with hL
    · exact portsOnFaces_nil
    · have outer : ∀ l ∈ stemXA M hostIn stem fringe d b, M.SameFace (M.pair dx) (G (linkOuter l)) := by
        intro l hl
        unfold stemXA passLinks at hl
        split_ifs at hl with hfs
        · exact outerF dx dxB l hl
        · rcases List.mem_append.mp hl with hl | hl
          · exact outerF dx dxB l hl
          · rw [List.mem_singleton.mp hl]
            show M.SameFace (M.pair dx) (G (sweepName b 0 2))
            rw [vB']; exact refl _
      have inner : ∀ l ∈ stemXA M hostIn stem fringe d b, M.SameFace (M.rotBefore dx) (G (linkInner l)) := by
        intro l hl
        unfold stemXA passLinks at hl
        split_ifs at hl with hfs
        · exact innerF dx dxB l hl
        · rcases List.mem_append.mp hl with hl | hl
          · exact innerF dx dxB l hl
          · rw [List.mem_singleton.mp hl]
            show M.SameFace (M.rotBefore dx) (G (sweepName b 0 1))
            rw [vB]; exact refl _
      refine (node _ (M.pair dx) pxlt fun p hp => ?_).append (node _ (M.rotBefore dx) rbx fun p hp => ?_)
      · rcases bundleNode_ports _ _ _ _ p hp with e | e
        · rw [e]; exact xO dsxne
        · rw [chainCross_fst] at e
          obtain ⟨l,hl,e'⟩ := List.mem_map.mp e
          rw [← e']; exact outer l hl
      · rcases unbundleNode_ports _ _ _ _ _ p hp with e | ⟨x,hx,e⟩
        · rw [e,xB]; exact refl _
        · rw [chainCross_fst] at hx
          obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hx
          obtain ⟨l,hl,e'⟩ := chainPartner_mem _ hl₀
          rw [e,e']; exact inner l hl
  -- the junctions of the clearing of `x'`
  have junX' : PortsOnFaces M G (T.junX'A M hostIn legs root stem fringe d b m) := by
    unfold junX'A
    split_ifs with hL
    · exact portsOnFaces_nil
    · refine (node _ (M.pair dx') px'lt fun p hp => ?_).append (node _ (M.rotBefore dx') rbx' fun p hp => ?_)
      · rcases bundleNode_ports _ _ _ _ p hp with e | e
        · rw [e]; exact yO dsx'ne
        · rw [chainCross_fst] at e
          obtain ⟨l,hl,e'⟩ := List.mem_map.mp e
          rw [← e']; exact outerF dx' dx'B l hl
      · rcases unbundleNode_ports _ _ _ _ _ p hp with e | ⟨x,hx,e⟩
        · rw [e,yB]; exact refl _
        · rw [chainCross_fst] at hx
          obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hx
          obtain ⟨l,hl,e'⟩ := chainPartner_mem _ hl₀
          rw [e,e']; exact innerF dx' dx'B l hl
  exact oldsRen.append ((junP.append junX).append junX')

/-- **The fringe leaves after the move of case A lie on the faces of the mates of their darts before the cut**
(Section 14): a kept leaf keeps its old ribbons; a shifted leaf, on the dart before `dx` in the black face,
reads the renamed old ribbons of the passed leaves, which lie on the face before `dx`, the face of the mate of that
dart. -/
theorem tag0FaceA_leaves (W : WrittenData T M m hostIn legs physical old root stem fringe) {d b : ℕ}
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {dsx dsx' : List ℕ}
    (cX : ChainAt M root (M.pair (M.rot (M.degreeTwoBlack d))) (sweepName b 2 0) (chainXA M legs root d b) dsx)
    (cX' : ChainAt M root (M.face (M.degreeTwoBlack d)) (sweepName b 3 0) (chainX'A M legs root d b) dsx') {k : ℕ}
    (oB : srcA M d k ∈ M.blackDarts) :
    ∀ f ∈ fringeA M hostIn stem fringe d b k,
      M.SameFace (M.pair (srcA M d k)) (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' f.input) ∧
      ∀ link ∈ f.links,
        M.SameFace (M.pair (srcA M d k)) (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' link.1) ∧
          M.SameFace (M.pair (srcA M d k)) (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' link.2.1) := by
  have col := W.coloured
  obtain ⟨vals,-,-,vσ⟩ := tag0FaceA_values col hostIn stem fringe rf cX cX'
  intro f hf
  unfold fringeA at hf
  set G := tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' with hG
  set o := srcA M d k with ho
  rcases List.mem_append.mp hf with hf | hf
  · have inR : ∀ x ∈ leafRibbons f, G x = rf x := fun x hx => vals x (hb x ((W.stem_in oB).2 f hf x hx))
    obtain ⟨a₁,a₂⟩ := F.leaves o oB f hf
    have i₁ : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    have l₁ : ∀ l ∈ f.links, l.1 ∈ leafRibbons f ∧ l.2.1 ∈ leafRibbons f := fun l hl => by
      simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap]
      exact ⟨Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩)),Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩))⟩
    refine ⟨by rw [inR _ i₁]; exact a₁,fun l hl => ?_⟩
    rw [inR _ (l₁ l hl).1,inR _ (l₁ l hl).2]
    exact a₂ l hl
  · split_ifs at hf with fo
    · unfold shiftedA at hf
      split_ifs at hf with hfs
      · exact absurd hf List.not_mem_nil
      · obtain ⟨f₀,hf₀,x,y,rfl,-⟩ := mem_shiftPath _ _ _ f hf
        obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hf₀
        have po : M.rotBefore (M.pair (M.rot (M.degreeTwoBlack d))) = M.pair o :=
          col.rotBefore_eq _ _ (col.pairLt o ((M.mem_blackDarts o).mp oB).1) fo
        have inσ : ∀ e ∈ leafOld g₀, G (tag0Rename M hostIn stem fringe d b e) = M.pair o := fun e he => by
          rw [vσ e (List.mem_flatMap.mpr ⟨g₀,hg₀,he⟩),po]
        refine ⟨by simp only [renameLeaf]; rw [inσ _ List.mem_cons_self]; exact M.sameFace_refl _,fun l hl => ?_⟩
        simp only [renameLeaf,List.mem_map] at hl
        obtain ⟨l₀,hl₀,rfl⟩ := hl
        have y₁ : l₀.1 ∈ leafOld g₀ := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l₀,hl₀,by simp⟩)
        have y₂ : l₀.2.1 ∈ leafOld g₀ := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l₀,hl₀,by simp⟩)
        simp only
        rw [inσ _ y₁,inσ _ y₂]
        exact ⟨M.sameFace_refl _,M.sameFace_refl _⟩
    · exact absurd hf List.not_mem_nil

/-- **The strips on the stems after the move of case A before the cut** (Section 14): the strip
moved onto a dart of `x` (of `x'`) by the clearing reads its outer ribbon on the face after the dart and writes its
inner ribbon on the face before it, and the old strips keep their faces. -/
theorem tag0FaceA_stems (W : WrittenData T M m hostIn legs physical old root stem fringe) {d b : ℕ}
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {dsx dsx' : List ℕ}
    (cX : ChainAt M root (M.pair (M.rot (M.degreeTwoBlack d))) (sweepName b 2 0) (chainXA M legs root d b) dsx)
    (cX' : ChainAt M root (M.face (M.degreeTwoBlack d)) (sweepName b 3 0) (chainX'A M legs root d b) dsx')
    (memX : ∀ k, k ∈ dsx ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧
      k ≠ M.pair (M.rot (M.degreeTwoBlack d)))
    (mem_x' : ∀ k, k ∈ dsx' ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.degreeTwoBlack d)) ∧
      k ≠ M.face (M.degreeTwoBlack d))
    {k : ℕ} (oB : srcA M d k ∈ M.blackDarts) (ox : srcA M d k ≠ M.pair (M.rot (M.degreeTwoBlack d)))
    (ox' : srcA M d k ≠ M.face (M.degreeTwoBlack d)) :
    ∀ link ∈ stemA M hostIn legs root stem fringe d b k,
      M.SameFace (M.pair (srcA M d k))
        (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' (if link.2.2.2 then link.2.1 else link.1)) ∧
      M.SameFace (M.rotBefore (srcA M d k))
        (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' (if link.2.2.2 then link.1 else link.2.1)) := by
  have col := W.coloured
  obtain ⟨vals,-⟩ := tag0FaceA_values col hostIn stem fringe rf cX cX'
  obtain ⟨-,xK,-,-⟩ := cX.faces col _ (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx')
    (tag0FaceA_agreeX col hostIn stem fringe rf cX')
  obtain ⟨-,yK,-,-⟩ := cX'.faces col _ (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx') fun _ _ => rfl
  -- the old strips keep their faces
  have viaOld : ∀ o ∈ M.blackDarts, ∀ l ∈ stem o,
      M.SameFace (M.pair o)
        (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' (if l.2.2.2 then l.2.1 else l.1)) ∧
      M.SameFace (M.rotBefore o)
        (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' (if l.2.2.2 then l.1 else l.2.1)) := by
    intro o oB' l hl
    have y₁ := (W.stem_in oB').1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,(by simp : l.1 ∈ [l.1,l.2.1])⟩))
    have y₂ := (W.stem_in oB').1 _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,(by simp : l.2.1 ∈ [l.1,l.2.1])⟩))
    have a := F.anchor col oB' hl
    cases h : l.2.2.2
    · simp only [h,Bool.false_eq_true,↓reduceIte] at a ⊢
      rw [vals _ (hb _ y₁),vals _ (hb _ y₂)]; exact a
    · simp only [h,↓reduceIte] at a ⊢
      rw [vals _ (hb _ y₁),vals _ (hb _ y₂)]; exact a
  -- a moved strip reads the wire written on the next dart and writes its own wire before the dart
  have moved : ∀ (o a out : ℕ),
      M.SameFace (M.pair o) (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' a) →
      tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' out = M.rotBefore o → ∀ l : StripLink,
      l = (a,out,root o,false) →
      M.SameFace (M.pair o)
        (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' (if l.2.2.2 then l.2.1 else l.1)) ∧
      M.SameFace (M.rotBefore o)
        (tag0FaceA M hostIn legs root stem fringe d b rf dsx dsx' (if l.2.2.2 then l.1 else l.2.1)) := by
    intro o a out fa fo l hl
    subst hl
    simp only [Bool.false_eq_true,↓reduceIte]
    exact ⟨fa,by rw [fo]; exact M.sameFace_refl _⟩
  intro link hl
  by_cases hX : M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧
      stemXA M hostIn stem fringe d b ≠ []
  · rw [stemA_x M hostIn legs root stem fringe d b k ox' hX] at hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨a,ha,fa,fo⟩ := xK (srcA M d k) ((memX _).mpr ⟨oB,hX.1,ox⟩)
      rw [ha,Option.toList_some,List.mem_singleton] at hl
      exact moved _ a _ fa fo link hl
    · exact viaOld _ oB link hl
  · by_cases hX' : M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧
        stem (M.face (M.degreeTwoBlack d)) ≠ []
    · rw [stemA_x' M hostIn legs root stem fringe d b k ox' hX hX'] at hl
      rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨a,ha,fa,fo⟩ := yK (srcA M d k) ((mem_x' _).mpr ⟨oB,hX'.1,ox'⟩)
        rw [ha,Option.toList_some,List.mem_singleton] at hl
        exact moved _ a _ fa fo link hl
      · exact viaOld _ oB link hl
    · rw [stemA_else M hostIn legs root stem fringe d b k ox' hX hX'] at hl
      exact viaOld _ oB link hl

end Clauses

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The face assignment after the move of case A** (Section 14): from the face
assignment of the state before the move, the assignment of case A (`tag0FaceA`) read at the first surviving dart of
each face is a face assignment of the drawing written by the move, with the old nodes, fringe leaves and stems after
the move. -/
theorem tag0A_faces (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord s.1 p.1, a.1 ∈ T.oldLetters)
    (facesOld : ∃ ribbonFace : ℕ → ℕ,
      (M.count ≠ 0 → ∀ e ∈ s.1.ribbonNames, (∃ a ∈ macroWord s.1 e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M.darts ∧ M.black (ribbonFace e) = false) ∧
      (∀ v ∈ old, ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, M.SameFace (M.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M.SameFace (M.pair i) (ribbonFace link.1) ∧ M.SameFace (M.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
        M.SameFace (M.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1)))) :
    ∃ ribbonFace : ℕ → ℕ,
      (M'.count ≠ 0 → ∀ e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1).ribbonNames,
        (∃ a ∈ macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1) e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M'.darts ∧ M'.black (ribbonFace e) = false) ∧
      (∀ v ∈ T.oldA M hostIn legs root stem fringe old d s.freshBase s.1, ∀ p ∈ v.2, ∀ p' ∈ v.2,
        M'.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ f ∈ fringeA M hostIn stem fringe d s.freshBase i,
        M'.SameFace (M'.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M'.SameFace (M'.pair i) (ribbonFace link.1) ∧ M'.SameFace (M'.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ link ∈ stemA M hostIn legs root stem fringe d s.freshBase i,
        ∃ w ∈ M'.darts, M'.rot w = i ∧
        M'.SameFace (M'.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M'.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1))) := by
  obtain ⟨rf,f₁,f₂,f₃,f₄⟩ := facesOld
  have F : StemFaces T M s.1 old stem fringe rf := ⟨f₁,f₂,f₃,f₄⟩
  have col := W.coloured
  have hb : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun _ he => s.drawingName_lt_freshBase he
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-⟩ := D
  obtain ⟨dsx,cX,memX,lenX⟩ := W.chainAt dxB s.freshBase 2
  obtain ⟨dsx',cX',mem_x',lenX'⟩ := W.chainAt dx'B s.freshBase 3
  have dsxne : dsx ≠ [] := by rintro rfl; exact h₁ (by simpa using lenX)
  have dsx'ne : dsx' ≠ [] := by rintro rfl; exact h₂ (by simpa using lenX')
  refine ⟨fun e => (dartCrosswalk M.count (M.vertexErased d)).idxOf
    (M.cutRep d (tag0FaceA M hostIn legs root stem fringe d s.freshBase rf dsx dsx' e)),?_,?_,?_,?_⟩
  · intro _ e he hold
    obtain ⟨lt,wh⟩ := tag0FaceA_white W z h₁ h₂ hb F cX cX' e he hold
    exact cutRep_white col z step lt wh
  · intro v hv p hp p' hp'
    exact (cutRep_sameFace col z step
      (tag0FaceA_olds W z h₁ h₂ hb F cX cX' dsxne dsx'ne oldPorts v hv p hp p' hp')).1
  · intro i hi f hf
    obtain ⟨oB,-,-,pa,-⟩ := degreeTwo_cutAnchors col z step hi
    obtain ⟨a,b⟩ := tag0FaceA_leaves W hb F cX cX' (k := i) oB f hf
    exact ⟨pa _ a,fun link hl => ⟨pa _ (b link hl).1,pa _ (b link hl).2⟩⟩
  · intro i hi link hl
    obtain ⟨oB,-,ox,pa,w,wD,wr,ra⟩ := degreeTwo_cutAnchors col z step hi
    by_cases fo : (dartCrosswalk M.count (M.vertexErased d)).getD i 0 = M.face (M.degreeTwoBlack d)
    · rw [stemA_dx' M hostIn legs root stem fringe d s.freshBase i fo] at hl
      exact absurd hl List.not_mem_nil
    · obtain ⟨a,b⟩ := tag0FaceA_stems W hb F cX cX' memX mem_x' (k := i) oB ox fo link hl
      refine ⟨w,wD,wr,pa _ a,ra _ ?_⟩
      rw [ite_eq_right fo]; exact b

/-- **The state after the move of case A writes the live map after the cut** (for Lemma 14.13),
from the physical data of the state and its face assignment, read at the first surviving dart of each face. -/
theorem Shape.tag0StateA_next_of (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (shape : Shape T entrance M s hostIn legs [] physical old)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    Shape T entrance M' (T.tag0StateA M hostIn legs root stem fringe d s) (hostInA M hostIn stem fringe d)
      (legsA M hostIn legs root stem fringe d s.freshBase) []
      (T.physicalA M M' hostIn legs root stem fringe d s.freshBase)
      (T.oldA M hostIn legs root stem fringe old d s.freshBase s.1) :=
  T.tag0StateA_shape entrance M M' s hostIn legs physical old root stem fringe shape W d z h₁ h₂ col' sh' step
    (tag0A_faces T M M' s hostIn legs physical old root stem fringe W d z h₁ h₂ step shape.oldPorts
      ⟨rf,F.darts,F.olds,F.leaves,F.stems⟩)

end SymPlGH.Record.Direct
