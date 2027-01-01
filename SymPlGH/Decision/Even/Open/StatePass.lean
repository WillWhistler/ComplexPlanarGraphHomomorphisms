module

public import SymPlGH.Decision.Even.Open.PassStep
public import SymPlGH.Decision.Even.Open.StateGraft

/-!
# The pass of a corner in the state

Theorem 14.10 on the open state. The black corner `r` of a vertex, followed in its black face
by the edge `b = left r`, passes the fringes of `b` (`OState.passNext`): the interval moves, its legs renamed, to the
end of the fringes of the edge `a = right r` before the corner; the leaf of `r` gets the strip of the pass, whose first
side, the old legs, the contour reads at the end of the white corner `b` before the leaf, and whose second side starts
the white corner `left⁻¹ r` after the leaf. In the white face of `r` the renamed legs and the second side are read
together, and the cup joining them enters its map. In the normal form for the pass (`OState.passNorm`: the black face
listed from `a`, the white face of `right b` listed from `right b`) every other reading is kept (`PassData.readChange`).
The pass keeps the invariant (`StateInv.passNext`) and is a `PassStep` (`PassData.step`), so it keeps the value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The normal form for a pass -/

/-- The turn that lists a face from `x` (no turn when `x` is not on it). -/
def turnTo (x : D) (L : List D) : ℕ := if x ∈ L then L.idxOf x else 0

omit [Fintype D] in
/-- A face turned to `x` starts with `x`. -/
theorem drop_turnTo {x : D} {L : List D} (h : x ∈ L) :
    ∃ rest, L.drop (turnTo x L) ++ L.take (turnTo x L) = x :: rest := by
  have hk : turnTo x L = L.idxOf x := ite_eq_left h
  have hlt : L.idxOf x < L.length := List.idxOf_lt_length_of_mem h
  rw [hk, List.drop_eq_getElem_cons hlt, List.getElem_idxOf hlt]
  exact ⟨_, rfl⟩

omit [Fintype D] in
/-- Rotating a list by `turnTo x` brings the member `x` to the front. -/
theorem rotate_turnTo {x : D} {L : List D} (h : x ∈ L) : ∃ rest, L.rotate (turnTo x L) = x :: rest := by
  have hk : turnTo x L ≤ L.length := by
    rw [show turnTo x L = L.idxOf x from ite_eq_left h]
    exact (List.idxOf_lt_length_of_mem h).le
  rw [List.rotate_eq_drop_append_take hk]
  exact drop_turnTo h

namespace OState

variable (st : OState D) (r : D)

/-- The records for the pass at `r`: the black faces listed from `right r`, the inner white faces from
`right (left r)`. -/
def passMid : OState D :=
  st.withRecords st.verts (st.blacks.map fun L => L.rotate (turnTo (st.S.right r) L))
    (st.whites.map fun w => w.rotate st.deco (turnTo (st.S.right (st.S.left r)) w.ds))

/-- **The normal form for the pass at `r`**: the black faces listed from `right r`, the white faces and the outer
faces from `right (left r)`. -/
def passNorm : OState D :=
  (st.passMid r).withPieces ((st.passMid r).pieces.map (Piece.rotateBy (turnTo (st.S.right (st.S.left r)))))

end OState

section Norm

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) (r : D)

include inv in
/-- The state invariant holds at the intermediate state of the pass move. -/
theorem StateInv.passMid : StateInv Kt letters decs PM (st.passMid r) :=
  inv.withRecords (List.Perm.refl _) (turnTo (st.S.right r)) (List.Perm.refl _)
    (fun w => turnTo (st.S.right (st.S.left r)) w.ds) (List.Perm.refl _)

include inv in
/-- **The normal form for the pass keeps the invariant.** -/
theorem StateInv.passNorm : StateInv Kt letters decs PM (st.passNorm r) :=
  (inv.passMid r).rotatePieces _

include inv in
/-- **The normal form for the pass keeps the value.** -/
theorem OState.value_passNorm (m₁ m₂ : ℕ) : (st.passNorm r).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  unfold OState.passNorm
  rw [OState.value_rotatePieces (inv.passMid r), OState.passMid,
    OState.value_withRecords _ Kt (List.Perm.refl _) (turnTo (st.S.right r)) (List.Perm.refl _)
      (fun w => turnTo (st.S.right (st.S.left r)) w.ds) (List.Perm.refl _)]

include inv in
/-- In the normal form the black face of `right r` is listed `right r, left r, …`, when the corner at `r` is black and
`right r ≠ left r`. -/
theorem StateInv.passNorm_face (hr : st.black r = true) (hne : st.S.right r ≠ st.S.left r) :
    ∃ (preB postB : List (List D)) (L : List D),
      (st.passNorm r).blacks = preB ++ (st.S.right r :: st.S.left r :: L) :: postB := by
  have hcol : st.C.faceColour (st.S.right r) = true := by
    have h₁ := st.C.colourAtFace (st.S.right r)
    have h₂ : (st.S.left * st.S.right) (st.S.right r) = st.S.left r := by
      simp only [Equiv.Perm.mul_apply, st.C.pairInvolutive r]
    rw [h₂] at h₁
    rw [← h₁]
    exact hr
  obtain ⟨L, hL, haL⟩ := inv.mem_blacks_of_colour hcol
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hL
  obtain ⟨rest, hrest⟩ := rotate_turnTo haL
  have cyc : IsCycleList (facePerm st.S) (L.rotate (turnTo (st.S.right r) L)) :=
    (inv.records.blackCycle L hL).1.rotate _
  rw [hrest] at cyc
  have step : facePerm st.S (st.S.right r) = st.S.left r := by
    show st.S.left (st.S.right (st.S.right r)) = _
    rw [st.C.pairInvolutive r]
  cases rest with
  | nil =>
      exfalso
      have h := cyc.2.2 0 (by simp)
      simp only [List.length_singleton, Nat.zero_add, Nat.mod_self, List.getElem_singleton] at h
      exact hne (by rw [← step, h])
  | cons c L' =>
      have hc : c = st.S.left r := by
        have h := cyc.2.2 0 (by simp)
        have e : (0 + 1) % (st.S.right r :: c :: L').length = 1 :=
          Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)
        simp only [e] at h
        rw [← step]
        exact h.symm
      subst hc
      refine ⟨P.map fun L => L.rotate (turnTo (st.S.right r) L), Q.map fun L => L.rotate (turnTo (st.S.right r) L),
        L', ?_⟩
      show st.blacks.map (fun L => L.rotate (turnTo (st.S.right r) L)) = _
      rw [hPQ, List.map_append, List.map_cons, hrest]

/-- In the normal form every white list holding `right (left r)` starts with it. -/
theorem OState.passNorm_white : ∀ L ∈ (st.passNorm r).whites.map (·.ds) ++ facePieces (st.passNorm r).pieces,
    st.S.right (st.S.left r) ∈ L → L.head? = some (st.S.right (st.S.left r)) := by
  intro L hL hx
  have key : ∀ M : List D, L = M.drop (turnTo (st.S.right (st.S.left r)) M) ++
      M.take (turnTo (st.S.right (st.S.left r)) M) → L.head? = some (st.S.right (st.S.left r)) := by
    intro M hM
    have hxM : st.S.right (st.S.left r) ∈ M := by
      have hp : (M.drop (turnTo (st.S.right (st.S.left r)) M) ++ M.take (turnTo (st.S.right (st.S.left r)) M)).Perm M :=
        List.perm_append_comm.trans (by rw [List.take_append_drop])
      exact hp.subset (hM ▸ hx)
    obtain ⟨rest, hrest⟩ := drop_turnTo hxM
    rw [hM, hrest]
    rfl
  rcases List.mem_append.mp hL with h | h
  · change L ∈ (st.whites.map fun w => w.rotate st.deco (turnTo (st.S.right (st.S.left r)) w.ds)).map (·.ds) at h
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp h
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hw'
    exact key w.ds rfl
  · change L ∈ facePieces ((st.passMid r).pieces.map (Piece.rotateBy (turnTo (st.S.right (st.S.left r))))) at h
    rw [facePieces_rotateBy] at h
    obtain ⟨M, -, rfl⟩ := List.mem_map.mp h
    exact key M rfl

end Norm

/-! ### The pass -/

namespace OState

variable (Kt : OpenKit) (st : OState D) (pre post : List (VRec D)) (v₀ : D) (ds : List D) (T₀ : CTree) (r : D)
  (yf ys : List ℕ)

/-- The tree of the vertex after the pass at `r`: the strip of the pass at the leaf of `r`. -/
def passTree : CTree :=
  T₀.substAt (st.cname r) (cornerPassStrip (intervalWord Kt (st.fringes (st.S.left r)))
    (intervalLegs (st.fringes (st.S.left r))) ys (st.cname r))

/-- The white corners after the pass at `r`: the old legs of the interval end the corner `left r` before the leaf of
`r`, the strip legs `ys`, reversed, start the corner `left⁻¹ r` after it. -/
def passSeg : D → List Item :=
  Function.update (Function.update st.seg (st.S.left r)
    (st.seg (st.S.left r) ++ (intervalLegs (st.fringes (st.S.left r))).map Sum.inl))
    (st.S.left⁻¹ r) (ys.reverse.map Sum.inl ++ st.seg (st.S.left⁻¹ r))

/-- The fringes after the pass at `r`: the interval of `left r`, renamed by `yf`, ends the fringes of `right r`. -/
def passFringes : D → List (Bool × CTree) :=
  Function.update (Function.update st.fringes (st.S.right r)
    (st.fringes (st.S.right r) ++ m2Renamed (st.fringes (st.S.left r)) yf)) (st.S.left r) []

/-- The records, the decorations and the legs after the pass at `r`. -/
def passNext₁ : OState D :=
  { st with
    verts := pre ++ ⟨v₀, ds, st.passTree Kt T₀ r ys⟩ :: post
    seg := st.passSeg r ys
    fringes := st.passFringes r yf
    legs := st.legs ++ (yf ++ ys) }

/-- **The pass of the corner `r`** across the fringes of the edge `left r` after it (Section 14): the
records, decorations and legs of `passNext₁`, and the cup joining `yf` to `ys` inserted into the region map where the
renamed legs are read. -/
def passNext : OState D :=
  { st.passNext₁ Kt pre post v₀ ds T₀ r yf ys with
    whites := st.whites.map fun w => ⟨w.ds, insertCup yf.head? yf.length
      (itemLegs ((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading w.ds)) w.R⟩
    outerMap := insertCup yf.head? yf.length
      (itemLegs (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading) st.outerMap }

end OState

/-- **The data of a pass** in a state: the record of the vertex, its black corner `r` (not the root), the black face of
`right r` listed `right r, left r, …`, no face of one edge at `left r`, the white lists holding `right (left r)`
starting with it, and new names `yf`, `ys` carrying the word of the interval and its flips. -/
structure PassData (Kt : OpenKit) (st : OState D) (pre post : List (VRec D)) (v₀ : D) (ds : List D) (T₀ : CTree)
    (r : D) (yf ys : List ℕ) : Prop where
  verts : st.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post
  mem : r ∈ ds
  black : st.black r = true
  face : ∃ (preB postB : List (List D)) (L : List D),
    st.blacks = preB ++ (st.S.right r :: st.S.left r :: L) :: postB
  loop : st.S.left (st.S.left r) ≠ st.S.right (st.S.left r)
  white : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, st.S.right (st.S.left r) ∈ L →
    L.head? = some (st.S.right (st.S.left r))
  letters_f : yf.map st.ltr = intervalWord Kt (st.fringes (st.S.left r))
  letters_s : ys.map st.ltr = (intervalWord Kt (st.fringes (st.S.left r))).map flipLetter
  nodup : (yf ++ ys).Nodup
  fresh : ∀ n ∈ st.legs, n ∉ yf ∧ n ∉ ys

section Facts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {v₀ : D} {ds : List D}
  {T₀ : CTree} {r : D} {yf ys : List ℕ} (dat : PassData Kt st pre post v₀ ds T₀ r yf ys)

include dat in
/-- The vertex record of the pass move is a vertex of the state. -/
theorem PassData.mem_rec : (⟨v₀, ds, T₀⟩ : VRec D) ∈ st.verts := by
  rw [dat.verts]; exact List.mem_append_right _ List.mem_cons_self

include dat in
/-- The other vertex records are vertices of the state. -/
theorem PassData.mem_other {u : VRec D} (hu : u ∈ pre ++ post) : u ∈ st.verts := by
  rw [dat.verts]
  rcases List.mem_append.mp hu with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

omit [Fintype D] [DecidableEq D] in
/-- Successive entries of a step chain. -/
theorem StepChain.step_of_append {f : D → D} : ∀ {P : List D} {x y : D} {Q : List D},
    StepChain f (P ++ x :: y :: Q) → f x = y
  | [], _, _, _, h => h.1
  | _ :: [], _, _, _, h => h.2.1
  | _ :: _ :: P, _, _, _, h => StepChain.step_of_append (P := _ :: P) h.2

include inv dat in
/-- **The corner `r` between its two white corners**: the darts of the vertex read `left r, r, left⁻¹ r`
consecutively. -/
theorem PassData.split : ∃ P Q, ds = P ++ st.S.left r :: r :: st.S.left⁻¹ r :: Q := by
  have cyc : IsCycleList st.S.left⁻¹ (v₀ :: ds) :=
    inv.records.vertCycle (v₀, ds) (List.mem_map.mpr ⟨_, dat.mem_rec, rfl⟩)
  have chain : StepChain (⇑(st.S.left⁻¹)) (v₀ :: ds) := stepChain_of_step _ fun i hi => by
    have h := cyc.2.2 i (by omega)
    have e : (i + 1) % (v₀ :: ds).length = i + 1 := Nat.mod_eq_of_lt hi
    simp only [e] at h
    exact h
  have hv₀ : st.black v₀ = true := inv.root_black dat.mem_rec
  have flipL : st.black (st.S.left r) = false := by
    have h := OState.black_leftInv st (st.S.left r)
    have e : st.S.left⁻¹ (st.S.left r) = r := by simp
    rw [e, dat.black] at h
    cases hc : st.black (st.S.left r)
    · rfl
    · rw [hc] at h; exact absurd h (by decide)
  have flipR : st.black (st.S.left⁻¹ r) = false := by
    rw [OState.black_leftInv, dat.black]; rfl
  obtain ⟨P', Q', hds⟩ := List.append_of_mem dat.mem
  -- the dart before `r`
  obtain ⟨P, hP⟩ : ∃ P, P' = P ++ [st.S.left r] := by
    rcases List.eq_nil_or_concat P' with h | ⟨P, p, h⟩
    · exfalso
      rw [h, List.nil_append] at hds
      rw [hds] at chain
      have e : st.S.left⁻¹ v₀ = r := chain.1
      have : v₀ = st.S.left r := by rw [← e]; simp
      rw [this, flipL] at hv₀
      exact absurd hv₀ (by decide)
    · rw [List.concat_eq_append] at h
      refine ⟨P, ?_⟩
      rw [h]
      rw [hds, h] at chain
      have e : st.S.left⁻¹ p = r :=
        StepChain.step_of_append (P := v₀ :: P) (by
          simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using chain)
      have : p = st.S.left r := by rw [← e]; simp
      rw [this]
  -- the dart after `r`
  obtain ⟨Q, hQ⟩ : ∃ Q, Q' = st.S.left⁻¹ r :: Q := by
    cases Q' with
    | nil =>
        exfalso
        have hl := cyc.apply_getLast
        rw [hds] at hl
        have e : (v₀ :: (P' ++ [r])).getLast (List.cons_ne_nil _ _) = r := by
          simp
        rw [e] at hl
        rw [hl, hv₀] at flipR
        exact absurd flipR (by decide)
    | cons q Q =>
        refine ⟨Q, ?_⟩
        rw [hds] at chain
        have e : st.S.left⁻¹ r = q :=
          StepChain.step_of_append (P := v₀ :: P') (by simpa only [List.cons_append] using chain)
        rw [e]
  exact ⟨P, Q, by rw [hds, hP, hQ, List.append_assoc]; rfl⟩

end Facts

/-! ### The decorations and the readings after the pass -/

section Readings

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {v₀ : D} {ds : List D}
  {T₀ : CTree} {r : D} {yf ys : List ℕ} (dat : PassData Kt st pre post v₀ ds T₀ r yf ys)

include dat in
/-- The two neighbours of the root lie at the front of a black face. -/
theorem PassData.face_mem : ∃ L, (st.S.right r :: st.S.left r :: L) ∈ st.blacks := by
  obtain ⟨preB, postB, L, hB⟩ := dat.face
  exact ⟨L, by rw [hB]; exact List.mem_append_right _ List.mem_cons_self⟩

include dat in
/-- The right neighbour of the root lies on a black face. -/
theorem PassData.a_mem : st.S.right r ∈ st.blacks.flatten := by
  obtain ⟨L, hL⟩ := dat.face_mem
  exact List.mem_flatten.mpr ⟨_, hL, List.mem_cons_self⟩

include dat in
/-- The left neighbour of the root lies on a black face. -/
theorem PassData.b_mem : st.S.left r ∈ st.blacks.flatten := by
  obtain ⟨L, hL⟩ := dat.face_mem
  exact List.mem_flatten.mpr ⟨_, hL, List.mem_cons_of_mem _ List.mem_cons_self⟩

include inv dat in
/-- The edges before and after the corner `r` in its black face differ. -/
theorem PassData.a_ne_b : st.S.right r ≠ st.S.left r := by
  obtain ⟨L, hL⟩ := dat.face_mem
  have nd := (inv.records.blackCycle _ hL).1.nodup
  intro e
  rw [e] at nd
  exact (List.nodup_cons.mp nd).1 List.mem_cons_self

include inv dat in
/-- The white corners before and after the corner `r` differ. -/
theorem PassData.b_ne_c : st.S.left r ≠ st.S.left⁻¹ r := by
  obtain ⟨P, Q, hds⟩ := dat.split inv
  have nd : ds.Nodup := (List.nodup_cons.mp (inv.vert_nodup dat.mem_rec)).2
  rw [hds] at nd
  intro e
  rw [e] at nd
  have h := (List.nodup_append.mp nd).2.1
  exact (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _ List.mem_cons_self)

include inv in
/-- The word of the fringes of an edge reads the letters of their legs. -/
theorem StateInv.intervalWord_eq (e : D) :
    intervalWord Kt (st.fringes e) = st.legWord (intervalLegs (st.fringes e)) := by
  unfold intervalWord intervalLegs OState.legWord
  rw [List.map_flatMap]
  exact List.flatMap_congr fun f hf => (inv.fringe_ok e f hf).2.2.1

include inv in
/-- The legs of the fringes of an edge of a black face are distinct. -/
theorem StateInv.interval_nodup {e : D} (he : e ∈ st.blacks.flatten) : (intervalLegs (st.fringes e)).Nodup := by
  have nd : st.objLegs.Nodup := inv.legs_obj.nodup_iff.mpr inv.legs_nodup
  unfold OState.objLegs at nd
  have sub : List.Sublist (intervalLegs (st.fringes e)) (st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e) := by
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
  exact ((nd.sublist (List.sublist_append_left _ _)).sublist (List.sublist_append_right _ _)).sublist sub

include inv dat in
/-- There is one first fresh name per interval leg of the fringes. -/
theorem PassData.len_f : yf.length = (intervalLegs (st.fringes (st.S.left r))).length := by
  have h := congrArg List.length (dat.letters_f.trans (inv.intervalWord_eq _))
  simpa [OState.legWord] using h

include inv dat in
/-- There is one second fresh name per interval leg of the fringes. -/
theorem PassData.len_s : ys.length = (intervalLegs (st.fringes (st.S.left r))).length := by
  have h := congrArg List.length (dat.letters_s.trans (congrArg (List.map flipLetter) (inv.intervalWord_eq _)))
  simpa [OState.legWord] using h

include inv dat in
/-- The renamed interval carries the new names. -/
theorem PassData.renamed : intervalLegs (m2Renamed (st.fringes (st.S.left r)) yf) = yf := by
  rw [m2Renamed, intervalLegs_mapLegs]
  exact map_renameTo _ _ (inv.interval_nodup dat.b_mem) (dat.len_f inv).symm

/-- The fringe legs after the pass. -/
theorem OState.passNext₁_fringeLegs (x : D) :
    (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs x =
      if x = st.S.left r then [] else if x = st.S.right r then
        st.deco.fringeLegs x ++ intervalLegs (m2Renamed (st.fringes (st.S.left r)) yf) else st.deco.fringeLegs x := by
  show (st.passFringes r yf x).flatMap _ = _
  unfold OState.passFringes
  by_cases h₁ : x = st.S.left r
  · rw [h₁, Function.update_self, ite_eq_left rfl]
    rfl
  · rw [Function.update_of_ne h₁, ite_eq_right h₁]
    by_cases h₂ : x = st.S.right r
    · rw [h₂, Function.update_self, ite_eq_left rfl, List.flatMap_append]
      rfl
    · rw [Function.update_of_ne h₂, ite_eq_right h₂]
      rfl

/-- The white corners after the pass. -/
theorem OState.passNext₁_seg (x : D) : (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).seg x =
    if x = st.S.left⁻¹ r then ys.reverse.map Sum.inl ++ st.seg x else if x = st.S.left r then
      st.seg x ++ (intervalLegs (st.fringes (st.S.left r))).map Sum.inl else st.seg x := by
  show st.passSeg r ys x = _
  unfold OState.passSeg
  by_cases h₁ : x = st.S.left⁻¹ r
  · rw [h₁, Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne h₁, ite_eq_right h₁]
    by_cases h₂ : x = st.S.left r
    · rw [h₂, Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne h₂, ite_eq_right h₂]

/-- **The entries after the pass** at darts other than `r`, `right (left r)` and `left (left r)` are kept. -/
theorem OState.passNext₁_entry_same {w w' : D} (hw : facePerm st.S w' = w) (h₁ : w ≠ r)
    (h₂ : w ≠ st.S.right (st.S.left r)) (h₃ : w ≠ st.S.left (st.S.left r)) :
    (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.entry w w' = st.deco.entry w w' := by
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  have hstep : st.S.left (st.S.right w') = w := hw
  show ((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs (st.S.right w)).map Sum.inl ++
      (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).seg (st.S.right w') =
    (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++ st.seg (st.S.right w')
  have n₁ : st.S.right w ≠ st.S.left r := fun e => h₂ (by rw [← e, inv' w])
  have n₂ : st.S.right w ≠ st.S.right r := fun e => h₁ (inv'.injective e)
  have n₃ : st.S.right w' ≠ st.S.left⁻¹ r := fun e => h₁ (by rw [← hstep, e]; simp)
  have n₄ : st.S.right w' ≠ st.S.left r := fun e => h₃ (by rw [← hstep, e])
  rw [OState.passNext₁_fringeLegs, OState.passNext₁_seg, ite_eq_right n₁, ite_eq_right n₂, ite_eq_right n₃,
    ite_eq_right n₄]

include inv dat in
/-- **The entry of `r` after the pass**: the cup block follows the fringes of `right r`. -/
theorem PassData.entry_r {w' : D} (hw : facePerm st.S w' = r) :
    ∃ Y, st.deco.entry r w' = (st.deco.fringeLegs (st.S.right r)).map Sum.inl ++ Y ∧
      (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.entry r w' =
        (st.deco.fringeLegs (st.S.right r)).map Sum.inl ++ (yf ++ ys.reverse).map Sum.inl ++ Y := by
  have hstep : st.S.left (st.S.right w') = r := hw
  have hw' : st.S.right w' = st.S.left⁻¹ r := by rw [← hstep]; simp
  refine ⟨st.seg (st.S.left⁻¹ r), ?_, ?_⟩
  · show (st.deco.fringeLegs (st.S.right r)).map Sum.inl ++ st.seg (st.S.right w') = _
    rw [hw']
  · show ((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs (st.S.right r)).map Sum.inl ++
        (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).seg (st.S.right w') = _
    rw [OState.passNext₁_fringeLegs, OState.passNext₁_seg, hw', ite_eq_right (dat.a_ne_b inv),
      ite_eq_left rfl, ite_eq_left rfl, dat.renamed inv]
    simp only [List.map_append, List.append_assoc]

include inv dat in
/-- **The two entries at the edge after the corner**: the old legs of the interval leave the fringes of `left r` and
end the white corner `left r`, which is read just before them. -/
theorem PassData.entry_pair {g : D} (hg : facePerm st.S g = st.S.right (st.S.left r)) :
    (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.entry (st.S.left (st.S.left r)) (st.S.right (st.S.left r)) ++
        (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.entry (st.S.right (st.S.left r)) g =
      st.deco.entry (st.S.left (st.S.left r)) (st.S.right (st.S.left r)) ++
        st.deco.entry (st.S.right (st.S.left r)) g := by
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  have hstep : st.S.left (st.S.right g) = st.S.right (st.S.left r) := hg
  have c₁ : st.S.right (st.S.left (st.S.left r)) ≠ st.S.left r := fun e => dat.loop (by
    have h := congrArg st.S.right e
    rwa [inv'] at h)
  have c₂ : st.S.right (st.S.left (st.S.left r)) ≠ st.S.right r := fun e => dat.b_ne_c inv (by
    have h := congrArg (⇑st.S.left⁻¹) (inv'.injective e)
    simpa using h)
  have c₃ : st.S.left r ≠ st.S.left⁻¹ r := dat.b_ne_c inv
  have c₄ : st.S.right g ≠ st.S.left⁻¹ r := fun e => dat.a_ne_b inv (by
    have h : st.S.right (st.S.left r) = r := by rw [← hstep, e]; simp
    have h' := congrArg st.S.right h
    rw [inv'] at h'
    exact h'.symm)
  have c₅ : st.S.right g ≠ st.S.left r := fun e => dat.loop (by rw [← hstep, e])
  show ((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs (st.S.right (st.S.left (st.S.left r)))).map
        Sum.inl ++ (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).seg (st.S.right (st.S.right (st.S.left r))) ++
      (((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs (st.S.right (st.S.right (st.S.left r)))).map
        Sum.inl ++ (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).seg (st.S.right g)) =
    (st.deco.fringeLegs (st.S.right (st.S.left (st.S.left r)))).map Sum.inl ++
        st.seg (st.S.right (st.S.right (st.S.left r))) ++
      ((st.deco.fringeLegs (st.S.right (st.S.right (st.S.left r)))).map Sum.inl ++ st.seg (st.S.right g))
  rw [inv' (st.S.left r), OState.passNext₁_fringeLegs, OState.passNext₁_seg, OState.passNext₁_fringeLegs,
    OState.passNext₁_seg, ite_eq_right c₁, ite_eq_right c₂, ite_eq_right c₃, ite_eq_left rfl, ite_eq_left rfl,
    ite_eq_right c₄, ite_eq_right c₅]
  show _ = _ ++ _ ++ ((intervalLegs (st.fringes (st.S.left r))).map Sum.inl ++ _)
  simp only [List.map_nil, List.nil_append, List.append_assoc]

include inv dat in
/-- **Every white list reads as before the pass, or with the cup block inserted in the entry of `r`.** -/
theorem PassData.readChange {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    ReadChange st.deco (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco id r ((yf ++ ys.reverse).map Sum.inl) L := by
  have cyc : IsCycleList (facePerm st.S) L := by
    rcases List.mem_append.mp hL with h | h
    · exact (inv.records.whiteCycle L h).1
    · exact (inv.records.outerCycle L h).1
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  have hφ : facePerm st.S (st.S.right (st.S.left r)) = st.S.left (st.S.left r) := by
    show st.S.left (st.S.right (st.S.right (st.S.left r))) = _
    rw [inv']
  -- runs whose pairs avoid the two darts of the edge after the corner
  have run : ∀ (p : D) (M : List D), (∀ pr ∈ pairsOf p M, facePerm st.S pr.2 = pr.1) →
      st.S.right (st.S.left r) ∉ M → st.S.left (st.S.left r) ∉ M → M.Nodup →
      (r ∉ M → (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.chain p M = st.deco.chain p M) ∧
        (r ∈ M → ∃ A B, st.deco.chain p M = A ++ B ∧
          (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.chain p M = A ++ (yf ++ ys.reverse).map Sum.inl ++ B) := by
    intro p M hstep hrb hlb hnd
    have same : ∀ pr ∈ pairsOf p M, pr.1 ≠ r →
        (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.entry pr.1 pr.2 = st.deco.entry pr.1 pr.2 :=
      fun pr hpr hne => OState.passNext₁_entry_same (hstep pr hpr) hne
        (fun e => hrb (by rw [← e]; exact mem_pairsOf_fst hpr))
        (fun e => hlb (by rw [← e]; exact mem_pairsOf_fst hpr))
    refine ⟨fun hr => Deco.chain_congr_pairs _ _ p M fun pr hpr =>
      same pr hpr fun e => hr (by rw [← e]; exact mem_pairsOf_fst hpr), fun hr => ?_⟩
    refine Deco.chain_insert_pairs _ _ r ((st.deco.fringeLegs (st.S.right r)).map Sum.inl) _ p M hr hnd same ?_
    intro pr hpr he
    obtain ⟨Y, h₁, h₂⟩ := dat.entry_r inv ((hstep pr hpr).trans he)
    exact ⟨Y, by rw [he]; exact h₁, by rw [he]; exact h₂⟩
  have hL0 := cyc.ne_nil
  have hlast : facePerm st.S (L.getLast hL0) = L.head hL0 := by
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hL0
    exact cyc.apply_getLast
  have steps : ∀ pr ∈ pairsOf (L.getLast hL0) L, facePerm st.S pr.2 = pr.1 := pairsOf_step cyc
  unfold ReadChange
  show (r ∉ L → (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading L = st.deco.reading L) ∧
    (r ∈ L → ∃ A B, st.deco.reading L = A ++ B ∧
      (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading L = A ++ (yf ++ ys.reverse).map Sum.inl ++ B)
  by_cases hrb : st.S.right (st.S.left r) ∈ L
  · -- the list starts at `right (left r)`, then `left (left r)`
    obtain ⟨rest₀, hL₀⟩ : ∃ rest₀, L = st.S.right (st.S.left r) :: rest₀ := by
      have hh := dat.white L hL hrb
      obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil hL0
      rw [hxl] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact ⟨l, by rw [hxl, hh]⟩
    obtain ⟨rest, hrest⟩ : ∃ rest, rest₀ = st.S.left (st.S.left r) :: rest := by
      cases rest₀ with
      | nil =>
          exfalso
          have h := cyc.2.2 0 (by rw [hL₀]; simp)
          simp only [hL₀, List.length_singleton, Nat.zero_add, Nat.mod_self, List.getElem_singleton] at h
          rw [hφ] at h
          exact dat.loop h
      | cons x rest =>
          refine ⟨rest, ?_⟩
          have h := cyc.2.2 0 (by rw [hL₀]; simp)
          have e : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by rw [hL₀]; simp)
          simp only [e] at h
          simp only [hL₀, List.getElem_cons_zero, List.getElem_cons_succ] at h
          rw [hφ] at h
          rw [h]
    subst hrest
    subst hL₀
    have nd := cyc.nodup
    obtain ⟨n₁, nd₁⟩ := List.nodup_cons.mp nd
    obtain ⟨n₂, nd₂⟩ := List.nodup_cons.mp nd₁
    have gdef : (st.S.right (st.S.left r) :: st.S.left (st.S.left r) :: rest).getLast hL0 =
        (st.S.left (st.S.left r) :: rest).getLast?.getD (st.S.right (st.S.left r)) :=
      getLast_cons_eq_getD _ _
    have hg : facePerm st.S ((st.S.left (st.S.left r) :: rest).getLast?.getD (st.S.right (st.S.left r))) =
        st.S.right (st.S.left r) := by
      rw [← gdef, hlast]
      rfl
    have pairs : ∀ pr ∈ pairsOf (st.S.left (st.S.left r)) rest, facePerm st.S pr.2 = pr.1 := fun pr hpr =>
      steps pr (by
        simp only [pairsOf, List.mem_cons]
        exact Or.inr (Or.inr hpr))
    have hrb' : st.S.right (st.S.left r) ∉ rest := fun h => n₁ (List.mem_cons_of_mem _ h)
    have hR := run (st.S.left (st.S.left r)) rest pairs hrb' n₂ nd₂
    have hpair := dat.entry_pair inv hg
    have read : ∀ dc : Deco D, dc.reading (st.S.right (st.S.left r) :: st.S.left (st.S.left r) :: rest) =
        dc.chain (st.S.left (st.S.left r)) rest ++
          (dc.entry (st.S.left (st.S.left r)) (st.S.right (st.S.left r)) ++
            dc.entry (st.S.right (st.S.left r))
              ((st.S.left (st.S.left r) :: rest).getLast?.getD (st.S.right (st.S.left r)))) := by
      intro dc
      rw [Deco.reading_cons, Deco.chain_cons, List.append_assoc]
    have rNe₁ : r ≠ st.S.right (st.S.left r) := fun e => dat.a_ne_b inv (by
      have h := congrArg st.S.right e
      rwa [inv'] at h)
    have rNe₂ : r ≠ st.S.left (st.S.left r) := fun e => dat.b_ne_c inv (by
      have h := congrArg (⇑st.S.left⁻¹) e
      have e' : st.S.left⁻¹ (st.S.left (st.S.left r)) = st.S.left r := by simp
      rw [e'] at h
      exact h.symm)
    have memIff : r ∈ st.S.right (st.S.left r) :: st.S.left (st.S.left r) :: rest ↔ r ∈ rest := by
      simp only [List.mem_cons, rNe₁, rNe₂, false_or]
    rw [read, read, hpair, memIff]
    refine ⟨fun hr => by rw [hR.1 hr], fun hr => ?_⟩
    obtain ⟨A, B, h₁, h₂⟩ := hR.2 hr
    exact ⟨A, B ++ _, by rw [h₁, List.append_assoc], by rw [h₂]; simp only [List.append_assoc]⟩
  · have hlb : st.S.left (st.S.left r) ∉ L := fun h => hrb (by
      have := cyc.inv_apply_mem h
      rwa [show (facePerm st.S)⁻¹ (st.S.left (st.S.left r)) = st.S.right (st.S.left r) by
        rw [Equiv.Perm.inv_eq_iff_eq, hφ]] at this)
    have hR := run (L.getLast hL0) L steps hrb hlb cyc.nodup
    have read : ∀ dc : Deco D, dc.reading L = dc.chain (L.getLast hL0) L := by
      intro dc
      unfold Deco.reading
      rw [List.getLast?_eq_some_getLast hL0]
    rw [read, read]
    exact hR

end Readings

/-! ### The tree after the pass -/

section Tree

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {v₀ : D} {ds : List D}
  {T₀ : CTree} {r : D} {yf ys : List ℕ} (dat : PassData Kt st pre post v₀ ds T₀ r yf ys)

omit [Fintype D] [DecidableEq D] in
/-- The items of a corner pass strip are the first legs, the corner and the reversed second legs. -/
theorem cornerPassStrip_items (Y : Word) (y ys : List ℕ) (k : ℕ) :
    (cornerPassStrip Y y ys k).items = y.map Sum.inl ++ (Sum.inr k :: ys.reverse.map Sum.inl) := rfl

omit [Fintype D] [DecidableEq D] in
/-- The only leaf of a corner pass strip is the corner. -/
theorem cornerPassStrip_leaves (Y : Word) (y ys : List ℕ) (k : ℕ) : (cornerPassStrip Y y ys k).leaves = [k] := rfl

omit [Fintype D] [DecidableEq D] in
/-- The legs of a corner pass strip are the first legs and the reversed second legs. -/
theorem cornerPassStrip_legs (Y : Word) (y ys : List ℕ) (k : ℕ) :
    (cornerPassStrip Y y ys k).legs = y ++ ys.reverse := rfl

omit [Fintype D] [DecidableEq D] in
/-- A contour without the leaf `k` is kept by the substitution at `k`. -/
theorem flatMap_replace_of_not_mem (k : ℕ) (X : List Item) : ∀ l : List Item, (∀ i ∈ l, i ≠ Sum.inr k) →
    l.flatMap (fun i => if i = Sum.inr k then X else [i]) = l
  | [], _ => rfl
  | i :: l, h => by
      rw [List.flatMap_cons, ite_eq_right (h i List.mem_cons_self),
        flatMap_replace_of_not_mem k X l fun j hj => h j (List.mem_cons_of_mem _ hj), List.singleton_append]

include dat in
/-- The left neighbour of the root is white. -/
theorem PassData.b_white : st.black (st.S.left r) = false := by
  have h := OState.black_leftInv st (st.S.left r)
  have e : st.S.left⁻¹ (st.S.left r) = r := by simp
  rw [e, dat.black] at h
  cases hc : st.black (st.S.left r)
  · rfl
  · rw [hc] at h; exact absurd h (by decide)

include dat in
/-- The inverse left neighbour of the root is white. -/
theorem PassData.c_white : st.black (st.S.left⁻¹ r) = false := by
  rw [OState.black_leftInv, dat.black]; rfl

include inv dat in
/-- The leaf of `r` is a leaf of the tree of the vertex. -/
theorem PassData.leaf_k : st.cname r ∈ T₀.leaves := by
  have hT : T₀.items = (ds.map st.cornerItems).flatten := inv.items _ dat.mem_rec
  rw [CTree.leaves_eq_items, hT]
  refine List.mem_filterMap.mpr ⟨Sum.inr (st.cname r), List.mem_flatten.mpr ⟨st.cornerItems r,
    List.mem_map.mpr ⟨r, dat.mem, rfl⟩, ?_⟩, rfl⟩
  simp [OState.cornerItems, dat.black]

include inv dat in
/-- The leaves of the tree of the pass move are distinct. -/
theorem PassData.leaves_nodup : T₀.leaves.Nodup := by
  have h := inv.leaves_nodup
  rw [List.flatMap_def] at h
  exact h.sublist (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨_, dat.mem_rec, rfl⟩))

/-- The white corners after the pass hold the old ones off the two corners next to the leaf of `r`. -/
theorem OState.passNext₁_cornerItems {x : D} (h₁ : x ≠ st.S.left r) (h₂ : x ≠ st.S.left⁻¹ r) :
    (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).cornerItems x = st.cornerItems x := by
  show (if st.black x then [Sum.inr (st.cname x)] else (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).seg x) = _
  rw [OState.passNext₁_seg, ite_eq_right h₂, ite_eq_right h₁]
  rfl

include inv dat in
/-- **The contour of the tree after the pass** is read by the corners after the pass. -/
theorem PassData.tree_items :
    (st.passTree Kt T₀ r ys).items = (ds.map (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).cornerItems).flatten := by
  obtain ⟨P, Q, hds⟩ := dat.split inv
  have nd : ds.Nodup := (List.nodup_cons.mp (inv.vert_nodup dat.mem_rec)).2
  have hT : T₀.items = (ds.map st.cornerItems).flatten := inv.items _ dat.mem_rec
  have other : ∀ x ∈ ds, x ≠ r → ∀ i ∈ st.cornerItems x, i ≠ Sum.inr (st.cname r) := by
    intro x hx hxr i hi e
    rw [e] at hi
    unfold OState.cornerItems at hi
    by_cases hb : st.black x = true
    · rw [ite_eq_left hb, List.mem_singleton] at hi
      exact hxr (inv.cname_inj x r hb dat.black (Sum.inr.inj hi).symm)
    · rw [ite_eq_right hb] at hi
      have hw : st.black x = false := by simpa using hb
      rcases inv.seg_items x hw _ hi with ⟨n, hn⟩ | h | h
      · exact Sum.inr_ne_inl hn
      · exact (inv.cname_mark r dat.black).1 (Sum.inr.inj h)
      · exact (inv.cname_mark r dat.black).2 (Sum.inr.inj h)
  have ndl := nd
  rw [hds] at ndl
  obtain ⟨-, ndR, disj⟩ := List.nodup_append.mp ndl
  have hb : st.S.left r ∉ r :: st.S.left⁻¹ r :: Q := (List.nodup_cons.mp ndR).1
  have hr : r ∉ st.S.left⁻¹ r :: Q := (List.nodup_cons.mp (List.nodup_cons.mp ndR).2).1
  have hc : st.S.left⁻¹ r ∉ Q := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp ndR).2).2).1
  have memP : ∀ x ∈ P, x ∈ ds := fun x hx => by rw [hds]; exact List.mem_append_left _ hx
  have memQ : ∀ x ∈ Q, x ∈ ds := fun x hx => by rw [hds]; simp [hx]
  have flatKeep : ∀ M : List D, (∀ x ∈ M, x ∈ ds ∧ x ≠ r) →
      ((M.map st.cornerItems).flatten).flatMap (fun i => if i = Sum.inr (st.cname r) then
        (cornerPassStrip (intervalWord Kt (st.fringes (st.S.left r))) (intervalLegs (st.fringes (st.S.left r))) ys
          (st.cname r)).items else [i]) = (M.map st.cornerItems).flatten := by
    intro M hM
    refine flatMap_replace_of_not_mem _ _ _ fun i hi => ?_
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact other x (hM x hx).1 (hM x hx).2 i hil
  have cb : st.cornerItems (st.S.left r) = st.seg (st.S.left r) := by
    simp only [OState.cornerItems, dat.b_white, Bool.false_eq_true, ↓reduceIte]
  have cc : st.cornerItems (st.S.left⁻¹ r) = st.seg (st.S.left⁻¹ r) := by
    simp only [OState.cornerItems, dat.c_white, Bool.false_eq_true, ↓reduceIte]
  have cr : st.cornerItems r = [Sum.inr (st.cname r)] := by
    simp only [OState.cornerItems, dat.black, ↓reduceIte]
  have segb : ∀ i ∈ st.seg (st.S.left r), i ≠ Sum.inr (st.cname r) := fun i hi =>
    other (st.S.left r) (by rw [hds]; simp) (fun e => hb (by rw [e]; exact List.mem_cons_self)) i
      (by rw [cb]; exact hi)
  have segc : ∀ i ∈ st.seg (st.S.left⁻¹ r), i ≠ Sum.inr (st.cname r) := fun i hi =>
    other (st.S.left⁻¹ r) (by rw [hds]; simp) (fun e => hr (List.mem_cons.mpr (Or.inl e.symm))) i
      (by rw [cc]; exact hi)
  have key : ∀ f : D → List Item, (∀ x ∈ P ++ Q, f x = st.cornerItems x) →
      f (st.S.left r) = st.seg (st.S.left r) ++ (intervalLegs (st.fringes (st.S.left r))).map Sum.inl →
      f r = [Sum.inr (st.cname r)] → f (st.S.left⁻¹ r) = ys.reverse.map Sum.inl ++ st.seg (st.S.left⁻¹ r) →
      (st.passTree Kt T₀ r ys).items = (ds.map f).flatten := by
    intro f hPQ fb fr fc
    rw [OState.passTree, CTree.items_substAt, hT, hds]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, List.flatMap_append]
    rw [flatKeep P fun x hx => ⟨memP x hx, fun e => disj x hx r (by simp) e⟩,
      flatKeep Q fun x hx => ⟨memQ x hx, fun e => hr (by rw [← e]; exact List.mem_cons_of_mem _ hx)⟩,
      List.map_congr_left (fun x hx => hPQ x (List.mem_append_left _ hx)),
      List.map_congr_left (fun x hx => hPQ x (List.mem_append_right _ hx)), cb, cc, cr, fb, fc, fr,
      flatMap_replace_of_not_mem _ _ _ segb, flatMap_replace_of_not_mem _ _ _ segc]
    simp only [List.flatMap_cons, List.flatMap_nil, ↓reduceIte, List.append_nil, cornerPassStrip_items,
      List.append_assoc, List.cons_append, List.nil_append]
  refine key _ (fun x hx => OState.passNext₁_cornerItems (fun e => ?_) (fun e => ?_)) ?_ ?_ ?_
  · rcases List.mem_append.mp hx with h | h
    · exact disj x h _ List.mem_cons_self e
    · exact hb (by rw [← e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  · rcases List.mem_append.mp hx with h | h
    · exact disj x h _ (by simp) e
    · exact hc (by rw [← e]; exact h)
  · show (if st.black (st.S.left r) then _ else (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).seg (st.S.left r)) = _
    rw [dat.b_white, OState.passNext₁_seg, ite_eq_right (dat.b_ne_c inv), ite_eq_left rfl]
    rfl
  · show (if st.black r then [Sum.inr (st.cname r)] else _) = _
    rw [dat.black]
    rfl
  · show (if st.black (st.S.left⁻¹ r) then _ else
      (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).seg (st.S.left⁻¹ r)) = _
    rw [dat.c_white, OState.passNext₁_seg, ite_eq_left rfl]
    rfl

/-- Passing a corner keeps the leaves of the tree. -/
theorem OState.passTree_leaves : (st.passTree Kt T₀ r ys).leaves = T₀.leaves := by
  rw [OState.passTree, CTree.leaves_substAt, cornerPassStrip_leaves]
  have : ∀ l : List ℕ, l.flatMap (fun j => if j = st.cname r then [st.cname r] else [j]) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
        rw [List.flatMap_cons, ih]
        by_cases hj : j = st.cname r
        · rw [ite_eq_left hj, hj]; rfl
        · rw [ite_eq_right hj]; rfl
  exact this _

/-- Passing a corner keeps the marks of the tree. -/
theorem OState.passTree_marks (m : ℕ) : Sum.inr m ∈ (st.passTree Kt T₀ r ys).items ↔ Sum.inr m ∈ T₀.items := by
  rw [OState.passTree, CTree.items_substAt, cornerPassStrip_items]
  constructor
  · intro h
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h
    by_cases e : i = Sum.inr (st.cname r)
    · rw [ite_eq_left e] at hm
      simp only [List.mem_append, List.mem_map, List.mem_cons, reduceCtorEq, and_false, exists_false, false_or,
        or_false] at hm
      rw [hm, ← e]
      exact hi
    · rw [ite_eq_right e, List.mem_singleton] at hm
      rw [hm]; exact hi
  · intro h
    refine List.mem_flatMap.mpr ⟨Sum.inr m, h, ?_⟩
    by_cases e : (Sum.inr m : Item) = Sum.inr (st.cname r)
    · rw [ite_eq_left e]
      simp only [Sum.inr.injEq] at e
      simp [e]
    · rw [ite_eq_right e]; exact List.mem_singleton_self _

include inv dat in
/-- The strip of the pass reads the letters of its legs. -/
theorem PassData.strip_word :
    (cornerPassStrip (intervalWord Kt (st.fringes (st.S.left r))) (intervalLegs (st.fringes (st.S.left r))) ys
        (st.cname r)).word (Kt.strand (st.C.shore v₀)) =
      (cornerPassStrip (intervalWord Kt (st.fringes (st.S.left r))) (intervalLegs (st.fringes (st.S.left r))) ys
        (st.cname r)).legs.map st.ltr := by
  rw [cornerPassStrip_legs, List.map_append, List.map_reverse, dat.letters_s]
  show WordNode.dualWord (WordNode.dualWord (intervalWord Kt (st.fringes (st.S.left r)))) ++
      ([] ++ WordNode.dualWord (intervalWord Kt (st.fringes (st.S.left r)))) = _
  rw [dualWord_involutive, List.nil_append, ← dualWord_eq_map_flip, inv.intervalWord_eq]
  rfl

include inv dat in
/-- Under the kit laws, the passed tree is well formed, its word is the leg word of its legs, and
    its decoders are among those of the shore. -/
theorem PassData.tree_ok (laws : KitLaws Kt letters decs) :
    (st.passTree Kt T₀ r ys).WF (Kt.strand (st.C.shore v₀)) letters ∧
      (st.passTree Kt T₀ r ys).word (Kt.strand (st.C.shore v₀)) = st.legWord (st.passTree Kt T₀ r ys).legs ∧
      (st.passTree Kt T₀ r ys).DecsIn (decs (st.C.shore v₀)) := by
  obtain ⟨wf, word, dec⟩ := inv.tree_ok _ dat.mem_rec
  have wf' : T₀.WF (Kt.strand (st.C.shore v₀)) letters := wf
  have word' : T₀.word (Kt.strand (st.C.shore v₀)) = T₀.legs.map st.ltr := word
  have dec' : T₀.DecsIn (decs (st.C.shore v₀)) := dec
  have onY : MagicBlocks.OnWord letters (intervalWord Kt (st.fringes (st.S.left r))) := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨-, fwf, -, fdec⟩ := inv.fringe_ok _ f hf
    exact CTree.onWord_word laws f.1 f.2 fwf fdec x hx
  have hylen : (intervalLegs (st.fringes (st.S.left r))).length =
      (intervalWord Kt (st.fringes (st.S.left r))).length := by
    rw [inv.intervalWord_eq]; simp [OState.legWord]
  have swf : (cornerPassStrip (intervalWord Kt (st.fringes (st.S.left r))) (intervalLegs (st.fringes (st.S.left r)))
      ys (st.cname r)).WF (Kt.strand (st.C.shore v₀)) letters :=
    ⟨by rw [dualWord_length, hylen], by rw [List.length_reverse, dualWord_length, dat.len_s inv, hylen],
      onWord_dualWord onY, trivial⟩
  refine ⟨CTree.WF_substAt _ swf T₀ wf', ?_, CTree.DecsIn_substAt (decs (st.C.shore v₀)) (st.cname r)
    (s := cornerPassStrip (intervalWord Kt (st.fringes (st.S.left r))) (intervalLegs (st.fringes (st.S.left r))) ys
      (st.cname r)) trivial T₀ dec'⟩
  exact CTree.wordLegs_substAt st.ltr _ (dat.strip_word inv) T₀ wf' word'

end Tree

/-! ### The invariant after the pass -/

section Inv

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {v₀ : D} {ds : List D}
  {T₀ : CTree} {r : D} {yf ys : List ℕ} (dat : PassData Kt st pre post v₀ ds T₀ r yf ys)
/-- The decoration after a pass is the decoration of the first step. -/
theorem OState.passNext_deco :
    (st.passNext Kt pre post v₀ ds T₀ r yf ys).deco = (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco := rfl


/-- Every vertex after a pass is an unchanged vertex or the vertex with the passed tree. -/
theorem OState.passNext_mem_verts {u : VRec D} (hu : u ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).verts) :
    u ∈ pre ++ post ∨ u = ⟨v₀, ds, st.passTree Kt T₀ r ys⟩ := by
  change u ∈ pre ++ ⟨v₀, ds, st.passTree Kt T₀ r ys⟩ :: post at hu
  rcases List.mem_append.mp hu with h | h
  · exact .inl (List.mem_append_left _ h)
  rcases List.mem_cons.mp h with h | h
  · exact .inr h
  · exact .inl (List.mem_append_right _ h)

include inv dat in
/-- The other records hold none of the darts of the vertex. -/
theorem PassData.disjoint {u : VRec D} (hu : u ∈ pre ++ post) {x : D} (hx : x ∈ u.root :: u.ds) :
    x ∉ v₀ :: ds := by
  intro hxd
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  have ne : u ≠ ⟨v₀, ds, T₀⟩ := by
    intro e
    rw [e] at hu
    rw [List.nodup_append] at nd
    rcases List.mem_append.mp hu with h | h
    · exact nd.2.2 _ h _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp nd.2.1).1 h
  exact ne (inv.record_unique _ (dat.mem_other hu) _ dat.mem_rec (decide_eq_true hx) (decide_eq_true hxd))

include inv dat in
/-- After the pass move, the items of every tree are its corner items. -/
theorem PassData.items : ∀ u ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).verts,
    u.tree.items = (u.ds.map (st.passNext Kt pre post v₀ ds T₀ r yf ys).cornerItems).flatten := by
  intro u hu
  show u.tree.items = (u.ds.map (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).cornerItems).flatten
  rcases OState.passNext_mem_verts hu with h | rfl
  · rw [inv.items u (dat.mem_other h)]
    congr 1
    refine List.map_congr_left fun x hx => (OState.passNext₁_cornerItems (fun e => ?_) (fun e => ?_)).symm
    · obtain ⟨P, Q, hds⟩ := dat.split inv
      exact dat.disjoint inv h (List.mem_cons_of_mem _ hx) (by rw [e, hds]; simp)
    · obtain ⟨P, Q, hds⟩ := dat.split inv
      exact dat.disjoint inv h (List.mem_cons_of_mem _ hx) (by rw [e, hds]; simp)
  · exact dat.tree_items inv

include inv in
/-- After the pass move, every item of a white segment is a leg or a mark. -/
theorem PassData.seg_items : ∀ e, (st.passNext Kt pre post v₀ ds T₀ r yf ys).black e = false →
    ∀ x ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).seg e,
      (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo := by
  intro e he x hx
  change x ∈ (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).seg e at hx
  rw [OState.passNext₁_seg] at hx
  have he' : st.black e = false := he
  by_cases h₁ : e = st.S.left⁻¹ r
  · rw [ite_eq_left h₁] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp h; exact .inl ⟨n, rfl⟩
    · exact inv.seg_items e he' x h
  · rw [ite_eq_right h₁] at hx
    by_cases h₂ : e = st.S.left r
    · rw [ite_eq_left h₂] at hx
      rcases List.mem_append.mp hx with h | h
      · exact inv.seg_items e he' x h
      · obtain ⟨n, -, rfl⟩ := List.mem_map.mp h; exact .inl ⟨n, rfl⟩
    · rw [ite_eq_right h₂] at hx
      exact inv.seg_items e he' x hx

include inv dat in
/-- After the pass move, the tree of every vertex is well formed, its word is the leg word of its
    legs, and its decoders are among those of its shore. -/
theorem PassData.tree_ok' (laws : KitLaws Kt letters decs) : ∀ v ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).verts,
    v.tree.WF (Kt.strand (st.C.shore v.root)) letters ∧
      v.tree.word (Kt.strand (st.C.shore v.root)) = st.legWord v.tree.legs ∧
      v.tree.DecsIn (decs (st.C.shore v.root)) := by
  intro v hv
  rcases OState.passNext_mem_verts hv with h | rfl
  · exact inv.tree_ok v (dat.mem_other h)
  · exact dat.tree_ok inv laws

include inv dat in
/-- After the pass move, the leaves of all trees are distinct. -/
theorem PassData.leaves_nodup' :
    ((st.passNext Kt pre post v₀ ds T₀ r yf ys).verts.flatMap fun v => v.tree.leaves).Nodup := by
  have h := inv.leaves_nodup
  rw [dat.verts] at h
  show ((pre ++ ⟨v₀, ds, st.passTree Kt T₀ r ys⟩ :: post).flatMap fun v => v.tree.leaves).Nodup
  simp only [List.flatMap_append, List.flatMap_cons] at h ⊢
  rw [OState.passTree_leaves]
  exact h

include inv dat in
/-- After the pass move, every tree carrying a mark is rooted on the left shore. -/
theorem PassData.marks_left : ∀ v ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) → st.C.shore v.root = false := by
  intro v hv hm
  rcases OState.passNext_mem_verts hv with h | rfl
  · exact inv.marks_left v (dat.mem_other h) hm
  · have hm' : Sum.inr markOne ∈ (st.passTree Kt T₀ r ys).items ∨ Sum.inr markTwo ∈ (st.passTree Kt T₀ r ys).items :=
      hm
    rw [OState.passTree_marks, OState.passTree_marks] at hm'
    exact inv.marks_left ⟨v₀, ds, T₀⟩ dat.mem_rec hm'

include inv dat in
/-- After the pass move, every fringe has no leaves, is well formed, has as word the leg word of
    its legs, and has its decoders among those of its shore. -/
theorem PassData.fringe_ok : ∀ e, ∀ f ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).fringes e,
    f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = st.legWord f.2.legs ∧
      f.2.DecsIn (decs f.1) := by
  intro e f hf
  change f ∈ st.passFringes r yf e at hf
  unfold OState.passFringes at hf
  by_cases h₁ : e = st.S.left r
  · rw [h₁, Function.update_self] at hf
    exact absurd hf List.not_mem_nil
  rw [Function.update_of_ne h₁] at hf
  by_cases h₂ : e = st.S.right r
  · rw [h₂, Function.update_self] at hf
    rcases List.mem_append.mp hf with h | h
    · exact inv.fringe_ok _ f h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      dsimp only
      obtain ⟨lv, wf, word, dec⟩ := inv.fringe_ok _ g hg
      have hf' : yf.map st.ltr = (intervalLegs (st.fringes (st.S.left r))).map st.ltr :=
        dat.letters_f.trans (inv.intervalWord_eq _)
      have keep := ltr_renameTo (inv.interval_nodup dat.b_mem) (dat.len_f inv).symm hf'
      refine ⟨by rw [CTree.leaves_mapLegs]; exact lv, (CTree.WF_mapLegs letters _ _).mpr wf, ?_,
        (CTree.DecsIn_mapLegs _ _ _).mpr dec⟩
      rw [CTree.word_mapLegs, word, CTree.legs_mapLegs, OState.legWord, OState.legWord, List.map_map]
      refine List.map_congr_left fun n hn => (keep n ?_).symm
      exact List.mem_flatMap.mpr ⟨g, hg, hn⟩
  · rw [Function.update_of_ne h₂] at hf
    exact inv.fringe_ok e f hf

end Inv

/-! ### The legs and the regions after the pass -/

section Regions

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {v₀ : D} {ds : List D}
  {T₀ : CTree} {r : D} {yf ys : List ℕ} (dat : PassData Kt st pre post v₀ ds T₀ r yf ys)

omit [Fintype D] [DecidableEq D] in
/-- The number of leaf items `k` in an item list is the number of occurrences of `k` among its
    leaves. -/
theorem count_inr_eq (k : ℕ) : ∀ l : List Item, l.count (Sum.inr k) = (l.filterMap Sum.getRight?).count k
  | [] => rfl
  | i :: l => by
      cases i with
      | inl n => simp [count_inr_eq k l, List.filterMap_cons]
      | inr m =>
          by_cases h : m = k
          · subst h; simp [count_inr_eq m l]
          · simp [h, count_inr_eq k l]

omit [Fintype D] [DecidableEq D] in
/-- The legs of a contour with one leaf replaced by a block are the old legs and the legs of the block. -/
theorem perm_itemLegs_replace (k : ℕ) (X : List Item) : ∀ (l : List Item), l.count (Sum.inr k) = 1 →
    (itemLegs (l.flatMap fun i => if i = Sum.inr k then X else [i])).Perm (itemLegs l ++ itemLegs X)
  | [], h => by simp at h
  | i :: l, h => by
      rw [List.flatMap_cons]
      by_cases hi : i = Sum.inr k
      · subst hi
        have h0 : l.count (Sum.inr k) = 0 := by simpa [List.count_cons] using h
        rw [ite_eq_left rfl, flatMap_replace_of_not_mem k X l fun j hj e => by
          rw [e] at hj; exact (List.count_eq_zero.mp h0) hj]
        rw [itemLegs_append, show itemLegs (Sum.inr k :: l) = itemLegs l from rfl]
        exact List.perm_append_comm
      · have h1 : l.count (Sum.inr k) = 1 := by
          rw [List.count_cons] at h
          simpa [hi] using h
        rw [ite_eq_right hi, itemLegs_append, show itemLegs (i :: l) = itemLegs [i] ++ itemLegs l by
          rw [← itemLegs_append]; rfl, List.append_assoc]
        exact (perm_itemLegs_replace k X l h1).append_left _

include inv dat in
/-- **The legs of the tree after the pass** are the old legs, the old legs of the interval and the strip legs. -/
theorem PassData.tree_legs : (st.passTree Kt T₀ r ys).legs.Perm
    (T₀.legs ++ (intervalLegs (st.fringes (st.S.left r)) ++ ys.reverse)) := by
  have hcount : T₀.items.count (Sum.inr (st.cname r)) = 1 := by
    rw [count_inr_eq, ← CTree.leaves_eq_items]
    exact List.count_eq_one_of_mem (dat.leaves_nodup inv) (dat.leaf_k inv)
  rw [CTree.legs_eq_items, CTree.legs_eq_items, OState.passTree, CTree.items_substAt]
  have h := perm_itemLegs_replace (st.cname r) (cornerPassStrip (intervalWord Kt (st.fringes (st.S.left r)))
    (intervalLegs (st.fringes (st.S.left r))) ys (st.cname r)).items T₀.items hcount
  have hX : itemLegs (cornerPassStrip (intervalWord Kt (st.fringes (st.S.left r)))
      (intervalLegs (st.fringes (st.S.left r))) ys (st.cname r)).items =
      intervalLegs (st.fringes (st.S.left r)) ++ ys.reverse := by
    rw [cornerPassStrip_items, itemLegs_append, itemLegs_map_inl,
      show itemLegs (Sum.inr (st.cname r) :: ys.reverse.map Sum.inl) = itemLegs (ys.reverse.map Sum.inl) from rfl,
      itemLegs_map_inl]
  rw [hX] at h
  exact h

include inv dat in
/-- The legs of the state together with the fresh names are distinct. -/
theorem PassData.legs_nodup : (st.legs ++ (yf ++ ys)).Nodup :=
  List.nodup_append.mpr ⟨inv.legs_nodup, dat.nodup, fun n hn m hm e => by
    subst e
    rcases List.mem_append.mp hm with h | h
    · exact (dat.fresh n hn).1 h
    · exact (dat.fresh n hn).2 h⟩

include inv dat in
/-- After the pass move, the object legs are a permutation of the legs. -/
theorem PassData.legs_obj : (st.passNext Kt pre post v₀ ds T₀ r yf ys).objLegs.Perm
    (st.passNext Kt pre post v₀ ds T₀ r yf ys).legs := by
  obtain ⟨preB, postB, L, hB⟩ := dat.face
  have flat : st.blacks.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  have flatEq : st.blacks.flatten = preB.flatten ++ st.S.right r :: st.S.left r :: (L ++ postB.flatten) := by
    rw [hB]; simp
  rw [flatEq] at flat
  obtain ⟨-, ndM, disj⟩ := List.nodup_append.mp flat
  obtain ⟨aNot, ndM'⟩ := List.nodup_cons.mp ndM
  obtain ⟨bNot, -⟩ := List.nodup_cons.mp ndM'
  have keepFL : ∀ x, x ≠ st.S.left r → x ≠ st.S.right r →
      (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs x = st.deco.fringeLegs x := by
    intro x h₁ h₂
    rw [OState.passNext₁_fringeLegs, ite_eq_right h₁, ite_eq_right h₂]
  have fa : (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs (st.S.right r) =
      st.deco.fringeLegs (st.S.right r) ++ yf := by
    rw [OState.passNext₁_fringeLegs, ite_eq_right (dat.a_ne_b inv), ite_eq_left rfl, dat.renamed inv]
  have fb : (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs (st.S.left r) = [] := by
    rw [OState.passNext₁_fringeLegs, ite_eq_left rfl]
  have mapPre : preB.flatten.flatMap (fun e => (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs e) =
      preB.flatten.flatMap (fun e => st.deco.fringeLegs e) :=
    List.flatMap_congr fun x hx => keepFL x (fun e => disj x hx _ (by simp) e) (fun e => disj x hx _ (by simp) e)
  have mapL : L.flatMap (fun e => (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs e) =
      L.flatMap (fun e => st.deco.fringeLegs e) :=
    List.flatMap_congr fun x hx => keepFL x (fun e => bNot (by rw [← e]; exact List.mem_append_left _ hx))
      (fun e => aNot (by rw [← e]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
  have mapPost : postB.flatten.flatMap (fun e => (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs e) =
      postB.flatten.flatMap (fun e => st.deco.fringeLegs e) :=
    List.flatMap_congr fun x hx => keepFL x (fun e => bNot (by rw [← e]; exact List.mem_append_right _ hx))
      (fun e => aNot (by rw [← e]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
  have hT := dat.tree_legs inv
  have old := inv.legs_obj
  rw [List.perm_iff_count] at old hT ⊢
  intro n
  have h₁ := old n
  have h₂ := hT n
  unfold OState.objLegs at h₁ ⊢
  rw [dat.verts, flatEq] at h₁
  change List.count n ((pre ++ ⟨v₀, ds, st.passTree Kt T₀ r ys⟩ :: post).flatMap (fun v => v.tree.legs) ++
    st.blacks.flatten.flatMap (fun e => (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.fringeLegs e) ++
    (treePieces st.pieces).flatMap CTree.legs) = List.count n (st.legs ++ (yf ++ ys))
  rw [flatEq]
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at h₁ h₂ ⊢
  rw [mapPre, mapL, mapPost, fa, fb]
  have hy : st.deco.fringeLegs (st.S.left r) = intervalLegs (st.fringes (st.S.left r)) := rfl
  rw [hy] at h₁
  simp only [List.count_append, List.count_nil, List.count_reverse] at h₁ h₂ ⊢
  omega

omit [Fintype D] [DecidableEq D] in
/-- Mapping the identity over the faces of pieces keeps them. -/
theorem map_mapFace_id : ∀ ps : List (Piece D), ps.map (Piece.mapFace id) = ps
  | [] => rfl
  | P :: ps => by
      rw [List.map_cons, map_mapFace_id ps]
      cases P <;> rfl

include inv dat in
/-- A pass leaves the reading of faces without the passed dart unchanged and inserts the new legs
    into the reading of the face with it. -/
theorem PassData.read_change' {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    (r ∉ L → (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading L = st.deco.reading L) ∧
      (r ∈ L → ∃ A B, st.deco.reading L = A ++ B ∧
        (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading L = A ++ (yf ++ ys.reverse).map Sum.inl ++ B) :=
  dat.readChange inv hL

include inv dat in
/-- **The region maps after the pass are plane.** -/
theorem PassData.region_mem : ∀ w' ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).whites,
    PM.mem ((st.passNext Kt pre post v₀ ds T₀ r yf ys).legWord
      (itemLegs ((st.passNext Kt pre post v₀ ds T₀ r yf ys).deco.reading w'.ds))) w'.R := by
  intro w' hw'
  change w' ∈ st.whites.map (fun w => (⟨w.ds, insertCup yf.head? yf.length
    (itemLegs ((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading w.ds)) w.R⟩ : WRec D)) at hw'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have ch := dat.read_change' inv hL
  have old := inv.region_mem w hw
  have legs := inv.reading_legs hL
  have yfHead : ∀ y, yf.head? = some y → y ∈ yf := fun y hy => by
    cases yf with
    | nil => simp at hy
    | cons y' r => simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; exact List.mem_cons_self
  change PM.mem ((itemLegs ((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading w.ds)).map st.ltr)
    (insertCup yf.head? yf.length (itemLegs ((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading w.ds)) w.R)
  change PM.mem ((itemLegs (st.deco.reading w.ds)).map st.ltr) w.R at old
  by_cases hr : r ∈ w.ds
  · obtain ⟨A, B, h₁, h₂⟩ := ch.2 hr
    rw [h₂]
    rw [h₁] at old legs
    exact mem_insertCup PM dat.letters_f dat.letters_s A B (fun y hy hyA =>
      (dat.fresh y (legs y (by rw [itemLegs_append]; exact List.mem_append_left _ hyA))).1 (yfHead y hy)) old
  · rw [ch.1 hr, insertCup_keep _ _ _ _ (fun y hy hmem => (dat.fresh y (legs y hmem)).1 (yfHead y hy))]
    exact old

include inv dat in
/-- **The inner white faces after the pass keep no mark.** -/
theorem PassData.inner_marks : ∀ w' ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).whites,
    Sum.inr markOne ∉ (st.passNext Kt pre post v₀ ds T₀ r yf ys).deco.reading w'.ds ∧
      Sum.inr markTwo ∉ (st.passNext Kt pre post v₀ ds T₀ r yf ys).deco.reading w'.ds := by
  intro w' hw'
  change w' ∈ st.whites.map (fun w => (⟨w.ds, insertCup yf.head? yf.length
    (itemLegs ((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading w.ds)) w.R⟩ : WRec D)) at hw'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have ch := dat.read_change' inv hL
  obtain ⟨n1, n2⟩ := inv.inner_marks w hw
  change Sum.inr markOne ∉ (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading w.ds ∧
    Sum.inr markTwo ∉ (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading w.ds
  by_cases hr : r ∈ w.ds
  · obtain ⟨A, B, h₁, h₂⟩ := ch.2 hr
    rw [h₂]
    rw [h₁] at n1 n2
    have noMark : ∀ k : ℕ, Sum.inr k ∉ (yf ++ ys.reverse).map (Sum.inl : ℕ → Item) := by simp
    simp only [List.mem_append, not_or] at n1 n2 ⊢
    exact ⟨⟨⟨n1.1, noMark _⟩, n1.2⟩, ⟨⟨n2.1, noMark _⟩, n2.2⟩⟩
  · rw [ch.1 hr]
    exact ⟨n1, n2⟩

include inv dat in
/-- The pass move keeps every mark of a piece reading. -/
theorem PassData.pieceReading_marks {P : Piece D} (hP : P ∈ st.pieces) {k : ℕ}
    (hk : Sum.inr k ∈ st.deco.pieceReading P) :
    Sum.inr k ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).deco.pieceReading P := by
  cases P with
  | face L =>
      have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ (mem_facePieces hP)
      have ch := dat.read_change' inv hL
      change Sum.inr k ∈ st.deco.reading L at hk
      change Sum.inr k ∈ (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading L
      by_cases hr : r ∈ L
      · obtain ⟨A, B, h₁, h₂⟩ := ch.2 hr
        rw [h₂]
        rw [h₁] at hk
        simp only [List.mem_append] at hk ⊢
        (first | (clear * -; tauto) | tauto)
      · rw [ch.1 hr]
        exact hk
  | tree m t => exact hk

include inv dat in
/-- After the pass move there is either one piece, whose reading contains both marks, or two
    pieces, the first containing the first mark and the second the second mark. -/
theorem PassData.pieces_shape :
    (∃ P, (st.passNext Kt pre post v₀ ds T₀ r yf ys).pieces = [P] ∧
      Sum.inr markOne ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.passNext Kt pre post v₀ ds T₀ r yf ys).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.passNext Kt pre post v₀ ds T₀ r yf ys).deco.pieceReading P₂ := by
  rcases inv.pieces_shape with ⟨P, hP, h1, h2⟩ | ⟨P₁, P₂, hP, h1, h2⟩
  · have mem : P ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
    exact .inl ⟨P, hP, dat.pieceReading_marks inv mem h1, dat.pieceReading_marks inv mem h2⟩
  · have mem₁ : P₁ ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
    have mem₂ : P₂ ∈ st.pieces := by rw [hP]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact .inr ⟨P₁, P₂, hP, dat.pieceReading_marks inv mem₁ h1, dat.pieceReading_marks inv mem₂ h2⟩

include inv dat in
/-- **The outer reading after the pass**: kept when `r` lies on no outer face, the cup block inserted when it does. -/
theorem PassData.outer_change :
    (r ∉ (facePieces st.pieces).flatten →
      (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading = st.frame.outerReading) ∧
    (r ∈ (facePieces st.pieces).flatten → ∃ A B, st.frame.outerReading = A ++ B ∧
      (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading = A ++ (yf ++ ys.reverse).map Sum.inl ++ B) := by
  have hnd : (facePieces st.pieces).flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append] at h
    exact (List.nodup_append.mp h).2.1
  have hshape : (∃ P, st.frame.pieces = [P] ∧ Sum.inr markOne ∈ st.frame.dc.pieceReading P) ∨
      ∃ P₁ P₂, st.frame.pieces = [P₁, P₂] ∧ Sum.inr markOne ∈ st.frame.dc.pieceReading P₁ ∧
        Sum.inr markTwo ∈ st.frame.dc.pieceReading P₂ := by
    rcases inv.pieces_shape with ⟨P, hP, h1, -⟩ | ⟨P₁, P₂, hP, h1, h2⟩
    · exact Or.inl ⟨P, hP, h1⟩
    · exact Or.inr ⟨P₁, P₂, hP, h1, h2⟩
  exact outerReading_m2 (fr := st.frame) (fr' := (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame) (tr := id)
    (fun x hx => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩)
    (map_mapFace_id st.pieces).symm
    (fun L hL => dat.readChange inv (List.mem_append_right _ hL)) hnd hshape

include inv dat in
/-- **The outer content after the pass is plane**: with one piece split at the second mark, with two pieces whole. -/
theorem PassData.outer_ok : (st.passNext Kt pre post v₀ ds T₀ r yf ys).OuterPlane Kt PM := by
  have hread := dat.outer_change inv
  have legs := inv.outer_legs
  have yfHead : ∀ y, yf.head? = some y → y ∈ yf := fun y hy => by
    cases yf with
    | nil => simp at hy
    | cons y' r => simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; exact List.mem_cons_self
  have hnew : (st.passNext Kt pre post v₀ ds T₀ r yf ys).frame.outerReading =
      (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading := rfl
  have hmap : (st.passNext Kt pre post v₀ ds T₀ r yf ys).outerMap = insertCup yf.head? yf.length
      (itemLegs (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading) st.outerMap := rfl
  have old := inv.outer_ok
  unfold OState.OuterPlane at old ⊢
  have hp : (st.passNext Kt pre post v₀ ds T₀ r yf ys).pieces = st.pieces := rfl
  rw [hp]
  rcases inv.pieces_shape with ⟨P, hP, -, -⟩ | ⟨P₁, P₂, hP, -, -⟩
  · simp only [hP] at old ⊢
    obtain ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩ := old
    rw [hnew, hmap]
    change ∃ (k' : ℕ) (g₁' g₂' : List ℕ → ℂ),
      k' = (itemLegs ((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading.takeWhile
        fun x => decide (x ≠ Sum.inr markTwo))).length ∧
      PM.mem (((itemLegs (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading).take k').map st.ltr) g₁' ∧
      PM.mem (((itemLegs (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading).drop k').map st.ltr) g₂' ∧
      ∀ l, insertCup yf.head? yf.length (itemLegs (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading)
        st.outerMap l = g₁' (l.take k') * g₂' (l.drop k')
    change PM.mem (((itemLegs st.frame.outerReading).take k).map st.ltr) g₁ at h₁
    change PM.mem (((itemLegs st.frame.outerReading).drop k).map st.ltr) g₂ at h₂
    by_cases hr : r ∈ (facePieces st.pieces).flatten
    · obtain ⟨A, B, e₁, e₂⟩ := hread.2 hr
      rw [e₂]
      rw [e₁] at hk h₁ h₂ legs
      exact split_insertCup PM dat.letters_f dat.letters_s A B (fun y hy hyA =>
        (dat.fresh y (legs y (by rw [itemLegs_append]; exact List.mem_append_left _ hyA))).1 (yfHead y hy))
        hk h₁ h₂ hR
    · rw [hread.1 hr]
      refine ⟨k, g₁, g₂, hk, h₁, h₂, fun l => ?_⟩
      rw [insertCup_keep _ _ _ _ (fun y hy hmem => (dat.fresh y (legs y hmem)).1 (yfHead y hy))]
      exact hR l
  · simp only [hP] at old ⊢
    rw [hnew, hmap]
    change PM.mem ((itemLegs (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading).map st.ltr)
      (insertCup yf.head? yf.length (itemLegs (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading)
        st.outerMap)
    change PM.mem ((itemLegs st.frame.outerReading).map st.ltr) st.outerMap at old
    by_cases hr : r ∈ (facePieces st.pieces).flatten
    · obtain ⟨A, B, e₁, e₂⟩ := hread.2 hr
      rw [e₂]
      rw [e₁] at old legs
      exact mem_insertCup PM dat.letters_f dat.letters_s A B (fun y hy hyA =>
        (dat.fresh y (legs y (by rw [itemLegs_append]; exact List.mem_append_left _ hyA))).1 (yfHead y hy)) old
    · rw [hread.1 hr, insertCup_keep _ _ _ _ (fun y hy hmem => (dat.fresh y (legs y hmem)).1 (yfHead y hy))]
      exact old

include dat in
/-- The pass move keeps the marked piece. -/
theorem PassData.markedP : (st.passNext Kt pre post v₀ ds T₀ r yf ys).markedP = st.markedP := by
  funext d
  apply propext
  unfold OState.markedP
  constructor
  · rintro ⟨v, hv, hd, hm⟩
    rcases OState.passNext_mem_verts hv with h | rfl
    · exact ⟨v, dat.mem_other h, hd, hm⟩
    · have hm' : Sum.inr markOne ∈ (st.passTree Kt T₀ r ys).items ∨
          Sum.inr markTwo ∈ (st.passTree Kt T₀ r ys).items := hm
      rw [OState.passTree_marks, OState.passTree_marks] at hm'
      exact ⟨_, dat.mem_rec, hd, hm'⟩
  · rintro ⟨v, hv, hd, hm⟩
    rw [dat.verts] at hv
    rcases List.mem_append.mp hv with h | h
    · exact ⟨v, List.mem_append_left _ h, hd, hm⟩
    rcases List.mem_cons.mp h with rfl | h
    · have hm' : Sum.inr markOne ∈ T₀.items ∨ Sum.inr markTwo ∈ T₀.items := hm
      rw [← OState.passTree_marks (Kt := Kt) (st := st) (T₀ := T₀) (r := r) (ys := ys) markOne,
        ← OState.passTree_marks (Kt := Kt) (st := st) (T₀ := T₀) (r := r) (ys := ys) markTwo] at hm'
      exact ⟨⟨v₀, ds, st.passTree Kt T₀ r ys⟩, List.mem_append_right _ List.mem_cons_self, hd, hm'⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_cons_of_mem _ h), hd, hm⟩

include inv dat in
/-- **The invariant after the pass** (Theorem 14.10). -/
theorem StateInv.passNext (laws : KitLaws Kt letters decs) :
    StateInv Kt letters decs PM (st.passNext Kt pre post v₀ ds T₀ r yf ys) where
  records := by
    have h := inv.records
    have hv : (st.passNext Kt pre post v₀ ds T₀ r yf ys).verts.map (fun v => (v.root, v.ds)) =
        st.verts.map (fun v => (v.root, v.ds)) := by
      show (pre ++ ⟨v₀, ds, st.passTree Kt T₀ r ys⟩ :: post).map _ = _
      rw [dat.verts]
      simp
    have hw : (st.passNext Kt pre post v₀ ds T₀ r yf ys).whites.map (·.ds) = st.whites.map (·.ds) := by
      show (st.whites.map fun w => (⟨w.ds, insertCup yf.head? yf.length
        (itemLegs ((st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).deco.reading w.ds)) w.R⟩ : WRec D)).map (·.ds) = _
      rw [List.map_map]
      rfl
    rw [← hv, ← hw] at h
    exact h
  cname_inj := inv.cname_inj
  cname_mark := inv.cname_mark
  corners := inv.corners
  items := dat.items inv
  seg_items := PassData.seg_items inv
  tree_ok := dat.tree_ok' inv laws
  leaves_nodup := dat.leaves_nodup' inv
  marks_left := dat.marks_left inv
  fringe_ok := dat.fringe_ok inv
  piece_ok := inv.piece_ok
  legs_nodup := dat.legs_nodup inv
  legs_obj := dat.legs_obj inv
  region_mem := dat.region_mem inv
  inner_marks := dat.inner_marks inv
  pieces_shape := dat.pieces_shape inv
  outer_ok := dat.outer_ok inv
  sel := by
    show OpenSelectorData st.S st.C st.OuterP (st.passNext Kt pre post v₀ ds T₀ r yf ys).markedP
    rw [dat.markedP]
    exact inv.sel

end Regions

/-! ### The pass as a step of the state -/

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {v₀ : D} {ds : List D}
  {T₀ : CTree} {r : D} {yf ys : List ℕ} (dat : PassData Kt st pre post v₀ ds T₀ r yf ys)

omit [Fintype D] [DecidableEq D] in
/-- A function constant along the steps of a chain is constant on the chain. -/
theorem StepChain.const {f : D → D} {sh : D → Bool} (hf : ∀ x, sh (f x) = sh x) :
    ∀ {l : List D} {x : D}, StepChain f (x :: l) → ∀ y ∈ l, sh y = sh x
  | [], _, _, y, hy => absurd hy List.not_mem_nil
  | z :: l, x, h, y, hy => by
      have hz : f x = z := h.1
      have ih := StepChain.const hf (l := l) (x := z) h.2
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [← hz, hf]
      · rw [ih y hy, ← hz, hf]

include inv dat in
/-- The corner `r` lies on the shore of the root of its vertex. -/
theorem PassData.shore_r : st.C.shore r = st.C.shore v₀ := by
  have cyc : IsCycleList st.S.left⁻¹ (v₀ :: ds) :=
    inv.records.vertCycle (v₀, ds) (List.mem_map.mpr ⟨_, dat.mem_rec, rfl⟩)
  have chain : StepChain (⇑(st.S.left⁻¹)) (v₀ :: ds) := stepChain_of_step _ fun i hi => by
    have h := cyc.2.2 i (by omega)
    have e : (i + 1) % (v₀ :: ds).length = i + 1 := Nat.mod_eq_of_lt hi
    simp only [e] at h
    exact h
  refine StepChain.const (fun x => ?_) chain r dat.mem
  have h := st.C.shoreAtVertex (st.S.left⁻¹ x)
  have e : st.S.left (st.S.left⁻¹ x) = x := by simp
  rw [e] at h
  exact h.symm

include inv in
/-- The word of the fringes of an edge is a word of the listed letters. -/
theorem StateInv.onWord_interval (laws : KitLaws Kt letters decs) (e : D) :
    MagicBlocks.OnWord letters (intervalWord Kt (st.fringes e)) := by
  intro x hx
  obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨-, fwf, -, fdec⟩ := inv.fringe_ok _ f hf
  exact CTree.onWord_word laws f.1 f.2 fwf fdec x hx

include inv in
/-- The fringes of an edge are good. -/
theorem StateInv.good_interval (e : D) : GoodFringes Kt letters (st.fringes e) := fun f hf =>
  ⟨(inv.fringe_ok _ f hf).1, (inv.fringe_ok _ f hf).2.1⟩

include inv dat in
/-- **The names of the pass.** -/
def PassData.names : M2Names Kt st.ltr (st.fringes (st.S.left r)) T₀ where
  yf := yf
  ys := ys
  len_f := dat.len_f inv
  len_s := dat.len_s inv
  nodup := by
    rw [List.append_assoc]
    refine List.nodup_append.mpr ⟨inv.interval_nodup dat.b_mem, dat.nodup, fun n hn n' hn' e => ?_⟩
    subst e
    have := dat.fresh n (inv.fringe_legs dat.b_mem n hn)
    rcases List.mem_append.mp hn' with h | h
    · exact this.1 h
    · exact this.2 h
  fresh_x := fun n hn => dat.fresh n (inv.tree_legs dat.mem_rec n hn)
  dims_f := by
    have := congrArg (List.map Prod.fst) dat.letters_f
    simp only [List.map_map] at this
    exact this
  dims_s := by
    calc ys.map (fun n => (st.ltr n).1) = (ys.map st.ltr).map Prod.fst := by
          simp only [List.map_map, Function.comp_def]
      _ = ((intervalWord Kt (st.fringes (st.S.left r))).map flipLetter).map Prod.fst := by rw [dat.letters_s]
      _ = (intervalWord Kt (st.fringes (st.S.left r))).map Prod.fst := by
          simp only [List.map_map, Function.comp_def, flipLetter]

include inv dat in
/-- **The pass is a step of the state** (`PassStep`, for Theorem 14.10). -/
theorem PassData.exists_step :
    ∃ step : PassStep Kt (st.C.shore r) st.frame (st.passNext Kt pre post v₀ ds T₀ r yf ys).frame,
      step.b = st.S.left r := by
  obtain ⟨preB, postB, L, hB⟩ := dat.face
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  have flat : st.blacks.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  have flatEq : st.blacks.flatten = preB.flatten ++ st.S.right r :: st.S.left r :: (L ++ postB.flatten) := by
    rw [hB]; simp
  have flat' := flat
  rw [flatEq] at flat'
  obtain ⟨-, ndM, disj⟩ := List.nodup_append.mp flat'
  obtain ⟨aNot, ndM'⟩ := List.nodup_cons.mp ndM
  obtain ⟨bNot, -⟩ := List.nodup_cons.mp ndM'
  have rds : r ∉ v₀ :: ds → False := fun h => h (List.mem_cons_of_mem _ dat.mem)
  have v₀r : v₀ ≠ r := fun e => (List.nodup_cons.mp (inv.vert_nodup dat.mem_rec)).1 (e ▸ dat.mem)
  have hlen : yf.length = ys.length := (dat.len_f inv).trans (dat.len_s inv).symm
  have yfHead : ∀ y, yf.head? = some y → y ∈ yf := fun y hy => by
    cases yf with
    | nil => simp at hy
    | cons y' r => simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; exact List.mem_cons_self
  -- the regions
  have hregion : ∀ κ ℓ ℓ' : ℕ → ℕ, (∀ n, n ∉ yf ++ ys → ℓ' n = ℓ n) →
      (st.passNext Kt pre post v₀ ds T₀ r yf ys).frame.regionProd ℓ' *
        (st.passNext Kt pre post v₀ ds T₀ r yf ys).frame.outerVal Kt κ ℓ' =
      st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ * joinVal yf ys ℓ' := by
    intro κ ℓ ℓ' hℓ
    have hndW : (st.whites.flatMap (·.ds)).Nodup := by
      have h := inv.records.faceNodup
      rw [List.flatten_append, List.flatten_append] at h
      have h' := (List.nodup_append.mp (List.nodup_append.mp h).1).2.1
      rw [List.flatMap_def]
      simpa [List.map_map] using h'
    have hin := regionProd_m2 (fr := st.frame) (fr' := (st.passNext Kt pre post v₀ ds T₀ r yf ys).frame)
      (tr := id) (ra := r) yf ys hlen rfl
      (fun w hw => dat.readChange inv (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))
      (fun w hw n hn => dat.fresh n (inv.reading_legs (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)) n hn))
      hndW ℓ ℓ' hℓ
    have hout := outerVal_m2 Kt (fr := st.frame) (fr' := (st.passNext Kt pre post v₀ ds T₀ r yf ys).frame)
      (tr := id) (ra := r) yf ys hlen (map_mapFace_id st.pieces).symm rfl (dat.outer_change inv)
      (fun n hn => dat.fresh n (inv.outer_legs n hn))
      (fun P hP m t hPt n hn => dat.fresh n (inv.piece_legs (hPt ▸ hP) n hn)) κ ℓ ℓ' hℓ
    refine regions_m2 Kt yf ys κ ℓ ℓ' hin hout ?_
    -- the dart `r` lies on exactly one white face
    have hwhite : st.C.faceColour r = false := by
      have h₁ := st.C.colourAcrossEdge (st.S.right r)
      rw [inv' r] at h₁
      have h₂ : st.C.faceColour (st.S.right r) = true := by
        obtain ⟨L', hL'⟩ := dat.face_mem
        exact (inv.records.blackCycle _ hL').2 _ List.mem_cons_self
      rw [h₂] at h₁
      exact h₁
    have hnd := inv.records.faceNodup
    have cover := inv.records.face_cover r
    simp only [List.flatten_append, List.mem_append] at cover
    rw [List.flatten_append, List.flatten_append] at hnd
    constructor
    · rintro ⟨w, hw, hrw⟩ hro
      have hw' : r ∈ (st.whites.map (·.ds)).flatten := List.mem_flatten.mpr ⟨w.ds, List.mem_map.mpr ⟨w, hw, rfl⟩, hrw⟩
      exact (List.nodup_append.mp hnd).2.2 r (List.mem_append_right _ hw') r hro rfl
    · intro hro
      rcases cover with (h | h) | h
      · exfalso
        obtain ⟨L', hL', hr'⟩ := List.mem_flatten.mp h
        have := (inv.records.blackCycle L' hL').2 r hr'
        rw [hwhite] at this
        exact absurd this (by decide)
      · obtain ⟨L', hL', hr'⟩ := List.mem_flatten.mp h
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL'
        exact ⟨w, hw, hr'⟩
      · exact absurd h hro
  refine ⟨{
    pre := pre
    post := post
    v₀ := v₀
    ds := ds
    T₀ := T₀
    r := r
    a := st.S.right r
    b := st.S.left r
    L := L
    preB := preB
    postB := postB
    nm := dat.names inv
    verts := dat.verts
    verts' := rfl
    blacks := hB
    blacks' := rfl
    right_a := inv' r
    shore_r := rfl
    shore_v := (dat.shore_r inv).symm
    right' := rfl
    shore' := rfl
    cname' := rfl
    fringes' := rfl
    a_ne_b := dat.a_ne_b inv
    corners' := rfl
    cornersNodup := inv.corners_nodup
    k_corner := inv.cname_mem_corners dat.black
    root_corner := inv.cname_mem_corners (inv.root_black dat.mem_rec)
    legs' := rfl
    ltr_old := fun _ _ => rfl
    y_legs := inv.fringe_legs dat.b_mem
    y_dims := by
      have := congrArg (List.map Prod.fst) (inv.intervalWord_eq (st.S.left r))
      simp only [OState.legWord, List.map_map] at this
      exact this.symm
    leaf_k := dat.leaf_k inv
    leaves_nodup := dat.leaves_nodup inv
    root_k := fun e => v₀r (inv.cname_inj _ _ (inv.root_black dat.mem_rec) dat.black e)
    next_k := fun e => dat.a_ne_b inv (by
      have h := inv.cname_inj _ _ (inv.right_black ⟨_, (dat.face_mem).choose_spec, List.mem_cons_of_mem _
        List.mem_cons_self⟩) dat.black e
      have h' := congrArg st.S.right h
      rw [inv'] at h'
      exact h'.symm)
    fringe_leaves := fun e f hf => (inv.fringe_ok e f hf).1
    rest_verts := by
      intro v hv
      have vMem := dat.mem_other hv
      have notR : r ∉ v.root :: v.ds := fun h => dat.disjoint inv hv h (List.mem_cons_of_mem _ dat.mem)
      refine ⟨fun k hk => inv.leaf_ne vMem hk dat.black (fun h => notR (List.mem_cons_of_mem _ h)),
        fun e => notR (by rw [inv.cname_inj _ _ (inv.root_black vMem) dat.black e]; exact List.mem_cons_self),
        fun n hn => dat.fresh n (inv.tree_legs vMem n hn)⟩
    rest_host := by
      intro e he
      have eMid : e ∈ preB.flatten ∨ e ∈ L ++ postB.flatten := by
        rcases he with h | ⟨L', hL', h⟩
        · exact .inr (List.mem_append_left _ h)
        · rcases List.mem_append.mp hL' with h' | h'
          · exact .inl (List.mem_flatten.mpr ⟨L', h', h⟩)
          · exact .inr (List.mem_append_right _ (List.mem_flatten.mpr ⟨L', h', h⟩))
      have eFlat : e ∈ st.blacks.flatten := by
        rw [flatEq]
        rcases eMid with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      have neA : e ≠ st.S.right r := by
        rintro rfl
        rcases eMid with h | h
        · exact disj _ h _ List.mem_cons_self rfl
        · exact aNot (List.mem_cons_of_mem _ h)
      have neB : e ≠ st.S.left r := by
        rintro rfl
        rcases eMid with h | h
        · exact disj _ h _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        · exact bNot h
      have eBlack : st.black (st.S.right e) = true := inv.right_black (List.mem_flatten.mp eFlat)
      refine ⟨fun h => neA ?_, neA, neB, fun n hn => dat.fresh n (inv.fringe_legs eFlat n hn)⟩
      have h' := congrArg st.S.right (inv.cname_inj _ _ eBlack dat.black h)
      rw [inv' e] at h'
      exact h'
    legs_a := fun n hn => dat.fresh n (inv.fringe_legs dat.a_mem n hn)
    outer_colours := by
      intro κ ℓ c
      show (st.pieces.map fun P => pieceVal Kt P (Function.update κ (st.cname r) c) ℓ).prod *
          st.outerMap ((itemLegs st.frame.outerReading).map ℓ) =
        (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod * st.outerMap ((itemLegs st.frame.outerReading).map ℓ)
      congr 2
      refine List.map_congr_left fun P hP => ?_
      cases P with
      | face L' => rfl
      | tree m t =>
        obtain ⟨hm, hleaves, -⟩ := inv.piece_ok m t hP
        have kk : ∀ k, (k = markOne ∨ k = markTwo) → Function.update κ (st.cname r) c k = κ k := by
          intro k hk
          have n1 : k ≠ st.cname r := by
            rcases hk with rfl | rfl
            · exact fun e => (inv.cname_mark r dat.black).1 e.symm
            · exact fun e => (inv.cname_mark r dat.black).2 e.symm
          rw [Function.update_of_ne n1]
        show t.val (Kt.strand false) _ _ ℓ = t.val (Kt.strand false) (κ m) κ ℓ
        rw [kk m hm]
        exact CTree.val_congr_colours t _ ℓ fun k hk => kk k (hleaves k hk)
    region := hregion }, rfl⟩

include inv dat in
/-- **The pass keeps the value** (Section 14), when the leaves of the interval pass the corners of the
shore of `r`. -/
theorem OState.value_passNext (laws : KitLaws Kt letters decs)
    (pass : LeavesPass (H := Kt.H) (st.C.shore r) Kt.dim (Kt.pass (st.C.shore r))
      ((st.fringes (st.S.left r)).map (toFringe Kt))) (m₁ m₂ : ℕ) :
    (st.passNext Kt pre post v₀ ds T₀ r yf ys).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  obtain ⟨step, hb⟩ := dat.exists_step inv
  have good := inv.good_interval (st.S.left r)
  have hold := inv.onWord_interval laws (st.S.left r)
  rw [← hb] at good hold pass
  exact (step.value_eq laws.hadamard laws.q_ne (laws.mate _) good hold pass m₁ m₂).symm

end Step

/-! ### The pass from any state -/

section Any

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {v₀ : D} {ds : List D}
  {T₀ : CTree} {r : D}

include inv in
/-- **The pass of a black corner from any state** (Theorem 14.10): for a black corner `r` of a vertex other than its
root, with `right r ≠ left r` and no face of one edge at `left r`, names for the pass exist in the normal form for the
pass at `r`; the pass keeps the invariant, and keeps the value when the leaves of the interval pass the corners of the
shore of `r`. -/
theorem StateInv.exists_pass (laws : KitLaws Kt letters decs) (hf : Supply st.ltr)
    (hv : st.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post) (hr : r ∈ ds) (hbr : st.black r = true)
    (hne : st.S.right r ≠ st.S.left r) (hloop : st.S.left (st.S.left r) ≠ st.S.right (st.S.left r)) :
    ∃ yf ys, PassData Kt (st.passNorm r) pre post v₀ ds T₀ r yf ys ∧
      StateInv Kt letters decs PM ((st.passNorm r).passNext Kt pre post v₀ ds T₀ r yf ys) ∧
      (LeavesPass (H := Kt.H) (st.C.shore r) Kt.dim (Kt.pass (st.C.shore r))
          ((st.fringes (st.S.left r)).map (toFringe Kt)) → ∀ m₁ m₂ : ℕ,
        ((st.passNorm r).passNext Kt pre post v₀ ds T₀ r yf ys).value Kt m₁ m₂ = st.value Kt m₁ m₂) := by
  have inv₁ := inv.passNorm r
  have hmem : (⟨v₀, ds, T₀⟩ : VRec D) ∈ st.verts := by rw [hv]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨preB, postB, L, hB⟩ := inv.passNorm_face r hbr hne
  have bMem : st.S.left r ∈ (st.passNorm r).blacks.flatten := by
    rw [hB]; simp
  obtain ⟨nm, avoid, hf', hs'⟩ := M2Names.exists_of_supply (Kt := Kt) (letters := letters) hf T₀ st.legs
    (fun f h => ⟨(inv.fringe_ok _ f h).1, (inv.fringe_ok _ f h).2.1⟩) (inv₁.interval_nodup bMem)
  have dat : PassData Kt (st.passNorm r) pre post v₀ ds T₀ r nm.yf nm.ys :=
    { verts := hv
      mem := hr
      black := hbr
      face := ⟨preB, postB, L, hB⟩
      loop := hloop
      white := OState.passNorm_white r
      letters_f := hf'
      letters_s := hs'
      nodup := by
        have := nm.nodup
        rw [List.append_assoc] at this
        exact (List.nodup_append.mp this).2.1
      fresh := avoid }
  exact ⟨nm.yf, nm.ys, dat, inv₁.passNext dat laws, fun pass m₁ m₂ =>
    (OState.value_passNext inv₁ dat laws pass m₁ m₂).trans (OState.value_passNorm inv r m₁ m₂)⟩

end Any

end SymPlGH.Decision.Even.Open
