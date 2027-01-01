module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyMarkOrigins
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyPlacement

/-!
# Exact mark words at one checkerboard body seam

The split word precedes the first head word and all tail words.
On the right, the head and the tail occupy disjoint addresses.
Every marked origin is read by the original ordered list.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Record.CheckerboardBodyWire

private theorem findOrigin_spec {V X : Type} {f : V → X} (unique : Function.Injective f)
    {x : X} {origin : Option V} (hit : ∀ v, origin = some v ↔ f v = x) :
    findOrigin f x = origin := by
  cases origin with
  | none =>
    apply (findOrigin_none f x).mpr
    intro v read
    cases (hit v).mpr read
  | some v => exact (findOrigin_some f unique x v).mpr ((hit v).mp rfl)

private theorem findOrigin_postcompose {V W X : Type} {f : V → W} {g : W → X}
    (unique : Function.Injective f) (uniqG : Function.Injective g) (z : W) :
    findOrigin (g ∘ f) (g z) = findOrigin f z :=
  findOrigin_spec (uniqG.comp unique) (fun v =>
    (findOrigin_some f unique z v).trans (uniqG.eq_iff).symm)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)
    {n : ℕ}

private abbrev headImage (v : HeadWire ⊕ HeadPrivate D) : RightVertex D n :=
  v.map Sum.inl Sum.inl

private abbrev tailImage (v : BodyVertex D n) : RightVertex D n :=
  v.map Sum.inr Sum.inr

private theorem right_cases (v : RightVertex D n) :
    (∃ h, v = headImage D h) ∨ (∃ t, v = tailImage D t) := by
  rcases v with (h|t) | (h|t)
  · exact Or.inl ⟨.inl h,rfl⟩
  · exact Or.inr ⟨.inl t,rfl⟩
  · exact Or.inl ⟨.inr h,rfl⟩
  · exact Or.inr ⟨.inr t,rfl⟩

private def rightWord : (right : Bool) → RightVertex D n → FieldWord P right
  | false => rightLeftWord D n
  | true => rightRightWord D n

private theorem rightWord_head (right : Bool) (v : HeadWire ⊕ HeadPrivate D) :
    rightWord D (n := n) right (headImage D v) =
      fieldWord (headAtom D).input right ((headAddresses D).symm v) := by
  cases right <;> cases v <;> rfl

private theorem rightWord_tail (right : Bool) (v : BodyVertex D n) :
    rightWord D (n := n) right (tailImage D v) = bodyFieldWord D n right v := by
  cases right <;> cases v <;> rfl

private abbrev headOrigin (n : ℕ) := headAddress D n ∘ headAddresses D
private abbrev tailOrigin (c : BodyCoupon n) := tailAddress D n ∘ localAddress D n c

private theorem head_contribution (right : Bool) (x : BodyVertex D (n+1)) :
    contribution D (n+1) (firstHeadCoupon n) right x =
      (findOrigin (headOrigin D n) x).elim [] (fieldWord (headAtom D).input right) :=
  contribution_transport D _ _ right x (headAtom D).input (firstHeadCopy D n) _
    ((headAddress_injective D n).comp (headAddresses D).injective) (fun v => (headAddress_local D n v).symm)

private theorem tail_contribution (right : Bool) (x : BodyVertex D (n+1)) (c : BodyCoupon n) :
    contribution D (n+1) (advanceCoupon c) right x =
      (findOrigin (tailOrigin D c) x).elim [] (fieldWord ((bodyNative D n).input c) right) :=
  contribution_transport D _ _ right x ((bodyNative D n).input c) (advanceLocalIncidence D c) _
    ((tailAddress_injective D n).comp (localAddress_injective D n c)) (fun v => (tailAddress_local D n c v).symm)

private theorem right_contribution (right : Bool) (x : BodyVertex D (n+1)) :
    contribution D (n+1) (firstHeadCoupon n) right x ++
      bodyWord n (fun c => contribution D (n+1) (advanceCoupon c) right x) =
      (findOrigin (rightAddress D n) x).elim [] (rightWord D right) := by
  rw [head_contribution]
  simp_rw [tail_contribution]
  rcases origin : findOrigin (rightAddress D n) x with _ | z
  · have absent := (findOrigin_none (rightAddress D n) x).mp origin
    have h : findOrigin (headOrigin D n) x = none :=
      (findOrigin_none _ _).mpr (fun v => absent (headImage D (headAddresses D v)))
    have t (c : BodyCoupon n) : findOrigin (tailOrigin D c) x = none :=
      (findOrigin_none _ _).mpr (fun v => absent (tailImage D (localAddress D n c v)))
    simp only [h,t,Option.elim_none,List.nil_append,bodyWord_empty]
  · have pos := (findOrigin_some _ (rightAddress_injective D n) x z).mp origin
    subst x
    rcases right_cases D z with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · change (findOrigin (headOrigin D n) (headAddress D n v)).elim [] _ ++
        bodyWord n (fun c => (findOrigin (tailOrigin D c) (headAddress D n v)).elim [] _) =
        rightWord D right (headImage D v)
      have h : findOrigin (headOrigin D n) (headAddress D n v) = some ((headAddresses D).symm v) :=
        (findOrigin_some _ ((headAddress_injective D n).comp (headAddresses D).injective) _ _).mpr
          (congrArg (headAddress D n) ((headAddresses D).apply_symm_apply v))
      have t (c : BodyCoupon n) : findOrigin (tailOrigin D c) (headAddress D n v) = none :=
        (findOrigin_none _ _).mpr (fun w => (headAddress_ne_tail D n v (localAddress D n c w)).symm)
      simp only [h,t,Option.elim_some,Option.elim_none,bodyWord_empty,List.append_nil,rightWord_head]
    · change (findOrigin (headOrigin D n) (tailAddress D n v)).elim [] _ ++
        bodyWord n (fun c => (findOrigin (tailOrigin D c) (tailAddress D n v)).elim [] _) =
        rightWord D right (tailImage D v)
      have h : findOrigin (headOrigin D n) (tailAddress D n v) = none :=
        (findOrigin_none _ _).mpr (fun w => headAddress_ne_tail D n (headAddresses D w) v)
      have t (c : BodyCoupon n) : findOrigin (tailOrigin D c) (tailAddress D n v) =
          findOrigin (localAddress D n c) v :=
        findOrigin_postcompose (localAddress_injective D n c) (tailAddress_injective D n) v
      simp only [h,t,Option.elim_none,List.nil_append,rightWord_tail]
      exact (bodyFieldWord_contributions D n right v).symm

variable (C : BodyIncidenceChart D n)
abbrev B_nativeCheckerboardBodyStepMarks := placedBodyStep D C
abbrev splitNumber := (splitAtom D n).seamPieceNumber (a := 2) (b := 4)
abbrev rightNumbered := (rightTurn D n).seamPieceNumber (a := 3+checkerboardSiteArity n) (b := 4)

private theorem split_contribution (right : Bool) (x : BodyVertex D (n+1)) :
    contribution D (n+1) (splitCoupon n) right x =
      ((B_nativeCheckerboardBodyStepMarks D C).leftOrigin x).elim [] (fun p => fieldWord (splitAtom D n).input right (splitNumber D p)) := by
  let addr := splitAddress D n ∘ (splitNumber D (n := n)).symm
  have localRead (v : (splitAtom D n).OldVertex) :
      localAddress D (n+1) (splitCoupon n) ((splitCopy D n).incidence.vertex v) = addr v := by
    change _ = splitAddress D n ((splitNumber D (n := n)).symm v)
    rw [splitAddress_local,Equiv.apply_symm_apply]
  rw [contribution_transport D _ _ right x (splitAtom D n).input (splitCopy D n) addr
    ((splitAddress_injective D n).comp (splitNumber D (n := n)).symm.injective) localRead]
  have lift (p : SplitVertex D n) : addr (splitNumber D p) = (B_nativeCheckerboardBodyStepMarks D C).left p := by
    change splitAddress D n ((splitNumber D (n := n)).symm (splitNumber D p)) = _
    rw [Equiv.symm_apply_apply,placedBodyStep_left]
  rw [findOrigin_transport (B_nativeCheckerboardBodyStepMarks D C).left (B_nativeCheckerboardBodyStepMarks D C).left.injective addr (splitNumber D) lift,
    findOrigin_spec (B_nativeCheckerboardBodyStepMarks D C).left.injective ((B_nativeCheckerboardBodyStepMarks D C).leftOrigin_eq_some x)]
  cases (B_nativeCheckerboardBodyStepMarks D C).leftOrigin x <;> rfl

private theorem optionWord_map {U V M : Type} (selected : Option U) (f : U → V)
    (old : V → List M) (word : U → List M) (read : ∀ p, old (f p) = word p) :
    (selected.map f).elim [] old = selected.elim [] word := by
  cases selected
  · rfl
  · exact read _

set_option maxHeartbeats 1400000 in
private theorem rightContribution_read (right : Bool) (x : BodyVertex D (n+1)) :
    (findOrigin (rightAddress D n) x).elim [] (rightWord D right) =
      ((B_nativeCheckerboardBodyStepMarks D C).rightOrigin x).elim [] (fun p => fieldWord (rightTurn D n).input right (rightNumbered D p)) := by
  let read := (rightNumbered D (n := n)).trans (rightTurnChart D C).incidence.vertex
  have lift (z : (rightTurn D n).SeamPieceVertex (a := 3+checkerboardSiteArity n) (b := 4)) :
      rightAddress D n (read z) = (B_nativeCheckerboardBodyStepMarks D C).right z := (placedBodyStep_right D C z).symm
  rw [findOrigin_transport (B_nativeCheckerboardBodyStepMarks D C).right (B_nativeCheckerboardBodyStepMarks D C).right.injective (rightAddress D n) read lift,
    findOrigin_spec (B_nativeCheckerboardBodyStepMarks D C).right.injective ((B_nativeCheckerboardBodyStepMarks D C).rightOrigin_eq_some x)]
  apply optionWord_map
  intro p
  cases right
  · change rightLeftWord D n ((rightTurnChart D C).incidence.vertex (rightNumbered D p)) =
      leftFieldWord (rightTurn D n).input (rightNumbered D p)
    exact ((rightTurnChart D C).leftWord (rightNumbered D p)).symm
  · change rightRightWord D n ((rightTurnChart D C).incidence.vertex (rightNumbered D p)) =
      rightFieldWord (rightTurn D n).input (rightNumbered D p)
    exact ((rightTurnChart D C).rightWord (rightNumbered D p)).symm

/-- The actual seam joins the literal split word and precisely
the corresponding head or tail word in the flat roster. -/
theorem placedBodyStep_marks (right : Bool) (x : BodyVertex D (n+1)) :
    bodyFieldWord D (n+1) right x =
      ((B_nativeCheckerboardBodyStepMarks D C).leftOrigin x).elim [] (fun p => fieldWord (splitAtom D n).input right (splitNumber D p)) ++
      ((B_nativeCheckerboardBodyStepMarks D C).rightOrigin x).elim [] (fun p => fieldWord (rightTurn D n).input right (rightNumbered D p)) := by
  rw [bodyFieldWord_contributions,bodyWord_succ,List.append_assoc,split_contribution D C]
  change _ ++ (contribution D (n+1) (firstHeadCoupon n) right x ++
    bodyWord n (fun c => contribution D (n+1) (advanceCoupon c) right x)) = _
  rw [right_contribution D,rightContribution_read D C]

private theorem bodyTag_wire (k : ℕ) (w : CheckerboardBodyWire k) :
    bodyTag D k (.inl w) = CheckerboardBodyWire.shore side w := by
  change shoreSide (rootedNumber side k (some w)) = _
  rcases w with ⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩)
  · cases side <;> fin_cases j <;> rfl
  · cases side <;> rfl
  · cases side <;> rfl

private theorem tail_tag (v : BodyVertex D n) :
    bodyTag D (n+1) (tailAddress D n v) = bodyTag D n v := by
  rcases v with w | ⟨c,p⟩
  · change bodyTag D (n+1) (.inl (advance w)) = _
    rw [bodyTag_wire,bodyTag_wire,advance_shore]
  · exact (advanceLocalIncidence D c).shore p.val

private theorem rightAddress_tag (v : RightVertex D n) :
    bodyTag D (n+1) (rightAddress D n v) = rightTag D n v := by
  rcases right_cases D v with ⟨h,rfl⟩ | ⟨t,rfl⟩
  · obtain ⟨p,rfl⟩ := (headAddresses D).surjective h
    have oldTag (z : HeadWire ⊕ HeadPrivate D) :
        rightTag D n (headImage D z) = shoreSide ((headAddresses D).symm z) := by
      cases z <;> rfl
    rw [oldTag,Equiv.symm_apply_apply]
    change bodyTag D (n+1) (headAddress D n (headAddresses D p)) = _
    rw [headAddress_local,localAddress,bodyTag_local]
    exact (firstHeadCopy D n).shore p
  · have oldTag : rightTag D n (tailImage D t) = bodyTag D n t := by
      cases t <;> rfl
    exact (tail_tag D t).trans oldTag.symm

/-- The body tag of a split seam vertex after placement is its seam piece side. -/
theorem placedBodyStep_tag_left (z : SplitVertex D n) :
    bodyTag D (n+1) ((B_nativeCheckerboardBodyStepMarks D C).left z) = (splitAtom D n).seamPieceSide z := by
  rw [placedBodyStep_left,splitAddress_local,localAddress,bodyTag_local]
  exact (splitCopy D n).shore (splitNumber D z)

/-- The body tag of a right turn seam vertex after placement is its seam piece side. -/
theorem placedBodyStep_tag_right
    (z : (rightTurn D n).SeamPieceVertex (a := 3+checkerboardSiteArity n) (b := 4)) :
    bodyTag D (n+1) ((B_nativeCheckerboardBodyStepMarks D C).right z) = (rightTurn D n).seamPieceSide z := by
  rw [placedBodyStep_right,rightAddress_tag]
  exact (rightTurnChart D C).tag (rightNumbered D z)

end SymPlGH.Record.CheckerboardSiteCoupon
