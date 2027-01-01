module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardRootPlacement
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyMarkOrigins

/-!
# Read the entire mark word of the rooted site roster

The root occurrence precedes the body in the writer. At their
two shared vertices the original root word comes first.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece NativeSeamRosterNames

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)
    {n : ℕ}

/-- The field word of a site vertex. -/
def siteFieldWord (n : ℕ) : (right : Bool) → (siteNative D n).Vertex → FieldWord P right
  | false => (names D n).leftMarkWord
  | true => (names D n).rightMarkWord

private def pieceWord (c : CheckerboardSiteCoupon n) :
    (right : Bool) → (siteNative D n).Vertex → FieldWord P right
  | false,v => leftPieceWord (pieces := pieces D) v c
  | true,v => rightPieceWord (pieces := pieces D) v c

private theorem site_index_read {X : Type} (f : CheckerboardSiteCoupon n → X) :
    List.ofFn (f ∘ (names D n).rowCoupon) = List.ofFn (f ∘ order n) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,NativeSeamRosterNames.rows_length]
    rfl
  · intro i first second
    simp only [List.getElem_ofFn,Function.comp_apply]
    apply congrArg f
    change order n (finCongr (NativeSeamRosterNames.rows_length (names D n)) _) = _
    apply congrArg (order n)
    rfl

private theorem siteOrder_split {X : Type} (f : CheckerboardSiteCoupon n → X) :
    List.ofFn (f ∘ order n) = f (rootCoupon n) ::
      List.ofFn (fun i : Fin (n*2+1) => f (order n (Fin.natAdd 1 i))) := by
  have split := List.ofFn_add (n := 1) (m := n*2+1) (f := f ∘ order n)
  have initial (i : Fin 1) :
      order n (Fin.castLE (Nat.le_add_right 1 (n*2+1)) i) = .inl i := by
    change ((Equiv.refl (Fin 1)).sumCongr _) (finSumFinEquiv.symm (Fin.castAdd (n*2+1) i)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  have start :
      List.ofFn (fun i : Fin 1 => (f ∘ order n) (Fin.castLE (Nat.le_add_right 1 (n*2+1)) i)) =
        [f (rootCoupon n)] := by
    simp only [Function.comp_apply,initial]
    rfl
  rw [start] at split
  exact split

private theorem siteWord_split (right : Bool) (v : (siteNative D n).Vertex) :
    siteFieldWord D n right v =
      pieceWord D (rootCoupon n) right v ++
        bodyWord n (fun c => pieceWord D (.inr c) right v) := by
  have read : siteFieldWord D n right v =
      (List.ofFn ((fun c => pieceWord D c right v) ∘ (names D n).rowCoupon)).flatten := by
    cases right <;> rfl
  rw [read,site_index_read D]
  let f := fun c : CheckerboardSiteCoupon n => pieceWord D c right v
  change (List.ofFn (f ∘ order n)).flatten = f (rootCoupon n) ++ bodyWord n (f ∘ Sum.inr)
  unfold bodyWord
  rw [siteOrder_split f,siteOrder_split (Sum.elim (fun _ => []) (f ∘ Sum.inr))]
  simp only [List.flatten_cons,List.tail_cons]
  apply congrArg (fun rows : List (FieldWord P right) => f (rootCoupon n) ++ rows.flatten)
  apply congrArg List.ofFn
  funext i
  have last : ∃ c, order n (Fin.natAdd 1 i) = Sum.inr c := by
    unfold order
    rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]
    exact ⟨_,rfl⟩
  obtain ⟨c,atBack⟩ := last
  rw [atBack]
  rfl

private theorem pieceWord_selected (c : CheckerboardSiteCoupon n) (right : Bool)
    (v : (siteNative D n).Vertex) (source : Option ((siteNative D n).Local c))
    (found : ∀ p, (siteNative D n).vertex c p = v ↔ some p = source) :
    pieceWord D c right v =
      source.elim [] (fieldWord ((siteNative D n).input c) right) := by
  cases right
  · exact leftPieceWord_selected v c source found
  · exact rightPieceWord_selected v c source found

variable (C : BodyIncidenceChart D n)

abbrev B_nativeCheckerboardRootMarks := placedRoot D C
abbrev NativeCheckerboardRootMarks.rootNumber := (rootAtom D n).seamPieceNumber (a := 1) (b := 2)
open NativeCheckerboardRootMarks
private abbrev rootOriginMap := (rootNumber D (n := n)).trans (rootCopy D n).incidence.vertex

private theorem mapped_some {V W : Type} (f : V ≃ W) (old : Option V) (v : V) :
    some (f v) = old.map f ↔ some v = old := by
  cases old <;> simp

private theorem root_contribution (right : Bool) (x : (siteNative D n).Vertex) :
    pieceWord D (rootCoupon n) right x =
      ((B_nativeCheckerboardRootMarks D C).leftOrigin x).elim [] (fun v => fieldWord (rootAtom D n).input right (rootNumber D v)) := by
  have read (p : (siteNative D n).Local (rootCoupon n)) :
      (siteNative D n).vertex (rootCoupon n) p = x ↔ some p = ((B_nativeCheckerboardRootMarks D C).leftOrigin x).map (rootOriginMap D) := by
    obtain ⟨v,rfl⟩ := (rootOriginMap D (n := n)).surjective p
    change (siteNative D n).vertex (rootCoupon n)
        ((rootCopy D n).incidence.vertex (rootNumber D v)) = x ↔ _
    rw [← rootAddress_local,mapped_some]
    exact (((B_nativeCheckerboardRootMarks D C).leftOrigin_eq_some x v).symm.trans eq_comm)
  rw [pieceWord_selected D _ right x _ read]
  rcases (B_nativeCheckerboardRootMarks D C).leftOrigin x with _ | v
  · rfl
  · cases right
    · exact ((rootCopy D n).leftWord (rootNumber D v)).symm
    · exact ((rootCopy D n).rightWord (rootNumber D v)).symm

private theorem bodyContribution_at (right : Bool) (v : BodyVertex D n) (c : BodyCoupon n) :
    pieceWord D (.inr c) right (rootedBodyAddress D n v) = contribution D n c right v := by
  have read (p : (siteNative D n).Local (.inr c)) :
      (siteNative D n).vertex (.inr c) p = rootedBodyAddress D n v ↔
        some p = findOrigin (localAddress D n c) v := by
    have readAt := rootedBodyAddress_local D n c (show (bodyNative D n).Local c from p)
    refine (Iff.of_eq (congrArg (fun a => a = rootedBodyAddress D n v) readAt.symm)).trans ?_
    refine ((rootedBodyAddress D n).injective.eq_iff).trans ?_
    exact ((findOrigin_some _ (localAddress_injective D n c) _ _).symm.trans eq_comm)
  exact pieceWord_selected D (.inr c) right _ _ read

private theorem bodyContribution_read (right : Bool) (x : (siteNative D n).Vertex) :
    bodyWord n (fun c => pieceWord D (.inr c) right x) =
      ((B_nativeCheckerboardRootMarks D C).rightOrigin x).elim [] (fun v =>
        fieldWord (turnedBody D n).input right ((turnedBody D n).seamPieceNumber v)) := by
  rcases hit : (B_nativeCheckerboardRootMarks D C).rightOrigin x with _ | p
  · have absent (c : BodyCoupon n) : pieceWord D (.inr c) right x = [] := by
      apply pieceWord_selected D (.inr c) right x none
      intro v
      constructor
      · intro pos
        obtain ⟨q,read⟩ := (rootRightNumber D C).surjective (localAddress D n c v)
        have reach : (B_nativeCheckerboardRootMarks D C).right q = x :=
          (congrArg (rootedBodyAddress D n) read).trans ((rootedBodyAddress_local D n c v).trans pos)
        have contradiction := ((B_nativeCheckerboardRootMarks D C).rightOrigin_eq_some x q).mpr reach
        rw [hit] at contradiction
        cases contradiction
      · intro impossible
        cases impossible
    simp only [absent,bodyWord_empty,Option.elim_none]
  · have read : (B_nativeCheckerboardRootMarks D C).right p = x := ((B_nativeCheckerboardRootMarks D C).rightOrigin_eq_some x p).mp hit
    let v := (rootRightNumber D C) p
    change rootedBodyAddress D n v = x at read
    rw [← read]
    simp only [bodyContribution_at,Option.elim_some]
    rw [← bodyFieldWord_contributions]
    cases right
    · exact ((turnedBodyChart D C).leftWord ((turnedBody D n).seamPieceNumber p)).symm
    · exact ((turnedBodyChart D C).rightWord ((turnedBody D n).seamPieceNumber p)).symm

/-- The site field word at a vertex is the field word of its origin in the root atom, if any,
    followed by the field word of its origin in the turned body, if any. -/
theorem placedRoot_marks (right : Bool) (x : (siteNative D n).Vertex) :
    siteFieldWord D n right x =
      ((B_nativeCheckerboardRootMarks D C).leftOrigin x).elim [] (fun v => fieldWord (rootAtom D n).input right (rootNumber D v)) ++
      ((B_nativeCheckerboardRootMarks D C).rightOrigin x).elim [] (fun v =>
        fieldWord (turnedBody D n).input right ((turnedBody D n).seamPieceNumber v)) := by
  rw [siteWord_split,root_contribution D C,bodyContribution_read D C]

end SymPlGH.Record.CheckerboardSiteCoupon
