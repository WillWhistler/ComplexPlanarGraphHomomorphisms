module

public import SymPlGH.Evaluation.Odd.Record.FoldTreeU
public import SymPlGH.Evaluation.Odd.Record.TrackSum

/-!
# The fold of a tree of intervals along a vector track

Lemma 15.24 (the
cap system along its own tree, read in the labels by `⟨P e_i, g_j⟩ = ⟨e_i, g_j⟩`), Lemma 15.24.

Along any tree of intervals whose leaves have at most one piece, any vector track gives a tree with keys and vectors
(`foldOfTrack`): at a leaf its values (`leafU`), at a join the join of its halves (`joinU`), the right half at the
member reached after the left half. When the transport along the whole word is defined, the tree is valid at the
member of its left end (`foldValid_foldOfTrack`), so the fold computes at its root the values of the family of its node
at the vectors of the track (`foldOfTrack_eval`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

namespace VerificationData
open VerShared (classLetters_drop)
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

section Fold

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

variable (V) in
/-- **The tree of intervals with its keys and the vectors of a track** at the member `i` of its left end, its positions
starting at the offset `s`: at a leaf its values, at a join the join of its halves, the right half at the member
reached after the left half. -/
def foldOfTrack : (i : Fam.ι) → (s : ℕ) → {t : ITree V.pieces} → V.VTrack t → V.FoldTree t.word
  | i, _, _, .leaf U k A => V.leafU Fam eι Γ₀ i U k A
  | i, s, _, .node (l := l) a b k κ => V.joinU Fam eι Γ₀ gc i s (foldOfTrack i s a)
      (foldOfTrack (nextMember Fam i l.word) (s + l.word.length) b) a b k κ

/-- The operations of the fold along a vector track are the key operations. -/
theorem ops_foldOfTrack : ∀ (i : Fam.ι) (s : ℕ) {t : ITree V.pieces} (S : V.VTrack t),
    (V.foldOfTrack Fam eι Γ₀ gc i s S).ops = V.allKeysOf Fam eι t
  | _, _, _, .leaf _ _ _ => rfl
  | _, _, _, .node _ _ _ _ => rfl

/-- The vector operations of the fold along a vector track are those of the track. -/
theorem vops_foldOfTrack : ∀ (i : Fam.ι) (s : ℕ) {t : ITree V.pieces} (S : V.VTrack t),
    (V.foldOfTrack Fam eι Γ₀ gc i s S).vops = S.vops (Γ₀ ++ lineUnits R)
  | _, _, _, .leaf _ _ _ => rfl
  | _, _, _, .node _ _ _ _ => rfl

/-- **The tree of intervals along a track is valid at the member of its left end** (Section 15): for a
tree of intervals whose leaves have at most one piece, the letters of the classes the pieces, and its word live at
that member. -/
theorem foldValid_foldOfTrack (hlt : Fam.LiveTransports) (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul)
    (hM0 : 0 < M) {C : Type} [Fintype C] [DecidableEq C] (G : ℕ → C) (code : C → ℕ) (hcode : Function.Injective code)
    (letterOf : C → Option (Fin V.pieces)) (hgc : gc = code ∘ G) :
    ∀ (i : Fam.ι) (s : ℕ) {t : ITree V.pieces} (S : V.VTrack t), ITree.SmallLeaves t →
      (∀ q (hq : q < t.word.length), letterOf (G (s + q)) = some t.word[q]) → (Fam.F i).LiveWord t.word →
      FoldValid Fam i t.word (fun q => G (s + q.val)) (V.foldOfTrack Fam eι Γ₀ gc i s S)
  | i, _, _, .leaf U k A, hsm, _, _ => foldValid_leaf Fam eι (Γ₀ ++ lineUnits R) hM hM0 i hsm _ k A
  | i, s, _, .node (l := l) (r := r) a b k κ, hsm, hlet, hlive => by
    have hl := foldValid_foldOfTrack hlt hstep hM hM0 G code hcode letterOf hgc i s a hsm.1
      (fun q hq => by
        have hq' : q < (l.word ++ r.word).length := by rw [List.length_append]; omega
        have h := hlet q hq'
        have e : (l.word ++ r.word)[q]'hq' = l.word[q] := List.getElem_append_left hq
        exact h.trans (congrArg some e))
      (VerComp.LiveWord.left hlive)
    have hr := foldValid_foldOfTrack hlt hstep hM hM0 G code hcode letterOf hgc (nextMember Fam i l.word)
      (s + l.word.length) b hsm.2 (classLetters_drop G letterOf s l.word r.word hlet)
      (liveWord_right_nextMember Fam hlt hstep i l.word r.word hlive)
    exact foldValid_joinU Fam eι Γ₀ gc hlt hstep hM0 G code hcode letterOf hgc i s _ _ a b k κ hl hr
      (ops_foldOfTrack Fam eι Γ₀ gc _ _ a) (ops_foldOfTrack Fam eι Γ₀ gc _ _ b)
      (vops_foldOfTrack Fam eι Γ₀ gc _ _ a) (vops_foldOfTrack Fam eι Γ₀ gc _ _ b) hlet hlive

/-- **The fold along a track computes the values of the family of its node** (Section 15): for a corner
of the word at the member `i`, so that the word is live there, the root of the tree at `i` computes the tables at the
keys of all members and the vector tables at the vectors of the track, of the family of projected ambient vectors of
its labels. -/
theorem foldOfTrack_eval (hcp : Fam.ClassParity) (hlt : Fam.LiveTransports) (hstep : Fam.Stepwise)
    (hM : ∀ i, (V.memberOf Fam i).ActMul) (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    (hM0 : 0 < M) {C : Type} [Fintype C] [DecidableEq C] (G : ℕ → C) (code : C → ℕ)
    (hcode : Function.Injective code) (letterOf : C → Option (Fin V.pieces)) (hgc : gc = code ∘ G) (i : Fam.ι)
    (s : ℕ) {t : ITree V.pieces} (S : V.VTrack t) (hsm : ITree.SmallLeaves t)
    (hlet : ∀ q (hq : q < t.word.length), letterOf (G (s + q)) = some t.word[q])
    (D : (V.memberOf Fam i).NMor [] t.word)
    (hD : D.ω = opCoords (V := (V.memberOf Fam i).toShared) t.word
      ((V.memberOf Fam i).classAverageOp t.word fun q => G (s + q.val))) :
    ∃ labs : List (List (ℕ × ℕ)),
      (V.foldOfTrack Fam eι Γ₀ gc i s S).toJV.eval (recPres L) R.conj (Fintype.card R.Reg) =
        (semTab R ((V.memberOf Fam i).labelFamily _ D labs) (V.allKeysOf Fam eι t),
          vTab R ((V.memberOf Fam i).labelFamily _ D labs) (S.vops (Γ₀ ++ lineUnits R)), labs) ∧
      (∀ ℓ ∈ labs, ℓ.length = t.word.length) ∧
      IsNodeFamily laws ((V.memberOf Fam i).stateMat _ D) ((V.memberOf Fam i).labelFamily _ D labs) ∧
      LinearIndependent L.K ((V.memberOf Fam i).labelFamily _ D labs) := by
  have hcls : ∀ a b : Fin t.word.length, G (s + a.val) = G (s + b.val) → t.word.get a = t.word.get b := by
    intro a b hab
    refine Option.some_injective _ ?_
    rw [List.get_eq_getElem, List.get_eq_getElem, ← hlet a.val a.isLt, ← hlet b.val b.isLt, hab]
  have hv := foldValid_foldOfTrack Fam eι Γ₀ gc hlt hstep hM hM0 G code hcode letterOf hgc i s S hsm hlet
    (liveWord_of_corner (V := V.memberOf Fam i) hcls hD)
  obtain ⟨labs, heval, hlen, hnode, hli⟩ := foldTree_eval Fam hcp hlt hM hA hJ hv hcls D hD
  refine ⟨labs, ?_, hlen, hnode, hli⟩
  rw [heval, ops_foldOfTrack, vops_foldOfTrack]

end Fold

end VerificationData

end SymPlGH.Evaluation.Odd.Record
