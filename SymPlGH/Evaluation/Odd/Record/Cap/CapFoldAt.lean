module

public import SymPlGH.Evaluation.Odd.Record.FoldTreeAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapFold

/-!
# The fold of a tree of intervals along a vector track at the members of a family

Lemma 15.24 (the
cap system along its own tree, read in the labels by `⟨P e_i, g_j⟩ = ⟨e_i, g_j⟩`), Lemmas 15.17 and 15.24.

Along any tree of intervals whose leaves have at most one piece, any vector track gives a tree with keys and vectors at
the members of a family (`PhaseWire.foldOfTrack`): at a leaf its values at its member (`PhaseWire.leafU`), at a join
the join of its halves (`PhaseWire.joinU`), the right half at the member reached after the left half. When the
transport along the whole word is defined, the tree is valid at the member of its left end
(`PhaseWire.foldValid_foldOfTrack`), so on a word read at that member the fold computes at its root the values of the
family of its node at the vectors of the track (`PhaseWire.foldOfTrack_eval`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open VerShared (VTrack classLetters_drop)
open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The tree of intervals with its keys and the vectors of a track** at the member `i` of its left end, its positions
starting at the offset `s`: at a leaf its values, at a join the join of its halves, the right half at the member
reached after the left half. -/
def foldOfTrack : (i : F.ι) → (s : ℕ) → {t : ITree V.pieces} → VTrack (V := V) t → V.FoldTree t.word
  | i, _, _, .leaf U k cf => Wa.leafU F Γ₀ i U k cf
  | i, s, _, .node (l := l) a b k κ => Wa.joinU F Γ₀ gc i s (foldOfTrack i s a)
      (foldOfTrack (F.nextMember i l.word) (s + l.word.length) b) a b k κ

/-- The operations of the fold along a vector track, at the members of a family, are the keys of
    the family at the tree. -/
theorem ops_foldOfTrack : ∀ (i : F.ι) (s : ℕ) {t : ITree V.pieces} (S : VTrack (V := V) t),
    (Wa.foldOfTrack F Γ₀ gc i s S).ops = Wa.keysAt F i t
  | _, _, _, .leaf _ _ _ => rfl
  | _, _, _, .node _ _ _ _ => rfl

/-- The vector operations of the fold along a vector track, at the members of a family, are the
    vector operations of the track over `Γ₀` followed by the line units. -/
theorem vops_foldOfTrack : ∀ (i : F.ι) (s : ℕ) {t : ITree V.pieces} (S : VTrack (V := V) t),
    (Wa.foldOfTrack F Γ₀ gc i s S).vops = S.vops (Γ₀ ++ lineUnits R)
  | _, _, _, .leaf _ _ _ => rfl
  | _, _, _, .node _ _ _ _ => rfl

variable {Wa F Γ₀ gc}

/-- **The tree of intervals along a track is valid at the member of its left end** (Section 15): for a
tree of intervals whose leaves have at most one piece, the letters of the classes the pieces, and the transport along
its word from that member defined. -/
theorem foldValid_foldOfTrack (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (G : ℕ → Cl) (code : Cl → ℕ) (hcode : Function.Injective code) (letterOf : Cl → Option (Fin V.pieces))
    (hgc : gc = code ∘ G) :
    ∀ (i : F.ι) (s : ℕ) {t : ITree V.pieces} (S : VTrack (V := V) t), ITree.SmallLeaves t →
      (∀ q (hq : q < t.word.length), letterOf (G (s + q)) = some t.word[q]) → (F.trm i t.word).isSome →
      PhaseFamily.FoldValid F i t.word (fun q => G (s + q.val)) (Wa.foldOfTrack F Γ₀ gc i s S)
  | i, _, _, .leaf U k cf, hsm, _, _ => foldValid_leafAt (Γ₀ ++ lineUnits R) hA hAL i hsm _ k cf
  | i, s, _, .node (l := l) (r := r) a b k κ, hsm, hlet, hsome => by
    have hsome' : (F.trm i (l.word ++ r.word)).isSome := hsome
    have hl := foldValid_foldOfTrack hA hF hW hC hAL hlive G code hcode letterOf hgc i s a hsm.1
      (fun q hq => by
        have hq' : q < (l.word ++ r.word).length := by rw [List.length_append]; omega
        have h := hlet q hq'
        have e : (l.word ++ r.word)[q]'hq' = l.word[q] := List.getElem_append_left hq
        exact h.trans (congrArg some e))
      (by rw [PhaseFamily.trm_left_of_isSome hF i l.word r.word hsome']; rfl)
    have hr := foldValid_foldOfTrack hA hF hW hC hAL hlive G code hcode letterOf hgc (F.nextMember i l.word)
      (s + l.word.length) b hsm.2 (classLetters_drop G letterOf s l.word r.word hlet)
      (PhaseFamily.trm_right_of_isSome hF i l.word r.word hsome')
    exact foldValid_joinU hA hF hW hC hlive G code hcode letterOf hgc i s _ _ a b k κ hl hr
      (ops_foldOfTrack Wa F Γ₀ gc _ _ a) (ops_foldOfTrack Wa F Γ₀ gc _ _ b)
      (vops_foldOfTrack Wa F Γ₀ gc _ _ a) (vops_foldOfTrack Wa F Γ₀ gc _ _ b) hlet hsome

/-- **The fold along a track computes the values of the family of its node** (Section 15): for a word
read at the member `i` along which the transport from `i` is defined, and a corner of the word at `i`, the root of the
tree at `i` computes the tables at the keys of the word at `i` and the vector tables at the vectors of the track, of
the family of projected ambient vectors of its labels. -/
theorem foldOfTrack_eval (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (G : ℕ → Cl) (code : Cl → ℕ) (hcode : Function.Injective code) (letterOf : Cl → Option (Fin V.pieces))
    (hgc : gc = code ∘ G) (i : F.ι) (s : ℕ) {t : ITree V.pieces} (S : VTrack (V := V) t)
    (hsm : ITree.SmallLeaves t) (hlet : ∀ q (hq : q < t.word.length), letterOf (G (s + q)) = some t.word[q])
    (hsome : (F.trm i t.word).isSome) (hlw : (F.F i).LiveWord t.word) (D : (F.F i).NMor [] t.word)
    (hD : D.ω = opCoords t.word (V.classAverageOp t.word fun q => G (s + q.val))) :
    ∃ labs : List (List (ℕ × ℕ)),
      (Wa.foldOfTrack F Γ₀ gc i s S).toJV.eval (recPres L) R.conj (Fintype.card R.Reg) =
        (semTab R (PhaseComp.labelFamily _ D labs) (Wa.keysAt F i t),
          vTab R (PhaseComp.labelFamily _ D labs) (S.vops (Γ₀ ++ lineUnits R)), labs) ∧
      (∀ ℓ ∈ labs, ℓ.length = t.word.length) ∧
      IsNodeFamily laws (PhaseComp.stateMat _ D) (PhaseComp.labelFamily _ D labs) ∧
      LinearIndependent L.K (PhaseComp.labelFamily _ D labs) := by
  have hcls : ∀ a b : Fin t.word.length, G (s + a.val) = G (s + b.val) → t.word.get a = t.word.get b := by
    intro a b hab
    refine Option.some_injective _ ?_
    rw [List.get_eq_getElem, List.get_eq_getElem, ← hlet a.val a.isLt, ← hlet b.val b.isLt, hab]
  have hv := foldValid_foldOfTrack (Γ₀ := Γ₀) hA hF hW hC hAL hlive G code hcode letterOf hgc i s S hsm hlet hsome
  obtain ⟨labs, heval, hlen, hnode, hli⟩ := PhaseFamily.foldTree_eval hA hF hAL hlive hv hcls hlw D hD
  refine ⟨labs, ?_, hlen, hnode, hli⟩
  rw [heval, ops_foldOfTrack, vops_foldOfTrack]

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
