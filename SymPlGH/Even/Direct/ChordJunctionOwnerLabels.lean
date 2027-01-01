module

public import SymPlGH.Even.Direct.StripJunctionOwnerLabels
public import SymPlGH.Even.Direct.White.WhiteBigonChordNext

/-!
# The grouping junctions of an unfolded chord are typed by the labels of their ports

Theorem 14.10 (the move of tag 3 unfolds the chord of a white bigon, with a grouping
junction after every strip), Lemma 14.23 (Section 12).

The unfolded chord has a grouping junction of one crossing after each of its strips (`unfoldJunctions`): it sends the
`Y` ribbon written by the strip and reads the next section of the wire, the last one the output of the chord. When these
ribbons replay one labelled word, as many letters as the word of the chord, every junction is typed by the labels of its
ports (`unfoldJunctions_ownerLabels`, from `bundleOne_ownerLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The grouping junctions of an unfolded chord are typed by the labels of their ports**
(Theorem 14.10 and Lemma 14.23) when the ribbons they send and read replay one labelled word, as
many letters as the word of the chord: the
`Y` ribbons the strips write, the sections of the wire between the strips and the output of the chord. -/
theorem unfoldJunctions_ownerLabels (p : MacroState) {e₀ aW yOut : ℕ} (empty : p.1.1.word e₀ = [])
    (W : LabelledWord) (hW : W.length = (p.1.1.word aW).length)
    (hOut : replayRecord (startsLabelled p.strands) p.wiring yOut = W) :
    ∀ ts : List SegTerm, (∀ t ∈ ts, replayRecord (startsLabelled p.strands) p.wiring t.yo = W) →
      (∀ t ∈ ts.dropLast, replayRecord (startsLabelled p.strands) p.wiring t.y = W) →
      ∀ v ∈ unfoldJunctions e₀ aW yOut ts, ∀ recipe, v.1 = .inr recipe →
        OwnerTyped p.1.1 listOne tsrc recipe (v.2.flatMap (portLabels p))
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | [t], hyo, _ => fun v hv recipe hr => by
      rw [unfoldJunctions, List.mem_singleton] at hv
      subst hv
      obtain rfl := Sum.inr.inj hr
      exact ownerTyped_of_exists listOne tsrc (bundleOne_ownerLabels listOne tsrc p empty
        (by rw [hyo t (List.mem_singleton_self t), hOut]) (by rw [hOut, hW]))
  | t :: t' :: ts, hyo, hy => fun v hv recipe hr => by
      rw [unfoldJunctions, List.mem_cons] at hv
      have hty : replayRecord (startsLabelled p.strands) p.wiring t.y = W :=
        hy t (by rw [List.dropLast_cons_cons]; exact List.mem_cons_self)
      rcases hv with rfl | hv
      · obtain rfl := Sum.inr.inj hr
        exact ownerTyped_of_exists listOne tsrc (bundleOne_ownerLabels listOne tsrc p empty
          (by rw [hyo t List.mem_cons_self, hty]) (by rw [hty, hW]))
      · exact unfoldJunctions_ownerLabels p empty W hW hOut (t' :: ts)
          (fun u hu => hyo u (List.mem_cons_of_mem _ hu))
          (fun u hu => hy u (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu)) v hv recipe hr

end SymPlGH.Record.Direct
