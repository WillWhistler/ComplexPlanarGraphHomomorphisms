module

public import SymPlGH.Problem.Swept.SweptEmittedContacts

/-!
# Both original directed pieces at a newly cut coupon

A new subdivision node is incident to the preceding and following
interval of its own original edge. The two addresses remain distinct
when the original edge is a loop.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Kasteleyn

variable {V E : Type} (cuts : OrderedEdgeCuts E) (G : MultiGraph V E)

/-- The original backward arm and the original forward arm are
precisely the outward darts at a new cut. -/
theorem graph_dart_at_sweepCut_iff (a : cuts.Cut) (d : Dart cuts.Piece) :
    ((cuts.graph G).dartPair d).1 = Sum.inr a ↔
      d = (⟨a.1,a.2.castSucc⟩,false) ∨ d = (⟨a.1,a.2.succ⟩,true) := by
  rcases d with ⟨⟨e,i⟩,s⟩
  rcases a with ⟨f,j⟩
  cases s
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [dartPair]
      rintro rfl same
      exact Fin.castSucc_ne_last j (eq_of_heq same).symm
    · constructor
      · intro eq
        have q : (⟨e,i⟩ : cuts.Cut) = ⟨f,j⟩ := by simpa [dartPair] using eq
        exact Or.inl (congrArg (fun x : cuts.Cut => ((⟨x.1,x.2.castSucc⟩ : cuts.Piece),false)) q)
      · rintro (hit | other)
        · have q : (⟨e,i⟩ : cuts.Cut) = ⟨f,j⟩ := by
            cases (congrArg (fun d : Dart cuts.Piece => d.1.1) hit)
            have idx : i = j := Fin.ext (congrArg (fun d : Dart cuts.Piece => d.1.2.val) hit)
            exact congrArg (Sigma.mk e) idx
          simpa [dartPair] using congrArg (Sum.inr : cuts.Cut → V ⊕ cuts.Cut) q
        · cases (congrArg Prod.snd other : false = true)
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [dartPair]
      rintro rfl same
      exact Fin.succ_ne_zero j (eq_of_heq same).symm
    · constructor
      · intro eq
        have q : (⟨e,i⟩ : cuts.Cut) = ⟨f,j⟩ := by simpa [dartPair] using eq
        exact Or.inr (congrArg (fun x : cuts.Cut => ((⟨x.1,x.2.succ⟩ : cuts.Piece),true)) q)
      · rintro (other | hit)
        · cases (congrArg Prod.snd other : true = false)
        · have q : (⟨e,i⟩ : cuts.Cut) = ⟨f,j⟩ := by
            cases (congrArg (fun d : Dart cuts.Piece => d.1.1) hit)
            have idx : i = j := Fin.ext (Nat.succ.inj (congrArg (fun d : Dart cuts.Piece => d.1.2.val) hit))
            exact congrArg (Sigma.mk e) idx
          simpa [dartPair] using congrArg (Sum.inr : cuts.Cut → V ⊕ cuts.Cut) q

end PlanarHom.MultiGraph.OrderedEdgeCuts
