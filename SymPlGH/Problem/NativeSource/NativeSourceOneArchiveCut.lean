module

public import SymPlGH.Problem.Native.NativeArchivedHostStrip
public import SymPlGH.Problem.NativeSource.NativeSourceOnePassageTape

/-!
# Read the original cut at a registered native word address

The typed packet tape and the signed word tape describe the same
shores and currents at each common address. An archive strip
uses that packet with the two occupied coordinates it was paid on.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.NativeOwner SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)

/-- The original signed ports carried by this typed source-one packet. -/
def cutPorts (A : NativeSourceOneSegment sources one) : PortRow R :=
  List.ofFn fun i => (A.val.word i,A.val.currents i)

omit [Nonempty I] in
/-- The empty segment has no cut ports. -/
@[simp] theorem cutPorts_empty : (empty (source := sources) L Q one).cutPorts = [] := rfl

omit [Nonempty I] in
/-- The cut ports of a concatenation of source-one segments are the cut ports of the first followed
    by those of the second. -/
@[simp] theorem cutPorts_cat (A B : NativeSourceOneSegment sources one) :
    (cat L Q A B).cutPorts = A.cutPorts ++ B.cutPorts := by
  rcases A with ⟨⟨a,b,n,u,p,X,_,_,F⟩,ha,hb⟩
  rcases B with ⟨⟨c,d,m,v,q,Y,_,_,G⟩,hc,hd⟩
  change a = one at ha
  change b = one at hb
  change c = one at hc
  change d = one at hd
  subst a b c d
  change List.ofFn (fun i => (Fin.append u v i,Fin.append p q i)) =
    List.ofFn (fun i => (u i,p i)) ++ List.ofFn (fun i => (v i,q i))
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left,Fin.append_right]

private theorem reversal_ofFn {n : ℕ} {A : Type} (f : Fin n → A) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  simp only [List.ofFn_eq_map,← List.map_reverse,List.finRange_reverse,List.map_map]

omit [Nonempty I] in
/-- The cut ports of the dual segment are the dual ports of the original cut ports. -/
@[simp] theorem cutPorts_dual (A : NativeSourceOneSegment sources one) :
    A.dual.cutPorts = dualPorts A.cutPorts := by
  rcases A with ⟨⟨a,b,n,u,p,X,_,_,F⟩,ha,hb⟩
  change a = one at ha
  change b = one at hb
  subst a b
  change List.ofFn (fun i => (u i.rev,-p i.rev)) =
    dualPorts (List.ofFn (fun i => (u i,p i)))
  rw [dualPorts,reversal_ofFn,List.map_ofFn]
  rfl

end SymPlGH.TwoSorted.NativeSourceOneSegment
