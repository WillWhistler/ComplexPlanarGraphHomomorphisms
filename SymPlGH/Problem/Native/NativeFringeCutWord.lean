module

public import SymPlGH.Problem.Native.NativeBlackFringeReplayTape
public import SymPlGH.Core.Native.NativeWordDag

/-!
# Decode the literal cuts of replayed fringe words

Reading a dual reverses the port order and negates every
current. Neither concatenation nor dual changes the shores
of the original letters.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.NativeOwner

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

/-- A row of ports with currents. -/
abbrev PortRow (R : ResiduePalette P) := List (Bool × R.PortCurrent)

/-- The physical cut in its original order, including each current. -/
def cutPorts {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}
    (F : NativeFringeEntry sources one H) : PortRow R :=
  List.ofFn fun i => (F.word i,F.current i)

/-- The dual port row: reversed with negated currents. -/
def dualPorts (p : PortRow R) : PortRow R := p.reverse.map fun port => (port.1,-port.2)

private theorem dualPorts_append (a b : PortRow R) : dualPorts (a ++ b) = dualPorts b ++ dualPorts a := by
  simp [dualPorts]

private theorem dualPorts_dualPorts (a : PortRow R) : dualPorts (dualPorts a) = a := by
  rw [dualPorts,dualPorts,← List.map_reverse,List.reverse_reverse,List.map_map]
  simp only [Function.comp_def,neg_neg,Prod.eta,List.map_id_fun',id_eq]

/-- Interpret the fixed old letter bindings in their saved
orientations. The interpreter is only used in the proof. -/
def readCut (letters : ℕ → PortRow R) (word : List (ℕ × Bool)) : PortRow R :=
  word.flatMap fun (name,dual) => if dual then dualPorts (letters name) else letters name

/-- Reading a concatenated cut word concatenates the reads. -/
@[simp] theorem readCut_append (letters : ℕ → PortRow R) (a b : List (ℕ × Bool)) :
    readCut letters (a ++ b) = readCut letters a ++ readCut letters b := List.flatMap_append

/-- Reading the dual of a cut word gives the dual read. -/
@[simp] theorem readCut_dual (letters : ℕ → PortRow R) (w : List (ℕ × Bool)) :
    readCut letters (WordNode.dualWord w) = dualPorts (readCut letters w) := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    have split : f :: w = [f] ++ w := rfl
    obtain ⟨name,side⟩ := f
    rw [split,WordNode.dualWord_append,readCut_append,ih,readCut_append,dualPorts_append]
    cases side <;> simp [WordNode.dualWord,readCut,dualPorts_dualPorts]

private theorem reverse_ofFn {n : ℕ} {A : Type*} (f : Fin n → A) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  apply List.ext_getElem (by simp only [List.length_reverse,List.length_ofFn])
  intro i before after
  simp only [List.getElem_reverse,List.length_ofFn,List.getElem_ofFn,Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

end SymPlGH.TwoSorted.NativeFringeEntry
