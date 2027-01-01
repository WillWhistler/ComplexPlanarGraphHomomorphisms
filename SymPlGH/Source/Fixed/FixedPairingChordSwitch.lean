module

public import SymPlGH.Source.Fixed.FixedPairingChordSwitchCriterion

/-!
# Replace two pairs at one ordered vertex

The literal mate table changes only at the four named ports.
At the selected vertex the absence of a separating chord,
together with the original noncrossing law, proves that the
new table is also noncrossing.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

variable {n : ℕ}

/-- A port other than the four selected endpoints. -/
abbrev PortOutsideChordSwitch (a b c d x : Fin n) : Prop :=
  x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d

/-- Replace the chords a-b and c-d by a-d and b-c. -/
def switchTwoPortPairs (mate : Fin n → Fin n) (a b c d : Fin n) (x : Fin n) : Fin n :=
  if x = a then d else if x = b then c else if x = c then b else if x = d then a else mate x

private theorem switchTwoPortPairs_fixed (mate : Fin n → Fin n) {a b c d x : Fin n}
    (outside : PortOutsideChordSwitch a b c d x) : switchTwoPortPairs mate a b c d x = mate x := by
  obtain ⟨xa,xb,xc,xd⟩ := outside
  simp [switchTwoPortPairs,xa,xb,xc,xd]

private theorem switchTwoPortPairs_ends (mate : Fin n → Fin n) {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    switchTwoPortPairs mate a b c d a = d ∧ switchTwoPortPairs mate a b c d b = c ∧
    switchTwoPortPairs mate a b c d c = b ∧ switchTwoPortPairs mate a b c d d = a := by
  simp [switchTwoPortPairs,hab.ne',hbc.ne',hcd.ne',(hab.trans hbc).ne',
    (hbc.trans hcd).ne',(hab.trans (hbc.trans hcd)).ne']

private theorem originalMate_outside {mate : Fin n → Fin n} {a b c d x : Fin n}
    (involutive : Function.Involutive mate) (ab : mate a = b) (cd : mate c = d)
    (outside : PortOutsideChordSwitch a b c d x) : PortOutsideChordSwitch a b c d (mate x) := by
  have reverseAB : mate b = a := by rw [← ab,involutive]
  have reverseCD : mate d = c := by rw [← cd,involutive]
  have transport {u v : Fin n} (old : mate u = v) (notEqual : x ≠ v) : mate x ≠ u := by
    intro equal
    apply notEqual
    rw [← involutive x,equal,old]
  exact ⟨transport ab outside.2.1,transport reverseAB outside.1,
    transport cd outside.2.2.2,transport reverseCD outside.2.2.1⟩

theorem switchTwoPortPairs_involutive {mate : Fin n → Fin n} {a b c d : Fin n}
    (involutive : Function.Involutive mate) (ab : mate a = b) (cd : mate c = d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Function.Involutive (switchTwoPortPairs mate a b c d) := by
  obtain ⟨first,second,third,last⟩ := switchTwoPortPairs_ends mate hab hbc hcd
  intro x
  by_cases xa : x = a
  · rw [xa,first,last]
  by_cases xb : x = b
  · rw [xb,second,third]
  by_cases xc : x = c
  · rw [xc,third,second]
  by_cases xd : x = d
  · rw [xd,last,first]
  have out : PortOutsideChordSwitch a b c d x := ⟨xa,xb,xc,xd⟩
  rw [switchTwoPortPairs_fixed mate out,
    switchTwoPortPairs_fixed mate (originalMate_outside involutive ab cd out),involutive]

theorem switchTwoPortPairs_noFixed {mate : Fin n → Fin n} {a b c d : Fin n}
    (fixedPointFree : ∀ x, mate x ≠ x)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∀ x, switchTwoPortPairs mate a b c d x ≠ x := by
  obtain ⟨first,second,third,last⟩ := switchTwoPortPairs_ends mate hab hbc hcd
  intro x
  by_cases xa : x = a
  · rw [xa,first]
    exact (hab.trans (hbc.trans hcd)).ne'
  by_cases xb : x = b
  · rw [xb,second]
    exact hbc.ne'
  by_cases xc : x = c
  · rw [xc,third]
    exact hbc.ne
  by_cases xd : x = d
  · rw [xd,last]
    exact (hab.trans (hbc.trans hcd)).ne
  rw [switchTwoPortPairs_fixed mate ⟨xa,xb,xc,xd⟩]
  exact fixedPointFree x

private def SameChord (a b x y : Fin n) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private theorem SameChord.interleave {a b x y u v : Fin n} (same : SameChord a b x y) :
    PortPairsInterleave x.val y.val u.val v.val ↔ PortPairsInterleave a.val b.val u.val v.val := by
  rcases same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact portPairsInterleave_swap_first _ _ _ _

namespace FixedPortPairing

variable {code : ShapeCode} (pairing : FixedPortPairing code) (v : Fin code.vertexCount)
  {a b c d : Fin (code.arity v)}

/-- Change the mate table at this one vertex and nowhere else. -/
def switchChords
    (ab : pairing.mate v a = b) (cd : pairing.mate v c = d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : FixedPortPairing code where
  mate := Function.update pairing.mate v (switchTwoPortPairs (pairing.mate v) a b c d)
  mate_involutive u := by
    by_cases same : u = v
    · subst u
      rw [Function.update_self]
      exact switchTwoPortPairs_involutive (pairing.mate_involutive v) ab cd hab hbc hcd
    · rw [Function.update_of_ne same]
      exact pairing.mate_involutive u
  mate_fixedPointFree u := by
    by_cases same : u = v
    · subst u
      simp only [Function.update_self]
      exact switchTwoPortPairs_noFixed (pairing.mate_fixedPointFree v) hab hbc hcd
    · rw [Function.update_of_ne same]
      exact pairing.mate_fixedPointFree u

end FixedPortPairing
end SymPlGH.Source
