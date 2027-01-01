module

public import SymPlGH.Even.Direct.TermRoute
public import SymPlGH.Even.Direct.Route.RouteHandleRep
public import SymPlGH.Evaluation.Odd.Record.TermEntryLines

/-!
# The ports of the references of the terms at the route

Lemma 14.36, at the typed datum, read at the lifts (Lemma 13.25), a key being kept only when its sort action sends
the start sorts, after the stored decorations, to the prescribed global reader sorts.

A reference of a term of the walk to the typed copy of a node `i` at a lift `ν`, read from a lift `l`, is read at the
typed port of `i` at the reading lift (`portAddrOf_typedAddr`): the copy at the lift of the port `portLiftAt`. Its right
lift is the lift after the word of the node from the lift of the port read forward, the lift of the port for the dual
(`tokPermA_typed_mul`), and its left lift is `l`, the lift before the untyped letters of the node from there
(`tabNodeLift_port`). When a member agrees at the sorts of the letters of the port with the member of the reference
moved by the twist from the copy to the port, the reference at the port read with that member denotes the untyped
selected word of the reference typed from `l` (`selWord_den_port`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok refTok)

section Ports

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ

omit [Fintype H] in
/-- The untyped letters of the port of a node read forward are the untyped letters of its word. -/
theorem portLetters_true (i : ℕ) : portLetters lo P i true = tabNodeLetters lo P i := by
  simp [portLetters, decoWordAt, tabNodeLetters]

include hmate hdual hlo hunlo in
/-- **The typed port of a reference to a typed copy** is the copy at the lift of the port read from the reading
lift. -/
theorem portAddrOf_typedAddr {tab : List (H × H)} (htab : TabReads T untyped PT DT tab) (i : ℕ) (ν : H) (b : Bool)
    (l : H) : portAddrOf tab (typedAddr i ν) b l = typedAddr i (portLiftAt T lo P i b l) := by
  unfold portAddrOf portLiftAt
  rw [addrNode_typedAddr]
  cases b
  · have h := htab (typedAddr i ν) 1 true
    rw [selPerm_den_typedAddr T untyped lo tl P DT hmate hdual hlo hunlo] at h
    have h0 : typedAddr i ν ≠ 0 := (typedAddr_pos i ν).ne'
    simp only [tokPermA, refTok, ↓reduceIte, h0, addrNode_typedAddr, one_ne_zero, portLetters_true] at h
    simp only [Bool.false_eq_true, ↓reduceIte, h, tabNodeLetters]
  · rfl

include hmate hdual hlo hunlo in
/-- **The right lift of a reference to a typed copy read from a lift**: the lift after the word of the node from the
lift of the port read forward, the lift of the port for the dual. -/
theorem tokPermA_typed_mul {tab : List (H × H)} (htab : TabReads T untyped PT DT tab) (i : ℕ) (ν : H) (m : RT.Perms)
    (b : Bool) (l : H) :
    tokPermA T untyped tab (refTok (typedAddr i ν) m b) * l =
      if b then wordPerm T.σ (tabNodeLetters lo P i) * portLiftAt T lo P i b l else portLiftAt T lo P i b l := by
  rw [htab, selPerm_den_typedAddr T untyped lo tl P DT hmate hdual hlo hunlo]
  cases b
  · rw [wordPerm_portLetters_false T lo P hmate]
    simp only [Bool.false_eq_true, ↓reduceIte, portLiftAt, decoNodePerm, portLetters, decoWordAt]
  · simp only [↓reduceIte, portLiftAt, portLetters_true]

omit [Fintype H] in
include hlo hunlo in
/-- Untyping the typed datum letter of a typed letter gives the letter. -/
theorem untyped_loT_tl (x : Letter) (l : H) : untyped (loT (tl x l)) = lo x := by
  rw [hlo, hunlo]

include hmate hdual hlo hunlo in
/-- **The left lift of a reference at its typed port is the reading lift**: the lift before the untyped letters of the
node from its right lift. -/
theorem tabNodeLift_port (i : ℕ) (b : Bool) (l : H) :
    tabNodeLift T.σ (fun y => untyped (loT y)) PT (typedAddr i (portLiftAt T lo P i b l)) b
      (if b then wordPerm T.σ (tabNodeLetters lo P i) * portLiftAt T lo P i b l else portLiftAt T lo P i b l) = l := by
  cases b
  · rw [tabNodeLift_typed_false T lo tl P _ hmate hdual (untyped_loT_tl lo tl loT untyped hlo hunlo)]
    simp only [Bool.false_eq_true, ↓reduceIte, portLiftAt, tabNodeLetters, mul_inv_cancel_left]
  · rw [tabNodeLift_typed_true T lo tl P _ hmate hdual (untyped_loT_tl lo tl loT untyped hlo hunlo)]
    simp only [↓reduceIte, portLiftAt, inv_mul_cancel_left]

include hmate hdual hlo hunlo hsd in
/-- **A reference read at its typed port with an agreeing member** (Lemmas 14.36 and 14.37): the reference to
the typed copy at `ν` with the member `k`, its untyped selected word typed from the reading lift `l`, is the reference
at the port read from `l` with a member `g` agreeing at the sorts of the letters of the port with `k` moved by the
twist
from the copy to the port. -/
theorem selWord_den_port [RT.PrincipalReaders] {i : ℕ} {ν : H} {k g : RT.Perms} {b : Bool} {l : H}
    (hA : SortsAgree loT (act (ν⁻¹ * portLiftAt T lo P i b l)⁻¹ k) g
      (typedDecoWord T lo tl P i (portLiftAt T lo P i b l))) :
    T.selWord readers hreaders (untypeSel readers untyped hun (DecoSel.den PT DT (.ref (typedAddr i ν) k b))) l =
      DecoSel.den PT DT (.ref (typedAddr i (portLiftAt T lo P i b l)) g b) := by
  have e : ν * (ν⁻¹ * portLiftAt T lo P i b l) = portLiftAt T lo P i b l := mul_inv_cancel_left ν _
  rw [← untypeSel_den_shift lo tl loT hτ P D₀ untyped hcount (fun h => (pv h).left) κ hun hunlo hlo hdual
    (ν⁻¹ * portLiftAt T lo P i b l) i ν k b, e,
    den_ref_of_sortsAgree lo tl loT hτ P pv hsd D₀ untyped hcount κ hA b]
  refine den_eq_selWord_of_liftUniform hunlo (refCons_typed T untyped lo tl P DT hmate hdual hlo hunlo) _ l ?_
  change refLift T untyped PT DT (typedAddr i (portLiftAt T lo P i b l)) b = l
  rw [refLift_typedAddr T untyped lo tl P DT hmate hdual hlo hunlo]
  exact refLift_portLiftAt lo P i b l

end Ports

end SymPlGH.Record.Direct
