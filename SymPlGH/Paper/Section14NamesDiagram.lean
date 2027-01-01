module

public import SymPlGH.Evaluation.Odd.Record.ActionGraphTest
public import SymPlGH.Paper.Section14Names

/-!
# Label legs follow the tree: (NR4) as an identity of diagrams (Section 14.10)

Lemma 14.45 states (NR4): a label leg taken at a gap and led to the exterior by passages reads
there the number that the lift of the gap moves. `Names.names_N4` states the bookkeeping of the global slots; this
file states the identity of the values behind it, in the labelled frame of the library:

* `names_N4_diagram`: the twist `A_t`, `t = d⁻¹ b`, carries the reader of a letter at the lift `b` to its reader at
  the lift `d`, the slot number kept, while the global slot it reads moves by the twist of the global slots `τ t`;
  and the same twist passes every word from the lift `b` to the lift `d`
  (`c_(w,d)⁻¹ (1 ⊗ A_t) c_(w,b) = A_t ⊗ 1`). So a reader led through a word by its passages from a gap of lift `b`
  to a gap of lift `d` reads the number moved by `τ (d⁻¹ b)`;
* `names_N4_diagram_exterior`: the case of the exterior, of lift `1`: the reader of a gap of lift `l` is the reader
  at the exterior conjugated by the twist `A_l`, which passes every word, and the slot read at the exterior is the
  slot read at the gap moved by `τ l`;
* `names_N4_probe`: the identity at the probe of the test of the graphs: beside an arm with top list
  `g`, the reader of a letter inside, at the slot `j`, after the reader below, at the slot `i`, is zero unless `j` is
  `g(i)` moved at the lift of the output side;
* `actionGraph_of_agTest`: the half of the step "supports (b)" that needs no hypothesis on the readers: at every
  nonzero record of the test of the graph the list read at the coupon is permitted and the slot read beside it is the
  image of the slot read below.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Names

open SymPlGH.Evaluation.Odd.Record Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}

/-- **(NR4) as an identity of diagrams** (Section 14.10, Lemma 14.45): for lifts `b`, `d` and the twist
`t = d⁻¹ b`, the twist `A_t` carries the reader `i` of the letter `a` at the lift `b` to the reader `i` at the lift
`d`; the global slot read moves by `τ t`; and `A_t` passes every word `w` from the lift `b` to the lift `d`. -/
theorem names_N4_diagram (laws : R.Laws) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hτ : SlotTwist T A act readers hreaders τ) (b d : H) (a : Fin n) (i : Fin (readers a)) :
    (A (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) *
        T.liftedReader readers hreaders b a i =
      T.liftedReader readers hreaders d a i *
        (A (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) ∧
    τ (d⁻¹ * b) ⟨R.letterSort (T.lo b a), R.readerSlot (T.lo b a) (Fin.cast (hreaders b a).symm i)⟩ =
      ⟨R.letterSort (T.lo d a), R.readerSlot (T.lo d a) (Fin.cast (hreaders d a).symm i)⟩ ∧
    ∀ w : List (Fin n), (wordPassageAt T.σ (T.passage laws) w d).cinv *
        ((1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K) ⊗ₖ A (d⁻¹ * b)) *
        (wordPassageAt T.σ (T.passage laws) w b).c =
      A (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K) := by
  have e : b * (d⁻¹ * b)⁻¹ = d := by group
  refine ⟨?_, ?_, fun w => ?_⟩
  · have h := hτ.reader (d⁻¹ * b) b a i
    rw [e] at h
    exact h
  · rw [hτ.letter (d⁻¹ * b) b a (Fin.cast (hreaders b a).symm i)]
    refine (readSlot_congr e a (Fin.cast (hreaders b a).symm i) _ ((hreaders b a).trans (hreaders d a).symm)).trans ?_
    simp [Fin.cast_cast]
  · have h := wordPassageAt_twist hT hA w b d 1
    simpa [storedList, laws.slotAction_one] using h

/-- **(NR4) at the exterior** (Section 14.10): the reader `i` of the letter `a` at a gap of lift `l` is the reader at
the exterior, of lift `1`, conjugated by the twist `A_l`, which passes every word from the lift `l` to the lift `1`;
the global slot read at the exterior is the slot read at the gap moved by `τ l`. -/
theorem names_N4_diagram_exterior (laws : R.Laws) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hτ : SlotTwist T A act readers hreaders τ) (l : H) (a : Fin n) (i : Fin (readers a)) :
    (A l ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) * T.liftedReader readers hreaders l a i =
      T.liftedReader readers hreaders 1 a i * (A l ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) ∧
    τ l ⟨R.letterSort (T.lo l a), R.readerSlot (T.lo l a) (Fin.cast (hreaders l a).symm i)⟩ =
      ⟨R.letterSort (T.lo 1 a), R.readerSlot (T.lo 1 a) (Fin.cast (hreaders 1 a).symm i)⟩ ∧
    ∀ w : List (Fin n), (wordPassageAt T.σ (T.passage laws) w 1).cinv *
        ((1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K) ⊗ₖ A l) * (wordPassageAt T.σ (T.passage laws) w l).c =
      A l ⊗ₖ (1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K) := by
  have h := names_N4_diagram laws hA hT hτ l 1 a i
  simp only [inv_one, one_mul] at h
  exact h

/-- **The identity at the probe** (Section 14.10, Lemma 14.53): beside an arm `G` with top list
`g`, the value of `read a ⊗ G` at the slot `j`, after the reader of `a` at the slot `i` beside the identity of the
input of `G`, is zero unless `j` is the slot `g(i)` moved at the left lift of the letter on the output side, and is
the value of `read a ⊗ G` otherwise. -/
theorem names_N4_probe {laws : R.Laws} {S : CouponSignature n}
    {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hτ : SlotTwist T A act readers hreaders τ) (ρ : H)
    (a : Fin n) {u' v' : List (Fin n)} (G : Expr S u' v') (k : R.Perms) (j i : Fin (readers a))
    (ℓG : Expr.Labels R.Perms readers G) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) G) (k, ((1 : R.Perms), j), ℓG) *
        T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) (Expr.id u'))
          ((1 : R.Perms), ((1 : R.Perms), i), (1 : R.Perms)) =
      if j = T.moveReader hreaders (Expr.top G ℓG) (leftLift T.σ [a] (leftLift T.σ v' ρ)) a i then
        T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) G) (k, ((1 : R.Perms), j), ℓG) else 0 :=
  T.unitL_probe_mul hA hT hτ.twists_readers ρ a G k j i ℓG

/-- **Supports (b), the half with no hypothesis on the readers** (Section 14.10, Lemma 14.53): at every
labelling of the test of the graph with a nonzero record, the list read at the coupon is a permitted list and the
slot read by the reader beside the coupon is the image, under that list at the lift of the probe, of the slot read
by the reader below. -/
alias actionGraph_of_agTest := LoopCaps.mem_actionGraph_of_agTest

end SymPlGH.Paper.Names
