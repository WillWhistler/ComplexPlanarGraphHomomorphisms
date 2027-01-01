module

public import SymPlGH.Problem.Marked.MarkedOperatorState
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# A mixed exchange between two consecutive marked anchor pairs

Keep the outside anchor words in place and exchange the middle
two by their actual marked crossing. The regrouping uses the same
physical shore and current order, with the original scale of each
of the three local operators.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
local notation "K" => P.field.K
local notation "Colour" => Fin l ⊕ Fin r

/-- Change the grouping expression for an original ordered
operator without changing either the cut or its currents. -/
def recastArityWords {a b a' b' : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (ha : a' = a) (hb : b' = b)
    {u' : Fin a' → Bool} {v' : Fin b' → Bool} {p' : Fin a' → R.PortCurrent} {q' : Fin b' → R.PortCurrent}
    (inWord : u ∘ Fin.cast ha = u') (outWord : v ∘ Fin.cast hb = v')
    (inCurrent : p ∘ Fin.cast ha = p') (outCurrent : q ∘ Fin.cast hb = q') :
    MarkedRectangularOperator R u' v' p' q' := by
  subst a' b'
  exact G.castWordsAndCurrents inWord outWord inCurrent outCurrent

/-- Recasting the arity words of an operator does not change its action. -/
theorem act_recastArityWords {a b a' b' : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (ha : a' = a) (hb : b' = b)
    {u' : Fin a' → Bool} {v' : Fin b' → Bool} {p' : Fin a' → R.PortCurrent} {q' : Fin b' → R.PortCurrent}
    (inWord : u ∘ Fin.cast ha = u') (outWord : v ∘ Fin.cast hb = v')
    (inCurrent : p ∘ Fin.cast ha = p') (outCurrent : q ∘ Fin.cast hb = q')
    (state : PortState P a') (pins : Fin b' → Colour) :
    (G.recastArityWords ha hb inWord outWord inCurrent outCurrent).act state pins =
      G.act (fun input => state (input ∘ Fin.cast ha)) (pins ∘ Fin.cast hb.symm) := by
  subst a' b'
  change u = u' at inWord
  change v = v' at outWord
  change p = p' at inCurrent
  change q = q' at outCurrent
  subst u' v' p' q'
  rfl

theorem regroup_four (a b c d : ℕ) : (a+b)+(c+d) = a+((b+c)+d) :=
  (Nat.add_assoc a b (c+d)).trans (congrArg (a+·) (Nat.add_assoc b c d).symm)

theorem regroupFour_word {S : Type*} {a b c d : ℕ}
    (x : Fin a → S) (y : Fin b → S) (z : Fin c → S) (w : Fin d → S) :
    Fin.append x (Fin.append (Fin.append y z) w) ∘ Fin.cast (regroup_four a b c d) =
      Fin.append (Fin.append x y) (Fin.append z w) := by
  rw [Fin.append_assoc y z w,Fin.append_cast_right,Fin.append_assoc x y (Fin.append z w)]
  rfl

private theorem regroupFour_state {a b c d : ℕ} (x : PortState P a) (y : PortState P b)
    (z : PortState P c) (w : PortState P d) :
    (fun pins => appendState (appendState x y) (appendState z w) (pins ∘ Fin.cast (regroup_four a b c d))) =
      appendState x (appendState (appendState y z) w) := by
  funext pins
  obtain ⟨⟨u,tail⟩,rfl⟩ := (Fin.appendEquiv a ((b+c)+d)).surjective pins
  obtain ⟨⟨middle,s⟩,rfl⟩ := (Fin.appendEquiv (b+c) d).surjective tail
  obtain ⟨⟨v,t⟩,rfl⟩ := (Fin.appendEquiv b c).surjective middle
  change appendState (appendState x y) (appendState z w)
    (Fin.append u (Fin.append (Fin.append v t) s) ∘ Fin.cast (regroup_four a b c d)) =
      appendState x (appendState (appendState y z) w) (Fin.append u (Fin.append (Fin.append v t) s))
  rw [regroupFour_word]
  simp only [appendState_at]
  ring

/-- Appending scaled states `s • x` and `t • y` gives `s * t` times the appended state. -/
theorem appendState_scaled {a b : ℕ} (s t : K) (x : PortState P a) (y : PortState P b) :
    appendState (s • x) (t • y) = (s*t) • appendState x y := by
  funext pins
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv a b).surjective pins
  change appendState (s • x) (t • y) (Fin.append u v) = ((s*t) • appendState x y) (Fin.append u v)
  simp only [Pi.smul_apply,smul_eq_mul,appendState_at]
  ring

variable {a b c d : ℕ}
variable {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {x : Fin d → Bool}
variable {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}

/-- Cable an actual mixed crossing between the two surviving
outside intervals. -/
def anchorInterchange (A : MarkedRectangularOperator R u u p p)
    (B : MarkedRectangularOperator R x x t t)
    (S : MarkedRectangularOperator R (Fin.append v w) (Fin.append w v)
      (Fin.append q s) (Fin.append s q)) :
    MarkedRectangularOperator R (Fin.append (Fin.append u v) (Fin.append w x))
      (Fin.append (Fin.append u w) (Fin.append v x))
      (Fin.append (Fin.append p q) (Fin.append s t)) (Fin.append (Fin.append p s) (Fin.append q t)) :=
  (A.parallel (S.parallel B)).recastArityWords (regroup_four a b c d) (regroup_four a c b d)
    (regroupFour_word _ _ _ _) (regroupFour_word _ _ _ _) (regroupFour_word _ _ _ _) (regroupFour_word _ _ _ _)

/-- The actual crossing exchanges the middle chosen states while
the two outside identities retain their original states. -/
theorem anchorInterchange_read
    (A : MarkedRectangularOperator R u u p p)
    (B : MarkedRectangularOperator R x x t t)
    (S : MarkedRectangularOperator R (Fin.append v w) (Fin.append w v)
      (Fin.append q s) (Fin.append s q))
    (first : PortState P a) (second : PortState P b) (third : PortState P c) (last : PortState P d)
    (leftScale crossScale rightScale : K)
    (firstRead : A.act first = leftScale • first)
    (centreRead : S.act (appendState second third) = crossScale • appendState third second)
    (lastRead : B.act last = rightScale • last) :
    (anchorInterchange A B S).act (appendState (appendState first second) (appendState third last)) =
      (leftScale*crossScale*rightScale) • appendState (appendState first third) (appendState second last) := by
  funext pins
  rw [anchorInterchange,act_recastArityWords,regroupFour_state,
    act_parallel,act_parallel,firstRead,centreRead,lastRead,appendState_scaled,appendState_scaled]
  change (leftScale * (crossScale*rightScale)) *
    appendState first (appendState (appendState third second) last)
      (pins ∘ Fin.cast (regroup_four a c b d).symm) =
    (leftScale*crossScale*rightScale) * appendState (appendState first third) (appendState second last) pins
  have regrouped := congrFun (regroupFour_state first third second last)
    (pins ∘ Fin.cast (regroup_four a c b d).symm)
  have addresses :
      (pins ∘ Fin.cast (regroup_four a c b d).symm) ∘ Fin.cast (regroup_four a c b d) = pins := by
    funext i
    rfl
  change appendState (appendState first third) (appendState second last)
    ((pins ∘ Fin.cast (regroup_four a c b d).symm) ∘ Fin.cast (regroup_four a c b d)) = _ at regrouped
  rw [addresses] at regrouped
  rw [← regrouped]
  simp only [mul_assoc]

/-- COPY the two original anchors and regroup their copies by
one mixed crossing of the two middle words. -/
def pairedAnchorCopy (A : MarkedRectangularOperator R u u p p)
    (B : MarkedRectangularOperator R v v q q)
    (cross : MarkedRectangularOperator R (Fin.append u v) (Fin.append v u)
      (Fin.append p q) (Fin.append q p))
    (copyA : MarkedRectangularOperator R u (Fin.append u u) p (Fin.append p p))
    (copyB : MarkedRectangularOperator R v (Fin.append v v) q (Fin.append q q)) :
    MarkedRectangularOperator R (Fin.append u v) (Fin.append (Fin.append u v) (Fin.append u v))
      (Fin.append p q) (Fin.append (Fin.append p q) (Fin.append p q)) :=
  (copyA.parallel copyB).series (anchorInterchange A B cross)

/-- Each original typed anchor is duplicated exactly once. Its
field factors and the mixed crossing factor multiply unchanged. -/
theorem pairedAnchorCopy_read
    (A : MarkedRectangularOperator R u u p p) (B : MarkedRectangularOperator R v v q q)
    (cross : MarkedRectangularOperator R (Fin.append u v) (Fin.append v u) (Fin.append p q) (Fin.append q p))
    (copyA : MarkedRectangularOperator R u (Fin.append u u) p (Fin.append p p))
    (copyB : MarkedRectangularOperator R v (Fin.append v v) q (Fin.append q q))
    (first : PortState P a) (second : PortState P b) (left right swap splitL splitR : K)
    (readA : A.act first = left • first) (readB : B.act second = right • second)
    (readCross : cross.act (appendState first second) = swap • appendState second first)
    (readCopyA : copyA.act first = splitL • appendState first first)
    (readCopyB : copyB.act second = splitR • appendState second second) :
    (pairedAnchorCopy A B cross copyA copyB).act (appendState first second) =
      ((splitL*splitR)*(left*swap*right)) • appendState (appendState first second) (appendState first second) := by
  rw [pairedAnchorCopy,act_series,act_parallel,readCopyA,readCopyB,appendState_scaled,act_smul,
    anchorInterchange_read A B cross first first second second left swap right readA readCross readB,smul_smul]

end SymPlGH.TwoSorted.MarkedRectangularOperator
