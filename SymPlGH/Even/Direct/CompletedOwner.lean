module

public import SymPlGH.Even.Direct.CompletedRecipe
public import SymPlGH.Even.Direct.ExprNaturality
public import SymPlGH.Even.Direct.CornerLaws
public import SymPlGH.Even.Direct.Route.RouteMemCoupon

/-!
# The owner recipe of a completed coupon

Lemma 14.20 (the owner normal form). A completed coupon `c` of the
catalogue is a state on `V ++ dualWord w`, `w = [(M_B, true), (M_A, true)]` the word of the two flagged vacua. Its
owner is `J (ω_B ⊗ ω_A)` with `J` the coupon followed by the genuine cap of `w`: `J : w → V`. `J` is natural for
both strands because the coupon is (`couponNatural`) and the cap is (`MagicBlocks.cap_natural`).

* `completedMap`, `completedOwner` (`CompletedRecipe`): the recipes.
* `ReplayTable.completedMap_natural`, `ReplayTable.completedOwner_normalForm`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The pass of the table is a natural state for the alphabet. -/
theorem isNaturalState_alphabet {s : Bool} {W : Word} (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) {t : List ℕ → K}
    (nat : IsNaturalState T.old.dim T.q (T.pass s) W t) : IsNaturalState T.alphabet.dim T.q (T.pass s) W t := by
  intro i j hi hj y' vy
  rw [T.sumOver_old_dim W old]
  exact nat i j hi hj y' (T.valid_old_dim old vy)

/-- The pass of the table is a natural map for the alphabet. -/
theorem isNaturalMap_alphabet {s : Bool} {X Y : Word} (oldX : ∀ a ∈ X, a.1 ∈ T.oldLetters)
    (oldY : ∀ a ∈ Y, a.1 ∈ T.oldLetters) {f : List ℕ → List ℕ → K}
    (nat : IsNaturalMap T.old.dim T.q (T.pass s) X Y f) : IsNaturalMap T.alphabet.dim T.q (T.pass s) X Y f := by
  intro i j hi hj y' x vy vx
  rw [T.sumOver_old_dim Y oldY, T.sumOver_old_dim X oldX]
  exact nat i j hi hj y' x (T.valid_old_dim oldY vy) (T.valid_old_dim oldX vx)

/-- **The map of a completed coupon is natural for both strands** (Section 14). -/
theorem completedMap_natural (ws : WordProgram) (lc e₀ xc xIn xV w : ℕ) (he : ws.word e₀ = [])
    (hc : ws.word xc = ws.word xV ++ WordNode.dualWord (ws.word w)) (hIn : ws.word xIn = ws.word w)
    (hlc : lc ∈ T.oldLabels) (notLocal : lc ∉ T.localLabels) (notVac : ∀ s, lc ∉ T.vacua s)
    (oldV : ∀ a ∈ ws.word xV, a.1 ∈ T.oldLetters) (oldW : ∀ a ∈ ws.word w, a.1 ∈ T.oldLetters) (s : Bool) :
    IsNaturalMap T.alphabet.dim T.q (T.pass s) ((completedMap lc e₀ xc xIn xV w).src ws)
      ((completedMap lc e₀ xc xIn xV w).tgt ws) ((completedMap lc e₀ xc xIn xV w).eval T.alphabet ws) := by
  have oldDual : ∀ a ∈ WordNode.dualWord (ws.word w), a.1 ∈ T.oldLetters := by
    intro a ha
    simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact oldW b hb
  have oldC : ∀ a ∈ ws.word xc, a.1 ∈ T.oldLetters := by
    rw [hc]; intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact oldV a h
    · exact oldDual a h
  have coupon : IsNaturalMap T.alphabet.dim T.q (T.pass s) [] (ws.word xc)
      (fun o i => T.alphabet.coupon lc [] (ws.word xc) o i) := by
    apply isNaturalMap_ofState
    rw [T.alphabet_coupon_old hlc]
    exact T.isNaturalState_alphabet oldC (T.couponNatural lc hlc notLocal notVac (ws.word xc) oldC s)
  have first := isNaturalMap_tensor coupon (isNaturalMap_identity (dim := T.alphabet.dim) (n := T.q)
    (h := T.pass s) (ws.word xIn))
  have capN := (T.magic s).cap_natural (dim := T.old.dim) (ws.word w) oldDual
    (fun x hx j i a b => T.mate s x (by
      rcases List.mem_append.mp hx with h | h
      · exact oldDual x h
      · exact oldW x h) j i a b)
  have capA : IsNaturalMap T.alphabet.dim T.q (T.pass s) (WordNode.dualWord (ws.word w) ++ ws.word w) []
      (fun o i => if o = [] ∧ i.drop (ws.word w).length = (i.take (ws.word w).length).reverse then (1 : K) else 0) :=
    T.isNaturalMap_alphabet (by
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact oldDual a h
      · exact oldW a h) (by simp) capN
  have second := isNaturalMap_tensor (isNaturalMap_identity (dim := T.alphabet.dim) (n := T.q)
    (h := T.pass s) (ws.word xV)) capA
  have comp := isNaturalMap_comp first (by rw [hc, hIn, List.append_assoc]; exact second)
  have tgtEq : (completedMap lc e₀ xc xIn xV w).tgt ws = ws.word xV ++ [] := rfl
  have srcEq : (completedMap lc e₀ xc xIn xV w).src ws = [] ++ ws.word xIn := by
    simp only [completedMap, Expr.src, he]
  rw [tgtEq, srcEq]
  convert comp using 1
  funext o i
  simp only [completedMap, Expr.eval, Expr.src, Expr.tgt, he]
  rw [hc, hIn]
  simp only [List.append_assoc, ↓reduceIte, List.length_nil, List.take_zero, List.drop_zero]
  refine sumOver_congr _ _ fun m _ => ?_
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | congr 1


/-- **The owner of a completed coupon is in the owner normal form** (Section 14): the vacua of `M_B` and `M_A`,
then the coupon followed by the genuine cap of the vacuum word, natural for both strands. -/
theorem completedOwner_normalForm (ws : WordProgram) (lb la lc e₀ xB xA xc xIn xV w : ℕ) (he : ws.word e₀ = [])
    (hc : ws.word xc = ws.word xV ++ WordNode.dualWord (ws.word w)) (hIn : ws.word xIn = ws.word w)
    (hlb : lb ∈ T.vacua true) (hla : la ∈ T.vacua false)
    (hlc : lc ∈ T.oldLabels) (notLocal : lc ∉ T.localLabels) (notVac : ∀ s, lc ∉ T.vacua s)
    (oldV : ∀ a ∈ ws.word xV, a.1 ∈ T.oldLetters) (oldW : ∀ a ∈ ws.word w, a.1 ∈ T.oldLetters) :
    T.OwnerNormalForm ws (completedOwner lb la lc e₀ xB xA xc xIn xV w) :=
  ⟨_, _, completedMap lc e₀ xc xIn xV w, rfl, Or.inr ⟨lb, hlb, e₀, xB, rfl⟩, Or.inr ⟨la, hla, e₀, xA, rfl⟩,
    fun s => T.completedMap_natural ws lc e₀ xc xIn xV w he hc hIn hlc notLocal notVac oldV oldW s⟩


/-- **The map of a completed coupon reads the coupon at the reversed input** (Lemma 14.20): the genuine cap pairs the
vacuum ports of the coupon with the inputs, so `J(o, m) = c(o ++ m.reverse)`. -/
theorem completedMap_eval (ws : WordProgram) (lc e₀ xc xIn xV w : ℕ) (he : ws.word e₀ = [])
    (hc : ws.word xc = ws.word xV ++ WordNode.dualWord (ws.word w)) (hIn : ws.word xIn = ws.word w)
    (o m : List ℕ) (vo : Valid T.alphabet.dim (ws.word xV) o) (vm : Valid T.alphabet.dim (ws.word w) m) :
    (completedMap lc e₀ xc xIn xV w).eval T.alphabet ws o m =
      T.alphabet.coupon lc [] (ws.word xc) (o ++ m.reverse) [] := by
  have lo : o.length = (ws.word xV).length := (List.Forall₂.length_eq vo).symm
  have lm : m.length = (ws.word w).length := (List.Forall₂.length_eq vm).symm
  simp only [completedMap, Expr.eval, Expr.src, Expr.tgt, he]
  rw [hc, hIn]
  simp only [List.append_assoc, ↓reduceIte, List.length_nil, List.take_zero, List.drop_zero]
  rw [sumOver_append_word]
  have lw : (WordNode.dualWord (ws.word w)).length = (ws.word w).length := by simp [WordNode.dualWord]
  have o1 : List.take (List.length (ws.word xV)) o = o := by rw [← lo]; simp
  have o2 : List.drop (List.length (ws.word xV)) o = [] := by rw [← lo]; simp
  calc _ = sumOver T.alphabet.dim (ws.word xV) (fun x => (if o = x then (1 : K) else 0) * T.alphabet.coupon lc [] (ws.word xV ++ WordNode.dualWord (ws.word w)) (x ++ m.reverse) []) := by
        refine sumOver_congr T.alphabet.dim _ fun x vx => ?_
        have lx : x.length = (ws.word xV).length := (List.Forall₂.length_eq vx).symm
        rw [sumOver_append_word]
        calc _ = sumOver T.alphabet.dim (WordNode.dualWord (ws.word w)) (fun u =>
                (if u = m.reverse then (1 : K) else 0) * ((if o = x then (1 : K) else 0) * T.alphabet.coupon lc [] (ws.word xV ++ WordNode.dualWord (ws.word w)) (x ++ u) [])) := by
              refine sumOver_congr T.alphabet.dim _ fun u vu => ?_
              have lu : u.length = (ws.word w).length := by rw [← lw]; exact (List.Forall₂.length_eq vu).symm
              have e1 : ∀ v : List ℕ, List.take (List.length (ws.word xV)) (x ++ (u ++ v)) = x := fun v => by
                rw [← lx]; simp
              have e2 : ∀ v : List ℕ, List.drop (List.length (ws.word xV)) (x ++ (u ++ v)) = u ++ v := fun v => by
                rw [← lx]; simp
              have e3 : ∀ v : List ℕ,
                  List.take (List.length (ws.word xV ++ WordNode.dualWord (ws.word w))) (x ++ (u ++ v)) = x ++ u :=
                fun v => by
                  rw [List.length_append, ← lx, lw, ← lu, ← List.append_assoc, ← List.length_append]
                  exact List.take_left
              have e4 : ∀ v : List ℕ,
                  List.drop (List.length (ws.word xV ++ WordNode.dualWord (ws.word w))) (x ++ (u ++ v)) = v :=
                fun v => by
                  rw [List.length_append, ← lx, lw, ← lu, ← List.append_assoc, ← List.length_append]
                  exact List.drop_left
              have e5 : ∀ v : List ℕ, List.drop (List.length (ws.word w)) (u ++ v) = v := fun v => by
                rw [← lu]; simp
              have e6 : ∀ v : List ℕ, List.take (List.length (ws.word w)) (u ++ v) = u := fun v => by
                rw [← lu]; simp
              have key := sumOver_delta_right T.alphabet.dim (ws.word w) m vm (fun v =>
                (if o = x then (1 : K) else 0) * (if v = u.reverse then (1 : K) else 0) * T.alphabet.coupon lc [] (ws.word xV ++ WordNode.dualWord (ws.word w)) (x ++ u) [])
              calc _ = sumOver T.alphabet.dim (ws.word w) (fun v =>
                    (if o = x then (1 : K) else 0) * (if v = u.reverse then (1 : K) else 0) * T.alphabet.coupon lc [] (ws.word xV ++ WordNode.dualWord (ws.word w)) (x ++ u) [] *
                      (if v = m then 1 else 0)) := by
                    refine sumOver_congr T.alphabet.dim _ fun v _ => ?_
                    simp only [e1, e2, e3, e4, e5, e6, o1, o2, true_and]
                    ring
                _ = _ := key
                _ = _ := by
                    by_cases h : u = m.reverse
                    · subst h
                      simp only [List.reverse_reverse, ite_true]
                      ring
                    · have h' : ¬ m = u.reverse := fun e => h (by rw [e, List.reverse_reverse])
                      simp [h, h']
          _ = _ := sumOver_reverse_delta T.alphabet.dim (ws.word w) m vm _
    _ = _ := MagicBlocks.sumOver_delta T.alphabet.dim (ws.word xV) o vo _


/-- **The value of the owner of a completed coupon** (Lemma 14.20: `J_T(ω_(N_B) ⊗ ω_(N_A))`): the coupon read at the
open indices followed by the reversed vacuum indices, contracted with the two flagged vacua. -/
theorem completedOwner_eval (ws : WordProgram) (lb la lc e₀ xB xA xc xIn xV w : ℕ) (he : ws.word e₀ = [])
    (hc : ws.word xc = ws.word xV ++ WordNode.dualWord (ws.word w)) (hIn : ws.word xIn = ws.word w)
    (hBA : ws.word xB ++ ws.word xA = ws.word w) (o : List ℕ) (vo : Valid T.alphabet.dim (ws.word xV) o) :
    (completedOwner lb la lc e₀ xB xA xc xIn xV w).eval T.alphabet ws o [] =
      sumOver T.alphabet.dim (ws.word w) (fun m => T.alphabet.coupon lc [] (ws.word xc) (o ++ m.reverse) [] *
        (T.alphabet.coupon lb [] (ws.word xB) (m.take (ws.word xB).length) [] *
          T.alphabet.coupon la [] (ws.word xA) (m.drop (ws.word xB).length) [])) := by
  have cond : (Expr.tensor (.coupon lb e₀ xB) (.coupon la e₀ xA)).tgt ws =
      (completedMap lc e₀ xc xIn xV w).src ws := by
    simp only [Expr.tgt, Expr.src, completedMap, he, hIn, hBA, List.nil_append]
  rw [completedOwner, Expr.eval, ite_eq_left cond]
  simp only [Expr.tgt, Expr.src, Expr.eval, he, List.length_nil, List.take_nil, List.drop_nil]
  rw [hBA]
  refine sumOver_congr T.alphabet.dim _ fun m vm => ?_
  rw [T.completedMap_eval ws lc e₀ xc xIn xV w he hc hIn o m vo vm]

end ReplayTable

end SymPlGH.Record.Direct
