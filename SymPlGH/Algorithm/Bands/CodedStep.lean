module

public import SymPlGH.Algorithm.Bands.Marks
public import Mathlib.Algebra.Group.End

/-!
# The reduction of a system with codes in a monoid

Section 14, operation 2 of the interval calculation, whose compositions of functions keep their form.
The reduction of a band system acts on the codes of its bands only through the composite of the two bands of a move
(`step`, the function of the composite the function of the winner after that of the moved band). With codes in a monoid
the reduction runs on the coded system itself (`cstep`): a moved band takes the product of the code of the winner and
its own; its records (`CRecord`) carry codes in place of function addresses.

* `step_fnView`: the reduction of the band codes read through their functions (`fnView`, codes in the monoid of
  functions under composition) is the reduction of the coded system of functions.
* `cstep_boolView`: with all codes forgotten (`boolView`, every band unmarked) the reduction is the marked reduction:
  the coded reduction has the lines, lengths and signs of the marked one.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {M : Type} [Monoid M]

namespace System

/-- The code of a band (the unit off the table). -/
def codeOf (S : System M) (i : ℕ) : M := (S.fnOf i).getD 1

end System

/-- **A record of the reduction of a coded system**: an isolated final interval with the code of its band, a deleted
final interval read from a slice under a code, or `k` whole turns of a winner of code `t`: of a source winner over the
blocks read from slices under codes, of an image winner (`img`) over the last values of the total length of the
slices. -/
inductive CRecord (M : Type) where
  | iso (w : ℕ) (rev : Bool) (c : M)
  | move (l s : ℕ) (rev : Bool) (c : M)
  | batch (k : ℕ) (t : M) (slices : List (ℕ × ℕ × Bool × M)) (img : Bool)

/-- **One reduction of a coded system**, as `step` with the composite of two bands coded by the product of the code of
the winner and that of the moved band. -/
def cstep (S : System M) : Option (System M × CRecord M) :=
  match S.src.getLast?, S.img.getLast? with
  | some a, some b =>
      if a = b then
        some ((S.bands, S.src.dropLast, S.img.dropLast), .iso (S.lenOf a) (S.revOf a) (S.codeOf a))
      else if S.lenOf b < S.lenOf a then
        some ((((S.bands.set a (S.lenOf a - S.lenOf b, S.revOf a, S.codeOf a)).set b
            (S.lenOf b, S.revOf a ^^ S.revOf b, S.codeOf a * S.codeOf b)), S.src,
            if S.revOf a then insertBefore a b S.img.dropLast else insertAfter a b S.img.dropLast),
          .move (S.lenOf b) (S.srcStart b) (S.revOf b) (S.codeOf b))
      else if S.lenOf a < S.lenOf b then
        some ((((S.bands.set b (S.lenOf b - S.lenOf a, S.revOf b, S.codeOf b)).set a
            (S.lenOf a, S.revOf a ^^ S.revOf b, S.codeOf a * S.codeOf b)),
            (if S.revOf b then insertBefore b a S.src.dropLast else insertAfter b a S.src.dropLast), S.img),
          .move (S.lenOf a) (S.srcStart b + if S.revOf b then 0 else S.lenOf b - S.lenOf a) (S.revOf b) (S.codeOf b))
      else
        some (((S.bands.set b (S.lenOf a, S.revOf a ^^ S.revOf b, S.codeOf a * S.codeOf b)), S.src.dropLast,
            replaceFirst a b S.img.dropLast),
          .move (S.lenOf a) (S.srcStart b) (S.revOf b) (S.codeOf b))
  | _, _ => none

/-! ## The codes read through their functions -/

section Functions

variable {B V : Type} (ι : B → V → V)

/-- A function as an element of the monoid of functions under composition. -/
def endOf (f : V → V) : Function.End V := f

/-- **The coded system of functions of a system of band codes**: every code replaced by its function. -/
def fnView (S : System ℕ) (fp : List (FnNode B)) : System (Function.End V) :=
  (S.bands.map fun b => (b.1, b.2.1, endOf (fnEval ι fp b.2.2)), S.src, S.img)

/-- A record of the band codes read through their functions. -/
def toCRec (ev : ℕ → Function.End V) : Record → CRecord (Function.End V)
  | .iso w ρ f => .iso w ρ (ev f)
  | .move l s ρ f => .move l s ρ (ev f)

namespace System

variable {ι} {S : System ℕ} {fp : List (FnNode B)}

/-- The function view keeps band lengths. -/
theorem lenOf_fnView (i : ℕ) : (fnView ι S fp).lenOf i = S.lenOf i := by
  change ((S.bands.map fun b => (b.1, b.2.1, endOf (fnEval ι fp b.2.2)))[i]?.map Prod.fst).getD 0 =
    (S.bands[i]?.map Prod.fst).getD 0
  rw [List.getElem?_map]
  cases S.bands[i]? <;> rfl

/-- The function view keeps band orientations. -/
theorem revOf_fnView (i : ℕ) : (fnView ι S fp).revOf i = S.revOf i := by
  change ((S.bands.map fun b => (b.1, b.2.1, endOf (fnEval ι fp b.2.2)))[i]?.map fun b => b.2.1).getD
    false = (S.bands[i]?.map fun b => b.2.1).getD false
  rw [List.getElem?_map]
  cases S.bands[i]? <;> rfl

/-- The function view keeps source start positions. -/
theorem srcStart_fnView (i : ℕ) : (fnView ι S fp).srcStart i = S.srcStart i := by
  unfold srcStart
  rw [show (fnView ι S fp).lenOf = S.lenOf from funext lenOf_fnView]
  rfl

/-- The code of a band in the function view is the value of its address in the function program. -/
theorem codeOf_fnView {i : ℕ} (hi : i < S.bands.length) :
    (fnView ι S fp).codeOf i = endOf (fnEval ι fp (S.fnAt i)) := by
  change ((S.bands.map fun b => (b.1, b.2.1, endOf (fnEval ι fp b.2.2)))[i]?.map fun b => b.2.2).getD
      (1 : Function.End V) = endOf (fnEval ι fp ((S.bands[i]?.map fun b => b.2.2).getD 0))
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- The function view of a well-formed system is well formed. -/
theorem WF.fnView (hS : S.WF) : (Bands.fnView ι S fp).WF :=
  ⟨hS.nodup, hS.perm, fun i hi => by rw [lenOf_fnView]; exact hS.pos i hi⟩

end System

/-- Appending a composition node to the function program evaluates to the product of the two
    values. -/
theorem fnEval_comp_mul (fp : List (FnNode B)) (a c : ℕ) :
    endOf (fnEval ι (fp ++ [.comp a c]) fp.length) = endOf (fnEval ι fp a) * endOf (fnEval ι fp c) := by
  rw [fnEval_push_comp]
  rfl

/-- In a well-formed system whose function codes all lie in `fp`, the function code of each source
    band indexes into `fp`. -/
theorem fnAt_lt' {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {i : ℕ} (hi : i ∈ S.src) :
    S.fnAt i < fp.length := by
  have hil : i < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos i hi)
  unfold System.fnAt System.fnOf
  rw [List.getElem?_eq_getElem hil, Option.map_some, Option.getD_some]
  exact hfn _ (List.getElem_mem hil)

/-- **The reduction of the coded system of functions is the reduction of the band codes, read through their
functions.** -/
theorem step_fnView {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) :
    cstep (fnView ι S fp) =
      (step S fp).map fun x => (fnView ι x.1 x.2.1, toCRec (fun f => endOf (fnEval ι x.2.1 f)) x.2.2) := by
  have hlen : (fnView ι S fp).lenOf = S.lenOf := funext System.lenOf_fnView
  have hrev : (fnView ι S fp).revOf = S.revOf := funext System.revOf_fnView
  have hst : (fnView ι S fp).srcStart = S.srcStart := funext System.srcStart_fnView
  unfold cstep step
  rw [show (fnView ι S fp).src = S.src from rfl, show (fnView ι S fp).img = S.img from rfl, hlen, hrev, hst]
  cases ha : S.src.getLast? with
  | none => rfl
  | some a =>
    cases hb : S.img.getLast? with
    | none => rfl
    | some b =>
      have haS : a ∈ S.src := List.mem_of_getLast? ha
      have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
      have hal : a < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos a haS)
      have hbl : b < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos b hbS)
      have hca := System.codeOf_fnView (ι := ι) (fp := fp) hal
      have hcb := System.codeOf_fnView (ι := ι) (fp := fp) hbl
      have hfa : S.fnAt a < fp.length := fnAt_lt' hS hfn haS
      have hfb : S.fnAt b < fp.length := fnAt_lt' hS hfn hbS
      have e1 : ∀ e : List (FnNode B), S.bands.map (fun x => (x.1, x.2.1, endOf (fnEval ι (fp ++ e) x.2.2))) =
          S.bands.map (fun x => (x.1, x.2.1, endOf (fnEval ι fp x.2.2))) := fun e =>
        List.map_congr_left fun x hx => by
          simp only [Prod.mk.injEq, true_and]
          rw [fnEval_append _ _ _ (hfn x hx)]
      have hA : endOf (fnEval ι (fp ++ [FnNode.comp (S.fnAt a) (S.fnAt b)]) (S.fnAt a)) =
          endOf (fnEval ι fp (S.fnAt a)) := congrArg endOf (fnEval_append _ _ _ hfa)
      have hB : endOf (fnEval ι (fp ++ [FnNode.comp (S.fnAt a) (S.fnAt b)]) (S.fnAt b)) =
          endOf (fnEval ι fp (S.fnAt b)) := congrArg endOf (fnEval_append _ _ _ hfb)
      simp only
      rw [hca, hcb]
      by_cases hab : a = b
      · rw [ite_eq_left hab, ite_eq_left hab]
        rfl
      · rw [ite_eq_right hab, ite_eq_right hab]
        by_cases h1 : S.lenOf b < S.lenOf a
        · rw [ite_eq_left h1, ite_eq_left h1, Option.map_some]
          simp only [fnView, System.bands, System.src, System.img, List.map_set, e1, hA, hB, fnEval_comp_mul, toCRec]
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : S.lenOf a < S.lenOf b
          · rw [ite_eq_left h2, ite_eq_left h2, Option.map_some]
            simp only [fnView, System.bands, System.src, System.img, List.map_set, e1, hB, fnEval_comp_mul, toCRec]
          · rw [ite_eq_right h2, ite_eq_right h2, Option.map_some]
            simp only [fnView, System.bands, System.src, System.img, List.map_set, e1, hB, fnEval_comp_mul, toCRec]

end Functions

/-! ## The codes forgotten -/

section Forget

variable {N : Type}

/-- **A coded system with its codes forgotten**: every band unmarked. -/
def boolView (S : System N) : System Bool := (S.bands.map fun b => (b.1, b.2.1, false), S.src, S.img)

/-- A record with its codes forgotten. -/
def toMRecB : CRecord N → MRecord
  | .iso w ρ _ => .iso w ρ false
  | .move l s ρ _ => .move l s ρ
  | .batch k _ slices _ => .batch k (slices.map fun x => (x.1, x.2.1, x.2.2.1))

namespace System

variable {S : System N}

/-- The Boolean view of a system keeps the length of every band. -/
theorem lenOf_boolView (i : ℕ) : (boolView S).lenOf i = S.lenOf i := by
  change ((S.bands.map fun b => (b.1, b.2.1, false))[i]?.map Prod.fst).getD 0 = (S.bands[i]?.map Prod.fst).getD 0
  rw [List.getElem?_map]
  cases S.bands[i]? <;> rfl

/-- The Boolean view keeps band orientations. -/
theorem revOf_boolView (i : ℕ) : (boolView S).revOf i = S.revOf i := by
  change ((S.bands.map fun b => (b.1, b.2.1, false))[i]?.map fun b => b.2.1).getD false =
    (S.bands[i]?.map fun b => b.2.1).getD false
  rw [List.getElem?_map]
  cases S.bands[i]? <;> rfl

/-- The Boolean view of a system keeps the source start of every band. -/
theorem srcStart_boolView (i : ℕ) : (boolView S).srcStart i = S.srcStart i := by
  unfold srcStart
  rw [show (boolView S).lenOf = S.lenOf from funext lenOf_boolView]
  rfl

/-- Every band of the Boolean view is unmarked. -/
theorem markOf_boolView (i : ℕ) : (boolView S).markOf i = false := by
  change ((S.bands.map fun b => (b.1, b.2.1, false))[i]?.map fun b => b.2.2).getD false = false
  rw [List.getElem?_map]
  cases S.bands[i]? <;> rfl

/-- The Boolean view of a well-formed system is well formed. -/
theorem WF.boolView (hS : S.WF) : (Bands.boolView S).WF :=
  ⟨hS.nodup, hS.perm, fun i hi => by rw [lenOf_boolView]; exact hS.pos i hi⟩

end System

end Forget

/-- **With the codes forgotten the coded reduction is the marked reduction.** -/
theorem cstep_boolView (S : System M) :
    mstep (boolView S) = (cstep S).map fun x => (boolView x.1, toMRecB x.2) := by
  have hlen : (boolView S).lenOf = S.lenOf := funext System.lenOf_boolView
  have hrev : (boolView S).revOf = S.revOf := funext System.revOf_boolView
  have hst : (boolView S).srcStart = S.srcStart := funext System.srcStart_boolView
  have hmk : (boolView S).markOf = fun _ => false := funext System.markOf_boolView
  unfold mstep cstep
  rw [show (boolView S).src = S.src from rfl, show (boolView S).img = S.img from rfl, hlen, hrev, hst, hmk]
  cases S.src.getLast? with
  | none => rfl
  | some a =>
    cases S.img.getLast? with
    | none => rfl
    | some b =>
      simp only
      by_cases hab : a = b
      · rw [ite_eq_left hab, ite_eq_left hab]
        rfl
      · rw [ite_eq_right hab, ite_eq_right hab]
        by_cases h1 : S.lenOf b < S.lenOf a
        · rw [ite_eq_left h1, ite_eq_left h1, Option.map_some]
          simp only [boolView, System.bands, System.src, System.img, List.map_set, Bool.or_false, toMRecB]
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : S.lenOf a < S.lenOf b
          · rw [ite_eq_left h2, ite_eq_left h2, Option.map_some]
            simp only [boolView, System.bands, System.src, System.img, List.map_set, Bool.or_false, toMRecB]
          · rw [ite_eq_right h2, ite_eq_right h2, Option.map_some]
            simp only [boolView, System.bands, System.src, System.img, List.map_set, Bool.or_false, toMRecB]

end SymPlGH.Algorithm.Bands
