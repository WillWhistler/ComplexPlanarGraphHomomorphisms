module

public import SymPlGH.Algorithm.Bands.Lines
public import SymPlGH.Algorithm.Bands.FirstReturn
public import SymPlGH.Algorithm.Bands.Words

/-!
# One reduction of a band system

See Section 29. Compare the last band `a` of the source line with the last band `b` of the image line.

* `a = b`: the final interval of length `|a|` is isolated; it is removed (`Record.iso`).
* `|a| > |b|`: the final `|b|` coordinates are the image of `b` and a suffix of the source of `a`. They are deleted,
  `a` is shortened by `|b|`, and `b` takes the removed part of the image of `a`, just after the shortened `a` when `a`
  keeps the order and just before it when `a` reverses; `b` gets the product of the two signs and the composite of the
  functions, that of `b` first (`Record.move`: the deleted coordinates read the function of `b` on its source).
* `|a| < |b|`: the transposed move: the final `|a|` coordinates are the source of `a` and a suffix of the image of `b`;
  `a` takes, as its source, the part of the source of `b` entering them; the deleted coordinates read the function of
  `b` on that part.
* `|a| = |b|`: the first move with `a` exhausted: `a` is dropped and `b` takes its image.

On the remaining prefix `[0, M')` the reduced permutation is the first return of the permutation (`StepSpec.perm`), the
function of a reduced band is the composite of the functions along the skipped portion (`StepSpec.fn`), every deleted
coordinate has its successor in the prefix (`StepSpec.succ`), and every deleted coordinate is the image of a coordinate
of the recorded slice under the recorded function (`StepSpec.pred`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **A record of one reduction**: an isolated final interval (its length, sign and function), or a deleted final
interval whose values are the function `f` applied to the slice of `l` values from `s`, reversed when `rev`. -/
inductive Record where
  | iso (w : ℕ) (rev : Bool) (f : ℕ)
  | move (l s : ℕ) (rev : Bool) (f : ℕ)

namespace System

/-- The function address of a band (zero off the table). -/
def fnAt (S : System ℕ) (i : ℕ) : ℕ := (S.fnOf i).getD 0

/-- The band at a coordinate (zero off `[0, M)`). -/
def band {B : Type} (S : System B) (x : ℕ) : ℕ := (S.bandAt x).getD 0

end System

variable {B : Type}

/-- **One reduction** (Lemma 14.34), with the function program extended by the composite of a reduced band; none on the
empty system. -/
def step (S : System ℕ) (fp : List (FnNode B)) : Option (System ℕ × List (FnNode B) × Record) :=
  match S.src.getLast?, S.img.getLast? with
  | some a, some b =>
      if a = b then
        some ((S.bands, S.src.dropLast, S.img.dropLast), fp, .iso (S.lenOf a) (S.revOf a) (S.fnAt a))
      else if S.lenOf b < S.lenOf a then
        some ((((S.bands.set a (S.lenOf a - S.lenOf b, S.revOf a, S.fnAt a)).set b
            (S.lenOf b, S.revOf a ^^ S.revOf b, fp.length)), S.src,
            if S.revOf a then insertBefore a b S.img.dropLast else insertAfter a b S.img.dropLast),
          fp ++ [.comp (S.fnAt a) (S.fnAt b)], .move (S.lenOf b) (S.srcStart b) (S.revOf b) (S.fnAt b))
      else if S.lenOf a < S.lenOf b then
        some ((((S.bands.set b (S.lenOf b - S.lenOf a, S.revOf b, S.fnAt b)).set a
            (S.lenOf a, S.revOf a ^^ S.revOf b, fp.length)),
            (if S.revOf b then insertBefore b a S.src.dropLast else insertAfter b a S.src.dropLast), S.img),
          fp ++ [.comp (S.fnAt a) (S.fnAt b)],
          .move (S.lenOf a) (S.srcStart b + if S.revOf b then 0 else S.lenOf b - S.lenOf a) (S.revOf b) (S.fnAt b))
      else
        some (((S.bands.set b (S.lenOf a, S.revOf a ^^ S.revOf b, fp.length)), S.src.dropLast,
            replaceFirst a b S.img.dropLast),
          fp ++ [.comp (S.fnAt a) (S.fnAt b)], .move (S.lenOf a) (S.srcStart b) (S.revOf b) (S.fnAt b))
  | _, _ => none

/-- Every band on the lines has a function address in the program. -/
def FnOK (S : System ℕ) (fp : List (FnNode B)) : Prop := ∀ i ∈ S.src, S.fnAt i < fp.length

/-- The function of the transition at a coordinate. -/
def transFn {V : Type} (ι : B → V → V) (S : System ℕ) (fp : List (FnNode B)) (x : ℕ) : V → V :=
  fnEval ι fp (S.fnAt (S.band x))

/-- **The properties of a move** (the three cases other than isolation). -/
structure StepSpec (S S' : System ℕ) (fp fp' : List (FnNode B)) (l s : ℕ) (ρ : Bool) (f : ℕ) : Prop where
  wf : S'.WF
  size : S'.size + l = S.size
  pos : 0 < l
  slice : s + l ≤ S'.size
  fnOK : FnOK S' fp'
  ext : ∃ e, fp' = fp ++ e
  perm : ∀ x < S'.size, S'.perm x = firstReturn S.perm S'.size x
  succ : ∀ d, S'.size ≤ d → d < S.size → S.perm d < S'.size
  pred : ∀ x < S.size, S'.size ≤ S.perm x →
    s ≤ x ∧ x < s + l ∧ S.perm x = S'.size + (if ρ then l - 1 - (x - s) else x - s) ∧ S.fnAt (S.band x) = f
  fn : ∀ {V : Type} (ι : B → V → V), ∀ x < S'.size,
    transFn ι S' fp' x = compAlong S.perm (transFn ι S fp) x (retTime S.perm S'.size x)

/-- **The properties of an isolation.** -/
structure IsoSpec (S S' : System ℕ) (w : ℕ) (ρ : Bool) (f : ℕ) : Prop where
  wf : S'.WF
  size : S'.size + w = S.size
  pos : 0 < w
  perm : ∀ x < S'.size, S'.perm x = S.perm x
  band : ∀ x < S'.size, S'.fnAt (S'.band x) = S.fnAt (S.band x)
  inside : ∀ t < w, S.perm (S'.size + t) = S'.size + (if ρ then w - 1 - t else t) ∧
    S.fnAt (S.band (S'.size + t)) = f

/-! ## Common facts -/

/-- If `f x` leaves `[0, M')` and `f (f x)` returns, the first return time is two and the first
    return is `f (f x)`. -/
theorem firstReturn_eq_two {f : ℕ → ℕ} {M' x : ℕ} (h1 : M' ≤ f x) (h2 : f (f x) < M') :
    retTime f M' x = 2 ∧ firstReturn f M' x = f (f x) := by
  have hr : retTime f M' x = 2 := by
    refine le_antisymm (retTime_le (by omega) h2) ?_
    by_contra hlt
    have h1' : retTime f M' x = 1 := by have := retTime_pos (f := f) (M' := M') x; omega
    have := (retTime_spec (f := f) (M' := M') ⟨1, h2⟩).1
    rw [h1'] at this
    exact absurd this (Nat.not_lt.mpr h1)
  exact ⟨hr, by rw [firstReturn, hr]; rfl⟩

/-- The offset through two bands: the second of length `la` entered at `la - l` plus the offset in the first. -/
theorem offset_two (ra rb : Bool) {la l t : ℕ} (ht : t < l) (hl : l ≤ la) :
    (if ra then la - 1 - (la - l + (if rb then l - 1 - t else t)) else la - l + (if rb then l - 1 - t else t)) =
      (if ra then 0 else la - l) + (if (ra ^^ rb) then l - 1 - t else t) := by
  cases ra <;> cases rb <;> simp <;> omega

/-- The offset in a band shortened at the end of its source. -/
theorem offset_short (ra : Bool) {la l t : ℕ} (ht : t < la - l) :
    (if ra then l else 0) + (if ra then la - l - 1 - t else t) = (if ra then la - 1 - t else t) := by
  cases ra
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      Nat.zero_add]
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    omega

/-- Composing along one step of the orbit gives the map at the starting point. -/
theorem compAlong_one {V : Type} (f : ℕ → ℕ) (T : ℕ → V → V) (x : ℕ) : compAlong f T x 1 = T x := rfl

/-- Composing along two steps of the orbit gives `T (f x) ∘ T x`. -/
theorem compAlong_two {V : Type} (f : ℕ → ℕ) (T : ℕ → V → V) (x : ℕ) :
    compAlong f T x 2 = fun v => T (f x) (T x v) := rfl

namespace System

variable {S : System ℕ}

/-- In a well-formed system, the coordinate at offset `t` from the source start of band `i` belongs
    to band `i`. -/
theorem band_srcStart_add (hS : S.WF) {i t : ℕ} (hi : i ∈ S.src) (ht : t < S.lenOf i) :
    S.band (S.srcStart i + t) = i := by
  rw [band, bandAt_srcStart_add hS hi ht]
  rfl

/-- The last band of the source line ends the line. -/
theorem srcStart_last (hS : S.WF) {a : ℕ} (h : S.src.getLast? = some a) : S.srcStart a + S.lenOf a = S.size := by
  have e := eq_dropLast_append h
  have ha : a ∉ S.src.dropLast := by
    have := hS.nodup
    rw [e] at this
    exact fun hm => (List.nodup_append.mp this).2.2 a hm a (List.mem_singleton_self a) rfl
  unfold srcStart size
  rw [e, startOn_mid S.lenOf [] ha, List.map_append, List.sum_append]
  simp

/-- The last band of the image line ends the line. -/
theorem imgStart_last (hS : S.WF) {b : ℕ} (h : S.img.getLast? = some b) : S.imgStart b + S.lenOf b = S.size := by
  have e := eq_dropLast_append h
  have hb : b ∉ S.img.dropLast := by
    have := hS.img_nodup
    rw [e] at this
    exact fun hm => (List.nodup_append.mp this).2.2 b hm b (List.mem_singleton_self b) rfl
  unfold imgStart
  rw [← hS.size_img, e, startOn_mid S.lenOf [] hb, List.map_append, List.sum_append]
  simp

/-- The last band of the source line is a band of the source line. -/
theorem mem_src_of_getLast? {a : ℕ} (h : S.src.getLast? = some a) : a ∈ S.src :=
  List.mem_of_getLast? h

/-- In a well-formed system, the last band of the image line is a band of the source line. -/
theorem mem_src_of_img_getLast? (hS : S.WF) {b : ℕ} (h : S.img.getLast? = some b) : b ∈ S.src :=
  hS.mem_img.mp (List.mem_of_getLast? h)

end System

end SymPlGH.Algorithm.Bands
