module

public import SymPlGH.Decision.Even.Open.BBLocal

/-!
# Fresh names for the open moves

See Section 14: M2 and the black bigon name their new legs by fresh names carrying the letters of the words they read. A
letter function has a supply (`Supply`) when every letter is the letter of a name outside any finite list. The letter
function of the reduction is fixed once, with a supply, and every move draws its names from it outside the names in
use.

* `Supply.extend`: a letter function with a supply that agrees with a given one on a finite list of names;
* `Supply.allocate`: distinct fresh names whose letters are a given word, after a list of distinct names and outside a
  further list;
* `M2Names.exists_of_supply`, `BBNames.exists_of_supply`: the names of M2 and of the black bigon, outside a given list,
  with the letters the new trees read on them (the strip sides with the other orientations, `flipLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **A supply of names**: every letter is the letter of a name outside any finite list. -/
def Supply (f : ℕ → Letter) : Prop := ∀ (w : List ℕ) a, ∃ j ∉ w, f j = a

/-- Every member of a list of naturals is at most the maximum of the list. -/
theorem le_foldr_max_of_mem : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | y :: l, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (le_foldr_max_of_mem h).trans (le_max_right _ _)

/-- **A letter function with a supply** agreeing with `old` on the names `keys`: off `keys` the name `⟨⟨a, b⟩, n⟩`
(by `Nat.pair`) carries the letter `(a, b = 1)`, and a name with second component above a finite list lies outside it. -/
theorem Supply.extend (old : ℕ → Letter) (keys : List ℕ) :
    ∃ f, Supply f ∧ ∀ i ∈ keys, f i = old i := by
  let f := fun i => if i ∈ keys then old i else (i.unpair.1.unpair.1, decide (i.unpair.1.unpair.2 = 1))
  refine ⟨f, ?_, by intro i hi; simp [f, hi]⟩
  rintro w ⟨a, b⟩
  let n := ((keys ++ w).foldr max 0) + 1
  let j := Nat.pair (Nat.pair a b.toNat) n
  have h : j ∉ keys ++ w := by
    intro hm
    exact Nat.not_succ_le_self _ ((Nat.right_le_pair _ n).trans (le_foldr_max_of_mem hm))
  rw [List.mem_append, not_or] at h
  refine ⟨j, h.2, ?_⟩
  show (if j ∈ keys then old j else (j.unpair.1.unpair.1, decide (j.unpair.1.unpair.2 = 1))) = (a, b)
  simp only [h.1, ↓reduceIte]
  simp only [j, Nat.unpair_pair]
  cases b <;> rfl

namespace Supply

variable {f : ℕ → Letter} (hf : Supply f)
include hf

/-- **Fresh names for a word**: after the distinct names `u`, distinct new names outside `avoid` whose letters are the
letters of `w`. -/
theorem allocate (avoid : List ℕ) (w : Word) (u : List ℕ) (hu : u.Nodup) :
    ∃ z : List ℕ, (u ++ z).Nodup ∧ (∀ x ∈ avoid, x ∉ z) ∧ z.map f = w := by
  induction w generalizing u with
  | nil => exact ⟨[], by simpa, by simp, rfl⟩
  | cons a w ih =>
    obtain ⟨i, hi, he⟩ := hf (u ++ avoid) a
    rw [List.mem_append, not_or] at hi
    have h' : (u ++ [i]).Nodup := by
      simp [List.nodup_append, hu]
      rintro x hx rfl
      exact hi.1 hx
    obtain ⟨z, hz, hdis, hm⟩ := ih _ h'
    refine ⟨i :: z, by simpa using hz, ?_, by simp [he, hm]⟩
    intro x hx
    simp only [List.mem_cons, not_or]
    exact ⟨fun e => hi.2 (e ▸ hx), hdis x hx⟩

end Supply

/-- The letter with the other orientation. -/
abbrev flipLetter := @SymPlGH.Record.Direct.dualLetter

variable {Kt : OpenKit} {letters : List ℕ} {ltr : ℕ → Letter}

/-- **The names of M2 exist** for a letter function with a supply, outside a given list of names: the renamed legs of a
good interval with distinct legs carry the word `Y` of the interval and the strip legs carry `Y` with the other
orientations (the first side of the strip reads the dual of `Y`), avoiding the legs of the root tree `Tx`. -/
theorem M2Names.exists_of_supply (hf : Supply ltr) {Fz : List (Bool × CTree)} (Tx : CTree) (avoid : List ℕ)
    (g : GoodFringes Kt letters Fz) (h : (intervalLegs Fz).Nodup) :
    ∃ nm : M2Names Kt ltr Fz Tx, (∀ n ∈ avoid, n ∉ nm.yf ∧ n ∉ nm.ys) ∧
      nm.yf.map ltr = Fz.flatMap (fun a => a.2.word (Kt.strand a.1)) ∧
      nm.ys.map ltr = (Fz.flatMap fun a => a.2.word (Kt.strand a.1)).map flipLetter := by
  let w := Fz.flatMap fun a => a.2.word (Kt.strand a.1)
  obtain ⟨a, ha, fa, ma⟩ := hf.allocate (Tx.legs ++ avoid) w _ h
  obtain ⟨b, hb, fb, mb⟩ := hf.allocate (Tx.legs ++ avoid) (w.map flipLetter) _ ha
  have hw : w.length = (intervalLegs Fz).length := (intervalLegs_length Fz g).symm
  have la : a.length = (intervalLegs Fz).length := by rw [← hw, ← ma, List.length_map]
  have lb : b.length = (intervalLegs Fz).length := by rw [← hw, ← List.length_map (f := flipLetter), ← mb,
    List.length_map]
  have da : a.map (fun n => (ltr n).1) = w.map Prod.fst := by rw [← ma, List.map_map]; rfl
  have db : b.map (fun n => (ltr n).1) = w.map Prod.fst := by
    rw [show b.map (fun n => (ltr n).1) = (b.map ltr).map Prod.fst by rw [List.map_map]; rfl, mb, List.map_map]
    rfl
  exact ⟨⟨a, b, la, lb, by simpa only [List.append_assoc] using hb,
    fun n hn => ⟨fa n (List.mem_append_left _ hn), fb n (List.mem_append_left _ hn)⟩, da, db⟩,
    fun n hn => ⟨fa n (List.mem_append_right _ hn), fb n (List.mem_append_right _ hn)⟩, ma, mb⟩

/-- **The names of a black bigon exist** for a letter function with a supply, outside a given list of names, with the
letters read by the two grafts: the strip legs `zpx` at `P_x` carry the fringe word of `I` with the other orientations
and the legs `zpy` at `Q_y` the fringe word of `I`; the copies `zLx` at `P_x` carry the word of the leaves of the shore
`L` of `J I` and the strip legs `zLy` at `Q_y` that word with the other orientations. -/
theorem BBNames.exists_of_supply (hf : Supply ltr) {I J : List (Bool × CTree)} (avoid : List ℕ)
    (g : GoodFringes Kt letters (J ++ I)) (h : (intervalLegs J ++ intervalLegs I).Nodup) :
    ∃ nm : BBNames Kt ltr I J, (∀ n ∈ avoid, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy) ∧
      nm.zpx.map ltr = (fringeWord (I.map (toFringe Kt))).map flipLetter ∧
      nm.zpy.map ltr = fringeWord (I.map (toFringe Kt)) ∧
      nm.zLx.map ltr = lWord ((J ++ I).map (toFringe Kt)) ∧
      nm.zLy.map ltr = (lWord ((J ++ I).map (toFringe Kt))).map flipLetter := by
  let w := fringeWord (I.map (toFringe Kt))
  let u := lWord ((J ++ I).map (toFringe Kt))
  have hw : w.length = (intervalLegs I).length := by
    unfold w
    rw [fringeWord_map_toFringe]
    exact (intervalLegs_length (Kt := Kt) (letters := letters) I
      fun x hx => g x (List.mem_append_right _ hx)).symm
  have hu : u.length = (lLegs (J ++ I)).length := lWord_length _ g
  obtain ⟨a, ha, fa, ma⟩ := hf.allocate avoid (w.map flipLetter) _ h
  obtain ⟨b, hb, fb, mb⟩ := hf.allocate avoid w _ ha
  obtain ⟨c, hc, fc, mc⟩ := hf.allocate avoid u _ hb
  obtain ⟨d, hd, fd, md⟩ := hf.allocate avoid (u.map flipLetter) _ hc
  have len : ∀ (z : List ℕ) (v : Word), z.map ltr = v → z.length = v.length := fun z v e => by
    rw [← e, List.length_map]
  have fst : ∀ (z : List ℕ) (v : Word), z.map ltr = v → z.map (fun n => (ltr n).1) = v.map Prod.fst :=
    fun z v e => by rw [← e, List.map_map]; rfl
  have fstf : ∀ v : Word, (v.map flipLetter).map Prod.fst = v.map Prod.fst := fun v => by
    rw [List.map_map]; rfl
  refine ⟨⟨a, b, c, d, by rw [len a _ ma, List.length_map, hw], by rw [len b _ mb, hw],
    by rw [len c _ mc, hu], by rw [len d _ md, List.length_map, hu],
    by simpa only [List.append_assoc] using hd, by rw [fst a _ ma, fstf], fst b _ mb, fst c _ mc,
    by rw [fst d _ md, fstf]⟩, fun n hn => ?_, ma, mb, mc, md⟩
  simp only [List.mem_append, not_or]
  exact ⟨⟨⟨fa n hn, fb n hn⟩, fc n hn⟩, fd n hn⟩

end SymPlGH.Decision.Even.Open
