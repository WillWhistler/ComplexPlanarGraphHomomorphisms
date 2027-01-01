module

public import SymPlGH.Algorithm.Bands.Values

/-!
# Operation 2 has one solution

Section 14 (operation 2 of the reduction). When every orbit passes a band whose function is constant,
the equations of operation 2 have exactly one solution: two solutions agree just after the constant transition of an
orbit, hence along the whole orbit (`System.Solves.unique`). The value word is therefore every solution
(`valueWord_eq_of_solves`), and a solution found by other means is the value word.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

namespace System

variable {B V : Type} {S : System B}

/-- **Every coordinate of a well-formed system lies in a band with a function.** -/
theorem exists_code (hS : S.WF) {x : ℕ} (hx : x < S.size) : ∃ i b, S.bandAt x = some i ∧ S.fnOf i = some b := by
  obtain ⟨i, hi, t, ht, rfl⟩ := exists_src hS hx
  have hiL : i < S.bands.length := lt_length_of_lenOf_pos S (hS.pos i hi)
  refine ⟨i, S.bands[i].2.2, bandAt_srcStart_add hS hi ht, ?_⟩
  unfold fnOf
  rw [List.getElem?_eq_getElem hiL]
  rfl

variable (ι : B → V → V)

/-- Two solutions agreeing at a coordinate agree at every later point of its orbit. -/
theorem Solves.iterate_eq (hS : S.WF) {u w : List V} (hu : S.Solves ι u) (hw : S.Solves ι w) {x : ℕ}
    (hx : x < S.size) (h : u[x]? = w[x]?) : ∀ m, u[S.perm^[m] x]? = w[S.perm^[m] x]?
  | 0 => h
  | m + 1 => by
      rw [Function.iterate_succ_apply']
      have hy : S.perm^[m] x < S.size := (perm_on hS).iterate_lt hx m
      obtain ⟨i, b, hi, hb⟩ := exists_code hS hy
      rw [hu _ hy i b hi hb, hw _ hy i b hi hb, Solves.iterate_eq hS hu hw hx h m]

/-- **Operation 2 has at most one solution** when every orbit passes a band whose function is constant. -/
theorem Solves.unique (hS : S.WF) (hmet : S.ConstMet ι) {u w : List V} (hul : u.length = S.size)
    (hwl : w.length = S.size) (hu : S.Solves ι u) (hw : S.Solves ι w) : u = w := by
  refine List.ext_getElem? fun x => ?_
  by_cases hx : x < S.size
  · obtain ⟨k, i, b, c, hi, hb, hc⟩ := hmet x hx
    have hz : S.perm^[k] x < S.size := (perm_on hS).iterate_lt hx k
    have h1 : u[S.perm (S.perm^[k] x)]? = w[S.perm (S.perm^[k] x)]? := by
      rw [hu _ hz i b hi hb, hw _ hz i b hi hb, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), Option.map_some, Option.map_some, hc, hc]
    obtain ⟨m, hm⟩ := Orbit.symm (perm_on hS) hx ⟨k + 1, Function.iterate_succ_apply' S.perm k x⟩
    rw [← hm]
    exact Solves.iterate_eq ι hS hu hw ((perm_on hS).lt _ hz) h1 m
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end System

/-- **The value word is the solution of operation 2**: every solution with one value per coordinate is the value
word, when every orbit passes a band whose function is constant. -/
theorem valueWord_eq_of_solves {B V : Type} {S : System B} (hS : S.WF) (ι : B → V → V) (val : ℕ → V)
    (hmet : S.ConstMet ι) {u : List V} (hul : u.length = S.size) (hu : S.Solves ι u) :
    WProg.word val (fnEval ι (valueWord S).2.2) (valueWord S).1 (valueWord S).2.1 = u :=
  System.Solves.unique ι hS hmet (valueWord_spec hS ι val hmet).1 hul (valueWord_spec hS ι val hmet).2 hu

end SymPlGH.Algorithm.Bands
