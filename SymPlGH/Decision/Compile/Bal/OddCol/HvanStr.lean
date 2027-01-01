module

public import SymPlGH.Decision.Loops.Cut.GradedRules
public import SymPlGH.Decision.Compile.Bal.Graded.StringProg
public import SymPlGH.Decision.Spaces.Graded.GLiftIn

/-!
# The grades of the input letters along the cut letters of a word

See Section 44. The string of a word of
input letters is the concatenation of their strings (`nstr_inWord_flatMap`). When these are the normal strings of
grades, the exponents of the concatenation are the sums of the grades modulo the finite orders
(`expo_flatMap_normStr`), and two concatenations whose sums of grades agree modulo the orders reduce to one string
(`reducePath_flatMap_eq`; Section 44: two strings of the same grade reduce to the
same string).

The grades are read from the counts of a spanning tree (Section 44) by a map vanishing on the row lattice and additive
modulo the orders. The count of a concatenation is the sum of the counts (`SpanTree.cnt_flatMap`), the map takes sums
to sums modulo the orders (`gr_sum`), and when the count of `w u⁻¹` lies in the lattice the words `u` and `w` have one
grade
(`gr_modEq_of_inL`, `sum_gr_modEq`): Section 44: any nonzero target block `X → Y` gives `[X] = [Y]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded
open SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded

universe u v

/-! ### The string of a word of input letters -/

section Inputs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  (gc : GradedChecks (d := d) G) (gi : GradedInputs G gc)

/-- **The string of a word of input letters** is the concatenation of their strings. -/
theorem nstr_inWord_flatMap : ∀ es : List gi.ι, nstr gc gi (inWord gc gi es) = es.flatMap gi.v
  | [] => rfl
  | [e] => by
    show gi.v e = _
    simp
  | e :: e' :: es => by
    show gi.v e ++ nstr gc gi (inWord gc gi (e' :: es)) = _
    rw [nstr_inWord_flatMap (e' :: es)]
    exact (List.flatMap_cons ..).symm

end Inputs

/-! ### Concatenations of normal strings -/

section Strings

variable {Φ : Factors}

/-- **The exponents of a concatenation of normal strings are the sums of their grades** modulo the orders. -/
theorem expo_flatMap_normStr {τ : Type} (Gt : τ → Fin Φ.n → ℤ) (s : τ → List (GLetter Φ.n)) (j : Fin Φ.n) :
    ∀ ts : List τ, (∀ t ∈ ts, s t = normStr Φ (Gt t)) →
      Φ.expo (ts.flatMap s) j ≡ (ts.map fun t => Gt t j).sum [ZMOD (Φ.ord j : ℤ)]
  | [], _ => by simp [Int.ModEq]
  | t :: ts, h => by
    rw [List.flatMap_cons, Φ.expo_append, List.map_cons, List.sum_cons, h t List.mem_cons_self]
    exact (expo_normStr_modEq (Gt t) j).add
      (expo_flatMap_normStr Gt s j ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

/-- A concatenation of normal strings is valid. -/
theorem valid_flatMap_normStr {τ : Type} (Gt : τ → Fin Φ.n → ℤ) (s : τ → List (GLetter Φ.n)) :
    ∀ ts : List τ, (∀ t ∈ ts, s t = normStr Φ (Gt t)) → Φ.Valid (ts.flatMap s)
  | [], _ => by simp [Factors.Valid]
  | t :: ts, h => by
    rw [List.flatMap_cons, Φ.valid_append, h t List.mem_cons_self]
    exact ⟨valid_normStr _, valid_flatMap_normStr Gt s ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')⟩

/-- **Valid strings of one grade reduce to one string** by the first-rule procedure (Section 44). -/
theorem reducePath_eq_of_grade {w w' : List (GLetter Φ.n)} (hv : Φ.Valid w) (hv' : Φ.Valid w')
    (hg : Φ.grade w = Φ.grade w') :
    (reducePath (FactorsC.fac Φ) (w.map (FactorsC.cl Φ))).2 =
      (reducePath (FactorsC.fac Φ) (w'.map (FactorsC.cl Φ))).2 := by
  obtain ⟨v₁, h₁, r₁, i₁⟩ := FactorsC.reducePath_spec Φ w
  obtain ⟨v₂, h₂, r₂, i₂⟩ := FactorsC.reducePath_spec Φ w'
  rw [h₁, h₂, Φ.reduce_unique hv hv' hg r₁ r₂ i₁ i₂]

/-- **Concatenated normal strings whose sums of grades agree modulo the orders reduce to one string.** -/
theorem reducePath_flatMap_eq {τ : Type} (Gt : τ → Fin Φ.n → ℤ) (s : τ → List (GLetter Φ.n))
    {ts ts' : List τ} (h : ∀ t ∈ ts, s t = normStr Φ (Gt t)) (h' : ∀ t ∈ ts', s t = normStr Φ (Gt t))
    (hsum : ∀ j, (ts.map fun t => Gt t j).sum ≡ (ts'.map fun t => Gt t j).sum [ZMOD (Φ.ord j : ℤ)]) :
    (reducePath (FactorsC.fac Φ) ((ts.flatMap s).map (FactorsC.cl Φ))).2 =
      (reducePath (FactorsC.fac Φ) ((ts'.flatMap s).map (FactorsC.cl Φ))).2 := by
  refine reducePath_eq_of_grade (valid_flatMap_normStr Gt s ts h) (valid_flatMap_normStr Gt s ts' h') ?_
  funext j
  exact (expo_flatMap_normStr Gt s j ts h).trans ((hsum j).trans (expo_flatMap_normStr Gt s j ts' h').symm)

end Strings

/-! ### Grades read from the counts -/

section Counts

variable {g : LoopGraph} {b : Fin g.nv} (T : LoopGraph.SpanTree g b)

/-- A difference vanishing modulo `m` is a congruence modulo `m`. -/
theorem modEq_of_sub_emod {a b m : ℤ} (h : (a - b) % m = 0) : b ≡ a [ZMOD m] :=
  Int.modEq_iff_dvd.2 (Int.dvd_of_emod_eq_zero h)

variable {n : ℕ} (ord : Fin n → ℕ) (Gr : (Fin g.nv × g.Pos → ℤ) → Fin n → ℤ)
  (hGr0 : ∀ v, T.InL v → ∀ i, Gr v i % (ord i : ℤ) = 0)
  (hGradd : ∀ v v' i, (Gr (fun x => v x + v' x) i - (Gr v i + Gr v' i)) % (ord i : ℤ) = 0)

include hGr0 hGradd

/-- **The grade of a sum is the sum of the grades** modulo the orders. -/
theorem gr_sum {τ : Type} (f : τ → (Fin g.nv × g.Pos → ℤ)) (i : Fin n) :
    ∀ ts : List τ, Gr (fun e => (ts.map fun t => f t e).sum) i ≡ (ts.map fun t => Gr (f t) i).sum
      [ZMOD (ord i : ℤ)]
  | [] => by
    have h0 := hGr0 _ (LoopGraph.SpanTree.InL.zero T) i
    show Gr (fun _ => 0) i % (ord i : ℤ) = 0 % (ord i : ℤ)
    rw [h0, Int.zero_emod]
  | t :: ts => by
    have ih := gr_sum f i ts
    have ha := modEq_of_sub_emod (hGradd (f t) (fun e => (ts.map fun t => f t e).sum) i)
    simp only [List.map_cons, List.sum_cons]
    exact ha.symm.trans ((Int.ModEq.refl _).add ih)

/-- **Words whose count difference lies in the row lattice have one grade** (Section 44 and Theorem 44.3). -/
theorem gr_modEq_of_inL {u w : List g.Letter} (h : T.InL (T.cnt (w ++ g.inv u))) (i : Fin n) :
    Gr (T.cnt u) i ≡ Gr (T.cnt w) i [ZMOD (ord i : ℤ)] := by
  have ha := modEq_of_sub_emod (hGradd (T.cnt u) (T.cnt (w ++ g.inv u)) i)
  have hf : (fun x => T.cnt u x + T.cnt (w ++ g.inv u) x) = T.cnt w := by
    funext x
    rw [T.cnt_append, T.cnt_inv]
    ring
  rw [hf] at ha
  have h0 : (0 : ℤ) ≡ Gr (T.cnt (w ++ g.inv u)) i [ZMOD (ord i : ℤ)] :=
    modEq_of_sub_emod (by rw [sub_zero]; exact hGr0 _ h i)
  calc Gr (T.cnt u) i = Gr (T.cnt u) i + 0 := (add_zero _).symm
    _ ≡ Gr (T.cnt u) i + Gr (T.cnt (w ++ g.inv u)) i [ZMOD (ord i : ℤ)] := (Int.ModEq.refl _).add h0
    _ ≡ Gr (T.cnt w) i [ZMOD (ord i : ℤ)] := ha

/-- **Along two concatenations whose count difference lies in the row lattice the sums of the grades agree** modulo
the orders. -/
theorem sum_gr_modEq {τ : Type} (f : τ → List g.Letter) {ts ts' : List τ}
    (h : T.InL (T.cnt (ts'.flatMap f ++ g.inv (ts.flatMap f)))) (i : Fin n) :
    (ts.map fun t => Gr (T.cnt (f t)) i).sum ≡ (ts'.map fun t => Gr (T.cnt (f t)) i).sum [ZMOD (ord i : ℤ)] := by
  have e1 : ∀ l : List τ, (fun e => (l.map fun t => T.cnt (f t) e).sum) = T.cnt (l.flatMap f) := fun l => by
    funext e
    rw [T.cnt_flatMap l f e]
  have k := gr_modEq_of_inL T ord Gr hGr0 hGradd h i
  have a1 := gr_sum T ord Gr hGr0 hGradd (fun t => T.cnt (f t)) i ts
  have a2 := gr_sum T ord Gr hGr0 hGradd (fun t => T.cnt (f t)) i ts'
  rw [e1] at a1 a2
  exact a1.symm.trans (k.trans a2)

end Counts

end SymPlGH.Decision.Compile.Bal.OddCol
