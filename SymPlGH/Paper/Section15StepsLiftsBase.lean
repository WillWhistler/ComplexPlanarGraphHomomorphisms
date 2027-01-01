module

public import SymPlGH.Paper.Section15StepsStrings
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBank
public import SymPlGH.Evaluation.Frames.Projections

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, groups D5 and D6: realisability with lists adjoined, legs, strings and the padding

The constructions of the groups D5 to D10 are made with lists of the two coarse label wires
adjoined, and a map is *realisable* there if it is realisable on the strings of wires that the
lists are (head of Part D, *Lists and numberings*). This file fixes these notions.

* `WordChart R Y`: a wire `Y` read on a boundary of the palette `R`: the sides and the degrees of the
  terminals and an isometric chart from the colourings of the boundary onto `Y`. A map between two
  such wires is **realisable** (`WordChart.Realisable`) if, read in the two charts, it is the table
  of a gadget up to a nonzero scalar.
* `WordChart.tensor`: the string of two wires, its boundary the juxtaposition of the boundaries.
* `WordChart.realisable_projection`: **the principle (P)**, first part: a positive semidefinite
  realisable map of a wire to itself is `0` or a positive multiple of an orthogonal projection, at
  finite type.
* `KindCharts`: the charts of the coarse label wires (one terminal each) and of the leg `V` and its
  dual `Vᵛ`; `KindCharts.listChart`: the list wire `𝒩` of a list of numbers of the two kinds, as a
  wire (`F.Tup sort`); `KindCharts.legString`: a string of legs `V`, `Vᵛ` (a list of `Bool`,
  `true` for `V`), as a wire, with its carrier of the coarse label wires.
* `KindCharts.Realisable`: realisability of a map between strings with lists adjoined,
  `𝒩 ⊗ T → 𝒩 ⊗ T'`.
* `padIndex`, `padMap`: the padded string `T⁺ = (V T Vᵛ)^c` and the padding `f⁺ = 1 ⊗ f ⊗ 1` of a
  map between strings with lists adjoined.
* `legM`, `legH`: the two legs at a place, `M = l(p_c)(𝒩 ⊗ V)` and `H = r(p_c)(𝒩 ⊗ Vᵛ)`, as
  projections; `hostAt` (in Section15StepsLifts): the host `E = (V Vᵛ)^c`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

/-! ### Wires read on a boundary, and realisable maps -/

section Words

variable {l r : ℕ} {Pr : Presentation l r} (R : ResiduePalette Pr)

/-- **A wire read on a boundary** of the palette: the sides and the degrees of its terminals and an
isometric chart from the colourings of the boundary onto the wire. -/
structure WordChart (Y : Type) [Fintype Y] [DecidableEq Y] where
  k : ℕ
  side : Fin k → Bool
  current : Fin k → R.PortCurrent
  chart : Matrix (Fin k → Fin l ⊕ Fin r) Y ℂ
  iso : chartᴴ * chart = 1

variable {R} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

/-- **A realisable map** between two wires read on boundaries: read in the two charts, it is the
table of a gadget of the palette, up to a nonzero scalar. -/
def WordChart.Realisable (A : WordChart R X) (B : WordChart R Y) (f : Matrix Y X ℂ) : Prop :=
  f ∈ R.currentCodeMapBank A.side B.side A.current B.current A.chart B.chart

/-- **The string of two wires**: the boundaries side by side, the chart the product of the charts. -/
def WordChart.tensor (A : WordChart R X) (B : WordChart R Y) : WordChart R (X × Y) where
  k := A.k + B.k
  side := Fin.append A.side B.side
  current := Fin.append A.current B.current
  chart := Matrix.of fun w p => A.chart (fun i => w (Fin.castAdd B.k i)) p.1 *
    B.chart (fun j => w (Fin.natAdd A.k j)) p.2
  iso := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    have hA := congrFun (congrFun A.iso x) x'
    have hB := congrFun (congrFun B.iso y) y'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply] at hA hB ⊢
    rw [← (Fin.appendEquiv A.k B.k).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, star_mul']
    have e : ∑ u : Fin A.k → Fin l ⊕ Fin r, ∑ v : Fin B.k → Fin l ⊕ Fin r,
        star (A.chart u x) * star (B.chart v y) * (A.chart u x' * B.chart v y') =
        (∑ u, star (A.chart u x) * A.chart u x') * ∑ v, star (B.chart v y) * B.chart v y' := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, hA, hB]
    by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [Matrix.one_apply, Prod.ext_iff, hx, hy]

/-- **The principle (P), first part**: at finite type at the boundary, a positive semidefinite
realisable map of a wire to itself is `0` or a positive multiple of an orthogonal projection. -/
theorem WordChart.realisable_projection (A : WordChart R X)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour A.side A.side)).Finite) {f : Matrix X X ℂ}
    (hf : A.Realisable A f) (psd : f.PosSemidef) :
    f = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∃ P, IsOrthProjection P ∧ f = (c : ℂ) • P :=
  powers_rule psd (SymPlGH.Evaluation.Odd.Codes.finitePowerRays_of_mem_bank R A.iso finite hf)

end Words

/-! ### The mate of a passage, read off a cup -/

/-- **A passage whose cup with a second passage is natural has that passage as its mate**: if the
entries of `c` and `c'` are magic arrays and `∑_h B_{h b} (B'_{a h})ᵀ = δ_{a b}` (the cup
`∑ₓ eₓ ⊗ eₓ` carried across by `c` followed by `c'`), then `c'` is the mate of `c`. -/
theorem mate_of_cup {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {c c' : Matrix (Y × D) (D × Y) ℂ} (hc : CheckerboardBlockProjections c)
    (cup : ∀ a b, ∑ h, passageBlock c h b * (passageBlock c' a h)ᵀ = if a = b then 1 else 0) :
    c' = SymPlGH.Paper.StepsDualYB.mate c := by
  have key : ∀ a k, (passageBlock c' a k)ᵀ = passageBlock c k a := by
    intro a k
    have h1 : ∀ b, passageBlock c k b * (passageBlock c' a k)ᵀ =
        if a = b then passageBlock c k b else 0 := by
      intro b
      have e := congrArg (fun M => passageBlock c k b * M) (cup a b)
      simp only [Matrix.mul_sum, ← Matrix.mul_assoc, hc.columnProduct, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
      rw [e]
      split_ifs <;> simp
    have h2 := Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) => h1 b
    rw [← Finset.sum_mul, hc.rowSum, Matrix.one_mul, Finset.sum_ite_eq] at h2
    simpa using h2
  ext ⟨y, a⟩ ⟨k, y'⟩
  have e := congrFun (congrFun (key a k) y') y
  have e2 : passageBlock (SymPlGH.Paper.StepsDualYB.mate c) a k y y' = passageBlock c k a y' y := by
    rw [SymPlGH.Paper.StepsDualYB.passageBlock_mate_of_hermitian c hc.hermitian]; rfl
  exact (show c' (y, a) (k, y') = passageBlock c' a k y y' from rfl).trans
    ((show passageBlock c' a k y y' = (passageBlock c' a k)ᵀ y' y from rfl).trans (e.trans e2.symm))

/-! ### The coarse label wires, the legs and the strings -/

section Kinds

variable {l r : ℕ} {Pr : Presentation l r} (R : ResiduePalette Pr) (F : CodeFamily Bool) (q : ℕ)

/-- **The charts of the wires of Part D**: the coarse label wires `F.X false` (the classes of rows)
and `F.X true` (the classes of columns), each on one terminal, as ranges of realisable projections on
a leg of degree zero; and the leg `V` (`true`) and its dual `Vᵛ` (`false`), on one terminal each,
with the passages of the coarse label wires through them. -/
structure KindCharts where
  kindSide : Bool → Bool
  kindCurrent : Bool → R.PortCurrent
  kindChart : (b : Bool) → Matrix (Fin 1 → Fin l ⊕ Fin r) (F.X b) ℂ
  kindIso : ∀ b, (kindChart b)ᴴ * kindChart b = 1
  legSide : Bool → Bool
  legCurrent : Bool → R.PortCurrent
  legChart : Bool → Matrix (Fin 1 → Fin l ⊕ Fin r) (Fin q) ℂ
  legIso : ∀ b, (legChart b)ᴴ * legChart b = 1
  /-- The passages of the coarse label wires through the leg (`true`) and through its dual. -/
  legCarrier : Bool → F.Carrier (Fin q)
  /-- The passage through the dual leg is the mate of the passage through the leg. -/
  legMate : ∀ s, (legCarrier false).pass s = SymPlGH.Paper.StepsDualYB.mate ((legCarrier true).pass s)

variable {R F q} (K : KindCharts R F q)

/-- A product over the numbers of a list of sums over colours is a sum over colourings. -/
theorem prod_sum_colours {N : ℕ} {C : Type} [Fintype C] [DecidableEq C] (f : Fin N → C → ℂ) :
    ∑ w : Fin N → C, ∏ i, f i (w i) = ∏ i, ∑ c, f i c :=
  (Finset.prod_univ_sum (fun i => (Finset.univ : Finset C)) f).symm

/-- **The list wire `𝒩` as a wire**: the coarse label wire of its kind at every number. -/
def KindCharts.listChart {N : ℕ} (sort : Fin N → Bool) : WordChart R (F.Tup sort) where
  k := N
  side i := K.kindSide (sort i)
  current i := K.kindCurrent (sort i)
  chart := Matrix.of fun w z => ∏ i, K.kindChart (sort i) (fun _ => w i) (z i)
  iso := by
    ext z z'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
    rw [show (∑ w : Fin N → Fin l ⊕ Fin r, (∏ i, star (K.kindChart (sort i) (fun _ => w i) (z i))) *
        ∏ i, K.kindChart (sort i) (fun _ => w i) (z' i)) =
        ∑ w : Fin N → Fin l ⊕ Fin r, ∏ i, (star (K.kindChart (sort i) (fun _ => w i) (z i)) *
          K.kindChart (sort i) (fun _ => w i) (z' i)) from
        Finset.sum_congr rfl fun w _ => (Finset.prod_mul_distrib).symm]
    rw [prod_sum_colours (fun i c => star (K.kindChart (sort i) (fun _ => c) (z i)) *
      K.kindChart (sort i) (fun _ => c) (z' i))]
    have h1 : ∀ i, ∑ c, star (K.kindChart (sort i) (fun _ => c) (z i)) * K.kindChart (sort i) (fun _ => c) (z' i) =
        if z i = z' i then 1 else 0 := by
      intro i
      have h := congrFun (congrFun (K.kindIso (sort i)) (z i)) (z' i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      rw [← h]
      symm
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l ⊕ Fin r)) _ _ (fun j => ?_)
      have hj : j = fun _ => j default := funext fun x => congrArg j (Subsingleton.elim x default)
      rw [hj]
      rfl
    simp only [h1, Matrix.one_apply]
    by_cases hz : z = z'
    · subst hz; simp
    · obtain ⟨i, hi⟩ : ∃ i, z i ≠ z' i := by
        by_contra hh
        push_neg at hh
        exact hz (funext hh)
      rw [if_neg hz]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The empty string, the unit wire on the empty boundary. -/
def emptyWord : WordChart R Unit where
  k := 0
  side := Fin.elim0
  current := Fin.elim0
  chart := Matrix.of fun _ _ => 1
  iso := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply]

/-- One leg, `V` (`true`) or `Vᵛ` (`false`), as a wire on one terminal. -/
def KindCharts.legWord (b : Bool) : WordChart R (Fin q) where
  k := 1
  side _ := K.legSide b
  current _ := K.legCurrent b
  chart := K.legChart b
  iso := K.legIso b

/-- The space of a string of legs, a list of letters (`true` for `V`, `false` for `Vᵛ`). -/
def strType (q : ℕ) : List Bool → Type
  | [] => Unit
  | _ :: T => Fin q × strType q T

instance strType.fintype (q : ℕ) : ∀ T : List Bool, Fintype (strType q T)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: T => @instFintypeProd _ _ _ (strType.fintype q T)

instance strType.decEq (q : ℕ) : ∀ T : List Bool, DecidableEq (strType q T)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: T => @instDecidableEqProd _ _ _ (strType.decEq q T)

/-- **A string of legs as a wire**: the letters side by side. -/
def KindCharts.legString : (T : List Bool) → WordChart R (strType q T)
  | [] => emptyWord
  | b :: T => (K.legWord b).tensor (KindCharts.legString T)

/-- **The passage of the coarse label wires through a string of legs**, letter by letter. -/
def KindCharts.strCarrier : (T : List Bool) → F.Carrier (strType q T)
  | [] => CodeFamily.Carrier.unitC F
  | b :: T => (K.legCarrier b).tensor (KindCharts.strCarrier T)

/-- **A realisable map between strings with lists adjoined**, `𝒩 ⊗ T → 𝒩 ⊗ T'`: realisable on the
strings of wires that the list and the legs are. -/
def KindCharts.Realisable {N : ℕ} (sort : Fin N → Bool) (T T' : List Bool)
    (f : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T) ℂ) : Prop :=
  ((K.listChart sort).tensor (K.legString T)).Realisable ((K.listChart sort).tensor (K.legString T')) f

end Kinds

end SymPlGH.Paper.Section15Steps
