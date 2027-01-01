module

public import SymPlGH.Hardness.Sorted.ThreadNetBasic
public import PlanarHom.Basic
public import SymPlGH.Hardness.Sorted.ThreadNetCharge

/-!
# Thread: the network of the actual gadget and its compression

Theorem 29.2 and Section 28. The threaded walk
starts from the network of an actual two-row gadget `G`: one trunk per
column vertex, carrying the column weight and one `K`-edge of sign `+` per
edge of `G` at that column (`initParts`). The old rows are the two
terminals and the private row vertices of `G`, numbered by `rowEq`.

The class-level table of `G` (`classTable`) sums the native colours of the
private vertices, with a weight at every private vertex (the row weight at
a row, the column weight at a column) and one factor `K(row, column)` per
edge; its block compression (`classCompression`) sums the coordinates `u`
of the two terminals in the block `l`.

`compG_initParts`: the compressed tensor `compG` of the threaded network at
`h = 0`, with the outer labels of `ThreadInstance`, is the block compression
of the class-level table of `G` (the case `h = 0`, for Theorem 29.2).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel PlanarHom
open scoped BigOperators

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K)

/-- The private row vertices of a sorted gadget (shore `0`). -/
abbrev GRows {V : Type} (sort : V → Fin 2) : Type := {v : V // sort v = 0}

/-- The column vertices of a sorted gadget (the other shore). -/
abbrev GCols {V : Type} (sort : V → Fin 2) : Type := {v : V // ¬ sort v = 0}

/-- **A sorted two-row gadget** read as a network: every edge joins a row
(a terminal or a private row vertex) to a column. -/
structure GadgetNet (O : OldRows ι) where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  graph : MultiGraph (Fin 2 ⊕ V) E
  sort : V → Fin 2
  rowEnd : E → Fin 2 ⊕ GRows sort
  colEnd : E → GCols sort
  ends : ∀ ε, (graph.src ε = Sum.map id Subtype.val (rowEnd ε) ∧ graph.dst ε = .inr (colEnd ε).1) ∨
    (graph.src ε = .inr (colEnd ε).1 ∧ graph.dst ε = Sum.map id Subtype.val (rowEnd ε))
  rowEq : Fin 2 ⊕ GRows sort ≃ Fin O.base
  rowEq_r₁ : (rowEq (.inl 0)).val = O.r₁
  rowEq_r₂ : (rowEq (.inl 1)).val = O.r₂

attribute [instance] GadgetNet.fintypeV GadgetNet.decEqV GadgetNet.fintypeE GadgetNet.decEqE

namespace GadgetNet

variable {O : OldRows ι} (Γ : GadgetNet O)

/-- The `K`-edges of the trunk of a column. -/
def colEdges (c : GCols Γ.sort) : List Edge :=
  (univ.filter fun ε => Γ.colEnd ε = c).toList.map fun ε => ((Γ.rowEq (Γ.rowEnd ε)).val, true)

/-- **The network of the gadget**: one trunk per column, with its weight
and its edges. -/
def initParts (cw : GCols Γ.sort → ι → ℂ) : List (Part ι (GCols Γ.sort)) :=
  (univ : Finset (GCols Γ.sort)).toList.map fun c => .trunk c (cw c) (Γ.colEdges c)

/-- The colour of a row end, the terminals at `x`, `y`. -/
def rowCol (f : Γ.V → ι) (x y : ι) : Fin 2 ⊕ GRows Γ.sort → ι := Sum.elim ![x, y] fun v => f v.1

/-- **The class-level table of the gadget**: the private vertices summed
with their weights, one factor `K(row, column)` per edge. -/
def classTable (rw : GRows Γ.sort → ι → ℂ) (cw : GCols Γ.sort → ι → ℂ) (x y : ι) : ℂ :=
  ∑ f : Γ.V → ι, ((∏ v : GRows Γ.sort, rw v (f v.1)) * ∏ c : GCols Γ.sort, cw c (f c.1)) *
    ∏ ε, K (Γ.rowCol f x y (Γ.rowEnd ε)) (f (Γ.colEnd ε).1)

/-- **The block compression of the class-level table** (for Theorem 29.2): the
coordinates of the two terminals summed in the block `l`. -/
def classCompression (rw : GRows Γ.sort → ι → ℂ) (cw : GCols Γ.sort → ι → ℂ) (l : Fin k)
    (x y : Fin e → Bool) : ℂ :=
  ∑ u₁ : Fin a, ∑ u₂ : Fin a, Γ.classTable (K := K) rw cw (lab.symm ((l, x), u₁)) (lab.symm ((l, y), u₂))

/-- Inner rows are distinct from the two old rows. -/
theorem inner_ne (v : GRows Γ.sort) :
    (Γ.rowEq (.inr v)).val ≠ O.r₁ ∧ (Γ.rowEq (.inr v)).val ≠ O.r₂ := by
  constructor
  · intro h
    have := Γ.rowEq.injective (Fin.ext (h.trans Γ.rowEq_r₁.symm))
    cases this
  · intro h
    have := Γ.rowEq.injective (Fin.ext (h.trans Γ.rowEq_r₂.symm))
    cases this

/-- The private rows are the inner old rows. -/
def innerEquiv : GRows Γ.sort ≃ O.Inner :=
  Equiv.ofBijective (fun v => ⟨Γ.rowEq (.inr v), Γ.inner_ne v⟩)
    ⟨fun v w hvw => by
      have := Γ.rowEq.injective (congrArg Subtype.val hvw)
      exact Sum.inr.inj this,
     fun r => by
      rcases hq : Γ.rowEq.symm r.1 with t | v
      · exfalso
        have hr : Γ.rowEq (.inl t) = r.1 := by rw [← hq, Equiv.apply_symm_apply]
        fin_cases t
        · exact r.2.1 (by rw [← hr]; exact Γ.rowEq_r₁)
        · exact r.2.2 (by rw [← hr]; exact Γ.rowEq_r₂)
      · refine ⟨v, Subtype.ext ?_⟩
        simp only
        rw [← hq, Equiv.apply_symm_apply]⟩

/-- The inner row equivalence agrees with the row numbering. -/
theorem innerEquiv_val (v : GRows Γ.sort) : ((Γ.innerEquiv v).1 : Fin O.base) = Γ.rowEq (.inr v) := rfl

variable {κ : Type}

/-- The vertex functions of the trunks, edge by edge. -/
theorem netK_init (cw : GCols Γ.sort → ι → ℂ) (L : ℕ → ι) (cl : GCols Γ.sort → R.J) :
    netK R L cl (Γ.initParts cw) = ∏ c : GCols Γ.sort, ∑ c' ∈ cols R (cl c),
      cw c c' * ∏ ε ∈ univ.filter (fun ε => Γ.colEnd ε = c), K (L (Γ.rowEq (Γ.rowEnd ε))) c' := by
  unfold netK initParts
  rw [List.map_map, Finset.prod_map_toList]
  refine Finset.prod_congr rfl fun c _ => ?_
  simp only [Function.comp_apply, partK, colEdges, List.map_map]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.prod_map_toList]
  rfl

/-- Summing the `K`-network of the initial parts over column labels gives the sum over column
    colourings `fc` of `∏ c, cw c (fc c)` times the product over edges of `K` at the row label and
    the column colour of each edge. -/
theorem sum_cl_init (cw : GCols Γ.sort → ι → ℂ) (L : ℕ → ι) :
    ∑ cl : GCols Γ.sort → R.J, netK R L cl (Γ.initParts cw) =
      ∑ fc : GCols Γ.sort → ι, (∏ c, cw c (fc c)) *
        ∏ ε, K (L (Γ.rowEq (Γ.rowEnd ε))) (fc (Γ.colEnd ε)) := by
  simp_rw [Γ.netK_init R cw L]
  rw [← Fintype.prod_sum (fun c j => ∑ c' ∈ cols R j,
    cw c c' * ∏ ε ∈ univ.filter (fun ε => Γ.colEnd ε = c), K (L (Γ.rowEq (Γ.rowEnd ε))) c')]
  have hfib : ∀ c : GCols Γ.sort, ∑ j : R.J, ∑ c' ∈ cols R j,
      cw c c' * ∏ ε ∈ univ.filter (fun ε => Γ.colEnd ε = c), K (L (Γ.rowEq (Γ.rowEnd ε))) c' =
      ∑ c', cw c c' * ∏ ε ∈ univ.filter (fun ε => Γ.colEnd ε = c), K (L (Γ.rowEq (Γ.rowEnd ε))) c' :=
    fun c => Finset.sum_fiberwise univ R.cls _
  simp_rw [hfib]
  rw [Fintype.prod_sum (fun c c' =>
    cw c c' * ∏ ε ∈ univ.filter (fun ε => Γ.colEnd ε = c), K (L (Γ.rowEq (Γ.rowEnd ε))) c')]
  refine Fintype.sum_congr _ _ fun fc => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_fiberwise univ Γ.colEnd (fun ε => K (L (Γ.rowEq (Γ.rowEnd ε))) (fc (Γ.colEnd ε)))]
  refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun ε hε => ?_
  rw [(Finset.mem_filter.mp hε).2]

/-- A sum over colourings of the gadget vertices splits into sums over row and column colourings. -/
theorem sum_split (F : (GRows Γ.sort → ι) → (GCols Γ.sort → ι) → ℂ) :
    ∑ f : Γ.V → ι, F (fun v => f v.1) (fun c => f c.1) = ∑ fr, ∑ fc, F fr fc := by
  let eqv : (Γ.V → ι) ≃ (GRows Γ.sort → ι) × (GCols Γ.sort → ι) :=
    (Equiv.arrowCongr (Equiv.sumCompl fun v => Γ.sort v = 0).symm (Equiv.refl ι)).trans
      (Equiv.sumArrowEquivProdArrow _ _ ι)
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eqv]
  rfl

/-- The row labels of the outer labels at the block `l`, without the
column classes. -/
def loG (l : Fin k) (x y : Fin e → Bool) (gi : O.Inner → ι) (u : Fin a × Fin a) (r : ℕ) : ι :=
  if r = O.r₁ then lab.symm ((l, x), u.1)
  else if r = O.r₂ then lab.symm ((l, y), u.2)
  else if hr : r < O.base ∧ (r ≠ O.r₁ ∧ r ≠ O.r₂) then gi ⟨⟨r, hr.1⟩, hr.2⟩
  else lab.symm ((l, x), u.1)

/-- The outer labelling of the gadget at the row of `t` is the colour with label `(l, x)` and
    hidden index `u.1` at the first old row, the colour with label `(l, y)` and hidden index `u.2`
    at the second old row, and `fr t` at an inner row. -/
theorem loG_rowEq (l : Fin k) (x y : Fin e → Bool) (fr : GRows Γ.sort → ι) (u : Fin a × Fin a)
    (t : Fin 2 ⊕ GRows Γ.sort) :
    loG (lab := lab) l x y (fr ∘ Γ.innerEquiv.symm) u (Γ.rowEq t) =
      Sum.elim ![lab.symm ((l, x), u.1), lab.symm ((l, y), u.2)] fr t := by
  rcases t with t | v
  · fin_cases t
    · simp [loG, Γ.rowEq_r₁]
    · simp [loG, Γ.rowEq_r₂, O.r₁_ne.symm]
  · have hv := (Γ.innerEquiv v).2
    rw [← Γ.innerEquiv_val v]
    simp only [loG, hv.1, hv.2, ↓reduceIte, (Γ.innerEquiv v).1.isLt, ne_eq,
      not_false_eq_true, and_self, ↓reduceDIte, Function.comp_apply, Sum.elim_inr]
    rw [show (⟨⟨((Γ.innerEquiv v).1 : ℕ), (Γ.innerEquiv v).1.isLt⟩, hv⟩ : O.Inner) = Γ.innerEquiv v from
      rfl, Equiv.symm_apply_apply]

/-- **The case `h = 0` of the block compressions** (for Theorem 29.2): the compressed tensor of the network
of the gadget is the block compression of its class-level table. -/
theorem compG_initParts {h : ℕ} (H : History (GCols Γ.sort) R h O.base) (rw : GRows Γ.sort → ι → ℂ)
    (cw : GCols Γ.sort → ι → ℂ) (hN0 : H.N 0 = Γ.initParts cw)
    (hw : ∀ v : GRows Γ.sort, O.weight (Γ.rowEq (.inr v)).val = rw v) (l : Fin k) (x y : Fin e → Bool) :
    compG H (outerW R O x y) (outerLo R O l x y) (outerCl R O x y) =
      Γ.classCompression (lab := lab) (K := K) rw cw l x y := by
  unfold compG classCompression classTable
  rw [hN0]
  simp only [Fintype.sum_prod_type]
  change ∑ gi : O.Inner → ι, ∑ cl : GCols Γ.sort → R.J, ∑ u₁ : Fin a, ∑ u₂ : Fin a,
      (∏ r : O.Inner, O.weight r.1.val (gi r)) *
        netK R (loG (lab := lab) l x y gi (u₁, u₂)) cl (Γ.initParts cw) = _
  have hcl : ∀ gi : O.Inner → ι, ∑ cl : GCols Γ.sort → R.J, ∑ u₁ : Fin a, ∑ u₂ : Fin a,
      (∏ r : O.Inner, O.weight r.1.val (gi r)) *
        netK R (loG (lab := lab) l x y gi (u₁, u₂)) cl (Γ.initParts cw) =
      ∑ u₁ : Fin a, ∑ u₂ : Fin a, (∏ r : O.Inner, O.weight r.1.val (gi r)) *
        ∑ fc : GCols Γ.sort → ι, (∏ c, cw c (fc c)) *
          ∏ ε, K (loG (lab := lab) l x y gi (u₁, u₂) (Γ.rowEq (Γ.rowEnd ε))) (fc (Γ.colEnd ε)) := by
    intro gi
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun u₁ => ?_
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun u₂ => ?_
    rw [← Finset.mul_sum, Γ.sum_cl_init R cw]
  simp_rw [hcl]
  rw [← Equiv.sum_comp (Equiv.arrowCongr Γ.innerEquiv (Equiv.refl ι))]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun u₁ => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun u₂ => ?_
  have hsplit := Γ.sum_split (fun fr fc => ((∏ v : GRows Γ.sort, rw v (fr v)) * ∏ c, cw c (fc c)) *
    ∏ ε, K (Sum.elim ![lab.symm ((l, x), u₁), lab.symm ((l, y), u₂)] fr (Γ.rowEnd ε)) (fc (Γ.colEnd ε)))
  refine Eq.trans ?_ hsplit.symm
  refine Fintype.sum_congr _ _ fun fr => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun fc => ?_
  have hW : (∏ r : O.Inner, O.weight r.1.val ((Equiv.arrowCongr Γ.innerEquiv (Equiv.refl ι)) fr r)) =
      ∏ v : GRows Γ.sort, rw v (fr v) := by
    rw [← Equiv.prod_comp Γ.innerEquiv]
    refine Fintype.prod_congr _ _ fun v => ?_
    simp [Equiv.arrowCongr_apply, ← hw v, Γ.innerEquiv_val]
  rw [hW]
  have hK : ∀ ε, K (loG (lab := lab) l x y ((Equiv.arrowCongr Γ.innerEquiv (Equiv.refl ι)) fr) (u₁, u₂)
      (Γ.rowEq (Γ.rowEnd ε))) (fc (Γ.colEnd ε)) =
      K (Sum.elim ![lab.symm ((l, x), u₁), lab.symm ((l, y), u₂)] fr (Γ.rowEnd ε)) (fc (Γ.colEnd ε)) := by
    intro ε
    rw [show (Equiv.arrowCongr Γ.innerEquiv (Equiv.refl ι)) fr = fr ∘ Γ.innerEquiv.symm from rfl,
      Γ.loG_rowEq]
  rw [Fintype.prod_congr _ _ hK]
  ring

/-- The network of the gadget consists of trunks. -/
theorem initParts_trunk (cw : GCols Γ.sort → ι → ℂ) :
    ∀ p ∈ Γ.initParts cw, ∃ col fld es, p = .trunk col fld es := by
  intro p hp
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
  exact ⟨_, _, _, rfl⟩

/-- The charge of a row of the gadget is its number of edges (every edge
of `G` is a `K`-edge of sign `+`). -/
theorem rowCharge_initParts (cw : GCols Γ.sort → ι → ℂ) (t : Fin 2 ⊕ GRows Γ.sort) :
    rowCharge (Γ.initParts cw) (Γ.rowEq t).val = ((univ.filter fun ε => Γ.rowEnd ε = t).card : ℤ) := by
  unfold rowCharge initParts
  rw [List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_apply, Part.edgesOf, colEdges, List.map_map, Finset.sum_map_toList]
  rw [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_fiberwise univ Γ.colEnd (fun ε => ((if Γ.rowEnd ε = t then 1 else 0 : ℕ) : ℤ))]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ε _ => ?_
  simp only [edgeSign, ↓reduceIte, Fin.val_inj, Γ.rowEq.injective.eq_iff]
  split_ifs <;> simp

end GadgetNet

end SymPlGH.Hardness.Sorted.Thread
