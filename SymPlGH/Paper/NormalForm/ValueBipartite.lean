module

public import SymPlGH.Paper.NormalForm.Value

/-!
# The value of a bipartite block in normal form

A bipartite multigraph is given by its two sides `V_L`, `V_R` and, for every
edge, its end on each side. The value of a rectangular block `B` on it sums
over the colourings of `V_L` by rows and of `V_R` by columns
(`bipartiteSum`). For a bipartite block in normal form with admissible
multiplicities on both sides,

  `Z_B(G) = λ^{|E|} ∏_{v ∈ V_L} r(deg v) ∏_{v ∈ V_R} r'(deg v) · Z_D(G) · ∏_j I(G, S_j; κ_j)`

with `D` the Hadamard part, `R`, `R'` the local factors of the two sides and
`S_j = {v ∈ V_L : b_j(deg v) = 1} ∪ {v ∈ V_R : b'_j(deg v) = 1}`
(Theorems 22.8 and 23.3, sorted mode).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

section Sides

variable {VL VR E : Type} [Fintype VL] [Fintype VR] [Fintype E] [DecidableEq VL] [DecidableEq VR]

/-- The value `Z_B(G)` of a rectangular matrix on a bipartite multigraph whose
edge `ε` joins `left ε ∈ V_L` to `right ε ∈ V_R`. -/
def bipartiteSum {X Y : Type} [Fintype X] [Fintype Y] (left : E → VL) (right : E → VR)
    (B : X → Y → K) : K :=
  ∑ σ : VL → X, ∑ τ : VR → Y, ∏ ε, B (σ (left ε)) (τ (right ε))

/-- The bipartite multigraph as a multigraph on `V_L ⊕ V_R`. -/
def bipartiteGraph (left : E → VL) (right : E → VR) : MultiGraph (VL ⊕ VR) E where
  src ε := .inl (left ε)
  dst ε := .inr (right ε)

/-- Colours of a vertex of a bipartite multigraph: rows on the left, columns on
the right. -/
abbrev sideColours (VL VR X Y : Type) : VL ⊕ VR → Type := Sum.elim (fun _ => X) (fun _ => Y)

instance sideColours.fintype {X Y : Type} [Fintype X] [Fintype Y] :
    ∀ v, Fintype (sideColours VL VR X Y v)
  | .inl _ => inferInstanceAs (Fintype X)
  | .inr _ => inferInstanceAs (Fintype Y)

/-- A function on the colours of each side, as a function of a vertex and its
colour. -/
def sideRec {X Y T : Type} (f : X → T) (g : Y → T) : ∀ v, sideColours VL VR X Y v → T
  | .inl _ => f
  | .inr _ => g

theorem bipartiteSum_eq_pi {X Y : Type} [Fintype X] [Fintype Y] (left : E → VL)
    (right : E → VR) (B : X → Y → K) :
    bipartiteSum left right B =
      ∑ σ : (∀ v, sideColours VL VR X Y v), ∏ ε, B (σ (.inl (left ε))) (σ (.inr (right ε))) := by
  unfold bipartiteSum
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi (sideColours VL VR X Y)).symm _ _ fun _ => rfl

theorem bipartiteSum_equiv {X Y X' Y' : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (left : E → VL) (right : E → VR) (B : X → Y → K) (f : X ≃ X') (g : Y ≃ Y') :
    bipartiteSum left right B =
      bipartiteSum left right (fun x y => B (f.symm x) (g.symm y)) := by
  unfold bipartiteSum
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl VL) f) _ _ fun σ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl VR) g) _ _ fun τ => ?_
  refine Finset.prod_congr rfl fun ε _ => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq,
    Equiv.symm_apply_apply]

end Sides

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)

/-- The local factor `r(d)` of the rows. -/
def rowLocalFactor (n : Fin F.rowTwins → ℕ) (d : ℕ) : K :=
    profileFactor F.rowPhase F.rowMagnitude n d

/-- The local factor `r'(d)` of the columns. -/
def colLocalFactor (n' : Fin F.colTwins → ℕ) (d : ℕ) : K :=
  profileFactor F.colPhase F.colMagnitude n' d

/-- The vector `b(d)` of the sign law of the rows. -/
def rowSignVector (d : ℕ) : Fin F.bits → Bool := profileSignVector F.rowSignLaw d

/-- The vector `b'(d)` of the sign law of the columns. -/
def colSignVector (d : ℕ) : Fin F.bits → Bool := profileSignVector F.colSignLaw d

/-- The sign vector at a vertex of a bipartite multigraph: that of its side, at
its degree. -/
def sideSignVector {VL VR : Type} : VL ⊕ VR → ℕ → Fin F.bits → Bool :=
  Sum.elim (fun _ => F.rowSignVector) (fun _ => F.colSignVector)

/-- The entry formula at two coordinate triples. -/
theorem entry_symm (p : (Fin F.bits → Fin 2) × Fin F.order × Fin F.rowTwins)
    (q : (Fin F.bits → Fin 2) × Fin F.order × Fin F.colTwins) :
    B (F.rowColour.symm p) (F.colColour.symm q) =
      F.scale * gridFactor F.coupling p.1 q.1 * F.hadamard p.2.1 q.2.1 * F.rowMagnitude p.2.2 *
        F.colMagnitude q.2.2 * F.rowPhase p.1 p.2.1 p.2.2 * F.colPhase q.1 q.2.1 q.2.2 :=
  F.entry p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2

/-- **The value of a bipartite block in normal form** (Theorems 22.8 and 23.3). For
admissible multiplicities `n` on the rows and `n'` on the columns and every
bipartite multigraph, the value of the block is `λ^{|E|}`, times the row local
factor at every left vertex and the column local factor at every right vertex,
times the value of the Hadamard part on the same graph, times for every Ising
bit `j` the Ising sum with coupling `κ_j` and a sign at the left vertices with
`b_j(deg v) = 1` and the right vertices with `b'_j(deg v) = 1`. -/
theorem bipartiteSum_eq [Fintype L] [Fintype R] {n : Fin F.rowTwins → ℕ}
    {n' : Fin F.colTwins → ℕ} (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n')
    {VL VR E : Type} [Fintype VL] [Fintype VR] [Fintype E] [DecidableEq VL] [DecidableEq VR]
    [DecidableEq E] (left : E → VL) (right : E → VR) :
    bipartiteSum left right B =
      F.scale ^ Fintype.card E *
        (∏ u, F.rowLocalFactor n ((bipartiteGraph left right).degree (.inl u))) *
        (∏ w, F.colLocalFactor n' ((bipartiteGraph left right).degree (.inr w))) *
        bipartiteSum left right (F.hadamardPart n n') *
        ∏ j, siteInsertedIsingSum (bipartiteGraph left right) (fun _ => F.coupling j)
          (fun v => F.sideSignVector v ((bipartiteGraph left right).degree v) j) := by
  let TL := (Fin F.bits → Fin 2) × Fin F.order × Fin F.rowTwins
  let TR := (Fin F.bits → Fin 2) × Fin F.order × Fin F.colTwins
  set G := bipartiteGraph left right with hG
  let φL : TL → K := fun p => F.rowMagnitude p.2.2 * F.rowPhase p.1 p.2.1 p.2.2
  let φR : TR → K := fun p => F.colMagnitude p.2.2 * F.colPhase p.1 p.2.1 p.2.2
  have h1 : bipartiteSum left right B =
      ∑ σ : (∀ v, sideColours VL VR TL TR v), ∏ ε, F.scale *
        sideRec φL φR _ (σ (G.src ε)) * sideRec φL φR _ (σ (G.dst ε)) *
        F.hadamard (sideRec (fun p : TL => p.2.1) (fun p : TR => p.2.1) _ (σ (G.src ε)))
          (sideRec (fun p : TL => p.2.1) (fun p : TR => p.2.1) _ (σ (G.dst ε))) *
        gridFactor F.coupling (sideRec (fun p : TL => p.1) (fun p : TR => p.1) _ (σ (G.src ε)))
          (sideRec (fun p : TL => p.1) (fun p : TR => p.1) _ (σ (G.dst ε))) := by
    rw [bipartiteSum_equiv left right B F.rowColour F.colColour, bipartiteSum_eq_pi]
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => ?_
    change B (F.rowColour.symm (σ (.inl (left ε)))) (F.colColour.symm (σ (.inr (right ε)))) =
      F.scale * φL (σ (.inl (left ε))) * φR (σ (.inr (right ε))) *
        F.hadamard (σ (.inl (left ε)) : TL).2.1 (σ (.inr (right ε)) : TR).2.1 *
        gridFactor F.coupling (σ (.inl (left ε)) : TL).1 (σ (.inr (right ε)) : TR).1
    refine (F.entry_symm _ _).trans ?_
    simp only [φL, φR]
    ring
  have h2 := gridSum_factor (K := K) G (C := sideColours VL VR TL TR)
    (sideRec (fun p : TL => p.2.1) (fun p : TR => p.2.1))
    (sideRec (fun p : TL => p.1) (fun p : TR => p.1)) (sideRec φL φR) F.scale F.hadamard F.coupling
    (Sum.elim (fun _ a l => F.rowLocalFactor n l * partMoment F.rowPhase n 0 a l)
      (fun _ a l => F.colLocalFactor n' l * partMoment F.colPhase n' 0 a l))
    F.sideSignVector
    (fun v a l s => by
      cases v with
      | inl u =>
        exact (sum_filter_triple (fun p : TL => φL p ^ l) a s).trans
          (twinSum_eq F.rowProfileLaw F.rowSignLaw hn s a l)
      | inr w =>
        exact (sum_filter_triple (fun p : TR => φR p ^ l) a s).trans
          (twinSum_eq F.colProfileLaw F.colSignLaw hn' s a l))
  have h3 : bipartiteSum left right (F.hadamardPart n n') =
      ∑ a : VL ⊕ VR → Fin F.order, (∏ ε, 1 * F.hadamard (a (G.src ε)) (a (G.dst ε))) *
        ∏ v, (Sum.elim (fun _ a l => partMoment F.rowPhase n 0 a l)
          (fun _ a l => partMoment F.colPhase n' 0 a l) : VL ⊕ VR → Fin F.order → ℕ → K)
            v (a v) (G.degree v) := by
    have h := coreSum_eq (K := K) G (C := sideColours VL VR (F.RowPartColour n)
      (F.ColPartColour n'))
      (sideRec (fun y : F.RowPartColour n => y.1) (fun y : F.ColPartColour n' => y.1))
      (sideRec (fun y : F.RowPartColour n => F.rowPhase 0 y.1 y.2.1)
        (fun y : F.ColPartColour n' => F.colPhase 0 y.1 y.2.1)) 1 F.hadamard
      (Sum.elim (fun _ a l => partMoment F.rowPhase n 0 a l)
        (fun _ a l => partMoment F.colPhase n' 0 a l))
      (fun v a l => by
        cases v with
        | inl u => exact sum_filter_copies (fun a k => F.rowPhase 0 a k ^ l) a
        | inr w => exact sum_filter_copies (fun a k => F.colPhase 0 a k ^ l) a)
    refine Eq.trans ?_ h
    refine Eq.trans (bipartiteSum_eq_pi left right (fun x y => F.hadamardPart n n' x y)) ?_
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => ?_
    unfold hadamardPart
    simp only [one_mul]
    rfl
  rw [h1]
  refine h2.trans ?_
  rw [h3]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, one_mul,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

end BipartiteNormalForm

end SymPlGH.Paper
