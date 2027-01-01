module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueExpr
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCapProd

/-!
# The class sum of a walk

See Section 17. The value of the compiled expression of a valid walk is the class
sum of the walk (`walkClassSum`): over the class maps `σ` of its vertices, the product of the
weights `wt (vertexLine v) (σ v)`, of `U (σ child) (σ parent)` over the tree edges (down steps), and
of `U (σ (vertex of τ k)) (σ (vertex of k))` over the outgoing off-tree legs `k`
(`cfgSum_eq_walkClassSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {𝕜 : Type} [CommRing 𝕜] {n : ℕ} (c₀ : Fin n) {steps : List WalkStep}

/-- The class of a vertex under a class map of the vertices. -/
def vcol (c₀ : Fin n) (σ : Fin (vertexCountN steps) → Fin n) (v : ℕ) : Fin n :=
  if h : v < vertexCountN steps then σ ⟨v, h⟩ else c₀

variable (hN : 0 < N) (steps) (U : Fin n → Fin n → 𝕜) (wt : LineLetter N → Fin n → 𝕜) in
/-- **The class sum of a walk.** -/
def walkClassSum : 𝕜 :=
  ∑ σ : Fin (vertexCountN steps) → Fin n,
    (∏ v : Fin (vertexCountN steps), wt (vertexLine hN steps v) (σ v)) *
    (∏ k ∈ Finset.range steps.length, if tagAt steps k = 0 then
      U (vcol c₀ σ (childAt steps k)) (vcol c₀ σ (vertexAt steps k)) else 1) *
    (∏ k ∈ Finset.range steps.length, if OutLeg steps k then
      U (vcol c₀ σ (vertexAt steps (tauN steps k))) (vcol c₀ σ (vertexAt steps k)) else 1)

/-- The product of `f` over the filtered range is a product over a finset. -/
theorem list_prod_filter_range (p : ℕ → Prop) [DecidablePred p] (f : ℕ → 𝕜) : ∀ m : ℕ,
    (((List.range m).filter fun j => p j).map f).prod =
      ∏ k ∈ Finset.range m, if p k then f k else 1
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.prod_append,
      list_prod_filter_range p f m, Finset.prod_range_succ]
    by_cases h : p m <;> simp [h]

omit c₀ in
/-- **Summing the free classes**: the classes of the positions other than the marked ones are the
base class; at a marked position `j` the class `y` carries `F y (a j) · [y = b j]`. -/
theorem sum_free {m : ℕ} (c₀ : Fin n) (P : Fin m → Prop) [DecidablePred P] (a b : Fin m → Fin n)
    (F : Fin n → Fin n → 𝕜) :
    ∑ c : Fin m → Fin n, (if ∀ j, ¬ P j → c j = c₀ then (1 : 𝕜) else 0) *
        (∏ j, if P j then F (c j) (a j) else 1) * (∏ j, if P j then (if c j = b j then 1 else 0) else 1) =
      ∏ j, if P j then F (b j) (a j) else 1 := by
  have hg : ∀ c : Fin m → Fin n, (if ∀ j, ¬ P j → c j = c₀ then (1 : 𝕜) else 0) *
      (∏ j, if P j then F (c j) (a j) else 1) * (∏ j, if P j then (if c j = b j then 1 else 0) else 1) =
      ∏ j, (if P j then F (c j) (a j) * (if c j = b j then 1 else 0) else (if c j = c₀ then 1 else 0)) := by
    intro c
    have hb : (if ∀ j, ¬ P j → c j = c₀ then (1 : 𝕜) else 0) =
        ∏ j, (if ¬ P j → c j = c₀ then (1 : 𝕜) else 0) := by
      simp [Fintype.prod_boole]
    rw [hb, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : P j <;> simp [hj]
  simp_rw [hg]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun j y => if P j then F y (a j) * (if y = b j then 1 else 0) else (if y = c₀ then 1 else 0))]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : P j <;> simp [hj]

variable (hv : ValidWalk steps) (hl : LegsPaired steps)
include hv hl

/-- **The factor of the caps of the done legs** is the product over the outgoing legs. -/
theorem capFactor_doneAt (caps : List ℕ) (word : List (ℕ × VertexCode))
    (hw : word.map Prod.fst = ((List.range steps.length).filter fun j => tagAt steps j = 2).map
      (edgeAt steps))
    (hrun : capRun word caps = some []) (x : Cfg steps n) :
    capFactor (𝕜 := 𝕜) c₀ (doneAt steps steps.length) caps (doneCls c₀ steps.length x) =
      ∏ k ∈ Finset.range steps.length, if OutLeg steps k then
        (if freeAt c₀ x k = colAt c₀ x (vertexAt steps (tauN steps k)) then 1 else 0) else 1 := by
  set J := (List.range steps.length).filter fun j => tagAt steps j = 2 with hJ
  have hmemJ : ∀ j, j ∈ J ↔ j < steps.length ∧ tagAt steps j = 2 := by
    intro j; simp [hJ]
  let cls : ℕ → Fin n := fun j =>
    if outN steps j then freeAt c₀ x j else colAt c₀ x (vertexAt steps j)
  have h1 := capFactor_of_capRun (𝕜 := 𝕜) c₀ hv hl cls caps J word
    (List.nodup_range.filter _) (fun j hj => (hmemJ j).mp hj)
    (fun j hj => (hmemJ _).mpr (tauN_leg2 hl ((hmemJ j).mp hj).1 ((hmemJ j).mp hj).2)) hw hrun
  have hd : doneAt steps steps.length = J.map fun j => (edgeAt steps j, outN steps j) := rfl
  have hc : doneCls c₀ steps.length x = J.map cls := rfl
  rw [hd, hc, h1, hJ, list_prod_filter_range]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkm := Finset.mem_range.mp hk
  unfold legFactor OutLeg
  by_cases h2 : tagAt steps k = 2
  · by_cases ho : outN steps k = true
    · have hτ : outN steps (tauN steps k) = false := by
        rw [outN_tauN hv hl hkm, ho]; rfl
      simp [h2, ho, cls, hτ]
    · simp [h2, ho]
  · simp [h2]

/-- **The value sum over configurations is the class sum of the walk.** -/
theorem cfgSum_eq_walkClassSum (hN : 0 < N) (U : Fin n → Fin n → 𝕜) (wt : LineLetter N → Fin n → 𝕜)
    (hm : 0 < steps.length) (caps : List ℕ) (word : List (ℕ × VertexCode))
    (hw : word.map Prod.fst = ((List.range steps.length).filter fun j => tagAt steps j = 2).map
      (edgeAt steps))
    (hrun : capRun word caps = some []) :
    ∑ x : Cfg steps n, coefAt c₀ hN U wt steps.length x *
        capFactor c₀ (doneAt steps steps.length) caps (doneCls c₀ steps.length x) =
      walkClassSum c₀ steps hN U wt := by
  have hent : ∀ x : Cfg steps n, entInd (𝕜 := 𝕜) c₀ steps.length x = 1 := by
    intro x
    have h1 := next_eq_childAt hv steps.length le_rfl
    rw [← vertexCountN_eq] at h1
    unfold entInd
    rw [h1]
    exact ite_eq_left_of_eq_true _ _ (eq_true (fun v hv' => absurd v.isLt (by omega)))
  have hwts : ∀ x : Cfg steps n, wtsBelow hN wt (2 * steps.length) x =
      ∏ v : Fin (vertexCountN steps), wt (vertexLine hN steps v) (x.1 v) := by
    intro x
    refine Finset.prod_congr rfl fun v _ => ?_
    simp [vertexKey_lt hv hm v.isLt]
  simp_rw [capFactor_doneAt c₀ hv hl caps word hw hrun]
  unfold walkClassSum
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsum := sum_free c₀ (fun j : Fin steps.length => OutLeg steps j)
    (fun j => vcol c₀ σ (vertexAt steps j)) (fun j => vcol c₀ σ (vertexAt steps (tauN steps j))) U
  have hfree : ∀ c : Fin steps.length → Fin n, freeInd (𝕜 := 𝕜) c₀ steps.length (σ, c) =
      if ∀ j : Fin steps.length, ¬ OutLeg steps j → c j = c₀ then 1 else 0 := by
    intro c
    unfold freeInd
    congr 1
    refine propext (forall_congr' fun j => ?_)
    simp [j.isLt]
  have hout : ∀ c : Fin steps.length → Fin n, outW c₀ U steps.length (σ, c) =
      ∏ j : Fin steps.length, if OutLeg steps j then U (c j) (vcol c₀ σ (vertexAt steps j)) else 1 := by
    intro c
    unfold outW
    rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [freeAt_self c₀ (σ, c) j]; rfl
  have hcap : ∀ c : Fin steps.length → Fin n,
      (∏ k ∈ Finset.range steps.length, if OutLeg steps k then
        (if freeAt c₀ (σ, c) k = colAt c₀ (σ, c) (vertexAt steps (tauN steps k)) then (1 : 𝕜) else 0)
        else 1) =
      ∏ j : Fin steps.length, if OutLeg steps j then
        (if c j = vcol c₀ σ (vertexAt steps (tauN steps j)) then 1 else 0) else 1 := by
    intro c
    rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [freeAt_self c₀ (σ, c) j]; rfl
  have htree : ∀ c : Fin steps.length → Fin n, treeW c₀ U steps.length (σ, c) =
      ∏ k ∈ Finset.range steps.length, if tagAt steps k = 0 then
        U (vcol c₀ σ (childAt steps k)) (vcol c₀ σ (vertexAt steps k)) else 1 := fun c => rfl
  have hlast : (∏ k ∈ Finset.range steps.length, if OutLeg steps k then
      U (vcol c₀ σ (vertexAt steps (tauN steps k))) (vcol c₀ σ (vertexAt steps k)) else (1 : 𝕜)) =
      ∏ j : Fin steps.length, if OutLeg steps j then
        U (vcol c₀ σ (vertexAt steps (tauN steps j))) (vcol c₀ σ (vertexAt steps j)) else 1 :=
    Finset.prod_range _
  rw [hlast, ← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [coefAt, hent, hwts, hfree, hout, hcap, htree]
  ring

end SymPlGH.Evaluation.Ordinary.TypedRecord
