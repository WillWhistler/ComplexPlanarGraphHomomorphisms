module

public import SymPlGH.Even.Direct.Seed.SeedValue

/-!
# The seed value against the checkerboard value

Lemma 14.3 (the factor `<w_i, w_(i+1)>` of `τ_F` is
`<e_x, U e_y> = U_(xy)` when that edge is oriented from the row `x` to the column `y` (edge in
`E_+`), and `<U e_y, e_x> = conj(U_(xy))` when it is oriented from `y` to `x` (edge in `E_-`);
`conj(H_(xy)) H_(xy)^2 = H_(xy)`). The overlap of the corner of a black dart with the corner of
the next dart of its face is `q⁻¹ H_(xy)` at a dart of the shore L and `conj(H_(xy))` at a dart of
the shore R (`overlap_LR`, `overlap_RL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')

/-- **A corner of the shore L followed by a corner of the shore R** (Lemma 14.13): `<e_x, U e_y>`
with the host normalization of Theorem 14.1: `∑_h w_x(h) u_y(h) = q⁻¹ H_(xy)`. -/
theorem overlap_LR (x y : ℕ) (hx : x < T.q) :
    ∑ h : Fin T.q, cornerOut T false x h.val * cornerIn T true y h.val = (T.q : K')⁻¹ * natEntry T.H x y := by
  simp only [cornerOut,cornerIn,Bool.false_eq_true,↓reduceIte,ite_mul,one_mul,zero_mul]
  rw [sum_fin_eq_ite x (fun h => (T.q : K')⁻¹ * natEntry T.H h y)]
  simp [hx]

/-- **A corner of the shore R followed by a corner of the shore L** (Lemma 14.13): `<U e_y, e_x>`,
that is `∑_h w_y(h) u_x(h) = conj(H_(xy))`. -/
theorem overlap_RL (x y : ℕ) (hx : x < T.q) :
    ∑ h : Fin T.q, cornerOut T true y h.val * cornerIn T false x h.val = star (natEntry T.H x y) := by
  simp only [cornerOut,cornerIn,Bool.false_eq_true,↓reduceIte,mul_ite,mul_one,mul_zero]
  rw [sum_fin_eq_ite x (fun h => star (natEntry T.H h y))]
  simp [hx]

variable {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  {E : EntranceCoupons T ι block field}

/-- The gauge of a vertex is a power of its grade, read modulo `N`. -/
theorem gauge_pow_gradeOf (s : Bool) (x : ℕ) (hx : x < T.q) (m : ℕ) (hm : 1 ≤ m) :
    E.gauge s x ^ gradeOf E.N m = E.gauge s x ^ m := by
  have hN := E.gauge_pow s x hx
  have split : m = E.N * ((m - 1) / E.N) + gradeOf E.N m := by
    have := Nat.div_add_mod (m - 1) E.N
    unfold gradeOf
    omega
  conv_rhs => rw [split,pow_add,pow_mul,hN,one_pow,one_mul]

namespace SeedPlan

variable {nm : ℕ → ℕ → ℕ} {S : SeedPlan} {ws : WordProgram} {word : ℕ → Word}

/-- The factor of a black dart in the closed value: `q⁻¹ H_(xy)` at a dart of the shore L, and
`e · H_(xy)` at a dart of the shore R (its corner overlap `conj(H_(xy))` times the square source
`e · H_(xy)^2` of its edge of `E_-`). -/
def dartValue (E : EntranceCoupons T ι block field) (σ : Fin S.verts.length → Fin T.q) (nx : ℕ → ℕ) (d : ℕ) : K' :=
  if S.shOf d then ι (E.econst * block (S.colOf σ (nx d)) (S.colOf σ d))
  else (T.q : K')⁻¹ * ι (block (S.colOf σ d) (S.colOf σ (nx d)))

omit [StarRing K'] in
/-- A product over the darts, read edge by edge. -/
theorem prod_allDarts_pairs (pairing : S.Pairing) (g : ℕ → K') :
    (S.allDarts.map g).prod = (S.edges.map fun e => g e.1 * g e.2).prod := by
  rw [← (pairing.perm.map g).prod_eq,prod_map_flatMap]
  simp

/-- **The closed value of the seed** (Lemma 14.13): the contraction of the seed is the sum over one colour
per vertex of the vertex constants and states and of the dart values `q⁻¹ H_(xy)` (shore L) and
`e · H_(xy)` (shore R). -/
theorem value_closed (good : S.Good T E nm word) (nx : ℕ → ℕ) (cyc : S.Cycles nm nx) (pairing : S.Pairing)
    (more : WordProgram) (hws : ws = E.fixedWords ++ more) (c0 : ℕ → List ℕ)
    (nxShore : ∀ d ∈ S.allDarts, S.shOf (nx d) = !S.shOf d)
    (edgeCol : ∀ e ∈ S.edges, ∀ σ : Fin S.verts.length → Fin T.q, S.colOf σ e.2 = S.colOf σ (nx e.1)) :
    sumCol T.alphabet.dim word (S.ribbons nm) (nodeProd T ws word (S.nodes T E nm)) c0 =
      ∑ σ : Fin S.verts.length → Fin T.q,
        (∏ i, ι (E.vconst S.verts[i].shore S.verts[i].state) * ι (field S.verts[i].shore S.verts[i].state (σ i).val)) *
          (S.allDarts.map (S.dartValue T E σ nx)).prod := by
  have nd := good.darts
  rw [S.value good nx cyc pairing more hws c0]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have edgeDarts : ∀ p ∈ S.edges, p.1 ∈ S.allDarts ∧ p.2 ∈ S.allDarts := fun p hp =>
    ⟨pairing.perm.subset (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self⟩),
      pairing.perm.subset (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
  -- the vertex constants split into the states and the gauges
  have consts : ∏ i, vertexConst T E S.verts[i] (σ i).val =
      (∏ i, ι (E.vconst S.verts[i].shore S.verts[i].state) * ι (field S.verts[i].shore S.verts[i].state (σ i).val)) *
        (S.allDarts.map fun d => E.gauge (S.shOf d) (S.colOf σ d)).prod := by
    simp only [SeedPlan.vertexConst,Finset.prod_mul_distrib]
    congr 1
    rw [prod_allDarts,← Fin.prod_univ_fun_getElem]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gauge_pow_gradeOf T (E := E) _ _ (σ i).isLt _ (by omega)]
    rw [List.map_congr_left fun d hd => by rw [S.colOf_dart nd σ i d hd,S.shOf_dart nd i d hd]]
    simp [SeedVertex.darts,List.map_const',List.prod_replicate,pow_succ,mul_comm]
  rw [consts]
  rw [mul_assoc]
  congr 1
  -- regroup everything edge by edge
  rw [prod_allDarts_pairs pairing,prod_allDarts_pairs pairing,prod_allDarts_pairs pairing,← List.prod_map_mul,
    ← List.prod_map_mul]
  refine congrArg List.prod (List.map_congr_left fun e he => ?_)
  obtain ⟨h1,h2⟩ := edgeDarts e he
  have s1 := pairing.shoreR e he
  have s2 := pairing.shoreL e he
  have n1 : S.shOf (nx e.1) = false := by rw [nxShore e.1 h1,s1]; rfl
  have n2 : S.shOf (nx e.2) = true := by rw [nxShore e.2 h2,s2]; rfl
  have x := S.colOf_lt nd σ h2
  have y := S.colOf_lt nd σ h1
  have xn : S.colOf σ (nx e.2) < T.q := S.colOf_lt nd σ (cyc.perm.subset (List.mem_map_of_mem h2))
  rw [s1,s2,n1,n2,overlap_RL T _ _ (S.colOf_lt nd σ (cyc.perm.subset (List.mem_map_of_mem h1))),
    overlap_LR T _ _ x,← edgeCol e he σ]
  have edge := E.edgeValue (S.colOf σ e.2) (S.colOf σ e.1) x y
  have unit := (T.natEntry_unit (S.colOf σ e.2) (S.colOf σ e.1) x y).1
  simp only [SeedPlan.dartValue,s1,s2,↓reduceIte,Bool.false_eq_true]
  rw [E.hadamard _ _ x y] at unit
  rw [E.hadamard _ _ x y,E.hadamard _ _ x xn,← edgeCol e he σ]
  simp only [map_mul,map_pow] at edge ⊢
  linear_combination (star (ι (block (S.colOf σ e.2) (S.colOf σ e.1))) *
      ((T.q : K')⁻¹ * ι (block (S.colOf σ e.2) (S.colOf σ (nx e.2))))) * edge +
    (ι E.econst * ι (block (S.colOf σ e.2) (S.colOf σ e.1)) *
      ((T.q : K')⁻¹ * ι (block (S.colOf σ e.2) (S.colOf σ (nx e.2))))) * unit

end SeedPlan

end SymPlGH.Record.Direct
