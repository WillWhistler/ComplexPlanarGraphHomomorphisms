module

public import SymPlGH.Decision.Even.CertNF

@[expose] public section

attribute [local simp] Function.swap

/-!
# Identities of the junction and vertex coupons of the entrance

Lemmas 14.13 and 14.20 (Section 42) and Theorem 42.1, test 1 (the
entrance equations (A) for the junction coupons `J_j` and the vertex coupons `B_{f,j}`; for each grade the binary
split takes `v_C^{r+t}` to `v_C^r ⊗ v_C^t`, and the decoder fed by the indicated cup and field gives
`Σ_x β_x^m f(x) v^{-m}_{C(x)} ⊗ e_x`). Coupons are states stored as columns; their contracted values are
identities of `1 × 1` entries:

* the **junction** of a grade `j` on the port word `W_j ++ W̄_1 ++ W̄_{j-1}` (bars: the bent words) contracted
  with the class vector of colour `x` on `W_j` is the product of the class vectors of `x` on `W_1` and `W_{j-1}`
  (`jnIds`, `jn_of_ids`), one identity for every colour and every pair of assignments, read through the
  transposed class vectors and a literal unit column of the bent part;
* the **vertex coupon** of a normalized state on `W̄_g ++ Z̄` contracted with its decoder is
  `c · f(a) · γ(a)^g · v_a`, with `f(a)` a power of `ζ` or zero (`vnIds`, `vn_of_ids`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Finset SymPlGH.Record.Direct

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-! ### Assignments -/

/-- **All assignments** of letters of dimensions `ds`, in the order of the flat index. -/
def allAssign : List ℕ → List (List ℕ)
  | [] => [[]]
  | d :: ds => (List.range d).flatMap fun a => (allAssign ds).map (a :: ·)

/-- Every valid assignment of a word lies in the enumeration of assignments of its dimensions. -/
theorem mem_allAssign (dim : ℕ → ℕ) : ∀ {W : Word} {y : List ℕ}, Valid dim W y → y ∈ allAssign (dimsOf dim W)
  | [], [], _ => by simp [allAssign, dimsOf]
  | x :: W, a :: y, .cons ha hy => by
    simp only [dimsOf, List.map_cons, allAssign, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨a, ha, y, mem_allAssign dim hy, rfl⟩

/-- The sum over the valid assignments of a word is the sum over the enumeration of assignments. -/
theorem sumOver_allAssign (dim : ℕ → ℕ) (f : List ℕ → ℂ) :
    ∀ W : Word, sumOver dim W f = ((allAssign (dimsOf dim W)).map f).sum
  | [] => by simp [sumOver, allAssign, dimsOf]
  | x :: W => by
    have ih := fun i : ℕ => sumOver_allAssign dim (fun l => f (i :: l)) W
    simp only [sumOver, dimsOf, List.map_cons, allAssign, List.map_flatMap]
    rw [list_sum_flatMap', list_map_range_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih i, List.map_map]
    rfl

/-- The bent word: reversed, with every letter replaced by its dual. -/
def bentW (W : Word) : Word := W.reverse.map fun a => (a.1, !a.2)

/-! ### Sums of products of entries -/

/-- The tokens of a sum of products of `1 × 1` token expressions. -/
def prodSumToks (ps : List (List MTok × List MTok)) : List MTok := sumToks (ps.map fun p => bin p.1 p.2 2)

/-- A sum of products of scalar token expressions evaluates to the corresponding sum of products of
    scalars. -/
theorem ev_prodSumToks {β : Type*} {l : List β} (hne : l ≠ []) {P Q : β → List MTok} {a b : β → ℂ}
    (hP : ∀ m ∈ l, ∃ X : FM, Ev (fOps mat) rows cols (P m) (1, 1, X) ∧ X 0 0 = a m)
    (hQ : ∀ m ∈ l, ∃ Y : FM, Ev (fOps mat) rows cols (Q m) (1, 1, Y) ∧ Y 0 0 = b m) :
    ∃ F : FM, Ev (fOps mat) rows cols (prodSumToks (l.map fun m => (P m, Q m))) (1, 1, F) ∧
      F 0 0 = (l.map fun m => a m * b m).sum := by
  choose! X hX vX using hP
  choose! Y hY vY using hQ
  have e := ev_sumToksL (o := fOps mat) (rows := rows) (cols := cols) (fun _ _ _ _ => rfl)
    (T := fun m => bin (P m) (Q m) 2) (F := fun m => fmul 1 1 1 (X m) (Y m)) (fun _ => boxed_fmul _ _ _ _ _) l hne
    fun m hm => Ev.mul (hX m hm) (hY m hm) rfl
  refine ⟨(l.map fun m => fmul 1 1 1 (X m) (Y m)).sum, ?_, ?_⟩
  · unfold prodSumToks
    rw [List.map_map]
    exact e
  · rw [list_sum_apply]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    rw [fmul11, vX m hm, vY m hm]

/-- The entry of a column read through a unit column evaluates to a `1 × 1` matrix holding that
    entry. -/
theorem ev_colEntry {w : ℕ → ℕ} {d τ S : ℕ} (hw : rows (w τ) = d ∧ cols (w τ) = 1 ∧ mat (w τ) = unitCol d τ)
    (hS : rows S = d ∧ cols S = 1) (hτ : τ < d) :
    ∃ X : FM, Ev (fOps mat) rows cols (rowToks (w τ) S) (1, 1, X) ∧ X 0 0 = mat S τ 0 :=
  ⟨_, ev_rowToks hw hS, row_entry hτ (mat S) 0 zero_lt_one⟩

/-- The entry of a matrix read through two unit columns evaluates to a `1 × 1` matrix holding that
    entry. -/
theorem ev_entry {ua ub : ℕ → ℕ} {r c a b X : ℕ}
    (hua : rows (ua a) = r ∧ cols (ua a) = 1 ∧ mat (ua a) = unitCol r a)
    (hub : rows (ub b) = c ∧ cols (ub b) = 1 ∧ mat (ub b) = unitCol c b) (hX : rows X = r ∧ cols X = c)
    (ha : a < r) (hb : b < c) :
    ∃ Y : FM, Ev (fOps mat) rows cols (entUV ua ub (slotTok X) a b) (1, 1, Y) ∧ Y 0 0 = mat X a b := by
  have eX : Ev (fOps mat) rows cols (slotTok X) (r, c, mat X) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) X
    rwa [hX.1, hX.2] at this
  obtain ⟨Y, eY, -, vY⟩ := ev_entUV hua hub eX ha hb
  exact ⟨Y, eY, vY⟩

/-! ### The junction -/

variable (q : ℕ) (u : ℕ → ℕ)

/-- **The junction identities** for the class vectors of the grades `j`, `1`, `j - 1` (transposes `VTj`, columns
`V1`, `Vp`) and the junction `S` on `W_j ++ T`: for every colour `x` and every entry `(τ, f₁, f_p)` of `tri`
(`τ` the flat index on `T` of an assignment pair, `f₁`, `f_p` its flat indices on `W_1`, `W_{j-1}`),
`Σ_c Vᵀ_j(x, c) S(c · dim T + τ) = V_1(f₁, x) V_p(f_p, x)`. -/
def jnIds (dj dT VTj V1 Vp S : ℕ) (wj wS w1 wp : ℕ → ℕ) (tri : List (ℕ × ℕ × ℕ)) : List (List MTok × List MTok) :=
  (List.range q).flatMap fun x => tri.map fun e =>
    (prodSumToks ((List.range dj).map fun c => (entUV u wj (slotTok VTj) x c, rowToks (wS (c * dT + e.1)) S)),
      bin (entUV w1 u (slotTok V1) e.2.1 x) (entUV wp u (slotTok Vp) e.2.2 x) 2)

variable {q u}

/-- **The junction identities give the junction values.** -/
theorem jn_of_ids {dj dT d1 dp VTj V1 Vp S : ℕ} {wj wS w1 wp : ℕ → ℕ} {tri : List (ℕ × ℕ × ℕ)} (hdj : 0 < dj)
    (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hwj : ∀ a < dj, rows (wj a) = dj ∧ cols (wj a) = 1 ∧ mat (wj a) = unitCol dj a)
    (hwS : ∀ a < dj * dT, rows (wS a) = dj * dT ∧ cols (wS a) = 1 ∧ mat (wS a) = unitCol (dj * dT) a)
    (hw1 : ∀ a < d1, rows (w1 a) = d1 ∧ cols (w1 a) = 1 ∧ mat (w1 a) = unitCol d1 a)
    (hwp : ∀ a < dp, rows (wp a) = dp ∧ cols (wp a) = 1 ∧ mat (wp a) = unitCol dp a)
    (hVTj : rows VTj = q ∧ cols VTj = dj) (hV1 : rows V1 = d1 ∧ cols V1 = q) (hVp : rows Vp = dp ∧ cols Vp = q)
    (hS : rows S = dj * dT ∧ cols S = 1)
    (h : ∀ e ∈ jnIds q u dj dT VTj V1 Vp S wj wS w1 wp tri, PairAt mat rows cols e) :
    ∀ x < q, ∀ e ∈ tri, e.1 < dT → e.2.1 < d1 → e.2.2 < dp →
      ((List.range dj).map fun c => mat VTj x c * mat S (c * dT + e.1) 0).sum = mat V1 e.2.1 x * mat Vp e.2.2 x := by
  intro x hx e he hτ h1 hp
  have hidx : ∀ c < dj, c * dT + e.1 < dj * dT := fun c hc => by nlinarith
  obtain ⟨F, eF, vF⟩ := ev_prodSumToks (mat := mat) (rows := rows) (cols := cols)
    (l := List.range dj) (by simp; omega)
    (P := fun c => entUV u wj (slotTok VTj) x c) (Q := fun c => rowToks (wS (c * dT + e.1)) S)
    (a := fun c => mat VTj x c) (b := fun c => mat S (c * dT + e.1) 0)
    (fun c hc => ev_entry (hu x hx) (hwj c (List.mem_range.1 hc)) hVTj hx (List.mem_range.1 hc))
    (fun c hc => ev_colEntry (hwS _ (hidx c (List.mem_range.1 hc))) hS (hidx c (List.mem_range.1 hc)))
  obtain ⟨A, eA, vA⟩ := ev_entry (hw1 _ h1) (hu x hx) hV1 h1 hx
  obtain ⟨B, eB, vB⟩ := ev_entry (hwp _ hp) (hu x hx) hVp hp hx
  have hm : (prodSumToks ((List.range dj).map fun c => (entUV u wj (slotTok VTj) x c, rowToks (wS (c * dT + e.1)) S)),
      bin (entUV w1 u (slotTok V1) e.2.1 x) (entUV wp u (slotTok Vp) e.2.2 x) 2) ∈
        jnIds q u dj dT VTj V1 Vp S wj wS w1 wp tri :=
    List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, List.mem_map.2 ⟨e, he, rfl⟩⟩
  have := pairAt_eq eF (Ev.mul eA eB rfl) (h _ hm)
  have e' := congrFun (congrFun this 0) 0
  simp only [fbox, zero_lt_one, and_self, ↓reduceIte, fOps, fmul11] at e'
  rw [← vF, e', vA, vB]

/-! ### The vertex coupon -/

variable (q u)

/-- The right side `c · ζ^e · γ(a)^g · V_g(f_t, a)` of a vertex identity, or `0` where the field vanishes. -/
def vnRhs (C Zs G Vg g : ℕ) (wg : ℕ → ℕ) (fa : Option ℕ) (a ft : ℕ) : List MTok :=
  fa.elim (zeroToks 1) fun e => bin (slotTok C) (bin (powT (slotTok Zs) e)
    (bin (powT (rowToks (u a) G) g) (entUV wg u (slotTok Vg) ft a) 2) 2) 2

/-- **The vertex identities** of the coupon `S` on `W̄_g ++ Z̄` with the decoder `D` (`q × dim Z`): for every colour
`a` and every entry `(f_t, zs)` of `pairs` (`f_t` the flat index of an assignment `t` of `W_g`, `zs` the pairs
(flat index on the port word of `(t̄, z̄)`, flat index of `z`) over the assignments `z` of `Z`),
`Σ_z S(τ) D(a, f_z) = c · f(a) · γ(a)^g · V_g(f_t, a)`. -/
def vnIds (S D C Zs G Vg g : ℕ) (wS wZ wg : ℕ → ℕ) (fld : ℕ → Option ℕ) (pairs : List (ℕ × List (ℕ × ℕ))) :
    List (List MTok × List MTok) :=
  (List.range q).flatMap fun a => pairs.map fun p =>
    (prodSumToks (p.2.map fun z => (rowToks (wS z.1) S, entUV u wZ (slotTok D) a z.2)),
      vnRhs u C Zs G Vg g wg (fld a) a p.1)

variable {q u}

/-- **The vertex identities give the vertex values.** -/
theorem vn_of_ids {S D C Zs G Vg g dS dZ dg : ℕ} {wS wZ wg : ℕ → ℕ} {fld : ℕ → Option ℕ}
    {pairs : List (ℕ × List (ℕ × ℕ))}
    (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hwS : ∀ a < dS, rows (wS a) = dS ∧ cols (wS a) = 1 ∧ mat (wS a) = unitCol dS a)
    (hwZ : ∀ a < dZ, rows (wZ a) = dZ ∧ cols (wZ a) = 1 ∧ mat (wZ a) = unitCol dZ a)
    (hwg : ∀ a < dg, rows (wg a) = dg ∧ cols (wg a) = 1 ∧ mat (wg a) = unitCol dg a)
    (hS : rows S = dS ∧ cols S = 1) (hD : rows D = q ∧ cols D = dZ) (hC : rows C = 1 ∧ cols C = 1)
    (hZ : rows Zs = 1 ∧ cols Zs = 1) (hG : rows G = q ∧ cols G = 1) (hVg : rows Vg = dg ∧ cols Vg = q)
    (h : ∀ e ∈ vnIds q u S D C Zs G Vg g wS wZ wg fld pairs, PairAt mat rows cols e) :
    ∀ a < q, ∀ p ∈ pairs, p.2 ≠ [] → p.1 < dg → (∀ z ∈ p.2, z.1 < dS ∧ z.2 < dZ) →
      (p.2.map fun z => mat S z.1 0 * mat D a z.2).sum =
        (fld a).elim 0 fun e => mat C 0 0 * (mat Zs 0 0 ^ e * (mat G a 0 ^ g * mat Vg p.1 a)) := by
  intro a ha p hp hne hft hz
  obtain ⟨F, eF, vF⟩ := ev_prodSumToks (mat := mat) (rows := rows) (cols := cols) (l := p.2) hne
    (P := fun z => rowToks (wS z.1) S) (Q := fun z => entUV u wZ (slotTok D) a z.2)
    (a := fun z => mat S z.1 0) (b := fun z => mat D a z.2)
    (fun z hz' => ev_colEntry (hwS _ (hz z hz').1) hS (hz z hz').1)
    (fun z hz' => ev_entry (hu a ha) (hwZ _ (hz z hz').2) hD ha (hz z hz').2)
  have hm : (prodSumToks (p.2.map fun z => (rowToks (wS z.1) S, entUV u wZ (slotTok D) a z.2)),
      vnRhs u C Zs G Vg g wg (fld a) a p.1) ∈ vnIds q u S D C Zs G Vg g wS wZ wg fld pairs :=
    List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, List.mem_map.2 ⟨p, hp, rfl⟩⟩
  have sl : ∀ {k r c : ℕ}, rows k = r ∧ cols k = c → Ev (fOps mat) rows cols (slotTok k) (r, c, mat k) := by
    intro k r c hk
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) k
    rwa [hk.1, hk.2] at this
  rcases hf : fld a with _ | e
  · have hm' := hm
    rw [hf] at hm'
    have := pairAt_eq eF (ev_zeroToks 1) (h _ hm')
    have e' := congrFun (congrFun this 0) 0
    simp only [fbox, zero_lt_one, and_self, ↓reduceIte] at e'
    rw [← vF, e']
    simp
  · have hm' := hm
    rw [hf] at hm'
    obtain ⟨Z1, eZ1, -, vZ1⟩ := ev_powT (sl hZ) e
    obtain ⟨G1, eG1, -, vG1⟩ := ev_powT (ev_rowToks (hu a ha) hG) g
    obtain ⟨V1, eV1, vV1⟩ := ev_entry (hwg _ hft) (hu a ha) hVg hft ha
    have eR := Ev.mul (sl hC) (Ev.mul eZ1 (Ev.mul eG1 eV1 rfl) rfl) rfl
    have := pairAt_eq eF eR (h _ hm')
    have e' := congrFun (congrFun this 0) 0
    simp only [fbox, zero_lt_one, and_self, ↓reduceIte, fOps, fmul11] at e'
    rw [← vF, e', vZ1, vG1, vV1, row_entry ha (mat G) 0 zero_lt_one]
    rfl

end SymPlGH.Decision.Even.Cert
