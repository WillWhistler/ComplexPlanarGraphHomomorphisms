module

public import SymPlGH.Evaluation.Odd.Record.CombChain

/-!
# The chain of coordinates as one step with letter weights

See Section 15.

The chain step of `CChain` with a letter member `g` (`stepV`) and with the unit of the letter (`stepU`) are one step
`wStep` with letter weights `w`: the indicator of `g`, or the unit expansion of the letter (`letterW`, the letter codes
being `0` for the unit and `g + 1` for the member `g`). Along a list of codes the coordinates are the iterated steps
(`chainFrom`); `coordsN_eq_chainFrom` identifies them with `coordsN`. Several chains run level by level side by side
(`batchStep`, `batchFrom`). The monomials of the flagged members of all levels are built upwards from the flags
(`monoTab`, `monoTab_eq_codes`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CChain

open scoped BigOperators

variable {K : Type} [CommRing K] (d : ℕ)

/-- **The step with letter weights**: the coordinates at the next level of `∑_g w_g` times the candidate tensor with
the member `g`, from the coordinates `v`, the flags `σ` and the coordinates `Γ` of the next level. -/
def wStep (w : List K) (σ : List ℕ) (Γ : List (List K)) (v : List K) : List K :=
  (List.range σ.length).map fun c => ((List.range w.length).map fun g =>
    w.getD g 0 * ((List.range v.length).map fun e => v.getD e 0 * (Γ.getD (candIdx d e g) []).getD c 0).sum).sum

/-- The indicator weights of the member `g`. -/
def ind (g : ℕ) : List K := (List.range d).map fun g' => if g' = g then 1 else 0

/-- The weights of a letter code: the unit expansion `u` for `0`, the indicator of `g` for `g + 1`. -/
def letterW (u : List K) (y : ℕ) : List K := if y = 0 then u else ind d (y - 1)

variable (hist : List (Entry K))

/-- Entry `g'` of the indicator vector of `g` is `1` when `g' = g < d` and `0` otherwise. -/
theorem getD_ind (g g' : ℕ) : (ind d g : List K).getD g' 0 = if g' < d ∧ g' = g then 1 else 0 := by
  by_cases h : g' < d
  · rw [ind, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]
    simp [h]
  · rw [List.getD_eq_default _ _ (by simp [ind]; omega)]
    simp [h]

/-- The vector step at `g < d` is the weighted step at the indicator vector of `g`. -/
theorem stepV_eq_wStep (k : ℕ) (v : List K) {g : ℕ} (hg : g < d) :
    stepV d hist k v g = wStep d (ind d g) (sigAt hist k) (gamAt hist k) v := by
  unfold stepV wStep lcomb
  have hn : nAt hist (k + 1) = (sigAt hist k).length := rfl
  have hl : (ind d g : List K).length = d := by simp [ind]
  rw [hn, hl]
  refine List.map_congr_left fun c _ => ?_
  rw [list_sum_range d, Finset.sum_eq_single g]
  · simp only [getD_ind, hg, true_and, ↓reduceIte, one_mul]
  · intro g' _ hne
    simp only [getD_ind, hne, and_false, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr hg) h

/-- The unit step at `u` is the weighted step at `u`. -/
theorem stepU_eq_wStep (u : List K) (k : ℕ) (v : List K) :
    stepU d hist u k v = wStep d u (sigAt hist k) (gamAt hist k) v := by
  have hn : nAt hist (k + 1) = (sigAt hist k).length := rfl
  unfold stepU wStep
  rw [lcomb, hn]
  refine List.map_congr_left fun c hc => ?_
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  rw [stepV, getD_lcomb _ _ (by rw [hn]; simpa using hc), list_sum_range]

/-- **The chain along a list of letter codes** from level `p`. -/
def chainFrom (ues : ℕ → List K) : ℕ → List ℕ → List K → List K
  | _, [], v => v
  | p, y :: ys, v => chainFrom ues (p + 1) ys (wStep d (letterW d (ues (p + 1)) y) (sigAt hist p) (gamAt hist p) v)

/-- The chain from `ys ++ [y]` is one weighted step at `y` after the chain from `ys`. -/
theorem chainFrom_append (ues : ℕ → List K) :
    ∀ (p : ℕ) (ys : List ℕ) (y : ℕ) (v : List K),
      chainFrom d hist ues p (ys ++ [y]) v =
        wStep d (letterW d (ues (p + ys.length + 1)) y) (sigAt hist (p + ys.length)) (gamAt hist (p + ys.length))
          (chainFrom d hist ues p ys v)
  | p, [], y, v => rfl
  | p, y' :: ys, y, v => by
    simp only [List.cons_append, chainFrom, List.length_cons]
    rw [chainFrom_append ues (p + 1) ys y]
    have e : p + 1 + ys.length = p + (ys.length + 1) := by omega
    rw [e]

/-- The letter codes of the first `k` letters of a monomial: `0` for a unit, `g + 1` for the member `g`. -/
def codes (μ : List (Option ℕ)) (k : ℕ) : List ℕ :=
  (List.range k).map fun i => match μ.getD i none with
    | none => 0
    | some g => g + 1

/-- **The coordinates of a monomial are the chain along its codes.** -/
theorem coordsN_eq_chainFrom (ue : ℕ → List K) (μ : List (Option ℕ)) (hμ : ValidMono d μ) :
    ∀ k, coordsN d hist ue μ k = chainFrom d hist ue 0 (codes μ k) [1]
  | 0 => rfl
  | k + 1 => by
    have hcodes : codes μ (k + 1) = codes μ k ++ [match μ.getD k none with
        | none => 0
        | some g => g + 1] := by
      simp [codes, List.range_succ]
    rw [hcodes, chainFrom_append, ← coordsN_eq_chainFrom ue μ hμ k]
    have hl : (codes μ k).length = k := by simp [codes]
    simp only [hl, Nat.zero_add]
    cases hy : μ.getD k none with
    | none =>
      simp only [coordsN, hy, letterW, ↓reduceIte]
      exact stepU_eq_wStep d hist _ k _
    | some g =>
      have hg : g < d := hμ g (mem_of_getD_eq_some hy)
      simp only [coordsN, hy, letterW, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact stepV_eq_wStep d hist k _ hg

/-! ## Chains side by side -/

/-- **One level of several chains**: every chain `i` makes the step with its own weights `ws_i`. -/
def batchStep (ws : List (List K)) (σ : List ℕ) (Γ : List (List K)) (vs : List (List K)) : List (List K) :=
  (List.range vs.length).map fun i => wStep d (ws.getD i []) σ Γ (vs.getD i [])

/-- The weights of the chains with codes `cs` at the letter `j` of the chains, at level `p + j`. -/
def levelWs (ues : ℕ → List K) (p j : ℕ) (cs : List (List ℕ)) : List (List K) :=
  cs.map fun c => letterW d (ues (p + j + 1)) (c.getD j 0)

/-- **Several chains along codes of length `r` from level `p`**, level by level. -/
def batchFrom (ues : ℕ → List K) (p : ℕ) (cs : List (List ℕ)) (vs : List (List K)) : ℕ → List (List K)
  | 0 => vs
  | j + 1 => batchStep d (levelWs d ues p j cs) (sigAt hist (p + j)) (gamAt hist (p + j)) (batchFrom ues p cs vs j)

/-! ## The monomials of the flagged members -/

/-- **The codes of the monomials of the flagged members at every level**, built upwards from the flags. -/
def monoTab : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range (nAt hist (k + 1))).map fun c =>
    if (sigAt hist k).getD c 0 = 0 then List.replicate (k + 1) 0
    else (monoTab k).getD (((sigAt hist k).getD c 0 - 1) / d) [] ++ [((sigAt hist k).getD c 0 - 1) % d + 1]

omit [CommRing K] in
/-- The codes of `μ ++ [y]` are the codes of `μ` followed by `0` for `none` and `g + 1` for `some
    g`. -/
theorem codes_append {k : ℕ} (μ : List (Option ℕ)) (y : Option ℕ) (hμ : μ.length = k) :
    codes (μ ++ [y]) (k + 1) = codes μ k ++ [match y with
      | none => 0
      | some g => g + 1] := by
  rw [codes, List.range_succ, List.map_append, codes]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.getD_append _ _ _ _ (by rw [hμ]; exact List.mem_range.mp hi)]
  · rw [List.map_cons, List.map_nil, List.getD_append_right _ _ _ _ (by omega), hμ, Nat.sub_self]
    rfl

omit [CommRing K] in
/-- The codes of a list of `none` are zero. -/
theorem codes_replicate (k : ℕ) : codes (List.replicate k (none : Option ℕ)) k = List.replicate k 0 := by
  rw [codes]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  rw [List.getD_eq_getElem _ _ (by simpa using h₂)]
  simp

omit [CommRing K] in
/-- **The monomial codes of the flagged members**, built upwards, are the codes of the decoded monomials. -/
theorem monoTab_getD (hd : 0 < d)
    (hf : ∀ k, ∀ c < nAt hist (k + 1), (sigAt hist k).getD c 0 < 1 + nAt hist k * d) :
    ∀ k, ∀ c < nAt hist k, (monoTab d hist k).getD c [] = codes (decN d hist k c) k
  | 0, c, hc => by
    have : c = 0 := by simpa [nAt] using hc
    subst this
    rfl
  | k + 1, c, hc => by
    rw [monoTab, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]
    unfold decN
    split_ifs with h0
    · exact (codes_replicate (k + 1)).symm
    · have hf' := hf k c hc
      have he : ((sigAt hist k).getD c 0 - 1) / d < nAt hist k := by
        rw [Nat.div_lt_iff_lt_mul hd]
        omega
      rw [monoTab_getD hd hf k _ he, codes_append _ _ (length_decN d hist k _)]

end CChain

end SymPlGH.Evaluation.Odd.Record
