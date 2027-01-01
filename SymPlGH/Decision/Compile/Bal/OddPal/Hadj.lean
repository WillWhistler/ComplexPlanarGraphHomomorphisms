module

public import SymPlGH.Decision.Compile.Bal.OddPal.ColsSpan
public import SymPlGH.Decision.Compile.Bal.OddPal.Base
public import SymPlGH.Decision.Compile.Bal.OddPal.Closed
public import SymPlGH.Decision.Compile.Bal.OddPal.Bend
public import SymPlGH.Decision.Compile.Bal.OrdPal.PalAdj

/-!
# Bent states and their adjoints are generated

Theorem 43.4, on an alphabet of letters of `q` colours with coordinate duals `dl` whose cups are
literal states.

* `capD_litF`, `genL_adj_of_dual`: a primitive state `S'` on the dual letters, reversed, with
  `S' (x reversed) = conj (S x)`, closed by the nested coordinate cap, is the adjoint of the state `S`, a generated
  map of the sweep.
* `bendF`: the bent state of a map `F` from `n` letters to `m` letters, `z ↦ F (z.drop n) (z.take n).reverse` on the
  dual input, reversed, followed by the output; `bendF_zero`: a state is its own bent state.
* `bendF_fid`, `bendF_fid_succ`, `bendF_eq_mul`: the nested coordinate cup is the bent identity, built letter by
  letter as `(1 ⊗ cup_n ⊗ 1) cup`, and the bent state of `F` is `(1 ⊗ F) cup_n`.
* `litGen_of_bendF`: a bent state that is a literal state gives its map (the snakes of the nested caps).
* `genL_adj_bendF`: the adjoint of a bent state is generated when the bent adjoint is a primitive state.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows SymPlGH.Decision.Branch
open SymPlGH.Decision.Run
open SymPlGH.Decision.RealTest (envOf)
open SymPlGH.Decision.Compile.Bal.OrdPal (LPh primsOn GenL fullOn letterOn ofFMOn toFM_ofFMOn_of_boxed
  osize_real flat_closed cupL)
open SymPlGH.Decision.Compile.Bal.RowsCert SymPlGH.Decision.Compile.Bal.RowsEnc SymPlGH.Decision.Compile.Bal.Cols

/-! ### Closing a dual primitive state by the nested coordinate cap -/

section Generic

variable {κ Λ Col σ : Type} [Fintype Col] [ColNum Col] [DecidableEq Col] [Nonempty Col]
  {nL : Λ ⊕ κ → ℕ} {lt : σ → Λ ⊕ κ}

local notation "q" => Fintype.card Col

/-- **The nested coordinate cap** on the dual sorts reversed followed by the sorts: the colours of the first part,
reversed, are those of the second. -/
theorem capD_litF (hq : ∀ s, nL (lt s) = q) (dl : σ → σ) {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}
    (hcup : ∀ s, LitF nL base .empty (wT lt [dl s, s]) 0 2 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y)
    (Ws : List σ) :
    LitF nL base (.tensor (wT lt (Ws.map dl).reverse) (wT lt Ws)) .empty (Ws.length + Ws.length) 0
      fun _ (x : List Col) => deltaL (x.take Ws.length).reverse (x.drop Ws.length) := by
  have hid : LitF nL base (wT lt Ws) (wT lt (Ws ++ [])) Ws.length (Ws.length + ([] : List σ).length)
      (deltaL (Col := Col)) := by
    simp only [List.append_nil, List.length_nil, Nat.add_zero]
    exact LitF.id (wsize_wT hq Ws)
  have hu := unbend_d hq dl hcup Ws Ws [] _ hid
  have hs := (splitT (base := base) (Col := Col) hq (Ws.map dl).reverse Ws).adjoint
  have hs' := hs.congr (T' := deltaL) fun y x _ _ => star_deltaL x y
  have hlen : ((Ws.map dl).reverse).length = Ws.length := by simp
  rw [hlen] at hs'
  refine (litF_delta_comp hs' hu rfl).congr fun y x hy _ => ?_
  obtain rfl : y = [] := List.length_eq_zero_iff.mp hy
  simp only [List.append_nil]

/-- **The adjoint of a literal state is a closed dual primitive state** (Theorem 43.4): when the dual sorts of a
word, reversed, carry a primitive state `S'` with `S' (x reversed) = conj (S x)`, the adjoint of the state `S` on the
word is that primitive state closed by the nested coordinate cap, a generated map of the sweep. -/
theorem genL_adj_of_dual (hq : ∀ s, nL (lt s) = q) (dl : σ → σ)
    {basePh : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}
    (hcup : ∀ s, LitF nL basePh .empty (wT lt [dl s, s]) 0 2 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y)
    (primL : Word (Λ ⊕ κ) → Set FM) (Ws : List σ) (S S' : List Col → ℂ)
    (hS' : flat Ws.length 0 (fun z _ => S' z) ∈ primL (wT lt (Ws.map dl).reverse))
    (hval : ∀ x : List Col, x.length = Ws.length → S' x.reverse = star (S x)) :
    GenL nL (LPh nL basePh) (primsOn nL primL) (wT lt Ws) .empty
      (fadj (SymPlGH.Decision.Diagram.wsize nL (wT lt Ws)) 1 (flat Ws.length 0 fun z _ => S z)) := by
  set m := Ws.length with hm
  have hW : ∀ ss : List σ, osize (real (letterOn (Λ ⊕ κ) nL) (wT lt ss)) = q ^ ss.length := fun ss => by
    rw [osize_real, wsize_wT hq]
  have hlen : ((Ws.map dl).reverse).length = m := by simp [hm]
  let σ' : 𝟙_ (Obj (fullOn (Λ ⊕ κ) nL)) ⟶ real (letterOn (Λ ⊕ κ) nL) (wT lt (Ws.map dl).reverse) :=
    ofFMOn (flat m 0 fun z _ => S' z)
  have hσ'v : toFM σ' = flat m 0 fun z _ => S' z := toFM_ofFMOn_of_boxed (by
    rw [hW, osize_unit, hlen, ← pow_zero q]; exact boxed_flat _ _ _)
  have hσ' : σ' ∈ primsOn nL primL (wT lt (Ws.map dl).reverse) := by
    show toFM σ' ∈ primL _
    rw [hσ'v]; exact hS'
  let k : real (letterOn (Λ ⊕ κ) nL) (.tensor (wT lt (Ws.map dl).reverse) (wT lt Ws)) ⟶
      real (letterOn (Λ ⊕ κ) nL) .empty :=
    ofFMOn (flat 0 (m + m) fun _ (x : List Col) => deltaL (x.take m).reverse (x.drop m))
  have hkv : toFM k = flat 0 (m + m) fun _ (x : List Col) => deltaL (x.take m).reverse (x.drop m) :=
    toFM_ofFMOn_of_boxed (by
      rw [osize_real, osize_real]
      simp only [SymPlGH.Decision.Diagram.wsize, wsize_wT hq, hlen, ← pow_add]
      rw [← pow_zero q]; exact boxed_flat _ _ _)
  have hk : LPh nL basePh k := by
    unfold LPh; rw [hkv]
    exact (capD_litF hq dl hcup Ws).2.2
  refine ⟨_, GenS.eff hσ' hk, ?_⟩
  rw [← Category.assoc, toFM_comp, toFM_comp, toFM_whiskerRight, toFM_leftUnitor_inv, hσ'v, hkv]
  simp only [osize_tensor, osize_unit, hW, hlen, wsize_wT hq]
  rw [show (1 : ℕ) = q ^ 0 from (pow_zero q).symm, flat_closed, fadj_flat]
  refine flat_congr fun y x _ hx => ?_
  have e : ∀ z : List Col, z.length = m →
      deltaL ((z ++ x).take m).reverse ((z ++ x).drop m) * S' z = deltaL x.reverse z * S' z := by
    intro z hz
    rw [List.take_left' hz, List.drop_left' hz]
    simp only [deltaL]
    by_cases h : z.reverse = x
    · subst h; simp
    · have h' : x.reverse ≠ z := fun e => h (by rw [← e, List.reverse_reverse])
      simp [h, h']
  rw [lsum_congr e, lsum_delta_left x.reverse (by simp [hx]) (fun z => S' z)]
  exact hval x hx

/-! ### Bent states -/

variable (Col) in
/-- **The bent state of a map** (Theorem 43.4, `σ_p = (1 ⊗ p) cup` with the nested coordinate cup): a map `F` from words
of `n` letters to words of `m` letters as the state on the dual input, reversed, followed by the output. -/
def bendF (n m : ℕ) (F : FM) : FM :=
  flat (C := Col) (n + m) 0 fun z _ => F (idx (z.drop n)) (idx (z.take n).reverse)

/-- A boxed matrix is the flat matrix of its entries at the indices of the colour lists. -/
theorem flat_idx_eq {m n : ℕ} {F : FM} (hF : Boxed (q ^ m) (q ^ n) F) :
    flat (C := Col) m n (fun y x => F (idx y) (idx x)) = F := by
  refine Boxed.ext (boxed_flat _ _ _) hF fun i hi j hj => ?_
  simp only [flat, hi, hj, and_self, ↓reduceIte]
  rw [idx_dec hi, idx_dec hj]

/-- **A state is its own bent state.** -/
theorem bendF_zero {m : ℕ} {F : FM} (hF : Boxed (q ^ m) 1 F) : bendF Col 0 m F = F := by
  have hF' : Boxed (q ^ m) (q ^ 0) F := hF.mono rfl (pow_zero q).symm
  refine Eq.trans ?_ (flat_idx_eq (Col := Col) hF')
  unfold bendF
  rw [Nat.zero_add]
  refine flat_congr fun y x _ hx => ?_
  have : x = [] := List.length_eq_zero_iff.mp hx
  subst this
  simp

/-- The identity as the flat matrix of `deltaL`. -/
theorem fid_flat_deltaL (n : ℕ) : fid (q ^ n) = flat (C := Col) n n deltaL := fid_flat n

/-- The entries of the identity at the indices of colour lists of its length. -/
theorem fid_idx {n : ℕ} {a b : List Col} (ha : a.length = n) (hb : b.length = n) :
    fid (q ^ n) (idx a) (idx b) = deltaL a b := by
  rw [fid_flat_deltaL (Col := Col) n, flat_apply_idx _ a b ha hb]

/-- **The nested coordinate cup** as a bent identity: the colours of the dual part, reversed, are those of the second
part. -/
theorem bendF_fid (n : ℕ) :
    bendF Col n n (fid (q ^ n)) = flat (C := Col) (n + n) 0 fun z _ => deltaL (z.drop n) (z.take n).reverse := by
  unfold bendF
  refine flat_congr fun z _ hz _ => ?_
  exact fid_idx (by simp [hz]) (by simp [hz])

/-- **A bent map is the map beside the identity applied to the nested cup** (Theorem 43.4, `σ_p = (1 ⊗ p) cup`). -/
theorem bendF_eq_mul {n m : ℕ} {F : FM} (hF : Boxed (q ^ m) (q ^ n) F) :
    fmul (q ^ (n + m)) (q ^ (n + n)) (q ^ 0) (fkron (q ^ n) (q ^ n) (q ^ m) (q ^ n) (fid (q ^ n)) F)
      (bendF Col n n (fid (q ^ n))) = bendF Col n m F := by
  have hF' := flat_idx_eq (Col := Col) hF
  rw [bendF_fid, fid_flat_deltaL (Col := Col) n]
  conv_lhs => rw [← hF']
  rw [fkron_flat, fmul_flat]
  unfold bendF
  refine flat_congr fun y _ hy _ => ?_
  have key : ∀ a : List Col, a.length = n →
      (lsum n fun b : List Col => deltaL (y.take n) ((a ++ b).take n) * F (idx (y.drop n)) (idx ((a ++ b).drop n)) *
        deltaL ((a ++ b).drop n) ((a ++ b).take n).reverse) =
        deltaL (y.take n) a * F (idx (y.drop n)) (idx a.reverse) := by
    intro a ha
    rw [lsum_congr fun b _ => by rw [List.take_left' ha, List.drop_left' ha]]
    exact lsum_delta_right a.reverse (by simp [ha]) fun b => deltaL (y.take n) a * F (idx (y.drop n)) (idx b)
  rw [lsum_add, lsum_congr key, lsum_delta_left (y.take n) (by simp; omega)]

/-- **The nested cup on one more letter** (`cupTok`): the identity beside the nested cup beside the identity, applied to
the cup of a letter and its dual. -/
theorem bendF_fid_succ (n : ℕ) :
    fmul (q ^ (1 + (n + n) + 1)) (q ^ (1 + 0 + 1)) (q ^ 0)
      (fkron (q ^ (1 + (n + n))) (q ^ (1 + 0)) (q ^ 1) (q ^ 1)
        (fkron (q ^ 1) (q ^ 1) (q ^ (n + n)) (q ^ 0) (fid (q ^ 1)) (bendF Col n n (fid (q ^ n)))) (fid (q ^ 1)))
      (flat (C := Col) (1 + 0 + 1) 0 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y) =
      bendF Col (n + 1) (n + 1) (fid (q ^ (n + 1))) := by
  rw [bendF_fid, bendF_fid, fid_flat_deltaL (Col := Col) 1, fkron_flat, fkron_flat, fmul_flat,
    show 1 + (n + n) + 1 = n + 1 + (n + 1) by omega]
  refine flat_congr fun z x hz hx => ?_
  have hx0 : x = [] := List.length_eq_zero_iff.mp hx
  subst hx0
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, z = c :: rest := by
    cases z with
    | nil => simp at hz
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hrest : rest ≠ [] := by
    intro h; subst h; simp at hz; omega
  obtain ⟨mid, e, rfl⟩ : ∃ mid e, rest = mid ++ [e] :=
    ⟨rest.dropLast, rest.getLast hrest, (List.dropLast_append_getLast hrest).symm⟩
  have hm : mid.length = n + n := by simp at hz; omega
  rw [show 1 + 0 + 1 = 2 from rfl, lsum_two]
  have t1 : (c :: (mid ++ [e])).take (1 + (n + n)) = c :: mid := by
    rw [Nat.add_comm, List.take_succ_cons, List.take_left' hm]
  have t2 : (c :: (mid ++ [e])).drop (1 + (n + n)) = [e] := by
    rw [Nat.add_comm, List.drop_succ_cons, List.drop_left' hm]
  have t3 : (c :: (mid ++ [e])).take (n + 1) = c :: mid.take n := by
    rw [List.take_succ_cons, List.take_append_of_le_length (by omega)]
  have t4 : (c :: (mid ++ [e])).drop (n + 1) = mid.drop n ++ [e] := by
    rw [List.drop_succ_cons, List.drop_append_of_le_length (by omega)]
  rw [t1, t2, t3, t4]
  show (∑ a, ∑ b, deltaL [c] [a] * deltaL (mid.drop n) (mid.take n).reverse * deltaL [e] [b] *
      pairD (fun _ : Col => (1 : ℂ)) [a, b]) = deltaL (mid.drop n ++ [e]) (c :: mid.take n).reverse
  rw [Fintype.sum_eq_single c fun a ha => Finset.sum_eq_zero fun b _ => by simp [deltaL, Ne.symm ha],
    Fintype.sum_eq_single e fun b hb => by simp [deltaL, Ne.symm hb]]
  have hl : (mid.drop n).length = ((mid.take n).reverse).length := by simp; omega
  have key : (mid.drop n ++ [e] = (mid.take n).reverse ++ [c]) ↔ (mid.drop n = (mid.take n).reverse ∧ c = e) := by
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := List.append_inj h hl
      exact ⟨h1, (List.singleton_inj.mp h2).symm⟩
    · rintro ⟨h1, rfl⟩
      rw [h1]
  simp only [deltaL, pairD, List.reverse_cons, key]
  by_cases h1 : mid.drop n = (mid.take n).reverse <;> by_cases h2 : c = e <;> simp [h1, h2]

/-- **A bent state that is a literal state gives its map** (Section 43: closing the nested input caps, the snakes apply
the required map). -/
theorem litGen_of_bendF (hq : ∀ s, nL (lt s) = q) (dl : σ → σ) (hdl : ∀ s, dl (dl s) = s)
    {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}
    (hcup : ∀ s, LitF nL base .empty (wT lt [dl s, s]) 0 2 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y)
    (xs ys : List σ) {F : FM} (hF : Boxed (q ^ ys.length) (q ^ xs.length) F)
    (h : LitGen nL base .empty (wT lt ((xs.map dl).reverse ++ ys)) (bendF Col xs.length ys.length F)) :
    LitGen nL base (wT lt xs) (wT lt ys) F := by
  have hlen : ((xs.map dl).reverse).length = xs.length := by simp
  have hS : LitF nL base .empty (wT lt ((xs.map dl).reverse ++ ys)) 0 (((xs.map dl).reverse).length + ys.length)
      fun (y : List Col) _ => F (idx (y.drop xs.length)) (idx (y.take xs.length).reverse) := by
    refine ⟨(pow_zero q).symm, by rw [wsize_wT hq, List.length_append], ?_⟩
    rw [hlen]
    exact h
  have hu := litF_of_state hq dl hcup _ ys _ hS
  have hx : ((xs.map dl).reverse.map dl).reverse = xs := by
    simp [List.map_reverse, List.map_map, Function.comp_def, hdl]
  rw [hx, hlen] at hu
  have e : flat (C := Col) ys.length xs.length (fun y x => F (idx ((x.reverse ++ y).drop xs.length))
      (idx ((x.reverse ++ y).take xs.length).reverse)) = F :=
    (flat_congr (T' := fun y x => F (idx y) (idx x)) fun y x _ hx' => by
      rw [List.drop_left' (by simp [hx']), List.take_left' (by simp [hx']), List.reverse_reverse]).trans
      (flat_idx_eq hF)
  rw [← e]
  exact hu.2.2

/-- **The adjoint of a bent state is generated** (Section 43: an adjoint that can be a primitive is included):
when the bent adjoint `bendF (F^*)` is a primitive state on the dual word, reversed, the adjoint of `bendF F` is that
primitive state closed by the nested coordinate cap. -/
theorem genL_adj_bendF (hq : ∀ s, nL (lt s) = q) (dl : σ → σ) (hdl : ∀ s, dl (dl s) = s)
    {basePh : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}
    (hcup : ∀ s, LitF nL basePh .empty (wT lt [dl s, s]) 0 2 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y)
    (primL : Word (Λ ⊕ κ) → Set FM) (xs ys : List σ) {F : FM}
    (h' : bendF Col ys.length xs.length (fadj (q ^ ys.length) (q ^ xs.length) F) ∈
      primL (wT lt ((ys.map dl).reverse ++ xs))) :
    GenL nL (LPh nL basePh) (primsOn nL primL) (wT lt ((xs.map dl).reverse ++ ys)) .empty
      (fadj (SymPlGH.Decision.Diagram.wsize nL (wT lt ((xs.map dl).reverse ++ ys))) 1
        (bendF Col xs.length ys.length F)) := by
  set Ws := (xs.map dl).reverse ++ ys with hWs
  have hWl : Ws.length = xs.length + ys.length := by simp [hWs]
  have hdual : (Ws.map dl).reverse = (ys.map dl).reverse ++ xs := by
    simp [hWs, List.map_reverse, List.map_map, Function.comp_def, hdl]
  have key := genL_adj_of_dual (Col := Col) hq dl hcup primL Ws
    (fun z => F (idx (z.drop xs.length)) (idx (z.take xs.length).reverse))
    (fun z => fadj (q ^ ys.length) (q ^ xs.length) F (idx (z.drop ys.length)) (idx (z.take ys.length).reverse))
    (by
      rw [hdual, hWl, Nat.add_comm xs.length ys.length]
      exact h')
    (fun x hx => by
      rw [hWl] at hx
      obtain ⟨a, b, rfl, ha⟩ : ∃ a b, x = a ++ b ∧ a.length = xs.length :=
        ⟨x.take xs.length, x.drop xs.length, (List.take_append_drop _ _).symm, by simp; omega⟩
      have hb : b.length = ys.length := by simp at hx; omega
      simp only [List.reverse_append]
      rw [List.drop_left' (by simp [hb]), List.take_left' (by simp [hb]), List.reverse_reverse,
        List.drop_left' ha, List.take_left' ha]
      have h1 : idx (C := Col) a.reverse < q ^ xs.length := by
        have := idx_lt (C := Col) a.reverse
        rwa [List.length_reverse, ha] at this
      have h2 : idx (C := Col) b < q ^ ys.length := by
        have := idx_lt (C := Col) b
        rwa [hb] at this
      simp only [fadj]
      rw [ite_of ⟨h1, h2⟩])
  rw [hWl] at key
  exact key

end Generic

end SymPlGH.Decision.Compile.Bal.OddPal
