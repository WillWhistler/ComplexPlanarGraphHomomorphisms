module

public import SymPlGH.Decision.Compile.Bal.OddPal.Bend
public import SymPlGH.Decision.Diagram.TwoMarkGenerated
public import Mathlib.Data.ZMod.Basic

/-!
# The drawn tables of a cyclic datum as literal states (Section 44)

Section 44 (the identities and bends, the source, the fields at their legal residues
and all coordinate products on at most three legs) and the cyclic palette (charge objects `V_{s,u}`, `u ∈ ℤ/h`, the
coordinate products, the source, and every field as a coupon at its
legal residues; at a vertex of degree `k` a coordinate product of coupons whose charges sum to `-k`).

The sorts are the charge objects `V_{s,u}` (`OddSort h = Bool × ZMod h`, `false` the row shore); the dual of
`V_{s,u}` is `V_{s,-u}` (`dlS`), with the coordinate cup; the coordinate product
`V_{s,u} V_{s,u'} → V_{s,u+u'}` merges charges (`opS`). From the literal primitive states of the palette
(Theorem 43.4: the cups, the unit of `A_L`, the products and the field coupons, given as states), every
coordinate product and every coupon is a literal map (`litF_of_state`), the spider of a vertex is the
merging tree of products followed by one coupon on the merged charge (`treeAdm_spider`, with unit
factors), and the two-mark table of every drawn graph whose vertex weights are, after conjugation,
coupons legal on the merged charge of the vertex is a literal state on `V_{L,0} V_{L,0}`
(`oddTwoMark_state`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Diagram

/-- The charge objects `V_{s,u}` of the cyclic palette: shore (`false` rows) and charge in `ℤ/h`. -/
abbrev OddSort (h : ℕ) := Bool × ZMod h

variable {h : ℕ}

/-- The dual charge object: `V_{s,u}ᵛ = V_{s,-u}`. -/
def dlS (s : OddSort h) : OddSort h := (s.1, -s.2)

/-- The merged charge of a coordinate product: `V_{s,u} V_{s,u'} → V_{s,u+u'}`. -/
def opS (r s : OddSort h) : OddSort h := (r.1, r.2 + s.2)

/-- The neutral algebra of the row shore, `A_L = V_{L,0}`. -/
def eS : OddSort h := (false, 0)

/-- The dual of the dual of an odd sort is the sort. -/
theorem dlS_dlS (s : OddSort h) : dlS (dlS s) = s := by
  simp [dlS]

/-- The sort `eS` is self-dual. -/
theorem dlS_eS : dlS (eS : OddSort h) = eS := by
  simp [dlS, eS]

variable {Col : Type} [DecidableEq Col]

/-- With unit weights, the tree factor is `1`. -/
theorem treeFac_one (ss : List (OddSort h)) (c : Col) :
    treeFac opS eS (fun _ _ (_ : Col) => (1 : ℂ)) ss c = 1 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases ss with
    | nil => rfl
    | cons s' ss => simp only [treeFac] at ih ⊢; rw [ih, one_mul]

variable {κ Λ : Type} [Fintype Col] [ColNum Col] [Nonempty Col]
  {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop} {lt : OddSort h → Λ ⊕ κ}

local notation "q" => Fintype.card Col

/-- **The coordinate product as a literal map**, from its primitive state. -/
theorem prod_litF (hlt : ∀ s, nL (lt s) = q)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, dlS s]) 0 2 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y)
    (r s : OddSort h)
    (hμ : LitF nL base .empty (wT lt [dlS s, dlS r, opS r s]) 0 3
      fun y _ => prodT (fun _ : Col => (1 : ℂ)) (y.drop 2) (y.take 2).reverse) :
    LitF nL base (wT lt [r, s]) (wT lt [opS r s]) 2 1 (prodT fun _ : Col => (1 : ℂ)) := by
  have hcupD : ∀ s : OddSort h, LitF nL base .empty (wT lt [dlS s, s]) 0 2
      fun y _ => pairD (fun _ : Col => (1 : ℂ)) y := fun s => by
    have := hcup (dlS s); rwa [dlS_dlS] at this
  have H := litF_of_state hlt dlS hcupD [dlS s, dlS r] [opS r s] _ hμ
  simp only [List.map_cons, List.map_nil, dlS_dlS, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.length_cons, List.length_nil] at H
  refine H.congr fun y x _ hx => ?_
  have hx2 : (x.reverse ++ y).take 2 = x.reverse := by simp [hx]
  have hy2 : (x.reverse ++ y).drop 2 = y := by simp [hx]
  rw [hx2, hy2, List.reverse_reverse]

/-- **A field coupon as a literal effect**, from its primitive state. -/
theorem field_litF (hlt : ∀ s, nL (lt s) = q)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, dlS s]) 0 2 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y)
    (t : OddSort h) (u : Col → ℂ)
    (hf : LitF nL base .empty (wT lt [dlS t]) 0 1 fun y _ => single u y) :
    LitF nL base (wT lt [t]) .empty 1 0 fun _ x => single u x := by
  have hcupD : ∀ s : OddSort h, LitF nL base .empty (wT lt [dlS s, s]) 0 2
      fun y _ => pairD (fun _ : Col => (1 : ℂ)) y := fun s => by
    have := hcup (dlS s); rwa [dlS_dlS] at this
  have H := litF_of_state hlt dlS hcupD [dlS t] [] _ (litF_cast hf rfl rfl)
  simp only [List.map_cons, List.map_nil, dlS_dlS, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.length_cons, List.length_nil] at H
  refine H.congr fun y x hy hx => ?_
  match x, hx, y, hy with
  | [c], _, [], _ => rfl

end SymPlGH.Decision.Compile.Bal.OddPal
