module

public import SymPlGH.Decision.Compile.Bal.OrdPal.PalEff
public import SymPlGH.Decision.Compile.Bal.OrdPal.LitCat
public import SymPlGH.Decision.Diagram.Realize

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoints of the palette states are closed primitive states in the word category

See Theorem 43.4. The nested cap of a word of sorts is a literal expression in the cups
(`capW_litF`), and the adjoint of the primitive state of a palette generator is the primitive state of
the adjoint generator closed by that cap (`palette_hadj`): the hypothesis `hadj` of `genL_of_litGen`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows

variable {Col : Type} [DecidableEq Col] [Fintype Col] [ColNum Col] [Nonempty Col]
  {κ Λ : Type} {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop} {lt : Bool → Λ ⊕ κ}

local notation "q" => Fintype.card Col

/-- The nested cap of a word of sorts on colour lists. -/
def capT (P : PalData Col) (Ws : List Bool) (x : List Col) : ℂ :=
  if x.drop Ws.length = (x.take Ws.length).reverse then star (cwL P Ws (x.drop Ws.length)) else 0

/-- **The nested cap is a literal expression in the cups.** -/
theorem capW_litF (hq : ∀ s, nL (lt s) = q) (P : PalData Col)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, s]) 0 2 (cupT P s)) (Ws : List Bool) :
    LitF nL base (.tensor (wT lt Ws.reverse) (wT lt Ws)) .empty (Ws.length + Ws.length) 0
      fun _ x => capT P Ws x := by
  have hid := LitF.id (base := base) (Col := Col) (wsize_wT hq Ws)
  have hu := unbend hq P hcup Ws Ws [] _ (litF_cast (LitF.castW hid rfl (by simp)) rfl (by simp))
  have hs := (splitT (base := base) (Col := Col) hq Ws.reverse Ws).adjoint
  have hs' : LitF nL base (.tensor (wT lt Ws.reverse) (wT lt Ws)) (wT lt (Ws.reverse ++ Ws))
      (Ws.length + Ws.length) (Ws.length + Ws.length) fun (y x : List Col) => deltaL y x :=
    litF_cast (hs.congr fun y x _ _ => star_deltaL' x y) (by simp) (by simp)
  refine (litF_delta_comp hs' (litF_cast hu rfl rfl) rfl).congr fun y x hy hx => ?_
  obtain rfl : y = [] := List.length_eq_zero_iff.mp hy
  simp only [List.append_nil, deltaL, capT]
  have hxt : (x.take Ws.length).length = Ws.length := by simp; omega
  by_cases h : x.drop Ws.length = (x.take Ws.length).reverse
  · have h' : (x.take Ws.length).reverse = x.drop Ws.length := h.symm
    simp only [show ((x.take Ws.length).reverse = x.drop Ws.length) = True from eq_true h',
      show (x.drop Ws.length = (x.take Ws.length).reverse) = True from eq_true h, ite_true, mul_one]
    rw [h, ← cwL_reverse P Ws (x.take Ws.length).reverse (by simp [hxt]), List.reverse_reverse]
  · have h' : ¬ (x.take Ws.length).reverse = x.drop Ws.length := fun e => h e.symm
    simp only [show ((x.take Ws.length).reverse = x.drop Ws.length) = False from eq_false h',
      show (x.drop Ws.length = (x.take Ws.length).reverse) = False from eq_false h, ite_false, mul_zero]

/-- Swapping the adjoint flag reverses the boundary word of a generator. -/
theorem srcA_tgtA_not (g : Gen) (adj : Bool) :
    (g.srcA (!adj)).reverse ++ g.tgtA (!adj) = ((g.srcA adj).reverse ++ g.tgtA adj).reverse := by
  cases adj <;> simp [Gen.srcA, Gen.tgtA]

/-- The flat matrix of a closed primitive state: the effect `x ↦ Σ_z k(z, x) σ(z)`. -/
theorem flat_closed (m : ℕ) (σf : List Col → List Col → ℂ) (kf : List Col → List Col → ℂ) :
    fmul (q ^ 0) (q ^ m * q ^ m) (q ^ m) (flat 0 (m + m) kf)
        (fmul (q ^ m * q ^ m) (q ^ 0 * q ^ m) (q ^ m)
          (fkron (q ^ m) (q ^ 0) (q ^ m) (q ^ m) (flat m 0 σf) (fid (q ^ m)))
          (fid (q ^ m))) =
      flat 0 m fun y x => lsum m fun z => kf y (z ++ x) * σf z [] := by
  rw [show q ^ 0 * q ^ m = q ^ (0 + m) by rw [← pow_add], show q ^ m * q ^ m = q ^ (m + m) by rw [← pow_add],
    fid_flat, fkron_flat]
  simp only [Nat.zero_add]
  rw [fmul_flat, fmul_flat]
  refine flat_congr fun y x hy hx => ?_
  rw [lsum_add]
  refine lsum_congr fun z hz => ?_
  have inner : ∀ z₂ : List Col, z₂.length = m →
      (lsum m fun z₁ => σf ((z ++ z₂).take m) (z₁.take 0) *
        (if (z ++ z₂).drop m = z₁.drop 0 then (1 : ℂ) else 0) *
        (if z₁ = x then (1 : ℂ) else 0)) = σf z [] * deltaL z₂ x := by
    intro z₂ _
    rw [show (z ++ z₂).take m = z by simp [hz], show (z ++ z₂).drop m = z₂ by simp [hz]]
    simp only [List.take_zero, List.drop_zero]
    exact lsum_delta_right x hx (fun z₁ => σf z [] * deltaL z₂ z₁)
  rw [lsum_congr (fun z₂ hz₂ => by rw [inner z₂ hz₂])]
  have := lsum_delta_right x hx (fun z₂ => kf y (z ++ z₂) * σf z [])
  rw [← this]
  exact lsum_congr fun z₂ _ => by ring

/-- **The adjoint of a palette state is a closed primitive state** (the hypothesis `hadj` of
`genL_of_litGen`): the adjoint of the primitive state of `(g, adj)` is the primitive state of
`(g, !adj)` closed by the nested cap. -/
theorem palette_hadj (hq : ∀ s, nL (lt s) = q) (P : PalData Col) (hH : ∀ c, star (P.H c c) * P.H c c = 1)
    (basePh : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop)
    (hcup : ∀ s, LitF nL basePh .empty (wT lt [s, s]) 0 2 (cupT P s)) (primL : Word (Λ ⊕ κ) → Set FM)
    (hprim : ∀ (g : Gen) (adj : Bool), flat ((g.srcA adj).length + (g.tgtA adj).length) 0 (sigmaA P g adj) ∈
      primL (wT lt ((g.srcA adj).reverse ++ g.tgtA adj)))
    (g : Gen) (adj : Bool) :
    GenL nL (LPh nL basePh) (primsOn nL primL) (wT lt ((g.srcA adj).reverse ++ g.tgtA adj)) .empty
      (fadj (SymPlGH.Decision.Diagram.wsize nL (wT lt ((g.srcA adj).reverse ++ g.tgtA adj))) 1
        (flat ((g.srcA adj).length + (g.tgtA adj).length) 0 (sigmaA P g adj))) := by
  set Ws := (g.srcA adj).reverse ++ g.tgtA adj with hWs
  set m := Ws.length with hm
  have hlen : (g.srcA adj).length + (g.tgtA adj).length = m := by simp [hm, hWs]
  have hlen' : (g.srcA (!adj)).length + (g.tgtA (!adj)).length = m := by
    cases adj <;> simp [hm, hWs, Gen.srcA, Gen.tgtA, Nat.add_comm]
  have hW : ∀ ss : List Bool, osize (real (letterOn (Λ ⊕ κ) nL) (wT lt ss)) = q ^ ss.length := fun ss => by
    rw [osize_real, wsize_wT hq]
  have hσp := hprim g (!adj)
  rw [srcA_tgtA_not, hlen'] at hσp
  let σ' : 𝟙_ (Obj (fullOn (Λ ⊕ κ) nL)) ⟶ real (letterOn (Λ ⊕ κ) nL) (wT lt Ws.reverse) :=
    ofFMOn (flat m 0 (sigmaA P g (!adj)))
  have hσ'v : toFM σ' = flat m 0 (sigmaA P g (!adj)) := toFM_ofFMOn_of_boxed (by
    rw [hW, osize_unit, List.length_reverse, ← pow_zero q]; exact boxed_flat _ _ _)
  have hσ' : σ' ∈ primsOn nL primL (wT lt Ws.reverse) := by
    simp only [primsOn, Set.mem_ofPred_eq]; rw [hσ'v]; exact hσp
  let k : real (letterOn (Λ ⊕ κ) nL) (.tensor (wT lt Ws.reverse) (wT lt Ws)) ⟶ real (letterOn (Λ ⊕ κ) nL) .empty :=
    ofFMOn (flat 0 (m + m) fun _ x => capT P Ws x)
  have hkv : toFM k = flat 0 (m + m) fun _ x => capT P Ws x := toFM_ofFMOn_of_boxed (by
    rw [osize_real, osize_real]
    simp only [SymPlGH.Decision.Diagram.wsize, wsize_wT hq, List.length_reverse, ← pow_add, ← hm]
    rw [← pow_zero q]; exact boxed_flat _ _ _)
  have hk : LPh nL basePh k := by
    unfold LPh; rw [hkv]
    have := (capW_litF hq P hcup Ws).2.2
    simpa [List.length_reverse, ← hm] using this
  refine ⟨_, GenS.eff hσ' hk, ?_⟩
  rw [← Category.assoc, toFM_comp, toFM_comp, toFM_whiskerRight, toFM_leftUnitor_inv, hσ'v, hkv]
  simp only [osize_tensor, osize_unit, hW, List.length_reverse, ← hm, hlen, wsize_wT hq]
  rw [show (1 : ℕ) = q ^ 0 from (pow_zero q).symm, flat_closed, fadj_flat]
  refine flat_congr fun y x _ hx => ?_
  have e : ∀ z : List Col, z.length = m → capT P Ws (z ++ x) * sigmaA P g (!adj) z [] =
      deltaL x.reverse z * (star (cwL P Ws x) * sigmaA P g (!adj) z []) := by
    intro z hz
    simp only [capT, ← hm, List.drop_left' hz, List.take_left' hz, deltaL]
    by_cases h : x = z.reverse
    · subst h
      simp
    · have h' : ¬ x.reverse = z := fun e => h (by rw [← e, List.reverse_reverse])
      simp only [h', h, ↓reduceIte, zero_mul]
  rw [lsum_congr e, lsum_delta_left x.reverse (by simp [hx])]
  have := sigmaA_flip P hH g adj x (by rw [hlen]; exact hx)
  show _ = star (sigmaA P g adj x [])
  rw [← this, mul_comm]

end SymPlGH.Decision.Compile.Bal.OrdPal
