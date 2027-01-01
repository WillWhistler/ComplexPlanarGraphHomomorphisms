module

public import SymPlGH.Decision.Compile.Bal.OddPal.Spider

/-!
# Drawn tables of the cyclic palette with products on one shore

Section 44 (all coordinate products on at most three legs;
the coordinate products `V_{s,u} V_{s,u'} → V_{s,u+u'}` merge charges on ONE shore `s`). The palette has no
product of two shores, and none is needed: at a vertex of a drawn graph of a cyclic datum every leg has the
shore of the vertex. The merging tree of a list of legs on one shore uses only products on that shore
(`tree_shore`, `spider_shore`), and the drawn two-mark table is a literal state on `V_{L,0} V_{L,0}` given the
products on one shore only (`oddTwoMark_state_shore`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Diagram

variable {h : ℕ}

/-- The merged charge of a nonempty list of legs on one shore lies on that shore. -/
theorem foldS_fst (b : Bool) :
    ∀ (s : OddSort h) (ss : List (OddSort h)), s.1 = b → (∀ r ∈ ss, r.1 = b) →
      (foldS opS eS (s :: ss)).1 = b
  | s, [], hs, _ => hs
  | s, s' :: ss, hs, _ => by simp only [foldS, opS]; exact hs

variable {Col : Type} [DecidableEq Col] {κ Λ : Type} [Fintype Col] [ColNum Col] [Nonempty Col]
  {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop} {lt : OddSort h → Λ ⊕ κ}

local notation "q" => Fintype.card Col

/-- **The merging tree of legs on one shore**, from the products on that shore. -/
theorem tree_shore (hlt : ∀ s, nL (lt s) = q)
    (hη : LitF nL base .empty (wT lt [eS]) 0 1 fun y _ => single (fun _ : Col => (1 : ℂ)) y)
    (hμ : ∀ r s : OddSort h, r.1 = s.1 →
      LitF nL base (wT lt [r, s]) (wT lt [opS r s]) 2 1 (prodT fun _ : Col => (1 : ℂ))) (b : Bool) :
    ∀ ss : List (OddSort h), (∀ s ∈ ss, s.1 = b) →
      LitF nL base (wT lt ss) (wT lt [foldS opS eS ss]) ss.length 1
        (treeT opS eS (fun _ _ (_ : Col) => (1 : ℂ)) ss)
  | [], _ => hη.congr fun y x hy hx => by
      match y, hy, x, hx with
      | [c], _, [], _ => simp [single, treeT, treeFac]
  | [s], _ => by
    have ha : wsize nL (wT lt [s]) = q ^ 1 := wsize_wT hlt [s]
    refine (LitF.id (base := base) (Col := Col) ha).congr fun y x hy hx => ?_
    match y, hy, x, hx with
    | [c], _, [a], _ => by_cases h : c = a <;> simp [treeT, treeFac, deltaL, h, eq_comm (a := a)]
  | s :: s' :: ss, hss => by
    have ha : wsize nL (Word.letter (lt s)) = q ^ 1 := by simp [wsize, hlt]
    have hrest : ∀ r ∈ s' :: ss, r.1 = b := fun r hr => hss r (List.mem_cons_of_mem _ hr)
    have h1 := LitF.tensor (LitF.id (base := base) (Col := Col) ha)
      (tree_shore hlt hη hμ b (s' :: ss) hrest)
    have hsh : s.1 = (foldS opS eS (s' :: ss)).1 := by
      rw [hss s (List.mem_cons_self ..), foldS_fst b s' ss (hrest s' (List.mem_cons_self ..))
        fun r hr => hrest r (List.mem_cons_of_mem _ hr)]
    have h := (h1.comp (hμ s (foldS opS eS (s' :: ss)) hsh)).cast (n' := (s :: s' :: ss).length)
      (by simp; omega) rfl
    refine h.congr fun y x hy hx => ?_
    match y, hy, x, hx with
    | [c], _, x₀ :: xs, hx =>
      simp only [List.length_cons] at hx
      rw [lsum_two]
      rw [Finset.sum_eq_single c, Finset.sum_eq_single c]
      · simp only [prodT, and_self, ite_true, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero, treeT, treeFac, deltaL, List.map_cons, List.prod_cons]
        by_cases h0 : c = x₀
        · subst h0; simp
        · simp [h0, Ne.symm h0]
      · intro b _ hb; simp [prodT, hb]
      · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [prodT, ha]
      · simp

/-- **The spider of legs on one shore**: the merging tree followed by a weight effect on the merged
charge. -/
theorem spider_shore (hlt : ∀ s, nL (lt s) = q)
    (hη : LitF nL base .empty (wT lt [eS]) 0 1 fun y _ => single (fun _ : Col => (1 : ℂ)) y)
    (hμ : ∀ r s : OddSort h, r.1 = s.1 →
      LitF nL base (wT lt [r, s]) (wT lt [opS r s]) 2 1 (prodT fun _ : Col => (1 : ℂ)))
    (b : Bool) (ss : List (OddSort h)) (hss : ∀ s ∈ ss, s.1 = b) {u : Col → ℂ}
    (hu : LitF nL base (wT lt [foldS opS eS ss]) .empty 1 0 fun _ x => single u x) :
    RealizedMem nL base lt ss (spiderEff u) := by
  have h := (tree_shore hlt hη hμ b ss hss).comp hu
  refine h.congr fun _ x _ _ => ?_
  rw [show (1 : ℕ) = 0 + 1 from rfl, lsum_succ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lsum_zero]
  simp only [single, treeT, treeFac_one, mul_one]

/-- **The drawn two-mark tables of the cyclic palette are literal states on `V_{L,0} V_{L,0}`**
(Section 44), with products on one shore: given the literal primitive states of the palette (the
coordinate cups, the unit of `A_L`, the coordinate products on one shore and the coupons `legal t u`, as
states on the dual charge), the edge state of the conjugate edge on the sorts of the two ends of every
graph edge, terminals of sort `V_{L,0}`, and at every vertex legs on one shore and a conjugate weight that
is a legal coupon on the merged charge of its legs. -/
theorem oddTwoMark_state_shore (hlt : ∀ s, nL (lt s) = q)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, dlS s]) 0 2 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y)
    (hη : LitF nL base .empty (wT lt [eS]) 0 1 fun y _ => single (fun _ : Col => (1 : ℂ)) y)
    (hμ : ∀ r s : OddSort h, r.1 = s.1 → LitF nL base .empty (wT lt [dlS s, dlS r, opS r s]) 0 3
      fun y _ => prodT (fun _ : Col => (1 : ℂ)) (y.drop 2) (y.take 2).reverse)
    (legal : OddSort h → (Col → ℂ) → Prop)
    (hfield : ∀ t u, legal t u → LitF nL base .empty (wT lt [dlS t]) 0 1 fun y _ => single u y)
    {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0]
    (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0) (Dr : SymPlGH.OrderedBoundaryDrawing Gr)
    (W : Matrix Col Col ℂ) (wt : V → Col → ℂ) (srt : Port E0 → OddSort h)
    (hA : ∀ i b, srt (.inr i, b) = eS)
    (hWc : ∀ e, W.map star ∈ edgeWs nL base lt (srt (.inl e, true)) (srt (.inl e, false)))
    (hAdm : ∀ (u : Fin 2 ⊕ V) (w : List (Port E0)), w.Nodup →
      (∀ p, p ∈ w ↔ portAt Gr p = some u) →
        (∃ b, ∀ s ∈ psorts srt w, s.1 = b) ∧
          legal (foldS opS eS (psorts srt w)) (markWeight (fun v c => star (wt v c)) u)) :
    LitF nL base .empty (wT lt [eS, eS]) 0 2 fun y _ => twoMarkTab Gr W wt y := by
  have hμm : ∀ r s : OddSort h, r.1 = s.1 →
      LitF nL base (wT lt [r, s]) (wT lt [opS r s]) 2 1 (prodT fun _ : Col => (1 : ℂ)) :=
    fun r s hrs => prod_litF hlt hcup r s (hμ r s hrs)
  refine twoMark_state_realized hlt dlS dlS_dlS (fun _ _ => (1 : ℂ)) (by simp) hcup
    (fun ss v => (∃ b, ∀ s ∈ ss, s.1 = b) ∧ ∃ t, legal t v ∧ t = foldS opS eS ss)
    (fun ss v hv => by
      obtain ⟨⟨b, hb⟩, t, ht, hteq⟩ := hv
      subst hteq
      exact spider_shore hlt hη hμm b ss hb (field_litF hlt hcup _ _ (hfield _ _ ht)))
    eS dlS_eS (fun _ => rfl) Gr Dr W wt srt hA hWc
    fun u w hw hp => ⟨(hAdm u w hw hp).1, _, (hAdm u w hw hp).2, rfl⟩

end SymPlGH.Decision.Compile.Bal.OddPal
