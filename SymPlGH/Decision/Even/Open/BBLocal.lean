module

public import SymPlGH.Decision.Even.Open.M2Local
public import SymPlGH.Decision.Even.Open.TreeLocal

/-!
# The local identity of a black bigon on named trees

Lemma 14.9, the black bigon: the absorption recursion on `Tr(P_i I Q_j J)` uses the corner law to pass a
corner, `P_k j_L(f) = f_k P_k` and `Q_j j_R(g) = g_j Q_j` to graft at the two roots, and
`Tr(P_k Q_c) = q^{-1}` at the end; the host is deleted, one decoder is grafted at each root and the scalar
`q^{-1}` is retained.

`trace_bigon_grafts` (Open/PhysMoves) writes the trace of a black face with two corners as `q⁻¹` times the contraction of
two grafts. In named form:

* `xgTree`: the graft at the corner `P_x`: the strip of `A_L` through the word of the interval `I` (first side on
  the old legs of `I`, second side on the new legs `zpx`), above the COPY of the leaves of the shore `L` of `J I`,
  renamed to the new legs `zLx`;
* `ygTree`: the graft at the corner `Q_y`: along `J I`, each leaf of the shore `R` (renamed to the legs `zs`, the old
  legs of `J` then the new legs `zpy`) and, for each leaf of the shore `L`, the strip of `A_R` through its word (first
  side on its legs in `zs`, second side on the new legs `zLy`);
* `trace_BB_named`: the trace is `q⁻¹` times the sum over the new legs of the two grafts and the two indicators joining
  `zpx` to `zpy` and `zLx` to `zLy` (the cups of the merged white region).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Matrix
open scoped BigOperators

/-- The fringe trees of the shore `L` of a host interval. -/
def lFringes (fs : List (Bool × CTree)) : List (Bool × CTree) := fs.filter fun f => !f.1

/-- The legs of the fringe trees of the shore `L`. -/
def lLegs (fs : List (Bool × CTree)) : List ℕ := intervalLegs (lFringes fs)

/-- The COPY of the leaves of the shore `L`, renamed by `ρ`. -/
def xgCopy (fs : List (Bool × CTree)) (ρ : ℕ → ℕ) : CTree :=
  .copy (CForest.ofList ((lFringes fs).map fun f => f.2.mapLegs ρ))

/-- **The graft at the corner `P_x`**. -/
def xgTree (WI : Word) (zI zpx : List ℕ) (fs : List (Bool × CTree)) (ρ : ℕ → ℕ) : CTree :=
  .strip (WordNode.dualWord WI) zI zpx.reverse (xgCopy fs ρ)

variable (Kt : OpenKit)

/-- **The graft at the corner `Q_y`**. -/
def ygTree : List (Bool × CTree) → List ℕ → List ℕ → CTree
  | [], _, _ => .copy .nil
  | f :: fs, zs, zLs =>
      if f.1 then
        .copy (.cons (f.2.mapLegs (renameTo f.2.legs (zs.take f.2.legs.length)))
          (.cons (ygTree fs (zs.drop f.2.legs.length) zLs) .nil))
      else
        .strip (WordNode.dualWord (f.2.word (Kt.strand false))) (zs.take f.2.legs.length)
          (zLs.take f.2.legs.length).reverse (ygTree fs (zs.drop f.2.legs.length) (zLs.drop f.2.legs.length))

variable {Kt}

/-- A fringe flagged `true` contributes no left legs. -/
theorem lLegs_cons_true (f : Bool × CTree) (fs : List (Bool × CTree)) (h : f.1 = true) :
    lLegs (f :: fs) = lLegs fs := by
  simp [lLegs, lFringes, h]

/-- A fringe flagged `false` contributes its legs to the left legs. -/
theorem lLegs_cons_false (f : Bool × CTree) (fs : List (Bool × CTree)) (h : f.1 = false) :
    lLegs (f :: fs) = f.2.legs ++ lLegs fs := by
  simp [lLegs, lFringes, h, intervalLegs]

/-- **The COPY of the leaves of the shore `L` is `xGraft`**, read on their renamed legs. -/
theorem xgCopy_val {letters : List ℕ} (ρ : ℕ → ℕ) (k : ℕ) (κ ℓ : ℕ → ℕ) :
    ∀ fs : List (Bool × CTree), GoodFringes Kt letters fs →
      (xgCopy fs ρ).val (Kt.strand false) k κ ℓ = xGraft (fs.map (toFringe Kt)) k ((lLegs fs).map (ℓ ∘ ρ))
  | [], _ => by simp [xgCopy, lFringes, CForest.ofList, CTree.val, CForest.val, xGraft]
  | f :: fs, hf => by
      have h₀ := hf f List.mem_cons_self
      have hrest : GoodFringes Kt letters fs := fun g hg => hf g (List.mem_cons_of_mem f hg)
      have ih := xgCopy_val ρ k κ ℓ fs hrest
      cases hs : f.1 with
      | true =>
          have e : lFringes (f :: fs) = lFringes fs := by simp [lFringes, hs]
          simp only [xgCopy, e] at ih ⊢
          rw [ih, lLegs_cons_true f fs hs]
          simp only [List.map_cons, xGraft, toFringe, hs, ↓reduceIte]
      | false =>
          have e : lFringes (f :: fs) = f :: lFringes fs := by simp [lFringes, hs]
          have hlen : f.2.legs.length = (f.2.word (Kt.strand f.1)).length := CTree.legs_length letters f.2 h₀.2
          simp only [xgCopy, e, List.map_cons, CForest.ofList, CTree.val, CForest.val] at ih ⊢
          rw [ih, lLegs_cons_false f fs hs]
          simp only [xGraft, toFringe, hs, Bool.false_eq_true, ↓reduceIte, List.map_append]
          have e₁ : (f.2.legs.map (ℓ ∘ ρ) ++ (lLegs fs).map (ℓ ∘ ρ)).take (f.2.word (Kt.strand false)).length =
              f.2.legs.map (ℓ ∘ ρ) := by
            rw [← hs, ← hlen]; exact List.take_left' (by simp)
          have e₂ : (f.2.legs.map (ℓ ∘ ρ) ++ (lLegs fs).map (ℓ ∘ ρ)).drop (f.2.word (Kt.strand false)).length =
              (lLegs fs).map (ℓ ∘ ρ) := by
            rw [← hs, ← hlen]; exact List.drop_left' (by simp)
          rw [e₁, e₂, CTree.val_mapLegs]
          congr 1
          rw [← hs]
          rw [CTree.val_toStrand letters 0 f.2 h₀.2 κ (by simp [h₀.1]) k (ℓ ∘ ρ)]

/-- The interval legs of `f :: fs` are the legs of `f` followed by the interval legs of `fs`. -/
theorem intervalLegs_cons (f : Bool × CTree) (fs : List (Bool × CTree)) :
    intervalLegs (f :: fs) = f.2.legs ++ intervalLegs fs := rfl

/-- The interval legs of a fringe list with a head are the legs of the head tree followed by the
    rest. -/
theorem intervalLegs_pair (b : Bool) (t : CTree) (fs : List (Bool × CTree)) :
    intervalLegs ((b, t) :: fs) = t.legs ++ intervalLegs fs := rfl

/-- A positive fringe tree adds no left legs. -/
theorem lLegs_true (t : CTree) (fs : List (Bool × CTree)) : lLegs ((true, t) :: fs) = lLegs fs :=
  lLegs_cons_true (true, t) fs rfl

/-- A negative fringe tree adds its legs to the left legs. -/
theorem lLegs_false (t : CTree) (fs : List (Bool × CTree)) : lLegs ((false, t) :: fs) = t.legs ++ lLegs fs :=
  lLegs_cons_false (false, t) fs rfl

/-- **The graft at `Q_y` is `yGraft`**, read on the legs `zs` of the interval and the legs `zLs` of the strips. -/
theorem ygTree_val {letters : List ℕ} (κ ℓ : ℕ → ℕ) :
    ∀ (fs : List (Bool × CTree)) (j : ℕ) (zs zLs : List ℕ), j < Kt.q → GoodFringes Kt letters fs →
      (∀ f ∈ fs, f.1 = true → f.2.legs.Nodup) →
      (∀ f ∈ fs, f.1 = false → ∀ x ∈ f.2.word (Kt.strand false), ∀ j i a b,
        Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a) →
      zs.length = (intervalLegs fs).length → zLs.length = (lLegs fs).length →
      (ygTree Kt fs zs zLs).val (Kt.strand true) j κ ℓ =
        yGraft Kt.q Kt.dim (Kt.pass true) (fs.map (toFringe Kt)) j (zs.map ℓ) (zLs.map ℓ)
  | [], j, zs, zLs, _, _, _, _, _, _ => by simp [ygTree, CTree.val, CForest.val, yGraft]
  | (true, t) :: fs, j, zs, zLs, hj, hf, hnd, hmate, hzs, hzLs => by
      have h₀ := hf (true, t) List.mem_cons_self
      have hrest : GoodFringes Kt letters fs := fun g hg => hf g (List.mem_cons_of_mem _ hg)
      have hnd' : ∀ g ∈ fs, g.1 = true → g.2.legs.Nodup := fun g hg => hnd g (List.mem_cons_of_mem _ hg)
      have hmate' : ∀ g ∈ fs, g.1 = false → ∀ x ∈ g.2.word (Kt.strand false), ∀ j i a b,
          Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a :=
        fun g hg => hmate g (List.mem_cons_of_mem _ hg)
      have hlen : t.legs.length = (t.word (Kt.strand true)).length := CTree.legs_length letters t h₀.2
      rw [intervalLegs_pair, List.length_append] at hzs
      rw [lLegs_true] at hzLs
      have hzs₁ : (zs.take t.legs.length).length = t.legs.length := by rw [List.length_take]; omega
      simp only [ygTree, ↓reduceIte, CTree.val, CForest.val, mul_one, List.map_cons, yGraft, toFringe]
      rw [ygTree_val κ ℓ fs j (zs.drop t.legs.length) zLs hj hrest hnd' hmate' (by simp; omega) hzLs]
      congr 1
      · rw [CTree.val_mapLegs, CTree.val_toStrand letters 0 t h₀.2 κ (by simp [h₀.1]) j, ← List.map_map,
          map_renameTo _ _ (hnd (true, t) List.mem_cons_self rfl) hzs₁.symm, ← hlen, List.map_take]
      · rw [← hlen, List.map_drop]
  | (false, t) :: fs, j, zs, zLs, hj, hf, hnd, hmate, hzs, hzLs => by
      have h₀ := hf (false, t) List.mem_cons_self
      have hrest : GoodFringes Kt letters fs := fun g hg => hf g (List.mem_cons_of_mem _ hg)
      have hnd' : ∀ g ∈ fs, g.1 = true → g.2.legs.Nodup := fun g hg => hnd g (List.mem_cons_of_mem _ hg)
      have hmate' : ∀ g ∈ fs, g.1 = false → ∀ x ∈ g.2.word (Kt.strand false), ∀ j i a b,
          Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a :=
        fun g hg => hmate g (List.mem_cons_of_mem _ hg)
      have hlen : t.legs.length = (t.word (Kt.strand false)).length := CTree.legs_length letters t h₀.2
      rw [intervalLegs_pair, List.length_append] at hzs
      rw [lLegs_false, List.length_append] at hzLs
      have hzs₁ : (zs.take t.legs.length).length = t.legs.length := by rw [List.length_take]; omega
      have hzLs₁ : (zLs.take t.legs.length).length = t.legs.length := by rw [List.length_take]; omega
      simp only [ygTree, Bool.false_eq_true, ↓reduceIte, CTree.val, List.map_cons, yGraft, toFringe]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ygTree_val κ ℓ fs c.val (zs.drop t.legs.length) (zLs.drop t.legs.length) c.isLt hrest hnd' hmate'
        (by simp; omega) (by simp; omega)]
      have hdual := wordBlock_dualWord (Kt.strand true).q (Kt.strand true).pass (t.word (Kt.strand false))
        (fun x hx => hmate (false, t) List.mem_cons_self rfl x hx) j c.val ((zs.take t.legs.length).map ℓ)
        ((zLs.take t.legs.length).map ℓ) hj c.isLt (by rw [List.length_map, hzs₁, hlen])
        (by rw [List.length_map, hzLs₁, hlen])
      rw [List.map_reverse, hdual, ← hlen, ← List.map_take, ← List.map_take, ← List.map_drop, ← List.map_drop]
      rfl

/-- **The graft at `P_x` is the strip of `A_L` above `xGraft`**: at the colour `i` of `P_x`, the sum over the colour
`k` of the strip through the word of `I` from `i` to `k` (second side on the new legs `zpx`) times `xGraft` at `k`. -/
theorem xgTree_val {letters : List ℕ} (WI : Word) (zI zpx : List ℕ) (fs : List (Bool × CTree)) (ρ : ℕ → ℕ)
    (good : GoodFringes Kt letters fs) (hmate : ∀ x ∈ WI, ∀ j i a b, Kt.pass false (x.1, !x.2) j i a b =
      Kt.pass false x i j b a) (hzI : zI.length = WI.length) (hzpx : zpx.length = WI.length)
    (i : ℕ) (hi : i < Kt.q) (κ ℓ : ℕ → ℕ) :
    (xgTree WI zI zpx fs ρ).val (Kt.strand false) i κ ℓ =
      ∑ k : Fin Kt.q, wordBlock Kt.q (Kt.pass false) WI k.val i (zpx.map ℓ) (zI.map ℓ) *
        xGraft (fs.map (toFringe Kt)) k.val ((lLegs fs).map (ℓ ∘ ρ)) := by
  simp only [xgTree, CTree.val]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [xgCopy_val ρ k.val κ ℓ fs good]
  congr 1
  have hdual := wordBlock_dualWord (Kt.strand false).q (Kt.strand false).pass WI hmate i k.val (zI.map ℓ)
    (zpx.map ℓ) hi k.isLt (by simp [hzI]) (by simp [hzpx])
  rw [List.map_reverse, hdual]
  rfl

/-- **The names of a black bigon move**: the new legs `zpx` (second side of the strip at `P_x`), `zpy` (the legs of
the interval `I` read by the graft at `Q_y`), `zLx` (the renamed leaves of the shore `L`), `zLy` (the second sides of
the strips of `A_R` at `Q_y`), fresh and of the right letters. -/
structure BBNames (Kt : OpenKit) (ltr : ℕ → Letter) (I J : List (Bool × CTree)) where
  zpx : List ℕ
  zpy : List ℕ
  zLx : List ℕ
  zLy : List ℕ
  len_px : zpx.length = (intervalLegs I).length
  len_py : zpy.length = (intervalLegs I).length
  len_Lx : zLx.length = (lLegs (J ++ I)).length
  len_Ly : zLy.length = (lLegs (J ++ I)).length
  nodup : (intervalLegs J ++ intervalLegs I ++ zpx ++ zpy ++ zLx ++ zLy).Nodup
  dims_px : zpx.map (fun n => (ltr n).1) = (fringeWord (I.map (toFringe Kt))).map Prod.fst
  dims_py : zpy.map (fun n => (ltr n).1) = (fringeWord (I.map (toFringe Kt))).map Prod.fst
  dims_Lx : zLx.map (fun n => (ltr n).1) = (lWord ((J ++ I).map (toFringe Kt))).map Prod.fst
  dims_Ly : zLy.map (fun n => (ltr n).1) = (lWord ((J ++ I).map (toFringe Kt))).map Prod.fst

/-- The sum over the names of four lists is the iterated sum over the assignments of their words. -/
theorem sumVars_four (dim : ℕ → ℕ) (ltr : ℕ → Letter) (A B C E : List ℕ) (wA wB wC wE : Word)
    (hA : A.map (fun n => (ltr n).1) = wA.map Prod.fst) (hB : B.map (fun n => (ltr n).1) = wB.map Prod.fst)
    (hC : C.map (fun n => (ltr n).1) = wC.map Prod.fst) (hE : E.map (fun n => (ltr n).1) = wE.map Prod.fst)
    (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) :
    sumVars (fun n => dim (ltr n).1) (A ++ B ++ C ++ E) F ℓ =
      sumOver dim wA (fun a => sumOver dim wB (fun b => sumOver dim wC (fun c => sumOver dim wE (fun e =>
        F (assign (assign (assign (assign ℓ A a) B b) C c) E e))))) := by
  rw [sumVars_append, sumVars_append, sumVars_append, sumVars_eq_sumOver dim ltr A,
    sumOver_eq_of_fst dim _ wA (by rw [List.map_map]; exact hA)]
  refine sumOver_congr dim wA fun a _ => ?_
  rw [sumVars_eq_sumOver dim ltr B, sumOver_eq_of_fst dim _ wB (by rw [List.map_map]; exact hB)]
  refine sumOver_congr dim wB fun b _ => ?_
  rw [sumVars_eq_sumOver dim ltr C, sumOver_eq_of_fst dim _ wC (by rw [List.map_map]; exact hC)]
  refine sumOver_congr dim wC fun c _ => ?_
  rw [sumVars_eq_sumOver dim ltr E, sumOver_eq_of_fst dim _ wE (by rw [List.map_map]; exact hE)]

/-- A sum over a second assignment against the indicator of the first one. -/
theorem sumOver_delta_left (dim : ℕ → ℕ) (w : Word) (u : List ℕ) (hu : Valid dim w u) (f : List ℕ → ℂ) :
    sumOver dim w (fun v => f v * (if u = v then 1 else 0)) = f u := by
  rw [← MagicBlocks.sumOver_delta dim w u hu f]
  exact sumOver_congr dim w fun v _ => mul_comm _ _

/-- For good fringes, the left word has one letter per left leg. -/
theorem lWord_length {letters : List ℕ} :
    ∀ fs : List (Bool × CTree), GoodFringes Kt letters fs → (lWord (fs.map (toFringe Kt))).length = (lLegs fs).length
  | [], _ => rfl
  | (true, t) :: fs, hf => by
      rw [lLegs_true]
      simp only [List.map_cons, lWord, toFringe, ↓reduceIte]
      exact lWord_length fs fun g hg => hf g (List.mem_cons_of_mem _ hg)
  | (false, t) :: fs, hf => by
      rw [lLegs_false]
      simp only [List.map_cons, lWord, toFringe, Bool.false_eq_true, ↓reduceIte, List.length_append]
      rw [lWord_length fs fun g hg => hf g (List.mem_cons_of_mem _ hg),
        CTree.legs_length letters t (hf (false, t) List.mem_cons_self).2]

/-- The left legs are a sublist of the interval legs. -/
theorem lLegs_sublist : ∀ fs : List (Bool × CTree), (lLegs fs).Sublist (intervalLegs fs)
  | [] => List.Sublist.slnil
  | (true, t) :: fs => by
      rw [lLegs_true, intervalLegs_pair]
      exact (lLegs_sublist fs).trans (List.sublist_append_right _ _)
  | (false, t) :: fs => by
      rw [lLegs_false, intervalLegs_pair]
      exact (lLegs_sublist fs).append_left _

/-- The interval legs of a concatenation are the concatenation of the interval legs. -/
theorem intervalLegs_append (fs gs : List (Bool × CTree)) :
    intervalLegs (fs ++ gs) = intervalLegs fs ++ intervalLegs gs := by
  simp [intervalLegs, List.flatMap_append]

/-- **The black bigon, named** (Section 14): `Tr(P_i I Q_j J)` is `q⁻¹` times the sum over the new legs of the
graft at `P_x` at the colour `i`, the graft at `Q_y` at the colour `j`, and the two indicators joining the new legs. -/
theorem trace_BB_named (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ} {ltr : ℕ → Letter}
    (I J : List (Bool × CTree)) (goodI : GoodFringes Kt letters I) (goodJ : GoodFringes Kt letters J)
    (hI : LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) (I.map (toFringe Kt)))
    (hJI : LeavesOppL (H := Kt.H) Kt.dim (Kt.pass true) ((J ++ I).map (toFringe Kt)))
    (hndR : ∀ f ∈ J ++ I, f.1 = true → f.2.legs.Nodup)
    (hmateR : ∀ f ∈ J ++ I, f.1 = false → ∀ x ∈ f.2.word (Kt.strand false), ∀ j i a b,
      Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a)
    (hmateL : ∀ x ∈ fringeWord (I.map (toFringe Kt)), ∀ j i a b,
      Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a)
    (nm : BBNames Kt ltr I J) (i j : Fin Kt.q) (κ ℓ : ℕ → ℕ)
    (vI : Valid Kt.dim (fringeWord (I.map (toFringe Kt))) ((intervalLegs I).map ℓ))
    (vJ : Valid Kt.dim (fringeWord (J.map (toFringe Kt))) ((intervalLegs J).map ℓ)) :
    Matrix.trace (Pc i * fringeMat Kt I κ ℓ * Qc Kt.H j * fringeMat Kt J κ ℓ) =
      (Kt.q : ℂ)⁻¹ * sumVars (fun n => Kt.dim (ltr n).1) (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy) (fun ℓ' =>
        (xgTree (fringeWord (I.map (toFringe Kt))) (intervalLegs I) nm.zpx (J ++ I)
            (renameTo (lLegs (J ++ I)) nm.zLx)).val (Kt.strand false) i.val κ ℓ' *
          (ygTree Kt (J ++ I) (intervalLegs J ++ nm.zpy) nm.zLy).val (Kt.strand true) j.val κ ℓ' *
          joinVal nm.zpx nm.zpy ℓ' * joinVal nm.zLx nm.zLy ℓ') ℓ := by
  set WI := fringeWord (I.map (toFringe Kt))
  set lW := lWord ((J ++ I).map (toFringe Kt))
  set zI := intervalLegs I
  set zJ := intervalLegs J
  have goodJI : GoodFringes Kt letters (J ++ I) := fun f hf =>
    (List.mem_append.mp hf).elim (goodJ f) (goodI f)
  -- the nodup facts
  have hnd := nm.nodup
  simp only [List.append_assoc] at hnd
  have hIx : ∀ n ∈ zI, n ∉ nm.zpx ∧ n ∉ nm.zpy ∧ n ∉ nm.zLx ∧ n ∉ nm.zLy := by
    intro n hn'
    have h₁ := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1)
    refine ⟨fun h => h₁.2.2 n hn' n (by simp [h]) rfl, fun h => h₁.2.2 n hn' n (by simp [h]) rfl,
      fun h => h₁.2.2 n hn' n (by simp [h]) rfl, fun h => h₁.2.2 n hn' n (by simp [h]) rfl⟩
  have hJx : ∀ n ∈ zJ, n ∉ nm.zpx ∧ n ∉ nm.zpy ∧ n ∉ nm.zLx ∧ n ∉ nm.zLy := by
    intro n hn'
    have h₁ := List.nodup_append.mp hnd
    refine ⟨fun h => h₁.2.2 n hn' n (by simp [h]) rfl, fun h => h₁.2.2 n hn' n (by simp [h]) rfl,
      fun h => h₁.2.2 n hn' n (by simp [h]) rfl, fun h => h₁.2.2 n hn' n (by simp [h]) rfl⟩
  have hnd₂ : (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy).Nodup := by
    have := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.1
    simpa [List.append_assoc] using this
  have hndL : (lLegs (J ++ I)).Nodup := by
    have h₀ : (zJ ++ zI).Nodup := by
      have := List.nodup_append.mp hnd
      have h₂ := List.nodup_append.mp this.2.1
      refine List.nodup_append.mpr ⟨this.1, h₂.1, fun a ha b hb e => this.2.2 a ha b (List.mem_append_left _ hb) e⟩
    rw [← intervalLegs_append] at h₀
    exact (lLegs_sublist _).nodup h₀
  -- the left side
  rw [fringeMat_eq_fringeProd κ ℓ I goodI, fringeMat_eq_fringeProd κ ℓ J goodJ]
  rw [List.map_append] at hJI
  rw [trace_bigon_grafts hH hn (I.map (toFringe Kt)) (J.map (toFringe Kt)) hI hJI i j _ _ vI vJ]
  congr 1
  -- the right side as four sums over assignments
  rw [sumVars_four Kt.dim ltr _ _ _ _ WI WI lW lW nm.dims_px nm.dims_py nm.dims_Lx nm.dims_Ly]
  -- the left side as one sum over the assignments of `I` and of the leaves of the shore `L`
  rw [← List.map_append]
  -- the integrand of the right side at four assignments
  have hlenI : zI.length = WI.length := by
    show (intervalLegs I).length = (fringeWord (I.map (toFringe Kt))).length
    rw [fringeWord_map_toFringe]; exact intervalLegs_length I goodI
  have hlenL : lW.length = (lLegs (J ++ I)).length := lWord_length (J ++ I) goodJI
  have hint : ∀ a, Valid Kt.dim WI a → ∀ b, Valid Kt.dim WI b → ∀ c, Valid Kt.dim lW c → ∀ e, Valid Kt.dim lW e →
      (xgTree WI zI nm.zpx (J ++ I) (renameTo (lLegs (J ++ I)) nm.zLx)).val (Kt.strand false) i.val κ
          (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) *
        (ygTree Kt (J ++ I) (zJ ++ nm.zpy) nm.zLy).val (Kt.strand true) j.val κ
          (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) *
        joinVal nm.zpx nm.zpy (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) *
        joinVal nm.zLx nm.zLy (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) =
      (if c = e then 1 else 0) * ((if a = b then 1 else 0) *
        ((∑ k : Fin Kt.q, wordBlock Kt.q (Kt.pass false) WI k.val i.val a (zI.map ℓ) *
          xGraft ((J ++ I).map (toFringe Kt)) k.val c) *
          yGraft Kt.q Kt.dim (Kt.pass true) ((J ++ I).map (toFringe Kt)) j.val (zJ.map ℓ ++ b) e)) := by
    intro a ha b hb c hc e he
    have la : a.length = nm.zpx.length := by rw [← ha.length_eq, ← hlenI, nm.len_px]
    have lb : b.length = nm.zpy.length := by rw [← hb.length_eq, ← hlenI, nm.len_py]
    have lc : c.length = nm.zLx.length := by rw [← hc.length_eq, nm.len_Lx, hlenL]
    have le : e.length = nm.zLy.length := by rw [← he.length_eq, nm.len_Ly, hlenL]
    -- the four new lists are distinct and disjoint
    have h₁ := List.nodup_append.mp hnd₂
    have h₂ := List.nodup_append.mp h₁.1
    have h₃ := List.nodup_append.mp h₂.1
    have dPY : ∀ n ∈ nm.zpx, n ∉ nm.zpy := fun n h h' => h₃.2.2 n h n h' rfl
    have dPLx : ∀ n ∈ nm.zpx ++ nm.zpy, n ∉ nm.zLx := fun n h h' => h₂.2.2 n h n h' rfl
    have dPLy : ∀ n ∈ nm.zpx ++ nm.zpy ++ nm.zLx, n ∉ nm.zLy := fun n h h' => h₁.2.2 n h n h' rfl
    have outside : ∀ n, n ∉ nm.zpx → n ∉ nm.zpy → n ∉ nm.zLx → n ∉ nm.zLy →
        assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e n = ℓ n := by
      intro n h1 h2 h3 h4
      rw [assign_of_not_mem _ _ _ h4, assign_of_not_mem _ _ _ h3, assign_of_not_mem _ _ _ h2,
        assign_of_not_mem _ _ _ h1]
    have mapE : nm.zLy.map (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) = e :=
      map_assign _ nm.zLy e h₁.2.1 le
    have mapC : nm.zLx.map (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) = c :=
      (List.map_congr_left fun n hn => assign_of_not_mem _ nm.zLy e
        (dPLy n (List.mem_append_right _ hn))).trans
        (map_assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c h₂.2.1 lc)
    have mapB : nm.zpy.map (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) = b := by
      refine (List.map_congr_left fun n hn => ?_).trans (map_assign (assign ℓ nm.zpx a) nm.zpy b h₃.2.1 lb)
      rw [assign_of_not_mem _ nm.zLy e (dPLy n (List.mem_append_left _ (List.mem_append_right _ hn))),
        assign_of_not_mem _ nm.zLx c (dPLx n (List.mem_append_right _ hn))]
    have mapA : nm.zpx.map (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) = a := by
      refine (List.map_congr_left fun n hn => ?_).trans (map_assign ℓ nm.zpx a h₃.1 la)
      rw [assign_of_not_mem _ nm.zLy e (dPLy n (List.mem_append_left _ (List.mem_append_left _ hn))),
        assign_of_not_mem _ nm.zLx c (dPLx n (List.mem_append_left _ hn)),
        assign_of_not_mem _ nm.zpy b (dPY n hn)]
    have mapI : zI.map (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) = zI.map ℓ :=
      List.map_congr_left fun n hn => outside n (hIx n hn).1 (hIx n hn).2.1 (hIx n hn).2.2.1 (hIx n hn).2.2.2
    have mapJ : zJ.map (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) = zJ.map ℓ :=
      List.map_congr_left fun n hn => outside n (hJx n hn).1 (hJx n hn).2.1 (hJx n hn).2.2.1 (hJx n hn).2.2.2
    have hlL : nm.zLx.length = (lLegs (J ++ I)).length := nm.len_Lx
    rw [xgTree_val WI zI nm.zpx (J ++ I) _ goodJI hmateL hlenI (by rw [nm.len_px, hlenI]) i.val i.isLt κ,
      ygTree_val κ _ (J ++ I) j.val (zJ ++ nm.zpy) nm.zLy j.isLt goodJI hndR hmateR
        (by rw [List.length_append, nm.len_py, intervalLegs_append, List.length_append]) nm.len_Ly]
    rw [← List.map_map, map_renameTo (lLegs (J ++ I)) nm.zLx hndL hlL.symm]
    simp only [List.map_append, mapA, mapB, mapC, mapE, mapI, mapJ, joinVal]
    ring
  -- collapse the two indicators
  have rhs : (sumOver Kt.dim WI fun a => sumOver Kt.dim WI fun b => sumOver Kt.dim lW fun c => sumOver Kt.dim lW fun e =>
      (xgTree WI zI nm.zpx (J ++ I) (renameTo (lLegs (J ++ I)) nm.zLx)).val (Kt.strand false) i.val κ
          (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) *
        (ygTree Kt (J ++ I) (zJ ++ nm.zpy) nm.zLy).val (Kt.strand true) j.val κ
          (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) *
        joinVal nm.zpx nm.zpy (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) *
        joinVal nm.zLx nm.zLy (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e)) =
      sumOver Kt.dim WI fun a => sumOver Kt.dim lW fun c =>
        (∑ k : Fin Kt.q, wordBlock Kt.q (Kt.pass false) WI k.val i.val a (zI.map ℓ) *
          xGraft ((J ++ I).map (toFringe Kt)) k.val c) *
          yGraft Kt.q Kt.dim (Kt.pass true) ((J ++ I).map (toFringe Kt)) j.val (zJ.map ℓ ++ a) c := by
    refine sumOver_congr Kt.dim WI fun a ha => ?_
    have step : ∀ b, Valid Kt.dim WI b →
        (sumOver Kt.dim lW fun c => sumOver Kt.dim lW fun e =>
          (xgTree WI zI nm.zpx (J ++ I) (renameTo (lLegs (J ++ I)) nm.zLx)).val (Kt.strand false) i.val κ
              (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) *
            (ygTree Kt (J ++ I) (zJ ++ nm.zpy) nm.zLy).val (Kt.strand true) j.val κ
              (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) *
            joinVal nm.zpx nm.zpy (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e) *
            joinVal nm.zLx nm.zLy (assign (assign (assign (assign ℓ nm.zpx a) nm.zpy b) nm.zLx c) nm.zLy e)) =
        (if a = b then 1 else 0) * sumOver Kt.dim lW fun c =>
          (∑ k : Fin Kt.q, wordBlock Kt.q (Kt.pass false) WI k.val i.val a (zI.map ℓ) *
            xGraft ((J ++ I).map (toFringe Kt)) k.val c) *
            yGraft Kt.q Kt.dim (Kt.pass true) ((J ++ I).map (toFringe Kt)) j.val (zJ.map ℓ ++ b) c := by
      intro b hb
      rw [← sumOver_mul_left]
      refine sumOver_congr Kt.dim lW fun c hc => ?_
      rw [sumOver_congr Kt.dim lW fun e he => hint a ha b hb c hc e he, MagicBlocks.sumOver_delta Kt.dim lW c hc]
    rw [sumOver_congr Kt.dim WI step, MagicBlocks.sumOver_delta Kt.dim WI a ha]
  rw [rhs, ← sumOver_fin_sum]
  refine sumOver_congr Kt.dim WI fun a _ => ?_
  simp only [← sumOver_mul_left]
  rw [← sumOver_fin_sum]
  refine sumOver_congr Kt.dim lW fun c _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

end SymPlGH.Decision.Even.Open
