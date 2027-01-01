module

public import SymPlGH.Decision.Even.Open.Kit
public import SymPlGH.Decision.Even.Open.Cycles
public import SymPlGH.Even.Direct.PassageAlgebra

/-!
# The local identity of M2 on named trees

Lemma 14.8 (the contraction): the single corner of the unmarked degree-two vertex, including all its grafts,
is a fringe when read from its host, and the corner law on `P_i F P_j` leaves one copy of `F` next to the
retained `P_j` and a passage from `i` to `j` on its whole input.

In named form (the trees read their legs through an assignment `ℓ` of names):

* `fringeMat_eq_fringeProd`: a host interval of fringe trees without leaves is the host product of their fringe
  leaves (`toFringe`), read on the indices of their legs;
* `sumOver_sumOver_delta`: a sum against the indicator of two independent assignments of one word reads them equal;
* `LeavesPass`, `CornerLaw`, `cornerLaw_fringeProd`, `sum_trace_M2`: the corners of one shore `s` (`P` for the
  shore `L`, `Q` for the shore `R`, Lemma 14.6 and its exchanged case) and the corner law between two of them;
* `trace_M2_named`: the corner `C_i` of the shore `s` before a host interval `F`, summed against the root tree of its
  vertex, leaves `F` with renamed legs next to the retained corner `C_j` and, on the root side, the strip of the
  strand of `s` through the word of `F` from the colour `j` to the old root, joined to the renamed legs by an indicator
  (the cup of the region where the two meet).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Matrix
open scoped BigOperators

variable (Kt : OpenKit)

/-- **The fringe leaf of a fringe tree**: its shore, its contour word and its tensor on assignments of the word. -/
def toFringe (f : Bool × CTree) : Fringe :=
  ⟨f.1, f.2.word (Kt.strand f.1), fun x z => f.2.toStrand.val (Kt.strand f.1) x 0 z⟩

/-- The legs of a host interval, in order. -/
def intervalLegs (fs : List (Bool × CTree)) : List ℕ := fs.flatMap fun f => f.2.legs

/-- A host interval of well-formed fringe trees without leaves. -/
def GoodFringes (letters : List ℕ) (fs : List (Bool × CTree)) : Prop :=
  ∀ f ∈ fs, f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters

variable {Kt}

/-- For good fringes, there is one interval leg per letter of the fringe words. -/
theorem intervalLegs_length {letters : List ℕ} :
    ∀ fs : List (Bool × CTree), GoodFringes Kt letters fs →
      (intervalLegs fs).length = (fs.flatMap fun f => f.2.word (Kt.strand f.1)).length
  | [], _ => rfl
  | f :: fs, hf => by
      have h1 := CTree.legs_length letters f.2 (hf f List.mem_cons_self).2
      have h2 := intervalLegs_length fs fun g hg => hf g (List.mem_cons_of_mem f hg)
      simp only [intervalLegs, List.flatMap_cons, List.length_append] at h2 ⊢
      rw [h1, h2]

/-- The fringe word of the fringes of a list of trees is the concatenation of their words. -/
theorem fringeWord_map_toFringe (fs : List (Bool × CTree)) :
    fringeWord (fs.map (toFringe Kt)) = fs.flatMap fun f => f.2.word (Kt.strand f.1) := by
  simp [fringeWord, toFringe, List.flatMap_map]

/-- **A host interval of fringe trees is the host product of their fringe leaves** on the indices of their legs. -/
theorem fringeMat_eq_fringeProd {letters : List ℕ} (κ ℓ : ℕ → ℕ) :
    ∀ fs : List (Bool × CTree), GoodFringes Kt letters fs →
      fringeMat Kt fs κ ℓ = fringeProd Kt.H (fs.map (toFringe Kt)) ((intervalLegs fs).map ℓ)
  | [], _ => rfl
  | f :: fs, hf => by
      have h₀ := hf f List.mem_cons_self
      have hrest : GoodFringes Kt letters fs := fun g hg => hf g (List.mem_cons_of_mem f hg)
      have hlen : f.2.legs.length = (f.2.word (Kt.strand f.1)).length := CTree.legs_length letters f.2 h₀.2
      simp only [fringeMat, List.map_cons, List.prod_cons, fringeProd, intervalLegs, List.flatMap_cons,
        List.map_append]
      have e₁ : (f.2.legs.map ℓ ++ (fs.flatMap fun f => f.2.legs).map ℓ).take (toFringe Kt f).w.length =
          f.2.legs.map ℓ := by
        simp only [toFringe]; rw [← hlen]; exact List.take_left' (by simp)
      have e₂ : (f.2.legs.map ℓ ++ (fs.flatMap fun f => f.2.legs).map ℓ).drop (toFringe Kt f).w.length =
          (fs.flatMap fun f => f.2.legs).map ℓ := by
        simp only [toFringe]; rw [← hlen]; exact List.drop_left' (by simp)
      rw [e₁, e₂]
      have rest := fringeMat_eq_fringeProd κ ℓ fs hrest
      simp only [fringeMat, intervalLegs] at rest
      rw [rest]
      congr 2
      funext x
      simp only [toFringe]
      exact CTree.val_toStrand letters 0 f.2 h₀.2 κ (by simp [h₀.1]) x ℓ

/-- The sum over the assignments of a word depends only on the dimensions of its letters. -/
theorem sumOver_eq_of_fst (dim : ℕ → ℕ) {M : Type} [AddCommMonoid M] :
    ∀ (w w' : Word), w.map Prod.fst = w'.map Prod.fst → ∀ f : List ℕ → M, sumOver dim w f = sumOver dim w' f
  | [], [], _, f => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: w, b :: w', h, f => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [sumOver]
      rw [Fin.sum_univ_eq_sum_range (fun i => sumOver dim w (fun l => f (i :: l))) (dim a.1),
        Fin.sum_univ_eq_sum_range (fun i => sumOver dim w' (fun l => f (i :: l))) (dim b.1), h1]
      exact Finset.sum_congr rfl fun i _ => sumOver_eq_of_fst (M := M) dim w w' h2 _

/-! ### The tensors read only their own legs -/

mutual
/-- The value of a tree depends only on the colours of its legs. -/
theorem CTree.val_congr_legs {K : StrandKit} : ∀ (t : CTree) (p : ℕ) (κ : ℕ → ℕ) {ℓ₁ ℓ₂ : ℕ → ℕ},
    (∀ n ∈ t.legs, ℓ₁ n = ℓ₂ n) → t.val K p κ ℓ₁ = t.val K p κ ℓ₂
  | .copy cs, p, κ, ℓ₁, ℓ₂, h => by
      simp only [CTree.val]; exact CForest.val_congr_legs cs p κ (by simpa only [CTree.legs] using h)
  | .strip W a b c, p, κ, ℓ₁, ℓ₂, h => by
      simp only [CTree.legs, List.mem_append] at h
      simp only [CTree.val]
      have ha : a.map ℓ₁ = a.map ℓ₂ := List.map_congr_left fun n hn => h n (.inl hn)
      have hb : b.map ℓ₁ = b.map ℓ₂ := List.map_congr_left fun n hn => h n (.inr (.inr hn))
      rw [ha, hb]
      exact Finset.sum_congr rfl fun i _ => by
        rw [CTree.val_congr_legs c i.val κ fun n hn => h n (.inr (.inl hn))]
  | .decoder d a, p, κ, ℓ₁, ℓ₂, h => by
      simp only [CTree.val]
      rw [List.map_congr_left fun n hn => h n (by simpa only [CTree.legs] using hn)]
  | .leaf k, p, κ, ℓ₁, ℓ₂, _ => rfl

/-- The value of a forest depends only on the colours of its legs. -/
theorem CForest.val_congr_legs {K : StrandKit} : ∀ (cs : CForest) (p : ℕ) (κ : ℕ → ℕ) {ℓ₁ ℓ₂ : ℕ → ℕ},
    (∀ n ∈ cs.legs, ℓ₁ n = ℓ₂ n) → cs.val K p κ ℓ₁ = cs.val K p κ ℓ₂
  | .nil, p, κ, ℓ₁, ℓ₂, _ => rfl
  | .cons t rest, p, κ, ℓ₁, ℓ₂, h => by
      simp only [CForest.legs, List.mem_append] at h
      simp only [CForest.val]
      rw [CTree.val_congr_legs t p κ fun n hn => h n (.inl hn), CForest.val_congr_legs rest p κ fun n hn => h n (.inr hn)]
end

/-- A host interval reads only the legs of its trees. -/
theorem fringeMat_congr_legs (fs : List (Bool × CTree)) (κ : ℕ → ℕ) {ℓ₁ ℓ₂ : ℕ → ℕ}
    (h : ∀ n ∈ intervalLegs fs, ℓ₁ n = ℓ₂ n) : fringeMat Kt fs κ ℓ₁ = fringeMat Kt fs κ ℓ₂ := by
  simp only [fringeMat]
  congr 1
  refine List.map_congr_left fun f hf => ?_
  congr 1
  funext x
  exact CTree.val_congr_legs f.2 x κ fun n hn =>
    h n (List.mem_flatMap.mpr ⟨f, hf, hn⟩)

/-- A renamed host interval reads the indices through the renaming. -/
theorem fringeMat_mapLegs (fs : List (Bool × CTree)) (ρ : ℕ → ℕ) (κ ℓ : ℕ → ℕ) :
    fringeMat Kt (fs.map fun f => (f.1, f.2.mapLegs ρ)) κ ℓ = fringeMat Kt fs κ (ℓ ∘ ρ) := by
  simp only [fringeMat, List.map_map]
  congr 1
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp_apply, CTree.val_mapLegs]

mutual
/-- Renaming legs renames the legs of a tree. -/
theorem CTree.legs_mapLegs (ρ : ℕ → ℕ) : ∀ t : CTree, (t.mapLegs ρ).legs = t.legs.map ρ
  | .copy cs => by simp only [CTree.mapLegs, CTree.legs, CForest.legs_mapLegs ρ cs]
  | .strip W a b c => by
      simp only [CTree.mapLegs, CTree.legs, CTree.legs_mapLegs ρ c, List.map_append]
  | .decoder d a => by simp only [CTree.mapLegs, CTree.legs]
  | .leaf k => by simp only [CTree.mapLegs, CTree.legs, List.map_nil]

/-- Renaming legs renames the legs of a forest. -/
theorem CForest.legs_mapLegs (ρ : ℕ → ℕ) : ∀ cs : CForest, (cs.mapLegs ρ).legs = cs.legs.map ρ
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.mapLegs, CForest.legs, CTree.legs_mapLegs ρ t, CForest.legs_mapLegs ρ rest, List.map_append]
end

/-- Renaming legs renames the interval legs. -/
theorem intervalLegs_mapLegs (fs : List (Bool × CTree)) (ρ : ℕ → ℕ) :
    intervalLegs (fs.map fun f => (f.1, f.2.mapLegs ρ)) = (intervalLegs fs).map ρ := by
  simp only [intervalLegs, List.flatMap_map, List.map_flatMap, CTree.legs_mapLegs]

/-! ### Renaming a list of names -/

/-- **The renaming of the names `y` to the names `y'`**, position by position (other names fixed). -/
def renameTo (y y' : List ℕ) (n : ℕ) : ℕ := ((y.zip y').lookup n).getD n

/-- Renaming a name other than the head of the list skips the head. -/
theorem renameTo_cons_ne {a b n : ℕ} (y y' : List ℕ) (h : n ≠ a) :
    renameTo (a :: y) (b :: y') n = renameTo y y' n := by
  have hna : (n == a) = false := beq_false_of_ne h
  simp only [renameTo, List.zip_cons_cons, List.lookup, hna]

/-- For a list without duplicates and a list of the same length, `renameTo` maps the first onto the
    second. -/
theorem map_renameTo : ∀ (y y' : List ℕ), y.Nodup → y.length = y'.length → y.map (renameTo y y') = y'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: y, b :: y', hn, hl => by
      have hn' := List.nodup_cons.mp hn
      have h1 : renameTo (a :: y) (b :: y') a = b := by
        simp only [renameTo, List.zip_cons_cons, List.lookup, beq_self_eq_true, Option.getD_some]
      have h2 : ∀ n ∈ y, renameTo (a :: y) (b :: y') n = renameTo y y' n := fun n hn =>
        renameTo_cons_ne y y' fun e => hn'.1 (e ▸ hn)
      simp only [List.map_cons, h1]
      rw [List.map_congr_left h2, map_renameTo y y' hn'.2 (by simpa using hl)]

/-! ### M2 at a corner `P` -/

/-- The indicator joining two lists of names (the cup of the region where they meet): their indices agree. -/
def joinVal (u v : List ℕ) (ℓ : ℕ → ℕ) : ℂ := if u.map ℓ = v.map ℓ then 1 else 0

/-- **The names of an M2 move**: the old legs `y` of the interval, the new legs `yf` of the renamed interval and the
new legs `ys` of the strip, with the hypotheses that make them fresh. -/
structure M2Names (Kt : OpenKit) (ltr : ℕ → Letter) (Fz : List (Bool × CTree)) (Tx : CTree) where
  yf : List ℕ
  ys : List ℕ
  len_f : yf.length = (intervalLegs Fz).length
  len_s : ys.length = (intervalLegs Fz).length
  nodup : (intervalLegs Fz ++ yf ++ ys).Nodup
  fresh_x : ∀ n ∈ Tx.legs, n ∉ yf ∧ n ∉ ys
  dims_f : yf.map (fun n => (ltr n).1) = (Fz.flatMap fun f => f.2.word (Kt.strand f.1)).map Prod.fst
  dims_s : ys.map (fun n => (ltr n).1) = (Fz.flatMap fun f => f.2.word (Kt.strand f.1)).map Prod.fst

variable {ltr : ℕ → Letter} {Fz : List (Bool × CTree)} {Tx : CTree}

namespace M2Names

variable (nm : M2Names Kt ltr Fz Tx)
include nm

/-- The interval legs of the fringes have no duplicates. -/
theorem nodup_y : (intervalLegs Fz).Nodup := by
  have := nm.nodup; rw [List.append_assoc] at this; exact (List.nodup_append.mp this).1

/-- The first fresh names have no duplicates. -/
theorem nodup_f : nm.yf.Nodup := by
  have := nm.nodup; exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1

/-- The second fresh names have no duplicates. -/
theorem nodup_s : nm.ys.Nodup := (List.nodup_append.mp nm.nodup).2.1

/-- The interval legs and the first fresh names are disjoint. -/
theorem disj_y_f : ∀ n ∈ intervalLegs Fz, n ∉ nm.yf := by
  intro n hn hf
  have := (List.nodup_append.mp (List.nodup_append.mp nm.nodup).1).2.2
  exact this n hn n hf rfl

/-- The interval legs and the second fresh names are disjoint. -/
theorem disj_y_s : ∀ n ∈ intervalLegs Fz, n ∉ nm.ys := by
  intro n hn hs
  exact (List.nodup_append.mp nm.nodup).2.2 n (List.mem_append_left _ hn) n hs rfl

/-- The two lists of fresh names are disjoint. -/
theorem disj_f_s : ∀ n ∈ nm.yf, n ∉ nm.ys := by
  intro n hn hs
  exact (List.nodup_append.mp nm.nodup).2.2 n (List.mem_append_right _ hn) n hs rfl

end M2Names

/-! ### The corners of one shore -/

section Shore

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}

/-- **The leaves of a host interval pass the corners of the shore `s`** (Lemma 14.6 and its exchanged case):
the corners `P` for the shore `L`, the corners `Q` for the shore `R`. -/
def LeavesPass (s : Bool) (dim : ℕ → ℕ) (h : Blocks ℂ) (Fs : List Fringe) : Prop :=
  if s then LeavesPassQ (H := H) dim h Fs else LeavesPassP (H := H) dim h Fs

variable (n H) in
/-- **The corner law of the shore `s`**: `CornerLawP` for the shore `L`, `CornerLawQ` for the shore `R`. -/
def CornerLaw (s : Bool) (dim : ℕ → ℕ) (h : Blocks ℂ) (w : Word) (F : List ℕ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  if s then CornerLawQ n H dim h w F else CornerLawP n dim h w F

/-- **A host interval of fringe leaves passes the corners of the shore `s`.** -/
theorem cornerLaw_fringeProd (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0) (s : Bool) {dim : ℕ → ℕ} {h : Blocks ℂ}
    (Fs : List Fringe) (hp : LeavesPass (H := H) s dim h Fs) :
    CornerLaw n H s dim h (fringeWord Fs) (fringeProd H Fs) := by
  cases s
  · simp only [LeavesPass, CornerLaw, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    exact cornerLawP_fringeProd hH hn Fs hp
  · simp only [LeavesPass, CornerLaw, ↓reduceIte] at hp ⊢
    exact cornerLawQ_fringeProd hH hn Fs hp

/-- **M2 between two corners of the shore `s`, summed against the root value `α` of the first corner**
(Lemma 14.8, by Lemma 14.6): the root value becomes a strip through the word of the interval, read at the colour `j`
of the retained corner. -/
theorem sum_trace_M2 (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0) (s : Bool) {dim : ℕ → ℕ} {h : Blocks ℂ} {w : Word}
    {F : List ℕ → Matrix (Fin n) (Fin n) ℂ} (hF : CornerLaw n H s dim h w F) (A B : Matrix (Fin n) (Fin n) ℂ)
    (α : ℕ → ℂ) (j : Fin n) (y : List ℕ) (hy : Valid dim w y) :
    ∑ i : Fin n, α i.val * Matrix.trace (A * corner H s i * F y * corner H s j * B) =
      sumOver dim w (fun y' => (∑ i : Fin n, α i.val * wordBlock n h w j.val i.val y' y) *
        Matrix.trace (A * F y' * corner H s j * B)) := by
  cases s
  · simp only [CornerLaw, Bool.false_eq_true, ↓reduceIte] at hF
    simp only [corner, Bool.false_eq_true, ↓reduceIte]
    exact sum_trace_M2_P hH hn hF A B α j y hy
  · simp only [CornerLaw, ↓reduceIte] at hF
    simp only [corner, ↓reduceIte, trace_M2_Q hH hn hF A B _ j y hy, ← sumOver_mul_left]
    rw [← sumOver_fin_sum]
    refine sumOver_congr dim w fun y' _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

end Shore

/-- **M2 at a corner of the shore `s`, named** (Lemma 14.8: Lemma 14.6 on `P_i F P_j`, and on `Q_i F Q_j` in the
exchanged case): the root tree `Tx` summed against the corner `C_i` of the shore `s` before the host interval `F`
equals, over the indices of the new legs, the strip of the strand of `s` through the word of `F` from the colour `j`
of the retained corner to `Tx` (its first side on the strip legs `ys`, its second side on the old legs of `F`), the
renamed interval `F` (legs `yf`) next to `C_j`, and the indicator joining `yf` to `ys`. -/
theorem trace_M2_named (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ} (s : Bool)
    (hgood : GoodFringes Kt letters Fz)
    (hpass : LeavesPass (H := Kt.H) s Kt.dim (Kt.pass s) (Fz.map (toFringe Kt)))
    (nm : M2Names Kt ltr Fz Tx) (A B : Matrix (Fin Kt.q) (Fin Kt.q) ℂ) (j : Fin Kt.q) (κ ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (Fz.flatMap fun f => f.2.word (Kt.strand f.1)) ((intervalLegs Fz).map ℓ)) :
    ∑ i : Fin Kt.q, Tx.val (Kt.strand s) i.val κ ℓ *
        Matrix.trace (A * corner Kt.H s i * fringeMat Kt Fz κ ℓ * corner Kt.H s j * B) =
      sumVars (fun n => Kt.dim (ltr n).1) (nm.yf ++ nm.ys) (fun ℓ' =>
        (CTree.strip (Fz.flatMap fun f => f.2.word (Kt.strand f.1)) nm.ys.reverse (intervalLegs Fz) Tx).val
            (Kt.strand s) j.val κ ℓ' *
          joinVal nm.yf nm.ys ℓ' *
          Matrix.trace (A * fringeMat Kt (Fz.map fun f => (f.1, f.2.mapLegs (renameTo (intervalLegs Fz) nm.yf)))
            κ ℓ' * corner Kt.H s j * B)) ℓ := by
  set Y := Fz.flatMap fun f => f.2.word (Kt.strand f.1) with hYdef
  set y := intervalLegs Fz with hydef
  have hFY : fringeWord (Fz.map (toFringe Kt)) = Y := fringeWord_map_toFringe Fz
  have hF : CornerLaw Kt.q Kt.H s Kt.dim (Kt.pass s) Y (fringeProd Kt.H (Fz.map (toFringe Kt))) := by
    rw [← hFY]; exact cornerLaw_fringeProd hH hn s _ hpass
  -- the left side through the host product of the fringe leaves
  have lhs : ∀ i : Fin Kt.q, Matrix.trace (A * corner Kt.H s i * fringeMat Kt Fz κ ℓ * corner Kt.H s j * B) =
      Matrix.trace (A * corner Kt.H s i * fringeProd Kt.H (Fz.map (toFringe Kt)) (y.map ℓ) * corner Kt.H s j * B) := by
    intro i; rw [fringeMat_eq_fringeProd κ ℓ Fz hgood]
  simp only [lhs]
  rw [sum_trace_M2 hH hn s hF A B (fun n => Tx.val (Kt.strand s) n κ ℓ) j (y.map ℓ) hv]
  -- the right side as two sums over assignments of `Y`
  rw [sumVars_append, sumVars_eq_sumOver Kt.dim ltr nm.yf,
    sumOver_eq_of_fst Kt.dim (nm.yf.map ltr) Y (by rw [List.map_map]; exact nm.dims_f)]
  refine sumOver_congr Kt.dim Y fun u hu => ?_
  have hYlen : Y.length = y.length := (intervalLegs_length Fz hgood).symm
  have hlu : u.length = nm.yf.length := by rw [← hu.length_eq, hYlen, nm.len_f]
  rw [sumVars_eq_sumOver Kt.dim ltr nm.ys,
    sumOver_eq_of_fst Kt.dim (nm.ys.map ltr) Y (by rw [List.map_map]; exact nm.dims_s)]
  -- evaluate the integrand at the two assignments
  have key : ∀ v, Valid Kt.dim Y v →
      (CTree.strip Y nm.ys.reverse y Tx).val (Kt.strand s) j.val κ (assign (assign ℓ nm.yf u) nm.ys v) *
          joinVal nm.yf nm.ys (assign (assign ℓ nm.yf u) nm.ys v) *
          Matrix.trace (A * fringeMat Kt (Fz.map fun f => (f.1, f.2.mapLegs (renameTo y nm.yf))) κ
            (assign (assign ℓ nm.yf u) nm.ys v) * corner Kt.H s j * B) =
        (if u = v then 1 else 0) *
          ((∑ i : Fin Kt.q, Tx.val (Kt.strand s) i.val κ ℓ * wordBlock Kt.q (Kt.pass s) Y j.val i.val v (y.map ℓ)) *
            Matrix.trace (A * fringeProd Kt.H (Fz.map (toFringe Kt)) u * corner Kt.H s j * B)) := by
    intro v hvv
    have hlv : v.length = nm.ys.length := by rw [← hvv.length_eq, hYlen, nm.len_s]
    have hout : ∀ n, n ∉ nm.ys → n ∉ nm.yf → assign (assign ℓ nm.yf u) nm.ys v n = ℓ n := fun n h1 h2 => by
      rw [assign_of_not_mem _ nm.ys v h1, assign_of_not_mem ℓ nm.yf u h2]
    have hs : nm.ys.map (assign (assign ℓ nm.yf u) nm.ys v) = v := map_assign _ nm.ys v nm.nodup_s hlv
    have hf : nm.yf.map (assign (assign ℓ nm.yf u) nm.ys v) = u :=
      (List.map_congr_left fun n hn => assign_of_not_mem _ nm.ys v (nm.disj_f_s n hn)).trans
        (map_assign ℓ nm.yf u nm.nodup_f hlu)
    have hy : y.map (assign (assign ℓ nm.yf u) nm.ys v) = y.map ℓ := List.map_congr_left fun n hn =>
      hout n (nm.disj_y_s n hn) (nm.disj_y_f n hn)
    have hx : ∀ p, Tx.val (Kt.strand s) p κ (assign (assign ℓ nm.yf u) nm.ys v) = Tx.val (Kt.strand s) p κ ℓ :=
      fun p => CTree.val_congr_legs Tx p κ fun n hn => hout n (nm.fresh_x n hn).2 (nm.fresh_x n hn).1
    -- the strip
    have hstrip : (CTree.strip Y nm.ys.reverse y Tx).val (Kt.strand s) j.val κ (assign (assign ℓ nm.yf u) nm.ys v) =
        ∑ i : Fin Kt.q, Tx.val (Kt.strand s) i.val κ ℓ * wordBlock Kt.q (Kt.pass s) Y j.val i.val v (y.map ℓ) := by
      simp only [CTree.val, List.map_reverse, List.reverse_reverse, hs, hy, hx]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    -- the renamed interval
    have hren : fringeMat Kt (Fz.map fun f => (f.1, f.2.mapLegs (renameTo y nm.yf))) κ
        (assign (assign ℓ nm.yf u) nm.ys v) = fringeProd Kt.H (Fz.map (toFringe Kt)) u := by
      rw [fringeMat_mapLegs, fringeMat_eq_fringeProd κ _ Fz hgood, ← List.map_map, map_renameTo y nm.yf nm.nodup_y
        (by rw [nm.len_f]), hf]
    have hjoin : joinVal nm.yf nm.ys (assign (assign ℓ nm.yf u) nm.ys v) = if u = v then 1 else 0 := by
      simp only [joinVal, hs, hf]
    rw [hstrip, hren, hjoin]
    ring
  rw [sumOver_congr Kt.dim Y key, MagicBlocks.sumOver_delta Kt.dim Y u hu]

end SymPlGH.Decision.Even.Open
