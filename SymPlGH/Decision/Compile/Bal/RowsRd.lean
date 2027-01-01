module

public import SymPlGH.Decision.Compile.Bal.RowsUnit

/-!
# Token readings of the structure maps of a model

See Section 43 and Lemma 43.2. In a model of a shape the readings of identities, associators,
unitors, whiskerings, composites and adjoints are expressions in the matrices of the shape: the flat
projections `fP_l` are sums of Kronecker products of the actions of the basis of the reference
(`tFP`), the unitors are the flat actions `Σ_i e_i^† ⊗ L(b_i)` cut down by the projections (`tLu`,
`tRu`). A token list *reads* a map (`RdEv`) when it evaluates to the reading of the map with the sizes of
its source and target; reading is compatible with composition, whiskering, adjoints and the structure
maps (`rd_comp`, `rd_wl`, `rd_wr`, `rd_adj`, `rd_assoc`, `rd_lu`, `rd_ru`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsRd

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram RowsTok RowsEnc

/-! ### Readings -/

section Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

local notation "ev" => Ev (s.mat A) s.rows s.cols
local notation "dm" => M.r.dim

/-- The size of an inner code list in the shape is its size in the model. -/
theorem csz_eq (l : List ℕ) (hl : s.Inner l) : s.csz l = szL dm l := (M.szL_inner hl).symm

/-- Code lists of the shape whose letters have actions of their sizes. -/
def ActOK (l : List ℕ) : Prop := ∀ c ∈ l, ActSz s c ∧ c ≤ s.ncode

/-- If the actions pass the action check on two code lists, they pass it on their concatenation. -/
theorem ActOK.append {l l' : List ℕ} (h : ActOK (s := s) l) (h' : ActOK (s := s) l') : ActOK (s := s) (l ++ l') :=
  fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)

/-- A code list on which the actions pass the action check is inner. -/
theorem ActOK.inner {l : List ℕ} (h : ActOK (s := s) l) : s.Inner l := fun c hc => (h c hc).2

/-- If the actions pass the action check on `c :: l`, they pass it on `l`. -/
theorem ActOK.tail {c : ℕ} {l : List ℕ} (h : ActOK (s := s) (c :: l)) : ActOK (s := s) l :=
  fun e he => h e (List.mem_cons_of_mem _ he)

/-- The flat projection of a list with two leading codes is the balancing of the first two composed
    with the projection of the rest. -/
theorem fProgram_cons_codes (c d : ℕ) (l : List ℕ) (hd : d ≤ s.ncode) :
    M.r.fP (c :: d :: l) =
      fmul (dm c * (dm d * szL dm l)) (dm c * (dm d * szL dm l)) (dm c * (dm d * szL dm l))
        (fkron (dm c * dm d) (dm c * dm d) (szL dm l) (szL dm l)
          (∑ i ∈ Finset.range s.kdim, fkron (dm c) (dm c) (dm d) (dm d) (M.r.ract [c] i) (M.r.lact [d] i))
          (fid (szL dm l)))
        (fkron (dm c) (dm c) (dm d * szL dm l) (dm d * szL dm l) (fid (dm c)) (M.r.fP (d :: l))) := by
  rw [M.fProgram_cons _ _ (List.cons_ne_nil _ _), fkron_sum_left, fmul_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← fkron_assoc, fmul_fkron, szL_cons]
  congr 2
  rcases l with _ | ⟨z, l⟩
  · have hb : Boxed (dm d) (dm d) (M.r.lact [d] i) := by
      rw [M.lact_one _ hd _ (Finset.mem_range.1 hi), M.dim_eq _ hd]; exact boxed_fbox _ _ _
    simp only [szL_nil]
    rw [fkron_one_right hb]
  · rw [M.lact_cons _ _ (List.cons_ne_nil _ _)]

/-- **The projection tokens evaluate to the flat projection.** -/
theorem tFP_ev (hk : 0 < s.kdim) : ∀ l : List ℕ, l ≠ [] → ActOK (s := s) l →
    ev (tFP s l) (szL dm l, szL dm l, M.r.fP l)
  | [], h, _ => absurd rfl h
  | [c], _, hl => by
    refine ev_congr (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) (s.cdim c) 0) ?_
    simp [M.fProgram_single, M.dim_eq c (hl c List.mem_cons_self).2]
  | c :: d :: l, _, hl => by
    have hc := (hl c List.mem_cons_self).1
    have hcn := (hl c List.mem_cons_self).2
    have hd := (hl d (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hdn := (hl d (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have il : s.Inner l := hl.tail.tail.inner
    have ih := tFP_ev hk (d :: l) (List.cons_ne_nil _ _) hl.tail
    have E1 := ev_kron (projTok_evc M hk hc hd hcn hdn) (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols)
      (s.csz l) 0) 0 0
    have E2 := ev_kron (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) (s.cdim c) 0) ih 0 0
    have hcd : s.cdim c = dm c := (M.dim_eq c hcn).symm
    have e11 : dm c * dm d * s.csz l = dm c * szL dm (d :: l) := by simp [Nat.mul_assoc, csz_eq M l il]
    have e22 : s.cdim c * szL dm (d :: l) = dm c * szL dm (d :: l) := by rw [hcd]
    have FP := ev_mul (ev_sizes E1 e11 e11) (ev_sizes E2 e22 e22) 0 0
    have etok : tFP s (c :: d :: l) = (projTok s.view c d ++ [(1, s.csz l, 0)] ++ [(3, 0, 0)]) ++
        ([(1, s.cdim c, 0)] ++ tFP s (d :: l) ++ [(3, 0, 0)]) ++ [(2, 0, 0)] := rfl
    rw [etok]
    refine ev_congr FP ?_
    rw [fProgram_cons_codes M c d l hdn, csz_eq M l il, hcd]
    simp [szL_cons]

/-- **A token list reads a map**: it evaluates to the reading with the sizes of the target and source. -/
def RdEv {X Y : M.C} (T : List MTok) (f : X ⟶ Y) : Prop :=
  ev T (M.r.osz Y, M.r.osz X, M.r.read f)


variable {M}

/-- The composite token expression reads the composite of the maps read by the two expressions. -/
theorem rd_comp {X Y Z : M.C} {f : X ⟶ Y} {g : Y ⟶ Z} {Tf Tg : List MTok} (hf : RdEv M Tf f)
    (hg : RdEv M Tg g) : RdEv M (tComp Tf Tg) (f ≫ g) := by
  refine ev_congr (ev_mul hg hf 0 0) ?_
  rw [M.r.read_comp]; rfl

/-- The adjoint token expression reads the adjoint of the map read by the expression. -/
theorem rd_adj {X Y : M.C} {f : X ⟶ Y} {T : List MTok} (hf : RdEv M T f) : RdEv M (tAdj T) (M.d.adjoint f) := by
  refine ev_congr (ev_adj hf 0 0) ?_
  rw [M.r.read_adjoint]; rfl

/-- For a nonzero reference, the left whiskering token expression reads the left whiskering of a
    read map. -/
theorem rd_wl (hk : 0 < s.kdim) (X : M.C) {Y Z : M.C} {g : Y ⟶ Z} {T : List MTok} (hg : RdEv M T g)
    (hXn : M.r.ol X ≠ []) (hX : ActOK (s := s) (M.r.ol X)) (hZ : ActOK (s := s) (M.r.ol Z)) :
    RdEv M (tWl s (M.r.ol X) (M.r.ol Z) T) (X ◁ g) := by
  have E := ev_mul (tFP_ev M hk _ (by simp [hXn]) (hX.append hZ))
    (ev_sizes (ev_kron (tFP_ev M hk _ hXn hX) hg 0 0) (szL_append _ _).symm
      (by simp only [FlatCat.osz]; exact (szL_append _ _).symm)) 0 0
  refine ev_congr E ?_
  simp only [FlatCat.osz, M.r.ol_tensor]
  rw [M.r.read_whiskerLeft]
  rfl

/-- For a nonzero reference, the right whiskering token expression reads the right whiskering of a
    read map. -/
theorem rd_wr (hk : 0 < s.kdim) {X Y : M.C} {f : X ⟶ Y} (Z : M.C) {T : List MTok} (hf : RdEv M T f)
    (hYn : M.r.ol Y ≠ []) (hZn : M.r.ol Z ≠ []) (hY : ActOK (s := s) (M.r.ol Y))
    (hZ : ActOK (s := s) (M.r.ol Z)) :
    RdEv M (tWr s (M.r.ol Y) (M.r.ol Z) T) (f ▷ Z) := by
  have E := ev_mul (tFP_ev M hk _ (by simp [hYn]) (hY.append hZ))
    (ev_sizes (ev_kron hf (tFP_ev M hk _ hZn hZ) 0 0) (szL_append _ _).symm
      (by simp only [FlatCat.osz]; exact (szL_append _ _).symm)) 0 0
  refine ev_congr E ?_
  simp only [FlatCat.osz, M.r.ol_tensor]
  rw [M.r.read_whiskerRight]
  rfl

/-- For a nonzero reference, the associator token expression reads the associator. -/
theorem rd_assoc (hk : 0 < s.kdim) (X Y Z : M.C) (hXn : M.r.ol X ≠ []) (hX : ActOK (s := s) (M.r.ol X))
    (hY : ActOK (s := s) (M.r.ol Y)) (hZ : ActOK (s := s) (M.r.ol Z)) :
    RdEv M (tFP s (M.r.ol X ++ (M.r.ol Y ++ M.r.ol Z))) (α_ X Y Z).hom := by
  unfold RdEv
  rw [M.r.read_assoc]
  refine ev_sizes (tFP_ev M hk _ (by simp [hXn]) (hX.append (hY.append hZ))) ?_ ?_
  · simp [FlatCat.osz, M.r.ol_tensor]
  · simp [FlatCat.osz, M.r.ol_tensor, List.append_assoc]

/-- For a nonzero reference, the inverse associator token expression reads the inverse associator. -/
theorem rd_assocInv (hk : 0 < s.kdim) (X Y Z : M.C) (hXn : M.r.ol X ≠ []) (hX : ActOK (s := s) (M.r.ol X))
    (hY : ActOK (s := s) (M.r.ol Y)) (hZ : ActOK (s := s) (M.r.ol Z)) :
    RdEv M (tAdj (tFP s (M.r.ol X ++ (M.r.ol Y ++ M.r.ol Z)))) (α_ X Y Z).inv := by
  rw [← M.d.adjoint_associator]; exact rd_adj (rd_assoc hk X Y Z hXn hX hY hZ)

/-- The left action program of a nonempty list evaluates to the flat left action. -/
theorem tLact_ev {i : ℕ} (hi : i < s.kdim) : ∀ l : List ℕ, l ≠ [] → ActOK (s := s) l →
    ev (tLact s l i) (szL M.r.dim l, szL M.r.dim l, M.r.lact l i)
  | [], h, _ => absurd rfl h
  | [c], _, hl => by
    have hc := (hl c List.mem_cons_self).1
    have hcn := (hl c List.mem_cons_self).2
    refine ev_congr (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) _ 0) ?_
    rw [(hc i hi).1, (hc i hi).2.1, show s.actLIdx c i = vActL s.view c i from rfl, ← lact_eqc M hc hcn hi]
    simp [M.dim_eq c hcn]
  | c :: d :: l, _, hl => by
    have hc := (hl c List.mem_cons_self).1
    have hcn := (hl c List.mem_cons_self).2
    refine ev_congr (ev_kron (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) _ 0)
      (ev_id (s.csz (d :: l)) 0) 0 0) ?_
    rw [(hc i hi).1, (hc i hi).2.1, show s.actLIdx c i = vActL s.view c i from rfl, ← lact_eqc M hc hcn hi,
      M.lact_cons _ _ (List.cons_ne_nil _ _), csz_eq M (d :: l) hl.tail.inner]
    simp [M.dim_eq c hcn, szL_cons]

/-- The right action program of a nonempty list evaluates to the flat right action. -/
theorem tRact_ev {i : ℕ} (hi : i < s.kdim) : ∀ l : List ℕ, l ≠ [] → ActOK (s := s) l →
    ev (tRact s l i) (szL M.r.dim l, szL M.r.dim l, M.r.ract l i)
  | [], h, _ => absurd rfl h
  | [c], _, hl => by
    have hc := (hl c List.mem_cons_self).1
    have hcn := (hl c List.mem_cons_self).2
    refine ev_congr (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) _ 0) ?_
    rw [(hc i hi).2.2.1, (hc i hi).2.2.2, show s.actRIdx c i = vActR s.view c i from rfl, ← ract_eqc M hc hcn hi]
    simp [M.dim_eq c hcn]
  | c :: d :: l, _, hl => by
    have hcn := (hl c List.mem_cons_self).2
    have ih := tRact_ev hi (d :: l) (List.cons_ne_nil _ _) hl.tail
    refine ev_congr (ev_kron (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) (s.cdim c) 0) ih 0 0) ?_
    rw [M.ract_cons _ _ (List.cons_ne_nil _ _), ← M.dim_eq c hcn]
    simp [szL_cons]

/-- **The left unitor tokens read the left unitor.** -/
theorem rd_lu (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas) (h0 : ActSz s 0)
    (X : M.C) (hXn : M.r.ol X ≠ []) (hX : ActOK (s := s) (M.r.ol X)) :
    RdEv M (tLu s bas (M.r.ol X)) (λ_ X).hom := by
  have hd0 := dim_zero M
  set l := M.r.ol X
  have hterm : ∀ i ∈ List.range s.kdim, ev ([(0, bas.getD i 0, 0), (4, 0, 0)] ++
      (tLact s l i ++ tFP s l ++ [(2, 0, 0)]) ++ [(3, 0, 0)]) (szL M.r.dim l, s.kdim * szL M.r.dim l,
        fkron 1 s.kdim (szL M.r.dim l) (szL M.r.dim l) (fadj s.kdim 1 (SymPlGH.Decision.Even.unitCol s.kdim i))
          (fmul (szL M.r.dim l) (szL M.r.dim l) (szL M.r.dim l) (M.r.lact l i) (M.r.fP l))) := by
    intro i hi
    have hi' := List.mem_range.1 hi
    obtain ⟨hm, hr, hc⟩ := hb i hi'
    have e := ev_kron (ev_adj (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (bas.getD i 0) 0) 0 0)
      (ev_mul (tLact_ev hi' l hXn hX) (tFP_ev M hk l hXn hX) 0 0) 0 0
    refine ev_congr e ?_
    rw [hm, hr, hc, Nat.one_mul]
  have E1 := ev_sumTerms _ _ (by rw [Ne, List.range_eq_nil]; exact hk.ne') hterm
    (fun i _ => (boxed_fkron _ _ _ _ _ _).mono (Nat.one_mul _) rfl)
  have h0l : ActOK (s := s) (0 :: l) := fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact ⟨h0, Nat.zero_le _⟩
    · exact hX c hc'
  have E2 := tFP_ev M hk (0 :: l) (List.cons_ne_nil _ _) h0l
  have e2 : szL M.r.dim (0 :: l) = s.kdim * szL M.r.dim l := by simp [szL_cons, hd0]
  have E := ev_mul E1 (ev_sizes E2 e2 e2) 0 0
  unfold RdEv
  refine ev_congr E ?_
  have hol : M.r.ol (𝟙_ M.C ⊗ X) = 0 :: l := by rw [M.r.ol_tensor, M.r.ol_unit, M.u_eq]; rfl
  rw [M.r.read_leftUnitor]
  simp only [mL, FlatCat.osz, hol, M.u_eq, hd0, e2]
  rw [fActL_eq_sum, list_sum_range]
  rw [show szL M.r.dim (0 :: M.r.ol X) = s.kdim * szL M.r.dim (M.r.ol X) by simp [szL_cons, hd0]]

/-- **The right unitor tokens read the right unitor.** -/
theorem rd_ru (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas) (h0 : ActSz s 0)
    (X : M.C) (hXn : M.r.ol X ≠ []) (hX : ActOK (s := s) (M.r.ol X)) :
    RdEv M (tRu s bas (M.r.ol X)) (ρ_ X).hom := by
  have hd0 := dim_zero M
  set l := M.r.ol X
  have hterm : ∀ i ∈ List.range s.kdim, ev ((tRact s l i ++ tFP s l ++ [(2, 0, 0)]) ++
      ([(0, bas.getD i 0, 0)] ++ [(4, 0, 0)]) ++ [(3, 0, 0)]) (szL M.r.dim l, szL M.r.dim l * s.kdim,
        fkron (szL M.r.dim l) (szL M.r.dim l) 1 s.kdim
          (fmul (szL M.r.dim l) (szL M.r.dim l) (szL M.r.dim l) (M.r.ract l i) (M.r.fP l))
          (fadj s.kdim 1 (SymPlGH.Decision.Even.unitCol s.kdim i))) := by
    intro i hi
    have hi' := List.mem_range.1 hi
    obtain ⟨hm, hr, hc⟩ := hb i hi'
    have e := ev_kron (ev_mul (tRact_ev hi' l hXn hX) (tFP_ev M hk l hXn hX) 0 0)
      (ev_adj (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (bas.getD i 0) 0) 0 0) 0 0
    refine ev_congr e ?_
    rw [hm, hr, hc, Nat.mul_one]
  have E1 := ev_sumTerms _ _ (by rw [Ne, List.range_eq_nil]; exact hk.ne') hterm
    (fun i _ => (boxed_fkron _ _ _ _ _ _).mono (Nat.mul_one _) rfl)
  have h0l : ActOK (s := s) (l ++ [0]) := hX.append fun c hc => by
    rw [List.mem_singleton.1 hc]; exact ⟨h0, Nat.zero_le _⟩
  have E2 := tFP_ev M hk (l ++ [0]) (by simp) h0l
  have e2 : szL M.r.dim (l ++ [0]) = szL M.r.dim l * s.kdim := by simp [szL_append, hd0]
  have E := ev_mul E1 (ev_sizes E2 e2 e2) 0 0
  unfold RdEv
  refine ev_congr E ?_
  have hol : M.r.ol (X ⊗ 𝟙_ M.C) = l ++ [0] := by rw [M.r.ol_tensor, M.r.ol_unit, M.u_eq]
  rw [M.r.read_rightUnitor]
  simp only [mL, FlatCat.osz, hol, M.u_eq, hd0, e2]
  rw [fActR_eq_sum, list_sum_range]
  rw [show szL M.r.dim (M.r.ol X ++ [0]) = szL M.r.dim (M.r.ol X) * s.kdim by simp [szL_append, hd0]]

/-- For a nonzero reference with literal basis columns, the inverse left unitor token expression
    reads the inverse left unitor. -/
theorem rd_luI (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas) (h0 : ActSz s 0)
    (X : M.C) (hXn : M.r.ol X ≠ []) (hX : ActOK (s := s) (M.r.ol X)) :
    RdEv M (tAdj (tLu s bas (M.r.ol X))) (λ_ X).inv := by
  rw [← M.d.adjoint_leftUnitor]; exact rd_adj (rd_lu hk hb h0 X hXn hX)

/-- For a nonzero reference with literal basis columns, the inverse right unitor token expression
    reads the inverse right unitor. -/
theorem rd_ruI (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas) (h0 : ActSz s 0)
    (X : M.C) (hXn : M.r.ol X ≠ []) (hX : ActOK (s := s) (M.r.ol X)) :
    RdEv M (tAdj (tRu s bas (M.r.ol X))) (ρ_ X).inv := by
  rw [← M.d.adjoint_rightUnitor]; exact rd_adj (rd_ru hk hb h0 X hXn hX)

/-- A map whose reading is the matrix of slot `k`, with matching sizes, is read by the slot token. -/
theorem rd_slot {X Y : M.C} {f : X ⟶ Y} {k : ℕ} (hr : s.rows k = M.r.osz Y) (hc : s.cols k = M.r.osz X)
    (hf : M.r.read f = s.mat A k) : RdEv M [(0, k, 0)] f := by
  unfold RdEv
  rw [hf, ← hr, ← hc]
  exact ev_mat k 0

end Model

end SymPlGH.Decision.Compile.Bal.RowsRd
