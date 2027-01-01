module

public import SymPlGH.Algorithm.Bands.FnPowers
public import SymPlGH.Algorithm.Bands.CodedRunsLaws
public import SymPlGH.Algorithm.Bands.RunSize

/-!
# Run steps on the addresses of a function program

Section 14, a sequence of strict wins by the same last band on the same line performed at once and a
complete turn repeated `k` times reconstructed at once: the run steps of the coded reduction (`rstepC`) on a system of
band addresses into a function program (`rstepF`). A source run of a winner `a` keeping its order writes the power of
`a` for its whole turns by squaring, then each band after `a` read under it and those won after the whole turns once
more under `a` (`recAddrsL`, `newAddrsL`); an image run multiplies on the right; a reversing winner multiplies the bands
it wins once. Read through the functions of its addresses, a run step is the run step of the coded system of functions
(`rstepF_view`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Records of addresses -/

/-- **A record with its codes mapped.** -/
def CRecord.map {M N : Type} (f : M → N) : CRecord M → CRecord N
  | .iso w ρ c => .iso w ρ (f c)
  | .move l s ρ c => .move l s ρ (f c)
  | .batch k t sl img => .batch k (f t) (sl.map fun x => (x.1, x.2.1, x.2.2.1, f x.2.2.2)) img

/-- **The addresses of a record are below a bound.** -/
def CRecord.AddrsLt (n : ℕ) : CRecord ℕ → Prop
  | .iso _ _ c => c < n
  | .move _ _ _ c => c < n
  | .batch _ t sl _ => t < n ∧ ∀ x ∈ sl, x.2.2.2 < n

/-- A record whose addresses are bounded by `n` has addresses bounded by every `m ≥ n`. -/
theorem CRecord.AddrsLt.mono {r : CRecord ℕ} {n m : ℕ} (h : r.AddrsLt n) (hm : n ≤ m) : r.AddrsLt m := by
  cases r with
  | iso => exact Nat.lt_of_lt_of_le h hm
  | move => exact Nat.lt_of_lt_of_le h hm
  | batch k t sl img => exact ⟨Nat.lt_of_lt_of_le h.1 hm, fun x hx => Nat.lt_of_lt_of_le (h.2 x hx) hm⟩

/-- A record of the reduction of band codes as a record of addresses. -/
def recF : Record → CRecord ℕ
  | .iso w ρ f => .iso w ρ f
  | .move l s ρ f => .move l s ρ f

/-- The coded record of a record is its map under the evaluation. -/
theorem toCRec_eq_map {V : Type} (ev : ℕ → Function.End V) (r : Record) : toCRec ev r = (recF r).map ev := by
  cases r <;> rfl

/-- Elementwise related lists remain related at every index read with a default. -/
theorem forall₂_getD {α : Type} {R : α → ℕ → Prop} : ∀ {xs : List α} {ys : List ℕ}, List.Forall₂ R xs ys →
    ∀ i (hi : i < xs.length), R xs[i] (ys.getD i 0)
  | _, _, List.Forall₂.nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, _, List.Forall₂.cons hxy hrest, 0, _ => hxy
  | _, _, List.Forall₂.cons _ hrest, i + 1, hi => forall₂_getD hrest i (by simpa using hi)

/-! ## Systems of addresses after a run -/

section Sys

variable {B : Type}

/-- The function address of a band is the third component of its entry. -/
theorem System.fnAt_getElem (T : System ℕ) {i : ℕ} (hi : i < T.bands.length) : T.fnAt i = T.bands[i].2.2 := by
  unfold System.fnAt System.fnOf
  rw [List.getElem?_eq_getElem hi]
  rfl

/-- If all function codes of a system lie in `fp`, the code of each band indexes into `fp`. -/
theorem fnAt_lt_of_fnAll {T : System ℕ} {fp : List (FnNode B)} (hfn : FnAll T fp) {i : ℕ} (hi : i < T.bands.length) :
    T.fnAt i < fp.length := by
  rw [T.fnAt_getElem hi]
  exact hfn _ (List.getElem_mem hi)

/-- **The system of addresses during a source run of `a` keeping its order**: `a` of length `L`, every other band `i`
at the address `addrs.getD i 0`, the image line `img`. -/
def turnSysF (T : System ℕ) (a L : ℕ) (addrs img : List ℕ) : System ℕ :=
  (T.bands.mapIdx fun i bnd => if i = a then (L, false, T.fnAt a) else (bnd.1, bnd.2.1, addrs.getD i 0), T.src, img)

/-- **The system of addresses during an image run of `b` keeping its order.** -/
def turnSysFI (T : System ℕ) (b L : ℕ) (addrs src : List ℕ) : System ℕ :=
  (T.bands.mapIdx fun i bnd => if i = b then (L, false, T.fnAt b) else (bnd.1, bnd.2.1, addrs.getD i 0), src, T.img)

/-- **The system of addresses during a source run of the reversing band `a`**: the bands of `Bs` reversed, at their
addresses in `addrs`. -/
def turnSysNF (T : System ℕ) (a L : ℕ) (Bs : ℕ → Bool) (addrs img : List ℕ) : System ℕ :=
  (T.bands.mapIdx fun i bnd =>
    if i = a then (L, true, T.fnAt a) else if Bs i then (bnd.1, !bnd.2.1, addrs.getD i 0) else bnd, T.src, img)

/-- **The system of addresses during an image run of the reversing band `b`.** -/
def turnSysNFI (T : System ℕ) (b L : ℕ) (Bs : ℕ → Bool) (addrs src : List ℕ) : System ℕ :=
  (T.bands.mapIdx fun i bnd =>
    if i = b then (L, true, T.fnAt b) else if Bs i then (bnd.1, !bnd.2.1, addrs.getD i 0) else bnd, src, T.img)

end Sys

/-! ## The systems of addresses read through their functions -/

section View

variable {B V : Type} (ι : B → V → V)

/-- Evaluating a coded record is unchanged when the function program is extended. -/
theorem CRecord.map_ext {fp fp' : List (FnNode B)} {r : CRecord ℕ} (h : r.AddrsLt fp.length)
    (he : ∃ e, fp' = fp ++ e) :
    r.map (fun f => endOf (fnEval ι fp' f)) = r.map (fun f => endOf (fnEval ι fp f)) := by
  cases r with
  | iso w ρ c => simp only [CRecord.map, fnEval_ext ι h he]
  | move l s ρ c => simp only [CRecord.map, fnEval_ext ι h he]
  | batch k t sl img =>
      simp only [CRecord.map, fnEval_ext ι h.1 he, CRecord.batch.injEq, true_and, and_true]
      exact List.map_congr_left fun x hx => by rw [fnEval_ext ι (h.2 x hx) he]

/-- The function view of an addressed turn is the coded turn of the function view. -/
theorem fnView_turnSysF {T : System ℕ} {fp fp' : List (FnNode B)} (hfn : FnAll T fp) (hext : ∃ e, fp' = fp ++ e)
    {a : ℕ} (ha : a < T.bands.length) (L : ℕ) (addrs img : List ℕ) (cnt : ℕ → ℕ)
    (h : ∀ i, i < T.bands.length → i ≠ a →
      endOf (fnEval ι fp' (addrs.getD i 0)) = endOf (fnEval ι fp (T.fnAt a)) ^ cnt i * endOf (fnEval ι fp (T.fnAt i))) :
    fnView ι (turnSysF T a L addrs img) fp' = turnSysC (fnView ι T fp) a L cnt img := by
  have hca := System.codeOf_fnView (ι := ι) (fp := fp) ha
  refine Prod.ext ?_ rfl
  refine List.ext_getElem (by simp [fnView, turnSysF, turnSysC, System.bands]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by simpa [fnView, turnSysF, System.bands] using h1
  simp only [turnSysC, hca]
  simp only [fnView, turnSysF, System.bands, List.getElem_map, List.getElem_mapIdx]
  by_cases hia : i = a
  · subst hia
    simp only [↓reduceIte, fnEval_ext ι (fnAt_lt_of_fnAll hfn ha) hext]
  · simp only [hia, ↓reduceIte, h i hi hia, T.fnAt_getElem hi]

/-- The function view of an addressed inverse turn is the coded inverse turn of the function view. -/
theorem fnView_turnSysFI {T : System ℕ} {fp fp' : List (FnNode B)} (hfn : FnAll T fp) (hext : ∃ e, fp' = fp ++ e)
    {b : ℕ} (hb : b < T.bands.length) (L : ℕ) (addrs src : List ℕ) (cnt : ℕ → ℕ)
    (h : ∀ i, i < T.bands.length → i ≠ b →
      endOf (fnEval ι fp' (addrs.getD i 0)) = endOf (fnEval ι fp (T.fnAt i)) * endOf (fnEval ι fp (T.fnAt b)) ^ cnt i) :
    fnView ι (turnSysFI T b L addrs src) fp' = turnSysCI (fnView ι T fp) b L cnt src := by
  have hcb := System.codeOf_fnView (ι := ι) (fp := fp) hb
  refine Prod.ext ?_ rfl
  refine List.ext_getElem (by simp [fnView, turnSysFI, turnSysCI, System.bands]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by simpa [fnView, turnSysFI, System.bands] using h1
  simp only [turnSysCI, hcb]
  simp only [fnView, turnSysFI, System.bands, List.getElem_map, List.getElem_mapIdx]
  by_cases hib : i = b
  · subst hib
    simp only [↓reduceIte, fnEval_ext ι (fnAt_lt_of_fnAll hfn hb) hext]
  · simp only [hib, ↓reduceIte, h i hi hib, T.fnAt_getElem hi]

/-- The function view of an addressed reversing turn is the coded reversing turn of the function
    view. -/
theorem fnView_turnSysNF {T : System ℕ} {fp fp' : List (FnNode B)} (hfn : FnAll T fp) (hext : ∃ e, fp' = fp ++ e)
    {a : ℕ} (ha : a < T.bands.length) (L : ℕ) (Bs : ℕ → Bool) (addrs img : List ℕ)
    (h : ∀ i, i < T.bands.length → i ≠ a → Bs i = true →
      endOf (fnEval ι fp' (addrs.getD i 0)) = endOf (fnEval ι fp (T.fnAt a)) * endOf (fnEval ι fp (T.fnAt i))) :
    fnView ι (turnSysNF T a L Bs addrs img) fp' = turnSysNC (fnView ι T fp) a L Bs img := by
  have hca := System.codeOf_fnView (ι := ι) (fp := fp) ha
  refine Prod.ext ?_ rfl
  refine List.ext_getElem (by simp [fnView, turnSysNF, turnSysNC, System.bands]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by simpa [fnView, turnSysNF, System.bands] using h1
  simp only [turnSysNC, hca]
  simp only [fnView, turnSysNF, System.bands, List.getElem_map, List.getElem_mapIdx]
  by_cases hia : i = a
  · subst hia
    simp only [↓reduceIte, fnEval_ext ι (fnAt_lt_of_fnAll hfn ha) hext]
  · by_cases hB : Bs i = true
    · simp only [hia, hB, ↓reduceIte, h i hi hia hB, T.fnAt_getElem hi]
    · simp only [hia, hB, ↓reduceIte, Bool.false_eq_true,
        fnEval_ext ι (hfn _ (List.getElem_mem hi)) hext]

/-- The function view of an addressed reversing inverse turn is the coded reversing inverse turn of
    the function view. -/
theorem fnView_turnSysNFI {T : System ℕ} {fp fp' : List (FnNode B)} (hfn : FnAll T fp) (hext : ∃ e, fp' = fp ++ e)
    {b : ℕ} (hb : b < T.bands.length) (L : ℕ) (Bs : ℕ → Bool) (addrs src : List ℕ)
    (h : ∀ i, i < T.bands.length → i ≠ b → Bs i = true →
      endOf (fnEval ι fp' (addrs.getD i 0)) = endOf (fnEval ι fp (T.fnAt i)) * endOf (fnEval ι fp (T.fnAt b))) :
    fnView ι (turnSysNFI T b L Bs addrs src) fp' = turnSysNIC (fnView ι T fp) b L Bs src := by
  have hcb := System.codeOf_fnView (ι := ι) (fp := fp) hb
  refine Prod.ext ?_ rfl
  refine List.ext_getElem (by simp [fnView, turnSysNFI, turnSysNIC, System.bands]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by simpa [fnView, turnSysNFI, System.bands] using h1
  simp only [turnSysNIC, hcb]
  simp only [fnView, turnSysNFI, System.bands, List.getElem_map, List.getElem_mapIdx]
  by_cases hib : i = b
  · subst hib
    simp only [↓reduceIte, fnEval_ext ι (fnAt_lt_of_fnAll hfn hb) hext]
  · by_cases hB : Bs i = true
    · simp only [hib, hB, ↓reduceIte, h i hi hib hB, T.fnAt_getElem hi]
    · simp only [hib, hB, ↓reduceIte, Bool.false_eq_true,
        fnEval_ext ι (hfn _ (List.getElem_mem hi)) hext]

end View

/-! ## The addresses of a run -/

section Addrs

variable {B : Type}

/-- **The addresses of the bands under a power on the left**: the power `x ^ k` of the address `x`, then each band `i`
read under it when in `C`. -/
def recAddrsL (S : System ℕ) (fp : List (FnNode B)) (x k : ℕ) (C : List ℕ) : List (FnNode B) × List ℕ :=
  fpMulLs (fpPow fp x k).1 ((List.range S.bands.length).map fun i =>
    (if i ∈ C then (fpPow fp x k).2 else none, S.fnAt i))

/-- **The addresses of the bands under a power on the right.** -/
def recAddrsR (S : System ℕ) (fp : List (FnNode B)) (x k : ℕ) (C : List ℕ) : List (FnNode B) × List ℕ :=
  fpMulRs (fpPow fp x k).1 ((List.range S.bands.length).map fun i =>
    (S.fnAt i, if i ∈ C then (fpPow fp x k).2 else none))

/-- **The addresses of the bands once more under `x` on the left**, those of `U`, from the addresses `q.2`. -/
def newAddrsL (S : System ℕ) (x : ℕ) (U : List ℕ) (q : List (FnNode B) × List ℕ) : List (FnNode B) × List ℕ :=
  fpMulLs q.1 ((List.range S.bands.length).map fun i => (if i ∈ U then some x else none, q.2.getD i 0))

/-- **The addresses of the bands once more under `x` on the right.** -/
def newAddrsR (S : System ℕ) (x : ℕ) (U : List ℕ) (q : List (FnNode B) × List ℕ) : List (FnNode B) × List ℕ :=
  fpMulRs q.1 ((List.range S.bands.length).map fun i => (q.2.getD i 0, if i ∈ U then some x else none))

/-- The addresses of the bands. -/
def bandAddrs (S : System ℕ) (fp : List (FnNode B)) : List (FnNode B) × List ℕ :=
  (fp, (List.range S.bands.length).map S.fnAt)

/-- The left address recording extends the function program. -/
theorem recAddrsL_ext (S : System ℕ) (fp : List (FnNode B)) (x k : ℕ) (C : List ℕ) :
    ∃ e, (recAddrsL S fp x k C).1 = fp ++ e :=
  ext_trans (fpPow_ext fp x k) (fpMulLs_ext _ _)

/-- The right address recording extends the function program. -/
theorem recAddrsR_ext (S : System ℕ) (fp : List (FnNode B)) (x k : ℕ) (C : List ℕ) :
    ∃ e, (recAddrsR S fp x k C).1 = fp ++ e :=
  ext_trans (fpPow_ext fp x k) (fpMulRs_ext _ _)

/-- The left new-address step extends the function program. -/
theorem newAddrsL_ext (S : System ℕ) (x : ℕ) (U : List ℕ) (q : List (FnNode B) × List ℕ) :
    ∃ e, (newAddrsL S x U q).1 = q.1 ++ e :=
  fpMulLs_ext _ _

/-- The right new-address step extends the function program. -/
theorem newAddrsR_ext (S : System ℕ) (x : ℕ) (U : List ℕ) (q : List (FnNode B) × List ℕ) :
    ∃ e, (newAddrsR S x U q).1 = q.1 ++ e :=
  fpMulRs_ext _ _

/-- The entries of the bands are below the program. -/
def AddrsLt (S : System ℕ) (q : List (FnNode B) × List ℕ) : Prop := ∀ i, i < S.bands.length → q.2.getD i 0 < q.1.length

/-- The band addresses of a system all lie in the function program. -/
theorem bandAddrs_lt {S : System ℕ} {fp : List (FnNode B)} (hfn : FnAll S fp) : AddrsLt S (bandAddrs S fp) :=
  fun i hi => by
    simp only [bandAddrs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
    exact fnAt_lt_of_fnAll hfn hi

section Eval

variable {V : Type} (ι : B → V → V)

/-- The left-recorded addresses lie in the program, and the address of band `i` evaluates to the
    `k`-th power of the value at `x` when `i ∈ C` (the identity otherwise) times the function of
    band `i`. -/
theorem recAddrsL_spec {S : System ℕ} {fp : List (FnNode B)} (hfn : FnAll S fp) {x : ℕ} (hx : x < fp.length)
    (k : ℕ) (C : List ℕ) : AddrsLt S (recAddrsL S fp x k C) ∧ ∀ i, i < S.bands.length →
      endOf (fnEval ι (recAddrsL S fp x k C).1 ((recAddrsL S fp x k C).2.getD i 0)) =
        (if i ∈ C then endOf (fnEval ι fp x) ^ k else 1) * endOf (fnEval ι fp (S.fnAt i)) := by
  have hle := le_length_of_ext (fpPow_ext fp x k)
  have h := fpMulLs_spec ι (fpPow fp x k).1 (fpPow fp x k).1 ((List.range S.bands.length).map fun i =>
    (if i ∈ C then (fpPow fp x k).2 else none, S.fnAt i)) ⟨[], by simp⟩ (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      refine ⟨?_, Nat.lt_of_lt_of_le (fnAt_lt_of_fnAll hfn (List.mem_range.mp hi)) hle⟩
      split_ifs
      · exact fpPow_lt hx k
      · exact optLt_none _)
  have hg := forall₂_getD h
  refine ⟨fun i hi => (hg i (by simpa using hi)).1, fun i hi => ?_⟩
  have := (hg i (by simpa using hi)).2
  simp only [List.getElem_map, List.getElem_range] at this
  rw [recAddrsL, this, fnEval_ext ι (fnAt_lt_of_fnAll hfn hi) (fpPow_ext fp x k)]
  congr 1
  split_ifs
  · exact fpPow_eval ι hx k
  · rfl

/-- The right-recorded addresses lie in the program, and the address of band `i` evaluates to the
    function of band `i` times the `k`-th power of the value at `x` when `i ∈ C` (the identity
    otherwise). -/
theorem recAddrsR_spec {S : System ℕ} {fp : List (FnNode B)} (hfn : FnAll S fp) {x : ℕ} (hx : x < fp.length)
    (k : ℕ) (C : List ℕ) : AddrsLt S (recAddrsR S fp x k C) ∧ ∀ i, i < S.bands.length →
      endOf (fnEval ι (recAddrsR S fp x k C).1 ((recAddrsR S fp x k C).2.getD i 0)) =
        endOf (fnEval ι fp (S.fnAt i)) * if i ∈ C then endOf (fnEval ι fp x) ^ k else 1 := by
  have hle := le_length_of_ext (fpPow_ext fp x k)
  have h := fpMulRs_spec ι (fpPow fp x k).1 (fpPow fp x k).1 ((List.range S.bands.length).map fun i =>
    (S.fnAt i, if i ∈ C then (fpPow fp x k).2 else none)) ⟨[], by simp⟩ (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      refine ⟨Nat.lt_of_lt_of_le (fnAt_lt_of_fnAll hfn (List.mem_range.mp hi)) hle, ?_⟩
      split_ifs
      · exact fpPow_lt hx k
      · exact optLt_none _)
  have hg := forall₂_getD h
  refine ⟨fun i hi => (hg i (by simpa using hi)).1, fun i hi => ?_⟩
  have := (hg i (by simpa using hi)).2
  simp only [List.getElem_map, List.getElem_range] at this
  rw [recAddrsR, this, fnEval_ext ι (fnAt_lt_of_fnAll hfn hi) (fpPow_ext fp x k)]
  congr 1
  split_ifs
  · exact fpPow_eval ι hx k
  · rfl

/-- The left new-address step keeps the addresses in range, and the new end value at band `i` is
    the old one multiplied on the left by the end value at `x` when `i ∈ U`, and unchanged
    otherwise. -/
theorem newAddrsL_spec {S : System ℕ} {x : ℕ} {U : List ℕ} {q : List (FnNode B) × List ℕ} (hq : AddrsLt S q)
    (hx : x < q.1.length) : AddrsLt S (newAddrsL S x U q) ∧ ∀ i, i < S.bands.length →
      endOf (fnEval ι (newAddrsL S x U q).1 ((newAddrsL S x U q).2.getD i 0)) =
        (if i ∈ U then endOf (fnEval ι q.1 x) else 1) * endOf (fnEval ι q.1 (q.2.getD i 0)) := by
  have h := fpMulLs_spec ι q.1 q.1 ((List.range S.bands.length).map fun i =>
    (if i ∈ U then some x else none, q.2.getD i 0)) ⟨[], by simp⟩ (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      refine ⟨?_, hq i (List.mem_range.mp hi)⟩
      split_ifs
      · intro p hp
        rw [Option.mem_def, Option.some.injEq] at hp
        rw [← hp]
        exact hx
      · exact optLt_none _)
  have hg := forall₂_getD h
  refine ⟨fun i hi => (hg i (by simpa using hi)).1, fun i hi => ?_⟩
  have := (hg i (by simpa using hi)).2
  simp only [List.getElem_map, List.getElem_range] at this
  rw [newAddrsL, this]
  congr 1
  split_ifs <;> rfl

/-- The right new-address step keeps the addresses in range, and the new end value at band `i` is
    the old one multiplied on the right by the end value at `x` when `i ∈ U`, and unchanged
    otherwise. -/
theorem newAddrsR_spec {S : System ℕ} {x : ℕ} {U : List ℕ} {q : List (FnNode B) × List ℕ} (hq : AddrsLt S q)
    (hx : x < q.1.length) : AddrsLt S (newAddrsR S x U q) ∧ ∀ i, i < S.bands.length →
      endOf (fnEval ι (newAddrsR S x U q).1 ((newAddrsR S x U q).2.getD i 0)) =
        endOf (fnEval ι q.1 (q.2.getD i 0)) * if i ∈ U then endOf (fnEval ι q.1 x) else 1 := by
  have h := fpMulRs_spec ι q.1 q.1 ((List.range S.bands.length).map fun i =>
    (q.2.getD i 0, if i ∈ U then some x else none)) ⟨[], by simp⟩ (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      refine ⟨hq i (List.mem_range.mp hi), ?_⟩
      split_ifs
      · intro p hp
        rw [Option.mem_def, Option.some.injEq] at hp
        rw [← hp]
        exact hx
      · exact optLt_none _)
  have hg := forall₂_getD h
  refine ⟨fun i hi => (hg i (by simpa using hi)).1, fun i hi => ?_⟩
  have := (hg i (by simpa using hi)).2
  simp only [List.getElem_map, List.getElem_range] at this
  rw [newAddrsR, this]
  congr 1
  split_ifs <;> rfl

end Eval

end Addrs

/-! ## The run steps on addresses -/

section Runs

variable {B : Type}

/-- **A source run of the band `a` keeping its order, on addresses**: the power of `a` for its whole turns, each band
after `a` on the image line read under it, those won after the whole turns once more under `a`. -/
def srcRunPosF (S : System ℕ) (fp : List (FnNode B)) (a : ℕ) : System ℕ × List (FnNode B) × List (CRecord ℕ) :=
  (turnSysF S a (posLenC S S.img a - ((posSplitC S S.img a).2.map S.lenOf).sum)
      (newAddrsL S (S.fnAt a) (posSplitC S S.img a).2
        (recAddrsL S fp (S.fnAt a) (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a))).2
      (S.img.take (S.img.idxOf a) ++ a :: ((posSplitC S S.img a).2 ++ (posSplitC S S.img a).1)),
    (newAddrsL S (S.fnAt a) (posSplitC S S.img a).2
      (recAddrsL S fp (S.fnAt a) (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a))).1,
    (posSplitC S S.img a).2.map (fun c => .move (S.lenOf c) (S.srcStart c) (S.revOf c)
      ((recAddrsL S fp (S.fnAt a) (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a)).2.getD c 0)) ++
      if 0 < batchK (sufLenC S S.img a) (S.lenOf a) then
        [.batch (batchK (sufLenC S S.img a) (S.lenOf a)) (S.fnAt a)
          ((afterOf S.img a).map fun c => (S.srcStart c, S.lenOf c, S.revOf c, S.fnAt c)) false]
      else [])

/-- **A source run of the reversing band `a`, on addresses**: each band it wins once under `a`. -/
def srcRunNegF (S : System ℕ) (fp : List (FnNode B)) (a : ℕ) : System ℕ × List (FnNode B) × List (CRecord ℕ) :=
  (turnSysNF S a (S.lenOf a - ((negSplitC S S.img a).2.map S.lenOf).sum)
      (fun i => decide (i ∈ (negSplitC S S.img a).2))
      (newAddrsL S (S.fnAt a) (negSplitC S S.img a).2 (bandAddrs S fp)).2
      (S.img.take (S.img.idxOf a) ++ (negSplitC S S.img a).2.reverse ++ a :: (negSplitC S S.img a).1),
    (newAddrsL S (S.fnAt a) (negSplitC S S.img a).2 (bandAddrs S fp)).1,
    (negSplitC S S.img a).2.map fun c => .move (S.lenOf c) (S.srcStart c) (S.revOf c) (S.fnAt c))

/-- **Moves reading consecutive slices** from `st` under the address of the winner `b`, on addresses. -/
def consecMovesF (T : System ℕ) (b : ℕ) : ℕ → List ℕ → List (CRecord ℕ)
  | _, [] => []
  | st, d :: D => .move (T.lenOf d) st false (T.fnAt b) :: consecMovesF T b (st + T.lenOf d) D

/-- **The moves of an image run of a reversing winner**, on addresses. -/
def negMovesF (T : System ℕ) (b s0 : ℕ) : List ℕ → List (CRecord ℕ)
  | [] => []
  | u :: U => .move (T.lenOf u) (s0 + (U.map T.lenOf).sum) true (T.fnAt b) :: negMovesF T b s0 U

/-- **An image run of the band `b` keeping its order, on addresses**: as a source run, with products on the right. -/
def imgRunPosF (S : System ℕ) (fp : List (FnNode B)) (b : ℕ) : System ℕ × List (FnNode B) × List (CRecord ℕ) :=
  (turnSysFI S b (posLenC S S.src b - ((posSplitC S S.src b).2.map S.lenOf).sum)
      (newAddrsR S (S.fnAt b) (posSplitC S S.src b).2
        (recAddrsR S fp (S.fnAt b) (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b))).2
      (S.src.take (S.src.idxOf b) ++ b :: ((posSplitC S S.src b).2 ++ (posSplitC S S.src b).1)),
    (newAddrsR S (S.fnAt b) (posSplitC S S.src b).2
      (recAddrsR S fp (S.fnAt b) (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b))).1,
    consecMovesF S b (((S.src.take (S.src.idxOf b)).map S.lenOf).sum +
        (posLenC S S.src b - ((posSplitC S S.src b).2.map S.lenOf).sum)) (posSplitC S S.src b).2 ++
      if 0 < batchK (sufLenC S S.src b) (S.lenOf b) then
        [.batch (batchK (sufLenC S S.src b) (S.lenOf b)) (S.fnAt b)
          [(S.srcStart b + posLenC S S.src b, sufLenC S S.src b, false, S.fnAt b)] true]
      else [])

/-- **An image run of the reversing band `b`, on addresses.** -/
def imgRunNegF (S : System ℕ) (fp : List (FnNode B)) (b : ℕ) : System ℕ × List (FnNode B) × List (CRecord ℕ) :=
  (turnSysNFI S b (S.lenOf b - ((negSplitC S S.src b).2.map S.lenOf).sum)
      (fun i => decide (i ∈ (negSplitC S S.src b).2))
      (newAddrsR S (S.fnAt b) (negSplitC S S.src b).2 (bandAddrs S fp)).2
      (S.src.take (S.src.idxOf b) ++ (negSplitC S S.src b).2.reverse ++ b :: (negSplitC S S.src b).1),
    (newAddrsR S (S.fnAt b) (negSplitC S S.src b).2 (bandAddrs S fp)).1,
    negMovesF S b ((S.src.take (S.src.idxOf b)).map S.lenOf).sum (negSplitC S S.src b).2)

/-- **One run step on addresses**: a whole maximal run of wins of one band, or an isolation or a tie. -/
def rstepF (S : System ℕ) (fp : List (FnNode B)) : Option (System ℕ × List (FnNode B) × List (CRecord ℕ)) :=
  match S.src.getLast?, S.img.getLast? with
  | some a, some b =>
      if a ≠ b ∧ S.lenOf b < S.lenOf a then
        some (if S.revOf a then srcRunNegF S fp a else srcRunPosF S fp a)
      else if a ≠ b ∧ S.lenOf a < S.lenOf b then
        some (if S.revOf b then imgRunNegF S fp b else imgRunPosF S fp b)
      else (step S fp).map fun x => (x.1, x.2.1, [recF x.2.2])
  | _, _ => (step S fp).map fun x => (x.1, x.2.1, [recF x.2.2])

end Runs

end SymPlGH.Algorithm.Bands
