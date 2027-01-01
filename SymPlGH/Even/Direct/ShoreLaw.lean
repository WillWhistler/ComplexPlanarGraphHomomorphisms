module

public import SymPlGH.Even.Direct.Leaf.LeafLaw
public import SymPlGH.Even.Direct.CornerAlgebra

/-!
# The corner law of a fringe leaf at a corner of either shore

See Section 14. The corner law
holds at the corners of both shores: the corner `C_i` of the shore `s` (`P_i` on the shore L, `Q_i`
on the shore R) passes a host matrix `N` that reads the colours of the ribbons of `ξ`,

  `C_i N(c) = Σ_u Σ_{c'} X^{s,ξ}_{i u}(c, c') N(c') C_u`,

`X^{s,ξ}` the sequential passage of the crossings `ξ` through the strand of the shore `s`
(`shoreCross`). The proof is the one at `P` with the passage of the strand of `s`: the corner enters
and leaves a host passage by the regular reads of its shore (`cornerMat_mul_hostBlock`,
`hostBlock_mul_cornerMat`); a decoder of the same shore is passed by its own root square, a decoder
of the other shore by its opposite square (`oppositeSquareR` at `P`, `oppositeSquareL` at `Q`, with
`Pm_mul_Qm` and `Qm_mul_Pm`).

* `ReplayTable.shoreCross`, `ReplayTable.ShoreLaw`.
* `ReplayTable.shoreLaw_hostBlock`, `ReplayTable.shoreLaw_leaf`, `ReplayTable.shoreLaw_mul`,
  `ReplayTable.shoreLaw_path`.
* `ReplayTable.shoreCross_false`, `ReplayTable.shoreLaw_false_iff`: at `P` these are `crossBlock`
  and `CornerLawP`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-! ## Corners of one shore -/

/-- The corner matrices of a shore are orthogonal idempotents. -/
theorem cornerMat_mul_self (s : Bool) (i t : Fin T.q) :
    T.cornerMat s i.val * T.cornerMat s t.val = if t = i then T.cornerMat s i.val else 0 := by
  cases s
  · simp only [T.cornerMat_false]; exact T.pm_mul_Pm i t
  · simp only [T.cornerMat_true]; exact T.qm_mul_Qm i t

/-- **The corner enters the host passage** (Lemma 14.13), at either shore:
`C_i Γ^W_{y' y}(M) = Σ_x Σ_m h^W_{i x}(y', m) Γ^W_{m y}(C_x M)`. -/
theorem cornerMat_mul_hostBlock (s : Bool) (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 W)
    (y' y : List ℕ) (v' : Valid T.old.dim W y') (v : Valid T.old.dim W y) (i : Fin T.q)
    (M : Matrix (Fin T.q) (Fin T.q) K) :
    T.cornerMat s i.val * T.hostBlock W y' y M =
      ∑ x : Fin T.q, sumOver T.old.dim W (fun m => wordBlock T.q (T.pass s) W i.val x.val y' m •
        T.hostBlock W m y (T.cornerMat s x.val * M)) := by
  have oldW : MagicBlocks.OnWord T.oldLetters W := old
  have expand : ∀ (x : Fin T.q) (m : List ℕ), Valid T.old.dim W m →
      T.hostBlock W m y (T.cornerMat s x.val * M) = sumOver T.old.dim W (fun m₂ =>
        ∑ z : Fin T.q, wordBlock T.q (T.pass s) W z.val x.val m m₂ • (T.cornerMat s z.val * T.hostBlock W m₂ y M)) := by
    intro x m vm
    rw [T.hostProduct W old based m y vm v]
    refine sumOver_congr_gen T.old.dim W fun m₂ vm₂ => ?_
    rw [← T.sum_strip_cornerMat s W old based m m₂ vm vm₂ x.val x.isLt,Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => Matrix.smul_mul _ _ _
  symm
  calc _ = ∑ x : Fin T.q, sumOver T.old.dim W (fun m => wordBlock T.q (T.pass s) W i.val x.val y' m •
        sumOver T.old.dim W (fun m₂ => ∑ z : Fin T.q,
          wordBlock T.q (T.pass s) W z.val x.val m m₂ • (T.cornerMat s z.val * T.hostBlock W m₂ y M))) := by
        refine Finset.sum_congr rfl fun x _ => sumOver_congr_gen T.old.dim W fun m vm => ?_
        rw [expand x m vm]
    _ = ∑ x : Fin T.q, sumOver T.old.dim W (fun m₂ => ∑ z : Fin T.q,
          sumOver T.old.dim W (fun m => wordBlock T.q (T.pass s) W i.val x.val y' m *
            wordBlock T.q (T.pass s) W z.val x.val m m₂) • (T.cornerMat s z.val * T.hostBlock W m₂ y M)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have inner : ∀ m, wordBlock T.q (T.pass s) W i.val x.val y' m •
            sumOver T.old.dim W (fun m₂ => ∑ z : Fin T.q,
              wordBlock T.q (T.pass s) W z.val x.val m m₂ • (T.cornerMat s z.val * T.hostBlock W m₂ y M)) =
            sumOver T.old.dim W (fun m₂ => ∑ z : Fin T.q, (wordBlock T.q (T.pass s) W i.val x.val y' m *
              wordBlock T.q (T.pass s) W z.val x.val m m₂) • (T.cornerMat s z.val * T.hostBlock W m₂ y M)) := by
          intro m
          rw [smul_sumOver]
          refine sumOver_congr_gen T.old.dim W fun m₂ _ => ?_
          simp only [Finset.smul_sum,smul_smul]
        simp only [inner]
        rw [sumOver_comm_gen]
        refine sumOver_congr_gen T.old.dim W fun m₂ _ => ?_
        rw [sumOver_finset_sum_gen]
        refine Finset.sum_congr rfl fun z _ => ?_
        exact sumOver_smul_vec T.old.dim W _ _
    _ = ∑ x : Fin T.q, sumOver T.old.dim W (fun m₂ =>
          wordBlock T.q (T.pass s) W i.val x.val y' m₂ • (T.cornerMat s i.val * T.hostBlock W m₂ y M)) := by
        refine Finset.sum_congr rfl fun x _ => sumOver_congr_gen T.old.dim W fun m₂ vm₂ => ?_
        have orth : ∀ z : Fin T.q, sumOver T.old.dim W (fun m => wordBlock T.q (T.pass s) W i.val x.val y' m *
            wordBlock T.q (T.pass s) W z.val x.val m m₂) =
            if i.val = z.val then wordBlock T.q (T.pass s) W i.val x.val y' m₂ else 0 := fun z =>
          MagicBlocks.wordBlock_orthogonal (T.magic s) W oldW x.val i.val z.val x.isLt y' m₂ v' vm₂
        simp only [orth]
        rw [Finset.sum_eq_single i]
        · simp
        · intro z _ hz
          have : i.val ≠ z.val := fun h => hz (Fin.ext h).symm
          simp [this]
        · simp
    _ = sumOver T.old.dim W (fun m₂ =>
          (∑ x : Fin T.q, wordBlock T.q (T.pass s) W i.val x.val y' m₂) • (T.cornerMat s i.val * T.hostBlock W m₂ y M)) := by
        rw [← sumOver_finset_sum_gen]
        refine sumOver_congr_gen T.old.dim W fun m₂ _ => ?_
        rw [Finset.sum_smul]
    _ = _ := by
        have row : ∀ m₂, Valid T.old.dim W m₂ →
            (∑ x : Fin T.q, wordBlock T.q (T.pass s) W i.val x.val y' m₂) = if y' = m₂ then 1 else 0 :=
          fun m₂ vm₂ => MagicBlocks.wordBlock_row (T.magic s) W oldW i.val i.isLt y' m₂ v' vm₂
        rw [sumOver_congr_gen T.old.dim W (g := fun m₂ => (if y' = m₂ then (1 : K) else 0) •
          (T.cornerMat s i.val * T.hostBlock W m₂ y M)) fun m₂ vm₂ => by rw [row m₂ vm₂]]
        exact sumOver_smul_delta T.old.dim W y' v' _

/-- **The corner leaves the host passage on the right** (Lemma 14.13), at either shore:
`Γ^W_{y' y}(M C_j) = Σ_m Σ_z h^W_{z j}(m, y) Γ^W_{y' m}(M) C_z`. -/
theorem hostBlock_mul_cornerMat (s : Bool) (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 W)
    (y' y : List ℕ) (v' : Valid T.old.dim W y') (v : Valid T.old.dim W y) (j : Fin T.q)
    (M : Matrix (Fin T.q) (Fin T.q) K) :
    T.hostBlock W y' y (M * T.cornerMat s j.val) =
      sumOver T.old.dim W (fun m => ∑ z : Fin T.q, wordBlock T.q (T.pass s) W z.val j.val m y •
        (T.hostBlock W y' m M * T.cornerMat s z.val)) := by
  rw [T.hostProduct W old based y' y v' v]
  refine sumOver_congr_gen T.old.dim W fun m vm => ?_
  rw [← T.sum_strip_cornerMat s W old based m y vm v j.val j.isLt,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => Matrix.mul_smul _ _ _

/-! ## The crossings of a stem of either shore -/

/-- **The sequential passage of the crossings of a stem of the shore `s`** (Section 14):
`crossBlock` with the passage of the strand of `s`. -/
def shoreCross (s : Bool) (word : ℕ → Word) : List (ℕ × Bool) → ℕ → ℕ → (ℕ → List ℕ) → (ℕ → List ℕ) → K
  | [], i, u, _, _ => if i = u then 1 else 0
  | (e,b) :: ξ, i, u, c, c' => ∑ x : Fin T.q,
      (if b then wordBlock T.q (T.pass s) (word e) x.val i (c' e) (c e)
        else wordBlock T.q (T.pass s) (word e) i x.val (c e) (c' e)) * shoreCross s word ξ x.val u c c'

/-- The shore crossing on the left shore is the crossing block. -/
theorem shoreCross_false (word : ℕ → Word) :
    ∀ (ξ : List (ℕ × Bool)) (i u : ℕ) (c c' : ℕ → List ℕ),
      T.shoreCross false word ξ i u c c' = T.crossBlock word ξ i u c c'
  | [], _, _, _, _ => rfl
  | (e,b) :: ξ, i, u, c, c' => by
      simp only [shoreCross,crossBlock]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [shoreCross_false word ξ x.val u c c']

/-- The shore crossing depends only on the colouring of the crossing ribbons. -/
theorem shoreCross_congr (s : Bool) (word : ℕ → Word) (c c' c'' : ℕ → List ℕ) :
    ∀ (ξ : List (ℕ × Bool)), (∀ e ∈ ξ.map Prod.fst, c'' e = c' e) → ∀ i u,
      T.shoreCross s word ξ i u c c'' = T.shoreCross s word ξ i u c c'
  | [], _, _, _ => rfl
  | (e,b) :: ξ, same, i, u => by
      simp only [shoreCross]
      rw [same e (by simp)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [shoreCross_congr s word c c' c'' ξ (fun e' he' => same e' (by simp [he'])) x.val u]

/-- The shore crossing depends only on the outer colouring of the crossing ribbons. -/
theorem shoreCross_congr_outer (s : Bool) (word : ℕ → Word) (c c₂ c' : ℕ → List ℕ) :
    ∀ (ξ : List (ℕ × Bool)), (∀ e ∈ ξ.map Prod.fst, c₂ e = c e) → ∀ i u,
      T.shoreCross s word ξ i u c₂ c' = T.shoreCross s word ξ i u c c'
  | [], _, _, _ => rfl
  | (e,b) :: ξ, same, i, u => by
      simp only [shoreCross]
      rw [same e (by simp)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [shoreCross_congr_outer s word c c₂ c' ξ (fun e' he' => same e' (by simp [he'])) x.val u]

/-- A last crossing into the leaf splits off. -/
theorem shoreCross_append_in (s : Bool) (word : ℕ → Word) (e : ℕ) (c c' : ℕ → List ℕ) (z : Fin T.q) :
    ∀ (ξ : List (ℕ × Bool)) (i : ℕ), i < T.q →
      T.shoreCross s word (ξ ++ [(e,true)]) i z.val c c' =
        ∑ u : Fin T.q, T.shoreCross s word ξ i u.val c c' * wordBlock T.q (T.pass s) (word e) z.val u.val (c' e) (c e)
  | [], i, hi => by
      simp only [List.nil_append,shoreCross,↓reduceIte,mul_ite,mul_one,mul_zero]
      rw [Finset.sum_eq_single z (fun x _ hx => by simp [Fin.val_ne_of_ne hx]) (by simp),
        Finset.sum_eq_single ⟨i,hi⟩ (fun x _ hx => by
          have : i ≠ x.val := fun h => hx (Fin.ext h.symm)
          simp [this]) (by simp)]
      simp
  | (e',b) :: ξ, i, _ => by
      simp only [List.cons_append,shoreCross]
      simp only [shoreCross_append_in s word e c c' z ξ _ (Fin.is_lt _),Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring

/-- The crossings of two consecutive pieces of a stem compose sequentially. -/
theorem shoreCross_append (s : Bool) (word : ℕ → Word) (c c' : ℕ → List ℕ) (ξ₂ : List (ℕ × Bool)) (v : ℕ) :
    ∀ (ξ₁ : List (ℕ × Bool)) (i : ℕ), i < T.q →
      T.shoreCross s word (ξ₁ ++ ξ₂) i v c c' =
        ∑ u : Fin T.q, T.shoreCross s word ξ₁ i u.val c c' * T.shoreCross s word ξ₂ u.val v c c'
  | [], i, hi => by
      simp only [List.nil_append,shoreCross,ite_mul,one_mul,zero_mul]
      rw [Finset.sum_eq_single ⟨i,hi⟩ (fun x _ hx => by
        have : i ≠ x.val := fun h => hx (Fin.ext h.symm)
        simp [this]) (by simp)]
      simp
  | (e,b) :: ξ₁, i, _ => by
      simp only [List.cons_append,shoreCross]
      simp only [shoreCross_append s word c c' ξ₂ v ξ₁ _ (Fin.is_lt _),Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring

/-- The shore crossing of one outgoing crossing is a word block of the pass. -/
theorem shoreCross_single_out (s : Bool) (word : ℕ → Word) (z : ℕ) (c c' : ℕ → List ℕ) (i u : Fin T.q) :
    T.shoreCross s word [(z,false)] i.val u.val c c' = wordBlock T.q (T.pass s) (word z) i.val u.val (c z) (c' z) := by
  simp only [shoreCross,Bool.false_eq_true,↓reduceIte,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single u (fun x _ hx => by simp [Fin.val_ne_of_ne hx]) (by simp)]
  simp

/-! ## The corner law at a corner of either shore -/

/-- **The corner law of a host matrix at the corner of the shore `s`** (Section 14): the corner `C_i`
before the host matrix `N`, which reads the colours of the ribbons of `ξ`, equals the sum over the
colours `u` and over new colours `c'` of these ribbons of `X^{s,ξ}_{i u}(c, c')` times `N(c') C_u`. -/
def ShoreLaw (s : Bool) (word : ℕ → Word) (ξ : List (ℕ × Bool)) (N : (ℕ → List ℕ) → Matrix (Fin T.q) (Fin T.q) K) :
    Prop :=
  ∀ c : ℕ → List ℕ, (∀ e ∈ ξ.map Prod.fst, Valid T.alphabet.dim (word e) (c e)) → ∀ i : Fin T.q,
    T.cornerMat s i.val * N c = ∑ u : Fin T.q, sumColM T.alphabet.dim word (ξ.map Prod.fst)
      (fun c' => T.shoreCross s word ξ i.val u.val c c' • (N c' * T.cornerMat s u.val)) c

/-- The shore law on the left shore is the corner law of `P`. -/
theorem shoreLaw_false_iff (word : ℕ → Word) (ξ : List (ℕ × Bool)) (N : (ℕ → List ℕ) → Matrix (Fin T.q) (Fin T.q) K) :
    T.ShoreLaw false word ξ N ↔ T.CornerLawP word ξ N := by
  simp only [ShoreLaw,CornerLawP,T.cornerMat_false,T.shoreCross_false]

/-- **A host passage on a leaf keeps the corner law** (Section 14), at either shore. -/
theorem shoreLaw_hostBlock (s : Bool) (word : ℕ → Word) (ξ : List (ℕ × Bool))
    (N : (ℕ → List ℕ) → Matrix (Fin T.q) (Fin T.q) K)
    (law : T.ShoreLaw s word ξ N) (y₁ y₂ : ℕ) (R : List ℕ)
    (reads : ∀ c c' : ℕ → List ℕ, (∀ e ∈ R, c' e = c e) → N c' = N c)
    (ξR : ∀ e ∈ ξ.map Prod.fst, e ∈ R) (y₁R : y₁ ∉ R) (y₂R : y₂ ∉ R) (y₁₂ : y₁ ≠ y₂)
    (w₂ : word y₂ = word y₁) (old : ∀ a ∈ word y₁, a.1 ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 (word y₁)) :
    T.ShoreLaw s word ((y₂,false) :: (ξ ++ [(y₁,true)]))
      (fun c => T.hostBlock (word y₁) (c y₂) (c y₁) (N c)) := by
  intro c valid i
  have ribbons : ((y₂,false) :: (ξ ++ [(y₁,true)])).map Prod.fst = y₂ :: (ξ.map Prod.fst ++ [y₁]) := by simp
  rw [ribbons] at valid ⊢
  have v₂ : Valid T.alphabet.dim (word y₁) (c y₂) := w₂ ▸ valid y₂ List.mem_cons_self
  have v₁ : Valid T.alphabet.dim (word y₁) (c y₁) := valid y₁ (by simp)
  have vξ : ∀ e ∈ ξ.map Prod.fst, Valid T.alphabet.dim (word e) (c e) := fun e he => valid e (by simp [he])
  have o₂ := T.valid_old_dim old v₂
  have o₁ := T.valid_old_dim old v₁
  have y₁ξ : y₁ ∉ ξ.map Prod.fst := fun h => y₁R (ξR y₁ h)
  have y₂ξ : y₂ ∉ ξ.map Prod.fst := fun h => y₂R (ξR y₂ h)
  set W := word y₁ with hW
  set h : List ℕ → List ℕ → ℕ → ℕ → K := fun a b j k => wordBlock T.q (T.pass s) W j k a b with hh
  set G : Fin T.q → Fin T.q → Fin T.q → List ℕ → List ℕ → (ℕ → List ℕ) → Matrix (Fin T.q) (Fin T.q) K :=
    fun z x u m m' c' => (h (c y₂) m i.val x.val * T.shoreCross s word ξ x.val u.val c c' * h m' (c y₁) z.val u.val) •
      (T.hostBlock W m m' (N c') * T.cornerMat s z.val) with hG
  have left : T.cornerMat s i.val * T.hostBlock W (c y₂) (c y₁) (N c) =
      ∑ z : Fin T.q, ∑ x : Fin T.q, ∑ u : Fin T.q, sumOver T.old.dim W (fun m =>
        sumColM T.alphabet.dim word (ξ.map Prod.fst) (fun c' => sumOver T.old.dim W (fun m' => G z x u m m' c')) c) := by
    rw [T.cornerMat_mul_hostBlock s W old based (c y₂) (c y₁) o₂ o₁ i (N c)]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have pass : ∀ m, Valid T.old.dim W m → h (c y₂) m i.val x.val • T.hostBlock W m (c y₁) (T.cornerMat s x.val * N c) =
        ∑ z : Fin T.q, ∑ u : Fin T.q, sumColM T.alphabet.dim word (ξ.map Prod.fst)
          (fun c' => sumOver T.old.dim W (fun m' => G z x u m m' c')) c := by
      intro m vm
      rw [law c vξ x,map_sum,Finset.smul_sum,Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← sumColM_finset_sum]
      change h (c y₂) m i.val x.val • (T.hostBlock W m (c y₁)).toAddMonoidHom (sumColM T.alphabet.dim word
        (ξ.map Prod.fst) (fun c' => T.shoreCross s word ξ x.val u.val c c' • (N c' * T.cornerMat s u.val)) c) = _
      rw [map_sumColM,smul_sumColM]
      congr 1
      funext c'
      simp only [LinearMap.toAddMonoidHom_coe,map_smul]
      rw [T.hostBlock_mul_cornerMat s W old based m (c y₁) vm o₁ u (N c'),smul_sumOver,smul_sumOver,
        ← sumOver_finset_sum_gen]
      refine sumOver_congr_gen T.old.dim W fun m' _ => ?_
      simp only [Finset.smul_sum,smul_smul,hG,mul_assoc,hh]
    rw [sumOver_congr_gen T.old.dim W pass,sumOver_finset_sum_gen]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sumOver_finset_sum_gen]
  have right : ∀ z : Fin T.q, sumColM T.alphabet.dim word (y₂ :: (ξ.map Prod.fst ++ [y₁]))
      (fun c'' => T.shoreCross s word ((y₂,false) :: (ξ ++ [(y₁,true)])) i.val z.val c c'' •
        (T.hostBlock W (c'' y₂) (c'' y₁) (N c'') * T.cornerMat s z.val)) c =
      ∑ x : Fin T.q, ∑ u : Fin T.q, sumOver T.old.dim W (fun m =>
        sumColM T.alphabet.dim word (ξ.map Prod.fst) (fun c' => sumOver T.old.dim W (fun m' => G z x u m m' c')) c) := by
    intro z
    have dimSame : ∀ (F : List ℕ → Matrix (Fin T.q) (Fin T.q) K),
        sumOver T.alphabet.dim W F = sumOver T.old.dim W F := fun F => T.sumOver_old_dim_gen W old F
    simp only [sumColM]
    rw [w₂,dimSame]
    have pointwise : ∀ m, sumColM T.alphabet.dim word (ξ.map Prod.fst ++ [y₁])
        (fun c'' => T.shoreCross s word ((y₂,false) :: (ξ ++ [(y₁,true)])) i.val z.val c c'' •
          (T.hostBlock W (c'' y₂) (c'' y₁) (N c'') * T.cornerMat s z.val)) (Function.update c y₂ m) =
        sumColM T.alphabet.dim word (ξ.map Prod.fst) (fun c' => sumOver T.old.dim W (fun m' =>
          ∑ x : Fin T.q, ∑ u : Fin T.q, G z x u m m' c')) c := by
      intro m
      rw [sumColM_append,sumColM_update T.alphabet.dim word y₂ m _ y₂ξ]
      congr 1
      funext c'
      simp only [sumColM]
      rw [dimSame]
      refine sumOver_congr_gen T.old.dim W fun m' _ => ?_
      have at₂ : Function.update (Function.update c' y₂ m) y₁ m' y₂ = m := by
        rw [Function.update_of_ne (Ne.symm y₁₂),Function.update_self]
      have at₁ : Function.update (Function.update c' y₂ m) y₁ m' y₁ = m' := Function.update_self ..
      have readN : N (Function.update (Function.update c' y₂ m) y₁ m') = N c' := reads _ _ fun e he => by
        rw [Function.update_of_ne (fun h' => y₁R (by rw [← h']; exact he)),
          Function.update_of_ne (fun h' => y₂R (by rw [← h']; exact he))]
      have readX : ∀ x u, T.shoreCross s word ξ x u c (Function.update (Function.update c' y₂ m) y₁ m') =
          T.shoreCross s word ξ x u c c' := fun x u =>
        T.shoreCross_congr s word c c' _ ξ (fun e he => by
          rw [Function.update_of_ne (fun h' => y₁ξ (by rw [← h']; exact he)),
            Function.update_of_ne (fun h' => y₂ξ (by rw [← h']; exact he))]) x u
      simp only [shoreCross,Bool.false_eq_true,↓reduceIte,at₂,at₁,readN]
      rw [w₂]
      simp only [T.shoreCross_append_in s word y₁ c _ z ξ _ (Fin.is_lt _),readX,at₁,Finset.sum_smul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [hG,hh]
      congr 1
      ring
    simp only [pointwise]
    simp only [← sumOver_finset_sum_gen,← sumColM_finset_sum]
  rw [left]
  refine Finset.sum_congr rfl fun z _ => (right z).symm

/-- **The corner law of a bare decoder leaf of the own shore** (Section 14): `C_i k(z) = Σ_u k(h^Z_{u i} z) C_u`,
from the own root square of the decoder. -/
theorem shoreLaw_decoderOwn (s : Bool) (word : ℕ → Word) (l : ℕ) (member : l ∈ T.decoders s) (z : ℕ)
    (oldZ : ∀ a ∈ word z, a.1 ∈ T.oldLetters) :
    T.ShoreLaw s word [(z,false)] (T.decoderMat s l word z) := by
  intro c valid i
  have vz : Valid T.old.dim (word z) (c z) := T.valid_old_dim oldZ (valid z (by simp))
  simp only [List.map_cons,List.map_nil,sumColM,T.shoreCross_single_out,Function.update_self]
  have prodN : ∀ (c' : ℕ → List ℕ) (u : Fin T.q), T.decoderMat s l word z c' * T.cornerMat s u.val =
      T.old.coupon l [] (word z ++ [(T.L.strand s,false)]) (c' z ++ [u.val]) [] • T.cornerMat s u.val := by
    intro c' u
    simp only [decoderMat,Finset.sum_mul,Matrix.smul_mul]
    simp only [show ∀ t : Fin T.q, T.cornerMat s t.val * T.cornerMat s u.val =
      if u = t then T.cornerMat s t.val else 0 from fun t => T.cornerMat_mul_self s t u,smul_ite,smul_zero]
    rw [Finset.sum_eq_single u (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp
  simp only [prodN,Function.update_self,smul_smul]
  have left : T.cornerMat s i.val * T.decoderMat s l word z c =
      T.old.coupon l [] (word z ++ [(T.L.strand s,false)]) (c z ++ [i.val]) [] • T.cornerMat s i.val := by
    simp only [decoderMat,Finset.mul_sum,Matrix.mul_smul]
    simp only [show ∀ t : Fin T.q, T.cornerMat s i.val * T.cornerMat s t.val =
      if t = i then T.cornerMat s i.val else 0 from fun t => T.cornerMat_mul_self s i t,smul_ite,smul_zero]
    rw [Finset.sum_eq_single i (fun t _ ht => by simp [ht]) (by simp)]
    simp
  rw [left]
  have square : ∀ u : Fin T.q, sumOver T.alphabet.dim (word z) (fun z' =>
      (wordBlock T.q (T.pass s) (word z) i.val u.val (c z) z' *
        T.old.coupon l [] (word z ++ [(T.L.strand s,false)]) (z' ++ [u.val]) []) • T.cornerMat s u.val) =
      (if i.val = u.val then T.old.coupon l [] (word z ++ [(T.L.strand s,false)]) (c z ++ [u.val]) [] else 0) •
        T.cornerMat s u.val := by
    intro u
    rw [sumOver_smul_vec,T.sumOver_old_dim_gen (word z) oldZ]
    congr 1
    have own := T.ownSquare s l member (word z) oldZ i.val u.val i.isLt u.isLt (c z) vz
    simp only [PhysicalLabels.strand]
    rw [← own]
  simp only [square]
  rw [Finset.sum_eq_single i (fun u _ hu => by simp [Fin.val_ne_of_ne (Ne.symm hu)]) (by simp)]
  simp

/-- **The corner law of a bare decoder leaf of the shore L at the corner `Q`** (Lemma 14.7, mirror):
`Q_i k(z) = Σ_u k(h^Z_{R, u i} z) Q_u`, from the opposite square `s_1 (I_R ⊗ k) = (k ⊗ I_R) p^Z_R`. -/
theorem shoreLaw_decoderQP (word : ℕ → Word) (l : ℕ) (member : l ∈ T.decoders false) (z : ℕ)
    (oldZ : ∀ a ∈ word z, a.1 ∈ T.oldLetters) :
    T.ShoreLaw true word [(z,false)] (T.decoderMat false l word z) := by
  intro c valid i
  have vz : Valid T.old.dim (word z) (c z) := T.valid_old_dim oldZ (valid z (by simp))
  simp only [List.map_cons,List.map_nil,sumColM,T.shoreCross_single_out,Function.update_self]
  have left : T.cornerMat true i.val * T.decoderMat false l word z c = ∑ u : Fin T.q, ∑ f : Fin T.q,
      (∑ x : Fin T.q, crossingEntry T.H f.val u.val i.val x.val *
        T.old.coupon l [] (word z ++ [(T.L.strand false,false)]) (c z ++ [x.val]) []) • (T.Pm f * T.Qm u) := by
    simp only [decoderMat,T.cornerMat_true,T.cornerMat_false,Finset.mul_sum,Matrix.mul_smul,T.Qm_mul_Pm,
      Finset.smul_sum,smul_smul,Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]
  rw [left]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [decoderMat,T.cornerMat_true,T.cornerMat_false,Finset.sum_mul,Matrix.smul_mul,Finset.smul_sum,smul_smul,
    Function.update_self]
  rw [sumOver_finset_sum_gen]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sumOver_smul_vec,T.sumOver_old_dim_gen (word z) oldZ]
  congr 1
  have opp := T.oppositeSquareL l member (word z) oldZ i.val f.val u.val i.isLt f.isLt u.isLt (c z) vz
  simp only [PhysicalLabels.strand,Bool.false_eq_true,↓reduceIte]
  rw [opp]

/-- **The corner law of a bare decoder leaf** at a corner of either shore, for a decoder of either
shore (Section 14). -/
theorem shoreLaw_decoder (s t : Bool) (word : ℕ → Word) (l : ℕ) (member : l ∈ T.decoders t) (z : ℕ)
    (oldZ : ∀ a ∈ word z, a.1 ∈ T.oldLetters) :
    T.ShoreLaw s word [(z,false)] (T.decoderMat t l word z) := by
  cases s <;> cases t
  · exact T.shoreLaw_decoderOwn false word l member z oldZ
  · exact (T.shoreLaw_false_iff word _ _).mpr (T.cornerLawP_decoderQ word l member z oldZ)
  · exact T.shoreLaw_decoderQP word l member z oldZ
  · exact T.shoreLaw_decoderOwn true word l member z oldZ

/-- **The corner law of a fringe leaf** at a corner of either shore (Lemma 14.7). -/
theorem shoreLaw_leaf (s t : Bool) (word : ℕ → Word) (l : ℕ) (member : l ∈ T.decoders t) (z : ℕ)
    (oldZ : ∀ a ∈ word z, a.1 ∈ T.oldLetters) :
    ∀ links : List StripLink, (z :: links.flatMap fun l => [l.1,l.2.1]).Nodup →
      (∀ link ∈ links, word link.2.1 = word link.1 ∧ (∀ a ∈ word link.1, a.1 ∈ T.oldLetters) ∧
        PathChain T.letterPath 1 (word link.1)) →
      T.ShoreLaw s word (negCross (leafCrossings z links)) (fun c => T.chainOp word c links (T.decoderMat t l word z c)) := by
  intro links
  induction links using List.reverseRecOn with
  | nil =>
      intro _ _
      simp only [leafCrossings,negCross,List.foldl_nil,List.map_cons,List.map_nil,Bool.not_true,chainOp,
        LinearMap.id_apply]
      exact T.shoreLaw_decoder s t word l member z oldZ
  | append_singleton init link ih =>
      intro nd words
      have ndInit : (z :: init.flatMap fun l => [l.1,l.2.1]).Nodup :=
        nd.sublist (List.Sublist.cons_cons z (by simp only [List.flatMap_append]; exact List.sublist_append_left _ _))
      have flat : (z :: (init ++ [link]).flatMap fun l => [l.1,l.2.1]) =
          (z :: init.flatMap fun l => [l.1,l.2.1]) ++ [link.1,link.2.1] := by simp
      rw [flat] at nd
      obtain ⟨_,ndL,dis⟩ := List.nodup_append.mp nd
      have y₁R : link.1 ∉ z :: init.flatMap fun l => [l.1,l.2.1] := fun h => dis _ h _ (by simp) rfl
      have y₂R : link.2.1 ∉ z :: init.flatMap fun l => [l.1,l.2.1] := fun h => dis _ h _ (by simp) rfl
      have y₁₂ : link.1 ≠ link.2.1 := by
        intro h; simp [h] at ndL
      obtain ⟨w₂,oldY,based⟩ := words link (by simp)
      have law := ih ndInit fun l hl => words l (List.mem_append_left _ hl)
      have step := T.shoreLaw_hostBlock s word (negCross (leafCrossings z init))
        (fun c => T.chainOp word c init (T.decoderMat t l word z c)) law link.2.1 link.1
        (z :: init.flatMap fun l => [l.1,l.2.1])
        (fun c c' same => by
          rw [T.chainOp_congr word c c' init fun l' hl' =>
              ⟨same _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l',hl',by simp⟩)),
              same _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l',hl',by simp⟩))⟩,
            T.decoderMat_congr t l word z c c' (same z List.mem_cons_self)])
        (fun e he => by
          rw [negCross_fst] at he
          rcases leafCrossings_ribbons z init e he with h | h
          · exact h ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ h)
        y₂R y₁R (Ne.symm y₁₂) w₂.symm (by rw [w₂]; exact oldY) (by rw [w₂]; exact based)
      rw [leafCrossings_append_single]
      simp only [negCross,List.map_cons,List.map_append,List.map_nil,Bool.not_true,Bool.not_false] at step ⊢
      have same : (fun c => T.chainOp word c (init ++ [link]) (T.decoderMat t l word z c)) =
          fun c => T.hostBlock (word link.2.1) (c link.1) (c link.2.1)
            (T.chainOp word c init (T.decoderMat t l word z c)) := by
        funext c
        rw [T.chainOp_append_single word c link init,LinearMap.comp_apply,w₂]
      rw [same]
      exact step

/-- **The corner law of a host product** (Section 14), at either shore. -/
theorem shoreLaw_mul (s : Bool) (word : ℕ → Word) (ξ₁ ξ₂ : List (ℕ × Bool))
    (N₁ N₂ : (ℕ → List ℕ) → Matrix (Fin T.q) (Fin T.q) K)
    (law₁ : T.ShoreLaw s word ξ₁ N₁) (law₂ : T.ShoreLaw s word ξ₂ N₂)
    (reads₁ : ∀ c c' : ℕ → List ℕ, (∀ e ∉ ξ₂.map Prod.fst, c' e = c e) → N₁ c' = N₁ c)
    (reads₂ : ∀ c c' : ℕ → List ℕ, (∀ e ∉ ξ₁.map Prod.fst, c' e = c e) → N₂ c' = N₂ c)
    (apart : ∀ e ∈ ξ₁.map Prod.fst, e ∉ ξ₂.map Prod.fst)
    (nd₁ : (ξ₁.map Prod.fst).Nodup) (nd₂ : (ξ₂.map Prod.fst).Nodup) :
    T.ShoreLaw s word (ξ₁ ++ ξ₂) (fun c => N₁ c * N₂ c) := by
  intro c valid i
  simp only [List.map_append] at valid ⊢
  have v₁ : ∀ e ∈ ξ₁.map Prod.fst, Valid T.alphabet.dim (word e) (c e) := fun e he => valid e (List.mem_append_left _ he)
  have v₂ : ∀ e ∈ ξ₂.map Prod.fst, Valid T.alphabet.dim (word e) (c e) := fun e he => valid e (List.mem_append_right _ he)
  have inner : ∀ (u : Fin T.q) (c' : ℕ → List ℕ), (∀ e ∉ ξ₁.map Prod.fst, c' e = c e) →
      (T.shoreCross s word ξ₁ i.val u.val c c' • (N₁ c' * T.cornerMat s u.val)) * N₂ c =
        ∑ v : Fin T.q, sumColM T.alphabet.dim word (ξ₂.map Prod.fst) (fun c'' =>
          (T.shoreCross s word ξ₁ i.val u.val c c'' * T.shoreCross s word ξ₂ u.val v.val c c'') •
            (N₁ c'' * N₂ c'' * T.cornerMat s v.val)) c' := by
    intro u c' out
    have same₂ : N₂ c = N₂ c' := (reads₂ c c' out).symm
    have v₂' : ∀ e ∈ ξ₂.map Prod.fst, Valid T.alphabet.dim (word e) (c' e) := fun e he => by
      rw [out e (fun h => apart e h he)]; exact v₂ e he
    rw [same₂,Matrix.smul_mul,Matrix.mul_assoc,law₂ c' v₂' u,Matrix.mul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    change T.shoreCross s word ξ₁ i.val u.val c c' • (AddMonoidHom.mulLeft (N₁ c')) (sumColM T.alphabet.dim word
      (ξ₂.map Prod.fst) (fun c'' => T.shoreCross s word ξ₂ u.val v.val c' c'' • (N₂ c'' * T.cornerMat s v.val)) c') = _
    rw [map_sumColM,smul_sumColM]
    refine sumColM_congr T.alphabet.dim word _ nd₂ _ _ c' fun c'' _ out₂ => ?_
    have same₁ : N₁ c'' = N₁ c' := reads₁ c' c'' out₂
    have x₁ : T.shoreCross s word ξ₁ i.val u.val c c'' = T.shoreCross s word ξ₁ i.val u.val c c' :=
      T.shoreCross_congr s word c c' c'' ξ₁ (fun e he => out₂ e (apart e he)) _ _
    have x₂ : T.shoreCross s word ξ₂ u.val v.val c' c'' = T.shoreCross s word ξ₂ u.val v.val c c'' :=
      T.shoreCross_congr_outer s word c c' c'' ξ₂ (fun e he => out e (fun h => apart e h he)) _ _
    simp only [AddMonoidHom.coe_mulLeft,Matrix.mul_smul,smul_smul,same₁,x₁,x₂,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,law₁ c v₁ i,Finset.sum_mul]
  have step : ∀ u : Fin T.q, sumColM T.alphabet.dim word (ξ₁.map Prod.fst)
      (fun c' => T.shoreCross s word ξ₁ i.val u.val c c' • (N₁ c' * T.cornerMat s u.val)) c * N₂ c =
      sumColM T.alphabet.dim word (ξ₁.map Prod.fst) (fun c' => ∑ v : Fin T.q,
        sumColM T.alphabet.dim word (ξ₂.map Prod.fst) (fun c'' =>
          (T.shoreCross s word ξ₁ i.val u.val c c'' * T.shoreCross s word ξ₂ u.val v.val c c'') •
            (N₁ c'' * N₂ c'' * T.cornerMat s v.val)) c') c := by
    intro u
    change (AddMonoidHom.mulRight (N₂ c)) (sumColM T.alphabet.dim word (ξ₁.map Prod.fst)
      (fun c' => T.shoreCross s word ξ₁ i.val u.val c c' • (N₁ c' * T.cornerMat s u.val)) c) = _
    rw [map_sumColM]
    exact sumColM_congr T.alphabet.dim word _ nd₁ _ _ c fun c' _ out => inner u c' out
  simp only [step,sumColM_append]
  simp only [sumColM_finset_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [← sumColM_finset_sum]
  congr 1
  funext c'
  congr 1
  funext c''
  rw [T.shoreCross_append s word c c'' ξ₂ v.val ξ₁ i.val i.isLt,Finset.sum_smul]

/-- **The corner law of a host path** (Section 14) at a corner of either shore: the product
of the host matrices of the fringe leaves of a host path satisfies the corner law for the crossings
of the path, when the old ribbons of the leaves are distinct. -/
theorem shoreLaw_path (s : Bool) (word : ℕ → Word) :
    ∀ fs : List FringeLeaf, (fs.flatMap leafOld).Nodup →
      (∀ f ∈ fs, f.decoder ∈ T.decoders f.shore ∧ (∀ a ∈ word f.input, a.1 ∈ T.oldLetters) ∧
        ∀ link ∈ f.links, word link.2.1 = word link.1 ∧ (∀ a ∈ word link.1, a.1 ∈ T.oldLetters) ∧
          PathChain T.letterPath 1 (word link.1)) →
      T.ShoreLaw s word (negCross (pathCrossings fs)) (fun c => (fs.map (T.leafMat word c)).prod)
  | [], _, _ => by
      intro c _ i
      simp only [pathCrossings,negCross,List.flatMap_nil,List.map_nil,List.prod_nil,Matrix.mul_one,sumColM,shoreCross,
        Matrix.one_mul,ite_smul,one_smul,zero_smul]
      rw [Finset.sum_eq_single i (fun u _ hu => by simp [Fin.val_ne_of_ne (Ne.symm hu)]) (by simp)]
      simp
  | f :: rest, nd, good => by
      obtain ⟨member,oldIn,links⟩ := good f List.mem_cons_self
      have ndAll : (leafOld f ++ rest.flatMap leafOld).Nodup := nd
      obtain ⟨ndF,ndR,dis⟩ := List.nodup_append.mp ndAll
      have permF := leafCrossings_perm f.input f.links
      have law₁ : T.ShoreLaw s word (negCross (leafCrossings f.input f.links)) (fun c => T.leafMat word c f) :=
        T.shoreLaw_leaf s f.shore word f.decoder member f.input oldIn f.links ndF links
      have law₂ := shoreLaw_path s word rest ndR fun g hg => good g (List.mem_cons_of_mem _ hg)
      have ribbonsR : ∀ e ∈ (negCross (pathCrossings rest)).map Prod.fst, e ∈ rest.flatMap leafOld := fun e he =>
        (pathCrossings_perm rest).subset (by rwa [negCross_fst] at he)
      have ndR' : ((negCross (pathCrossings rest)).map Prod.fst).Nodup := by
        rw [negCross_fst]; exact (pathCrossings_perm rest).nodup_iff.mpr ndR
      have step := T.shoreLaw_mul s word _ _ (fun c => T.leafMat word c f)
        (fun c => (rest.map (T.leafMat word c)).prod) law₁ law₂
        (fun c c' out => T.leafMat_reads word f c c' fun e he => out e fun h => dis e he e (ribbonsR e h) rfl)
        (fun c c' out => by
          congr 1
          refine List.map_congr_left fun g hg => T.leafMat_reads word g c c' fun e he => out e fun h =>
            dis e (permF.subset (by rwa [negCross_fst] at h)) e (List.mem_flatMap.mpr ⟨g,hg,he⟩) rfl)
        (fun e he h => dis e (permF.subset (by rwa [negCross_fst] at he)) e (ribbonsR e h) rfl)
        (by rw [negCross_fst]; exact permF.nodup_iff.mpr ndF) ndR'
      simpa [pathCrossings,negCross_append] using step

end ReplayTable

end SymPlGH.Record.Direct
