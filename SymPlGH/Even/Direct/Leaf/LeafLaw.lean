module

public import SymPlGH.Even.Direct.Leaf.LeafMatrix

/-!
# The corner law of a fringe leaf with a chain on its leg

See Section 14. A fringe leaf is a
host matrix depending on the colours of its old ribbons: its decoder read at the colour of its leg,
carried through the host passages of the strips of its leg chain to the corner (`chain_region`).
The corner law (Lemma 14.7) for the corner `P_i` of the shore L says that `P_i` passes the leaf on the
host path, its stem crossing the old ribbons of the leaf, each crossing the strip of the passage of
`A_L` through the word of the ribbon:

  `P_i N(c) = Σ_u Σ_{c'} X^ξ_{i u}(c, c') N(c') P_u`,

`X^ξ` the sequential passage of the crossings `ξ` of the stem (`crossBlock`), the leaf reading the
new colours `c'` on the crossed ribbons. A crossing of a ribbon running into the leaf is read from
the root (a strip with its `Y` input outside), a crossing of a ribbon running out of the leaf is read
towards the root (a strip with its `Y` input on the side of the leaf).

* `ReplayTable.Pm_mul_hostBlock`: `P_i Γ^W_{y' y}(M) = Σ_x Σ_m h^W_{i x}(y', m) Γ^W_{m y}(P_x M)`
  (the corner enters the host passage; host product, regular reads, orthogonality of a column and
  the row resolution).
* `ReplayTable.hostBlock_mul_Pm`: `Γ^W_{y' y}(M P_j) = Σ_m Σ_z h^W_{z j}(m, y) Γ^W_{y' m}(M) P_z`.
* `ReplayTable.CornerLawP`: the corner law of a host matrix for a list of crossings.
* `ReplayTable.cornerLawP_hostBlock`: a host passage of a word `W` on a leaf whose ribbons `y₁`
  (into the leaf) and `y₂` (out of the leaf) carry `W` keeps the corner law, with the crossings
  `(y₂, out) :: ξ ++ [(y₁, in)]` (Section 14).
* `ReplayTable.cornerLawP_decoderP`, `ReplayTable.cornerLawP_decoderQ`: the corner law of a bare
  decoder leaf of either shore, with the one crossing of its input (Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

/-! ## Sums over assignments with values in a module -/

section GenericSums

variable {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) (word : ℕ → Word)

/-- The sum over the assignments of the listed ribbons, with values in an additive monoid. -/
def sumColM : List ℕ → ((ℕ → List ℕ) → M) → (ℕ → List ℕ) → M
  | [], f, c => f c
  | e :: es, f, c => sumOver dim (word e) (fun l => sumColM es f (Function.update c e l))

/-- An additive map commutes with summing over assignments. -/
theorem sumOver_mapAddHom {M' : Type} [AddCommMonoid M'] (φ : M →+ M') (W : Word) (F : List ℕ → M) :
    φ (sumOver dim W F) = sumOver dim W (fun l => φ (F l)) := by
  induction W generalizing F with
  | nil => rfl
  | cons x W ih =>
      simp only [sumOver,map_sum]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- An additive map commutes with the matrix column sum. -/
theorem map_sumColM {M' : Type} [AddCommMonoid M'] (φ : M →+ M') :
    ∀ (es : List ℕ) (F : (ℕ → List ℕ) → M) (c : ℕ → List ℕ),
      φ (sumColM dim word es F c) = sumColM dim word es (fun c' => φ (F c')) c
  | [], _, _ => rfl
  | e :: es, F, c => by
      simp only [sumColM]
      rw [sumOver_mapAddHom]
      congr 1
      funext l
      exact map_sumColM φ es F _

/-- Summing over assignments respects pointwise equality. -/
theorem sumOver_congr_gen (W : Word) {f g : List ℕ → M} (same : ∀ l, Valid dim W l → f l = g l) :
    sumOver dim W f = sumOver dim W g := by
  induction W generalizing f g with
  | nil => exact same [] List.Forall₂.nil
  | cons a W ih =>
      refine Finset.sum_congr rfl fun i _ => ih fun l valid => same _ (List.Forall₂.cons i.isLt valid)

/-- Summing over assignments commutes with finite sums. -/
theorem sumOver_finset_sum_gen {ι : Type} (s : Finset ι) (W : Word) (F : ι → List ℕ → M) :
    sumOver dim W (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, sumOver dim W (F i) := by
  induction W generalizing F with
  | nil => rfl
  | cons a W ih =>
      simp only [sumOver]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- Two sums over assignments can be exchanged. -/
theorem sumOver_comm_gen (u v : Word) (g : List ℕ → List ℕ → M) :
    sumOver dim u (fun a => sumOver dim v (fun b => g a b)) = sumOver dim v (fun b => sumOver dim u (fun a => g a b)) := by
  induction u generalizing g with
  | nil => rfl
  | cons x u ih =>
      simp only [sumOver]
      rw [sumOver_finset_sum_gen]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- The matrix column sum commutes with finite sums. -/
theorem sumColM_finset_sum {ι : Type} (s : Finset ι) :
    ∀ (es : List ℕ) (F : ι → (ℕ → List ℕ) → M) (c : ℕ → List ℕ),
      sumColM dim word es (fun c' => ∑ i ∈ s, F i c') c = ∑ i ∈ s, sumColM dim word es (F i) c
  | [], _, _ => rfl
  | e :: es, F, c => by
      simp only [sumColM]
      rw [← sumOver_finset_sum_gen]
      congr 1
      funext l
      exact sumColM_finset_sum s es F _

/-- The matrix column sum over a concatenation is an iterated column sum. -/
theorem sumColM_append (a b : List ℕ) (F : (ℕ → List ℕ) → M) (c : ℕ → List ℕ) :
    sumColM dim word (a ++ b) F c = sumColM dim word a (fun c' => sumColM dim word b F c') c := by
  induction a generalizing c with
  | nil => rfl
  | cons e a ih =>
      simp only [List.cons_append,sumColM]
      congr 1
      funext l
      exact ih _

/-- Updating the colouring of a name outside the summed ribbons commutes with the matrix column sum. -/
theorem sumColM_update (e : ℕ) (l : List ℕ) :
    ∀ (es : List ℕ), e ∉ es → ∀ (F : (ℕ → List ℕ) → M) (c : ℕ → List ℕ),
      sumColM dim word es F (Function.update c e l) = sumColM dim word es (fun c' => F (Function.update c' e l)) c
  | [], _, _, _ => rfl
  | e' :: es, notIn, F, c => by
      have differ : e ≠ e' := fun h => notIn (h ▸ List.mem_cons_self)
      simp only [sumColM]
      congr 1
      funext l'
      rw [Function.update_comm differ]
      exact sumColM_update e l es (fun h => notIn (List.mem_cons_of_mem _ h)) F _

/-- The matrix column sum respects pointwise equality. -/
theorem sumColM_congr (es : List ℕ) (distinct : es.Nodup) (f g : (ℕ → List ℕ) → M) (c : ℕ → List ℕ)
    (same : ∀ c' : ℕ → List ℕ, (∀ e ∈ es, Valid dim (word e) (c' e)) → (∀ e ∉ es, c' e = c e) → f c' = g c') :
    sumColM dim word es f c = sumColM dim word es g c := by
  induction es generalizing c with
  | nil => exact same c (fun _ h => absurd h List.not_mem_nil) (fun _ _ => rfl)
  | cons e es ih =>
      simp only [sumColM]
      refine sumOver_congr_gen dim _ fun l valid => ih (List.nodup_cons.mp distinct).2 _ fun c' validRest outside => ?_
      have fresh := (List.nodup_cons.mp distinct).1
      refine same c' (fun e' member => ?_) (fun e' notMember => ?_)
      · rcases List.mem_cons.mp member with rfl | inRest
        · rw [outside e' fresh,Function.update_self]
          exact valid
        · exact validRest e' inRest
      · rw [outside e' (fun h => notMember (List.mem_cons_of_mem e h)),
          Function.update_of_ne (fun h => notMember (by rw [h]; exact List.mem_cons_self))]

end GenericSums

section ModuleSums

variable {K : Type} [CommRing K] {M : Type} [AddCommMonoid M] [Module K M] (dim : ℕ → ℕ)

/-- Summing zero over assignments gives zero. -/
theorem sumOver_zero_gen (W : Word) : sumOver dim W (fun _ => (0 : M)) = 0 := by
  induction W with
  | nil => rfl
  | cons x W ih => simp [sumOver,ih]

/-- Summing scalar multiples of a fixed vector is the summed scalar times the vector. -/
theorem sumOver_smul_vec (W : Word) (f : List ℕ → K) (X : M) :
    sumOver dim W (fun m => f m • X) = sumOver dim W f • X := by
  induction W generalizing f with
  | nil => rfl
  | cons x W ih =>
      simp only [sumOver,Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- Summing against a Kronecker delta picks out the value at `y'`. -/
theorem sumOver_smul_delta (W : Word) (y' : List ℕ) (valid : Valid dim W y') (F : List ℕ → M) :
    sumOver dim W (fun m => (if y' = m then (1 : K) else 0) • F m) = F y' := by
  induction W generalizing y' F with
  | nil => cases valid; simp [sumOver]
  | cons x W ih =>
      cases y' with
      | nil => cases valid
      | cons a r =>
      cases valid with
      | cons ha rest =>
      simp only [sumOver]
      rw [Finset.sum_eq_single ⟨a,ha⟩]
      · have := ih r rest (fun m => F (a :: m))
        simpa using this
      · intro c _ hc
        have zero : ∀ m, (if a :: r = c.val :: m then (1 : K) else 0) • F (c.val :: m) = (0 : M) := by
          intro m
          have ne : ¬(a :: r = c.val :: m) := fun e => hc (Fin.ext (List.cons.inj e).1.symm)
          simp [ne]
        simp only [zero]
        exact sumOver_zero_gen dim W
      · simp

/-- Scalar multiplication commutes with summing over assignments. -/
theorem smul_sumOver (W : Word) (a : K) (F : List ℕ → M) :
    a • sumOver dim W F = sumOver dim W (fun l => a • F l) :=
  sumOver_mapAddHom dim (DistribSMul.toAddMonoidHom M a) W F

/-- Scalar multiplication commutes with the matrix column sum. -/
theorem smul_sumColM (word : ℕ → Word) (es : List ℕ) (a : K) (F : (ℕ → List ℕ) → M) (c : ℕ → List ℕ) :
    a • sumColM dim word es F c = sumColM dim word es (fun c' => a • F c') c :=
  map_sumColM dim word (DistribSMul.toAddMonoidHom M a) es F c

end ModuleSums


/-- An entry of a matrix sum over assignments is the sum of the entries. -/
theorem sumOver_matrix_apply {K : Type} [CommRing K] {n : ℕ} (dim : ℕ → ℕ) (W : Word) (F : List ℕ → Matrix (Fin n) (Fin n) K)
    (a b : Fin n) : sumOver dim W F a b = sumOver dim W (fun m => F m a b) := by
  induction W generalizing F with
  | nil => rfl
  | cons x W ih =>
      simp only [sumOver,Matrix.sum_apply]
      exact Finset.sum_congr rfl fun i _ => ih _

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The sum over the assignments of a word of old letters does not depend on reading the dimensions
in the replay alphabet or in the old table. -/
theorem sumOver_old_dim_gen {M : Type} [AddCommMonoid M] (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (f : List ℕ → M) : sumOver T.alphabet.dim W f = sumOver T.old.dim W f := by
  induction W generalizing f with
  | nil => rfl
  | cons x W ih =>
      simp only [sumOver]
      have same := T.dim_old (old x List.mem_cons_self)
      rw [Fin.sum_univ_eq_sum_range (fun i => sumOver T.alphabet.dim W fun l => f (i :: l)),
        Fin.sum_univ_eq_sum_range (fun i => sumOver T.old.dim W fun l => f (i :: l)),same]
      exact Finset.sum_congr rfl fun i _ => ih (fun b hb => old b (List.mem_cons_of_mem x hb)) _

/-! ## The corner `P` and the host passage -/

/-! ## The crossings of a stem -/

/-- **The sequential passage of the crossings of a stem** (Section 14): from the colour
`i` at the root side to the colour `u` at the corner side, crossing the listed ribbons in order; a
crossing `(e, true)` of a ribbon running into the leaf is the block `h^{W_e}_{x i}(c' e, c e)` (input
outside, output on the side of the leaf), a crossing `(e, false)` of a ribbon running out of the leaf
is the block `h^{W_e}_{i x}(c e, c' e)` (read towards the root). -/
def crossBlock (word : ℕ → Word) : List (ℕ × Bool) → ℕ → ℕ → (ℕ → List ℕ) → (ℕ → List ℕ) → K
  | [], i, u, _, _ => if i = u then 1 else 0
  | (e,b) :: ξ, i, u, c, c' => ∑ x : Fin T.q,
      (if b then wordBlock T.q (T.pass false) (word e) x.val i (c' e) (c e)
        else wordBlock T.q (T.pass false) (word e) i x.val (c e) (c' e)) * crossBlock word ξ x.val u c c'

/-- The crossing block depends only on the colouring of the crossing ribbons. -/
theorem crossBlock_congr (word : ℕ → Word) (c c' c'' : ℕ → List ℕ) :
    ∀ (ξ : List (ℕ × Bool)), (∀ e ∈ ξ.map Prod.fst, c'' e = c' e) → ∀ i u,
      T.crossBlock word ξ i u c c'' = T.crossBlock word ξ i u c c'
  | [], _, _, _ => rfl
  | (e,b) :: ξ, same, i, u => by
      simp only [crossBlock]
      rw [same e (by simp)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [crossBlock_congr word c c' c'' ξ (fun e' he' => same e' (by simp [he'])) x.val u]

/-- **The corner law of a host matrix at `P`** (Section 14): the corner `P_i` of the shore L before the
host matrix `N`, which reads the colours of the ribbons of `ξ`, equals the sum over the colours `u`
and over new colours `c'` of these ribbons of the crossing block `X^ξ_{i u}(c, c')` times `N(c') P_u`. -/
def CornerLawP (word : ℕ → Word) (ξ : List (ℕ × Bool)) (N : (ℕ → List ℕ) → Matrix (Fin T.q) (Fin T.q) K) : Prop :=
  ∀ c : ℕ → List ℕ, (∀ e ∈ ξ.map Prod.fst, Valid T.alphabet.dim (word e) (c e)) → ∀ i : Fin T.q,
    T.Pm i * N c = ∑ u : Fin T.q, sumColM T.alphabet.dim word (ξ.map Prod.fst)
      (fun c' => T.crossBlock word ξ i.val u.val c c' • (N c' * T.Pm u)) c

/-- The corner matrices `Pm` are orthogonal idempotents. -/
theorem pm_mul_Pm (i t : Fin T.q) : T.Pm i * T.Pm t = if t = i then T.Pm i else 0 := by
  ext a b
  by_cases h : t = i
  · subst h
    simp only [↓reduceIte,Matrix.mul_apply,checkerboardRowProjection_apply]
    rw [Finset.sum_eq_single t]
    · by_cases ha : a = t <;> by_cases hb : b = t <;> simp [ha,hb]
    · intro c _ hc; simp [hc]
    · simp
  · simp only [h,↓reduceIte,Matrix.zero_apply,Matrix.mul_apply,checkerboardRowProjection_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c = i
    · subst hc; simp [Ne.symm h]
    · simp [hc]

/-- The crossing block of one outgoing crossing is a word block of the pass. -/
theorem crossBlock_single_out (word : ℕ → Word) (z : ℕ) (c c' : ℕ → List ℕ) (i u : Fin T.q) :
    T.crossBlock word [(z,false)] i.val u.val c c' = wordBlock T.q (T.pass false) (word z) i.val u.val (c z) (c' z) := by
  simp only [crossBlock,Bool.false_eq_true,↓reduceIte,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single u (fun x _ hx => by simp [Fin.val_ne_of_ne hx]) (by simp)]
  simp

/-- The corner `P_i` before the corner `Q_y` in the coordinates of the crossing (Lemma 14.4):
`P_i Q_y = Σ_{u,t} conj(s_1(i, y; t, u)) Q_t P_u`. -/
theorem Pm_mul_Qm (i y : Fin T.q) :
    T.Pm i * T.Qm y = ∑ u : Fin T.q, ∑ t : Fin T.q,
      star (crossingEntry T.H i.val y.val t.val u.val) • (T.Qm t * T.Pm u) := by
  ext a b
  have hq := T.q_nonzero
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,checkerboardRowProjection_apply,
    checkerboardColumnProjection_apply,Fintype.card_fin]
  have left : ∑ c : Fin T.q, (if a = i ∧ c = i then (1 : K) else 0) * ((T.q : K)⁻¹ * (T.H c y * star (T.H b y))) =
      if a = i then (T.q : K)⁻¹ * (T.H i y * star (T.H b y)) else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : a = i <;> simp [h]
    · intro c _ hc; simp [hc]
    · simp
  have right : ∑ u : Fin T.q, ∑ t : Fin T.q, star (crossingEntry T.H i.val y.val t.val u.val) *
      ∑ c : Fin T.q, (T.q : K)⁻¹ * (T.H a t * star (T.H c t)) * (if c = u ∧ b = u then 1 else 0) =
      ∑ t : Fin T.q, star (crossingEntry T.H i.val y.val t.val b.val) * ((T.q : K)⁻¹ * (T.H a t * star (T.H b t))) := by
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [hc]
      · simp
    · intro u _ hu
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Finset.sum_eq_zero]
      · simp
      · intro c _
        have : ¬(c = u ∧ b = u) := fun h => hu h.2.symm
        simp [this]
    · simp
  rw [left,right]
  have term : ∀ t : Fin T.q, star (crossingEntry T.H i.val y.val t.val b.val) *
      ((T.q : K)⁻¹ * (T.H a t * star (T.H b t))) =
      ((T.q : K)⁻¹ * (T.q : K)⁻¹ * star (T.H b y) * T.H i y) * (T.H a t * star (T.H i t)) := by
    intro t
    simp only [crossingEntry,natEntry,i.isLt,y.isLt,t.isLt,b.isLt,and_self,dite_true,star_mul,star_star,
      star_inv₀,star_natCast,Fin.eta]
    linear_combination ((T.q : K)⁻¹ * (T.q : K)⁻¹ * star (T.H b y) * T.H i y * (T.H a t * star (T.H i t))) *
      T.unit_entry b t
  simp only [term,← Finset.mul_sum,T.row_orth_fin]
  split_ifs with h
  · subst h
    field_simp
  · simp

/-- **The corner law of a bare decoder leaf of the shore R** (Lemma 14.7):
`P_i j_R(l(w)) = Σ_u j_R(l(h^W_{u i} w)) P_u`, from the opposite square of the decoder. -/
theorem cornerLawP_decoderQ (word : ℕ → Word) (l : ℕ) (member : l ∈ T.decoders true) (z : ℕ)
    (oldZ : ∀ a ∈ word z, a.1 ∈ T.oldLetters) :
    T.CornerLawP word [(z,false)] (T.decoderMat true l word z) := by
  intro c valid i
  have vz : Valid T.old.dim (word z) (c z) := T.valid_old_dim oldZ (valid z (by simp))
  simp only [List.map_cons,List.map_nil,sumColM,T.crossBlock_single_out,Function.update_self]
  have left : T.Pm i * T.decoderMat true l word z c = ∑ u : Fin T.q, ∑ t : Fin T.q,
      (∑ y : Fin T.q, star (crossingEntry T.H i.val y.val t.val u.val) *
        T.old.coupon l [] (word z ++ [(T.L.strand true,false)]) (c z ++ [y.val]) []) • (T.Qm t * T.Pm u) := by
    simp only [decoderMat,T.cornerMat_true,Finset.mul_sum,Matrix.mul_smul,T.Pm_mul_Qm,Finset.smul_sum,smul_smul,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_comm]
  rw [left]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [decoderMat,T.cornerMat_true,Finset.sum_mul,Matrix.smul_mul,Finset.smul_sum,smul_smul,
    Function.update_self]
  rw [sumOver_finset_sum_gen]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sumOver_smul_vec,T.sumOver_old_dim_gen (word z) oldZ]
  congr 1
  have opp := T.oppositeSquareR l member (word z) oldZ i.val t.val u.val i.isLt t.isLt u.isLt (c z) vz
  simp only [PhysicalLabels.strand,↓reduceIte]
  rw [opp]

/-- The crossings of the stem of a corner that passes a fringe leaf with input ribbon `input` and leg
chain `links`: the input first, then for each link, the link next to the decoder first, its ribbon `Y in`
before and its ribbon `Y out` after the crossings so far (Section 14). -/
def leafCrossings (input : ℕ) (links : List StripLink) : List (ℕ × Bool) :=
  links.foldl (fun ξ l => (l.1,true) :: (ξ ++ [(l.2.1,false)])) [(input,true)]

/-- The crossings of a leaf with one more link wrap the old crossings by that link. -/
theorem leafCrossings_append_single (input : ℕ) (links : List StripLink) (l : StripLink) :
    leafCrossings input (links ++ [l]) = (l.1,true) :: (leafCrossings input links ++ [(l.2.1,false)]) := by
  simp [leafCrossings,List.foldl_append]

/-- The crossings read with the wire of every crossed ribbon reversed: a strip drawn for a ribbon
running into the leaf has its `Y out` on the side of the leaf, so its wire runs out of the leaf
(Theorem 14.1, the strip as the inverse passage). -/
def negCross (ξ : List (ℕ × Bool)) : List (ℕ × Bool) := ξ.map fun p => (p.1,!p.2)

/-- Negating crossings keeps their ribbons. -/
theorem negCross_fst (ξ : List (ℕ × Bool)) : (negCross ξ).map Prod.fst = ξ.map Prod.fst := by
  simp [negCross,Function.comp_def]

/-- Negating crossings commutes with concatenation. -/
theorem negCross_append (ξ₁ ξ₂ : List (ℕ × Bool)) : negCross (ξ₁ ++ ξ₂) = negCross ξ₁ ++ negCross ξ₂ := by
  simp [negCross]

/-- Every crossing ribbon of a leaf is its input or a `y`-name of a link. -/
theorem leafCrossings_ribbons (input : ℕ) (links : List StripLink) :
    ∀ e ∈ (leafCrossings input links).map Prod.fst, e = input ∨ e ∈ links.flatMap fun l => [l.1,l.2.1] := by
  induction links using List.reverseRecOn with
  | nil => intro e he; simp [leafCrossings] at he; exact Or.inl he
  | append_singleton init l ih =>
      intro e he
      rw [leafCrossings_append_single] at he
      simp only [List.map_cons,List.map_append,List.map_nil,List.mem_cons,List.mem_append,List.mem_singleton] at he
      rcases he with he | he | he | he
      · right; simp [he]
      · rcases ih e he with h | h
        · exact Or.inl h
        · right; simp only [List.flatMap_append,List.mem_append]; exact Or.inl h
      · right; simp [he]
      · simp at he

/-- The chain operator of links with one more link composes with the host block of that link. -/
theorem chainOp_append_single (word : ℕ → Word) (c : ℕ → List ℕ) (l : StripLink) :
    ∀ links : List StripLink, T.chainOp word c (links ++ [l]) =
      (T.hostBlock (word l.1) (c l.1) (c l.2.1)).comp (T.chainOp word c links)
  | [] => by simp [chainOp]
  | a :: links => by
      simp only [List.cons_append,chainOp]
      rw [chainOp_append_single word c l links,LinearMap.comp_assoc]

/-- The decoder matrix depends on the colouring only through its value at `z`. -/
theorem decoderMat_congr (s : Bool) (l : ℕ) (word : ℕ → Word) (z : ℕ) (c c' : ℕ → List ℕ) (same : c' z = c z) :
    T.decoderMat s l word z c' = T.decoderMat s l word z c := by
  simp only [decoderMat,same]

/-- The crossing block depends only on the outer colouring of the crossing ribbons. -/
theorem crossBlock_congr_outer (word : ℕ → Word) (c c₂ c' : ℕ → List ℕ) :
    ∀ (ξ : List (ℕ × Bool)), (∀ e ∈ ξ.map Prod.fst, c₂ e = c e) → ∀ i u,
      T.crossBlock word ξ i u c₂ c' = T.crossBlock word ξ i u c c'
  | [], _, _, _ => rfl
  | (e,b) :: ξ, same, i, u => by
      simp only [crossBlock]
      rw [same e (by simp)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [crossBlock_congr_outer word c c₂ c' ξ (fun e' he' => same e' (by simp [he'])) x.val u]

/-- The crossings of two consecutive pieces of a stem compose sequentially. -/
theorem crossBlock_append (word : ℕ → Word) (c c' : ℕ → List ℕ) (ξ₂ : List (ℕ × Bool)) (v : ℕ) :
    ∀ (ξ₁ : List (ℕ × Bool)) (i : ℕ), i < T.q →
      T.crossBlock word (ξ₁ ++ ξ₂) i v c c' = ∑ u : Fin T.q, T.crossBlock word ξ₁ i u.val c c' * T.crossBlock word ξ₂ u.val v c c'
  | [], i, hi => by
      simp only [List.nil_append,crossBlock,ite_mul,one_mul,zero_mul]
      rw [Finset.sum_eq_single ⟨i,hi⟩ (fun x _ hx => by
        have : i ≠ x.val := fun h => hx (Fin.ext h.symm)
        simp [this]) (by simp)]
      simp
  | (e,b) :: ξ₁, i, _ => by
      simp only [List.cons_append,crossBlock]
      simp only [crossBlock_append word c c' ξ₂ v ξ₁ _ (Fin.is_lt _),Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring

/-- **The corner law of a host product** (Section 14): if `N₁` and `N₂` satisfy the corner law for the
crossings `ξ₁` and `ξ₂`, each reading only its own ribbons, so does `N₁ N₂` for `ξ₁ ++ ξ₂`. -/
theorem cornerLawP_mul (word : ℕ → Word) (ξ₁ ξ₂ : List (ℕ × Bool)) (N₁ N₂ : (ℕ → List ℕ) → Matrix (Fin T.q) (Fin T.q) K)
    (law₁ : T.CornerLawP word ξ₁ N₁) (law₂ : T.CornerLawP word ξ₂ N₂)
    (reads₁ : ∀ c c' : ℕ → List ℕ, (∀ e ∉ ξ₂.map Prod.fst, c' e = c e) → N₁ c' = N₁ c)
    (reads₂ : ∀ c c' : ℕ → List ℕ, (∀ e ∉ ξ₁.map Prod.fst, c' e = c e) → N₂ c' = N₂ c)
    (apart : ∀ e ∈ ξ₁.map Prod.fst, e ∉ ξ₂.map Prod.fst)
    (nd₁ : (ξ₁.map Prod.fst).Nodup) (nd₂ : (ξ₂.map Prod.fst).Nodup) :
    T.CornerLawP word (ξ₁ ++ ξ₂) (fun c => N₁ c * N₂ c) := by
  intro c valid i
  simp only [List.map_append] at valid ⊢
  have v₁ : ∀ e ∈ ξ₁.map Prod.fst, Valid T.alphabet.dim (word e) (c e) := fun e he => valid e (List.mem_append_left _ he)
  have v₂ : ∀ e ∈ ξ₂.map Prod.fst, Valid T.alphabet.dim (word e) (c e) := fun e he => valid e (List.mem_append_right _ he)
  have inner : ∀ (u : Fin T.q) (c' : ℕ → List ℕ), (∀ e ∉ ξ₁.map Prod.fst, c' e = c e) →
      (T.crossBlock word ξ₁ i.val u.val c c' • (N₁ c' * T.Pm u)) * N₂ c =
        ∑ v : Fin T.q, sumColM T.alphabet.dim word (ξ₂.map Prod.fst) (fun c'' =>
          (T.crossBlock word ξ₁ i.val u.val c c'' * T.crossBlock word ξ₂ u.val v.val c c'') •
            (N₁ c'' * N₂ c'' * T.Pm v)) c' := by
    intro u c' out
    have same₂ : N₂ c = N₂ c' := (reads₂ c c' out).symm
    have v₂' : ∀ e ∈ ξ₂.map Prod.fst, Valid T.alphabet.dim (word e) (c' e) := fun e he => by
      rw [out e (fun h => apart e h he)]; exact v₂ e he
    rw [same₂,Matrix.smul_mul,Matrix.mul_assoc,law₂ c' v₂' u,Matrix.mul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    change T.crossBlock word ξ₁ i.val u.val c c' • (AddMonoidHom.mulLeft (N₁ c')) (sumColM T.alphabet.dim word
      (ξ₂.map Prod.fst) (fun c'' => T.crossBlock word ξ₂ u.val v.val c' c'' • (N₂ c'' * T.Pm v)) c') = _
    rw [map_sumColM,smul_sumColM]
    refine sumColM_congr T.alphabet.dim word _ nd₂ _ _ c' fun c'' _ out₂ => ?_
    have same₁ : N₁ c'' = N₁ c' := reads₁ c' c'' out₂
    have x₁ : T.crossBlock word ξ₁ i.val u.val c c'' = T.crossBlock word ξ₁ i.val u.val c c' :=
      T.crossBlock_congr word c c' c'' ξ₁ (fun e he => out₂ e (apart e he)) _ _
    have x₂ : T.crossBlock word ξ₂ u.val v.val c' c'' = T.crossBlock word ξ₂ u.val v.val c c'' :=
      T.crossBlock_congr_outer word c c' c'' ξ₂ (fun e he => out e (fun h => apart e h he)) _ _
    simp only [AddMonoidHom.coe_mulLeft,Matrix.mul_smul,smul_smul,same₁,x₁,x₂,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,law₁ c v₁ i,Finset.sum_mul]
  have step : ∀ u : Fin T.q, sumColM T.alphabet.dim word (ξ₁.map Prod.fst)
      (fun c' => T.crossBlock word ξ₁ i.val u.val c c' • (N₁ c' * T.Pm u)) c * N₂ c =
      sumColM T.alphabet.dim word (ξ₁.map Prod.fst) (fun c' => ∑ v : Fin T.q,
        sumColM T.alphabet.dim word (ξ₂.map Prod.fst) (fun c'' =>
          (T.crossBlock word ξ₁ i.val u.val c c'' * T.crossBlock word ξ₂ u.val v.val c c'') •
            (N₁ c'' * N₂ c'' * T.Pm v)) c') c := by
    intro u
    change (AddMonoidHom.mulRight (N₂ c)) (sumColM T.alphabet.dim word (ξ₁.map Prod.fst)
      (fun c' => T.crossBlock word ξ₁ i.val u.val c c' • (N₁ c' * T.Pm u)) c) = _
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
  rw [T.crossBlock_append word c c'' ξ₂ v.val ξ₁ i.val i.isLt,Finset.sum_smul]

/-- The crossing ribbons of a leaf are a permutation of its input and the `y`-names of its links. -/
theorem leafCrossings_perm (input : ℕ) (links : List StripLink) :
    ((leafCrossings input links).map Prod.fst).Perm (input :: links.flatMap fun l => [l.1,l.2.1]) := by
  induction links using List.reverseRecOn with
  | nil => simp [leafCrossings]
  | append_singleton init l ih =>
      rw [leafCrossings_append_single]
      simp only [List.map_cons,List.map_append,List.map_nil,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
      refine ((ih.append_right [l.2.1]).cons l.1).trans ?_
      refine (List.perm_append_singleton l.1 _).symm.trans ?_
      simp only [List.cons_append,List.append_assoc,List.singleton_append,List.perm_cons]
      exact List.Perm.append_left _ (List.Perm.swap l.1 l.2.1 [])

/-- The crossings of a host path: those of its leaves in order. -/
def pathCrossings (fs : List FringeLeaf) : List (ℕ × Bool) := fs.flatMap fun f => leafCrossings f.input f.links


/-- The crossing ribbons of a path are a permutation of its old ribbons. -/
theorem pathCrossings_perm : ∀ fs : List FringeLeaf, ((pathCrossings fs).map Prod.fst).Perm (fs.flatMap leafOld)
  | [] => List.Perm.nil
  | f :: rest => by
      simp only [pathCrossings,List.flatMap_cons,List.map_append] at *
      exact (leafCrossings_perm f.input f.links).append (pathCrossings_perm rest)

/-- The leaf matrix depends on the colouring only through its values at the old ribbons of the
    leaf. -/
theorem leafMat_reads (word : ℕ → Word) (f : FringeLeaf) (c c' : ℕ → List ℕ) (same : ∀ e ∈ leafOld f, c' e = c e) :
    T.leafMat word c' f = T.leafMat word c f := T.leafMat_congr word c c' f same

end ReplayTable

end SymPlGH.Record.Direct
