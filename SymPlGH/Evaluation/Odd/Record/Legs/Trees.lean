module

public import SymPlGH.Evaluation.Odd.Record.Legs.Words
public import SymPlGH.Evaluation.Odd.Record.ReadPass

/-!
# The leg expansion of tree states and cap systems

Lemmas 15.17 and 15.18 (tree states read at single letters, cap
systems), Lemma 15.18.

The expansion `expandT` of a plane expression differs from `expandExpr` only at a reader step
`s ; (id_l ⊗ Θ_a ⊗ id_r)`: the reader of the letter `a` goes to a reader of the first letter of its word
(`readHead`), so that the step stays a reader step on one letter of the expanded word. Readers have the identity
as value, so `expandT` intertwines the expansion maps as `expandExpr` does (`value_expandT`). A tree state without
grows expands to a tree state without grows (`expandT_flat`) when no word is empty, and a cap system to a cap
system (`expandT_capSystem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Legs

open Matrix SymPlGH.Evaluation.Odd.Record.Bend
open scoped BigOperators Kronecker

variable {n : ℕ} {S S' : CouponSignature n}

/-! ## Reader steps -/

/-- A reader layer `id_l ⊗ Θ_a ⊗ id_r`, recognized. -/
structure ReadLayer {v w : List (Fin n)} (g : Expr S v w) where
  l : List (Fin n)
  a : Fin n
  r : List (Fin n)
  hv : v = l ++ [a] ++ r
  hw : w = l ++ [a] ++ r
  heq : HEq g (Expr.tensor (Expr.tensor (Expr.id (S := S) l) (Expr.read a)) (Expr.id r))

theorem heq_tensor {u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' : List (Fin n)} {f : Expr S u₁ v₁} {f' : Expr S u₁' v₁'}
    {g : Expr S u₂ v₂} {g' : Expr S u₂' v₂'} (h1 : u₁ = u₁') (h2 : v₁ = v₁') (h3 : u₂ = u₂') (h4 : v₂ = v₂')
    (hf : HEq f f') (hg : HEq g g') : HEq (Expr.tensor f g) (Expr.tensor f' g') := by
  subst h1 h2 h3 h4
  cases hf; cases hg; rfl

/-- Recognize an identity. -/
def idOf : ∀ {u v : List (Fin n)} (e : Expr S u v),
    Option (Σ' w : List (Fin n), u = w ∧ v = w ∧ HEq e (Expr.id (S := S) w))
  | _, _, .id w => some ⟨w, rfl, rfl, HEq.rfl⟩
  | _, _, _ => none

/-- Recognize a reader. -/
def readOf : ∀ {u v : List (Fin n)} (e : Expr S u v),
    Option (Σ' a : Fin n, u = [a] ∧ v = [a] ∧ HEq e (Expr.read (S := S) a))
  | _, _, .read a => some ⟨a, rfl, rfl, HEq.rfl⟩
  | _, _, _ => none

/-- Recognize `id_l ⊗ Θ_a`. -/
def idReadOf : ∀ {u v : List (Fin n)} (e : Expr S u v),
    Option (Σ' (l : List (Fin n)) (a : Fin n), u = l ++ [a] ∧ v = l ++ [a] ∧
      HEq e (Expr.tensor (Expr.id (S := S) l) (Expr.read a)))
  | _, _, .tensor f g =>
      match idOf f, readOf g with
      | some ⟨l, h1, h2, hf⟩, some ⟨a, h3, h4, hg⟩ =>
          some ⟨l, a, by rw [h1, h3], by rw [h2, h4], heq_tensor h1 h2 h3 h4 hf hg⟩
      | _, _ => none
  | _, _, _ => none

/-- Recognize a reader layer. -/
def readLayerOf : ∀ {v w : List (Fin n)} (g : Expr S v w), Option (ReadLayer g)
  | _, _, .tensor f g =>
      match idReadOf f, idOf g with
      | some ⟨l, a, h1, h2, hf⟩, some ⟨r, h3, h4, hg⟩ =>
          some ⟨l, a, r, by rw [h1, h3], by rw [h2, h4], heq_tensor h1 h2 h3 h4 hf hg⟩
      | _, _ => none
  | _, _, _ => none

/-- A reader on the first letter of the middle word `W` of `L ++ W ++ R` (the identity if `W` is empty). -/
def readHead (L : List (Fin n)) : ∀ (W R : List (Fin n)), Expr S' (L ++ W ++ R) (L ++ W ++ R)
  | [], _ => Expr.id _
  | b :: W, R => castExpr (by simp) (by simp)
      (Expr.tensor (Expr.tensor (Expr.id L) (Expr.read b)) (Expr.id (W ++ R)))

variable {word : Fin n → List (Fin n)}

theorem flatWord_layer (l : List (Fin n)) (a : Fin n) (r : List (Fin n)) :
    flatWord word l ++ word a ++ flatWord word r = flatWord word (l ++ [a] ++ r) := by
  rw [flatWord_append, flatWord_append, flatWord_singleton]

/-- The expanded reader layer: a reader on the first letter of the word of `a`. -/
def readLayerE (l : List (Fin n)) (a : Fin n) (r : List (Fin n)) :
    Expr S' (flatWord word (l ++ [a] ++ r)) (flatWord word (l ++ [a] ++ r)) :=
  castExpr (flatWord_layer l a r) (flatWord_layer l a r) (readHead (flatWord word l) (word a) (flatWord word r))

/-- **The leg expansion of a plane expression with reader steps kept on single letters** (Lemmas 15.17 and 15.18): as
`expandExpr`, with the reader of a reader layer on the first letter of the expanded word. -/
def expandT (B : ExpandSig S S' word) :
    ∀ {u v : List (Fin n)}, Expr S u v → Expr S' (flatWord word u) (flatWord word v)
  | _, _, .coupon k => castExpr (B.emb_input k) (B.emb_output k) (.coupon (B.emb k))
  | _, _, .id w => .id (flatWord word w)
  | _, _, .read a => .id (flatWord word [a])
  | _, _, .comp f g =>
      match readLayerOf g with
      | some L => .comp (expandT B f)
          (castExpr (congrArg (flatWord word) L.hv.symm) (congrArg (flatWord word) L.hw.symm)
            (readLayerE L.l L.a L.r))
      | none => .comp (expandT B f) (expandT B g)
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g =>
      castExpr (flatWord_append word u u').symm (flatWord_append word v v').symm
        (.tensor (expandT B f) (expandT B g))

/-! ## Values -/

section Value

variable {dim : Fin n → ℕ} {𝕜 : Type} [CommRing 𝕜]

theorem value_castExpr_eq_one (mat : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)
    {A B : List (Fin n)} (hu hv : A = B) (e : Expr S' A A) (he : Expr.value dim mat e = 1) :
    Expr.value dim mat (castExpr hu hv e) = 1 := by
  subst hu
  exact he

theorem value_readHead (mat : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)
    (L : List (Fin n)) : ∀ W R : List (Fin n), Expr.value dim mat (readHead (S' := S') L W R) = 1
  | [], _ => rfl
  | b :: W, R => value_castExpr_eq_one mat _ _ _ (value_readBlock dim mat L (W ++ R) b)

theorem value_readLayerE (mat : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)
    (l : List (Fin n)) (a : Fin n) (r : List (Fin n)) :
    Expr.value dim mat (readLayerE (S' := S') (word := word) l a r) = 1 :=
  value_castExpr_eq_one mat _ _ _ (value_readHead mat _ _ _)

variable (word) (iso : ∀ a, Matrix (WordIdx dim (word a)) (Fin (dim a)) 𝕜) (B : ExpandSig S S' word)

/-- **The expansion with reader steps kept intertwines the expansion maps** (Lemma 15.17). -/
theorem value_expandT (conj : 𝕜 →+* 𝕜) (hiso : ∀ a, (iso a)ᵀ.map conj * iso a = 1)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (mat' : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)
    (hmat : ∀ k y x, mat' (B.emb k) y x =
      (wordIso dim word iso (S.output k) * mat k * (wordIso dim word iso (S.input k))ᵀ.map conj)
        (cast (congrArg (WordIdx dim) (B.emb_output k)) y) (cast (congrArg (WordIdx dim) (B.emb_input k)) x)) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      Expr.value dim mat' (expandT B e) * wordIso dim word iso u =
        wordIso dim word iso v * Expr.value dim mat e
  | _, _, .coupon k => by
    have hc : Expr.value dim mat' (expandT B (.coupon k)) =
        wordIso dim word iso (S.output k) * mat k * (wordIso dim word iso (S.input k))ᵀ.map conj := by
      ext y x
      simp only [expandT]
      rw [value_castExpr]
      change mat' (B.emb k) _ _ = _
      rw [hmat]
      simp only [cast_cast, cast_eq]
    rw [hc, Matrix.mul_assoc, wordIso_isometry word iso conj hiso, Matrix.mul_one]
    rfl
  | _, _, .id w => by
    change (1 : Matrix _ _ 𝕜) * _ = _ * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | _, _, .read a => by
    change (1 : Matrix _ _ 𝕜) * _ = _ * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | _, _, .comp (v := v) (w := w) f g => by
    have hf := value_expandT conj hiso mat mat' hmat f
    simp only [expandT]
    split
    · next L _ =>
      obtain ⟨l, a, r, hv, hw, h⟩ := L
      subst hv
      subst hw
      cases h
      change Expr.value dim mat' (castExpr rfl rfl (readLayerE l a r)) * Expr.value dim mat' (expandT B f) * _ =
        _ * (Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) *
          Expr.value dim mat f)
      rw [value_readBlock, Matrix.one_mul, Matrix.mul_assoc, hf]
      rw [show Expr.value dim mat' (castExpr rfl rfl (readLayerE (S' := S') (word := word) l a r)) = 1 from
        value_readLayerE mat' l a r, Matrix.one_mul]
    · change Expr.value dim mat' (expandT B g) * Expr.value dim mat' (expandT B f) * _ =
        _ * (Expr.value dim mat g * Expr.value dim mat f)
      rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, value_expandT conj hiso mat mat' hmat g, Matrix.mul_assoc]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    have hf := value_expandT conj hiso mat mat' hmat f
    have hg := value_expandT conj hiso mat mat' hmat g
    ext y z
    simp only [expandT, Matrix.mul_apply]
    simp only [value_castExpr]
    change ∑ x, Expr.value dim mat' (Expr.tensor (expandT B f) (expandT B g)) _ _ * _ =
      ∑ m, _ * Expr.value dim mat (Expr.tensor f g) m z
    simp only [Expr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, appendEquiv_cast_flat,
      wordIso_append word iso]
    rw [← (flatAppendEquiv (dim := dim) word u u').symm.sum_comp,
      ← (appendEquiv dim v v').symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    have ef := fun y₁ z₁ => congrFun (congrFun hf y₁) z₁
    have eg := fun y₂ z₂ => congrFun (congrFun hg y₂) z₂
    simp only [Matrix.mul_apply] at ef eg
    have l : ∀ (a : WordIdx dim (flatWord word u)) (b : WordIdx dim (flatWord word u')),
        Expr.value dim mat' (expandT B f) (flatAppendEquiv (dim := dim) word v v' y).1 a *
            Expr.value dim mat' (expandT B g) (flatAppendEquiv (dim := dim) word v v' y).2 b *
          (wordIso dim word iso u a (appendEquiv dim u u' z).1 *
            wordIso dim word iso u' b (appendEquiv dim u u' z).2) =
        (Expr.value dim mat' (expandT B f) (flatAppendEquiv (dim := dim) word v v' y).1 a *
            wordIso dim word iso u a (appendEquiv dim u u' z).1) *
          (Expr.value dim mat' (expandT B g) (flatAppendEquiv (dim := dim) word v v' y).2 b *
            wordIso dim word iso u' b (appendEquiv dim u u' z).2) := fun _ _ => by ring
    have r : ∀ (a : WordIdx dim v) (b : WordIdx dim v'),
        wordIso dim word iso v (flatAppendEquiv (dim := dim) word v v' y).1 a *
            wordIso dim word iso v' (flatAppendEquiv (dim := dim) word v v' y).2 b *
          (Expr.value dim mat f a (appendEquiv dim u u' z).1 *
            Expr.value dim mat g b (appendEquiv dim u u' z).2) =
        (wordIso dim word iso v (flatAppendEquiv (dim := dim) word v v' y).1 a *
            Expr.value dim mat f a (appendEquiv dim u u' z).1) *
          (wordIso dim word iso v' (flatAppendEquiv (dim := dim) word v v' y).2 b *
            Expr.value dim mat g b (appendEquiv dim u u' z).2) := fun _ _ => by ring
    simp_rw [l, r, ← Finset.mul_sum, ← Finset.sum_mul, ef, eg]

end Value

/-! ## Shapes -/

section Shapes

variable (B : ExpandSig S S' word)

theorem castExpr_heq {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S' u v) :
    HEq (castExpr hu hv e) e := by
  subst hu hv; rfl

theorem eqRec_dom_eq_castExpr {u v : List (Fin n)} (h : u = []) (e : Expr S u v) :
    (h ▸ e : Expr S [] v) = castExpr h rfl e := by
  subst h; rfl

theorem eqRec_cod_eq_castExpr {u v : List (Fin n)} (h : v = []) (e : Expr S u v) :
    (h ▸ e : Expr S u []) = castExpr rfl h e := by
  subst h; rfl

theorem readLayerOf_coupon_dom (l r : List (Fin n)) (k : Fin S.coupons) {u : List (Fin n)}
    (h : S.input k = u) :
    readLayerOf (Expr.tensor (Expr.tensor (Expr.id l) (castExpr h rfl (Expr.coupon k))) (Expr.id r)) = none := by
  subst h; rfl

theorem readLayerOf_capSystem {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    readLayerOf c = none := by
  cases hc <;> rfl

theorem expandT_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) :
    expandT B (castExpr hu hv e) = castExpr (congrArg _ hu) (congrArg _ hv) (expandT B e) := by
  subst hu hv; rfl

theorem castExpr_castExpr {u v u' v' u'' v'' : List (Fin n)} (hu : u = u') (hv : v = v') (hu' : u' = u'')
    (hv' : v' = v'') (e : Expr S' u v) :
    castExpr hu' hv' (castExpr hu hv e) = castExpr (hu.trans hu') (hv.trans hv') e := by
  subst hu hv hu' hv'; rfl

theorem flat_castExpr {v v' : List (Fin n)} (hu : ([] : List (Fin n)) = []) (hv : v = v') {t : Expr S' [] v}
    (ht : IsFlatTreeState t) : IsFlatTreeState (castExpr hu hv t) := by
  subst hv; exact ht

theorem flat_insert_heq {W W' : List (Fin n)} (s : Expr S' [] W) (hs : IsFlatTreeState s) (L R : List (Fin n))
    (k : Fin S'.coupons) (hin : S'.input k = []) (hW : W = L ++ [] ++ R) (hW' : W' = L ++ S'.output k ++ R)
    (X : Expr S' W W')
    (hX : HEq X (Expr.tensor (Expr.tensor (Expr.id L) (castExpr hin rfl (Expr.coupon k))) (Expr.id R))) :
    IsFlatTreeState (Expr.comp s X) := by
  subst hW hW'
  cases hX
  exact IsFlatTreeState.insert s k hin hs

theorem flat_comp_castExpr {A B : List (Fin n)} (H : A = B) (s : Expr S' [] B) (X : Expr S' A A)
    (h : IsFlatTreeState (Expr.comp (castExpr rfl H.symm s) X)) :
    IsFlatTreeState (Expr.comp s (castExpr H H X)) := by
  subst H; exact h

theorem flat_readHead (L : List (Fin n)) :
    ∀ (W R : List (Fin n)) (s : Expr S' [] (L ++ W ++ R)), IsFlatTreeState s → W ≠ [] →
      IsFlatTreeState (Expr.comp s (readHead L W R))
  | [], _, _, _, hW => absurd rfl hW
  | b :: W, R, s, hs, _ => by
    apply flat_comp_castExpr
    exact IsFlatTreeState.read _ (flat_castExpr rfl _ hs)

theorem cap_heq {W W' : List (Fin n)} (X : Expr S' W W') (rest : Expr S' W' []) (L R : List (Fin n))
    (k : Fin S'.coupons) (hk : S'.output k = []) (hW : W = L ++ S'.input k ++ R) (hW' : W' = L ++ [] ++ R)
    (hX : HEq X (Expr.tensor (Expr.tensor (Expr.id L) (castExpr rfl hk (Expr.coupon k))) (Expr.id R)))
    (hr : IsCapSystem rest) : IsCapSystem (Expr.comp X rest) := by
  subst hW hW'
  cases hX
  exact IsCapSystem.cap k hk rest hr

/-- **A tree state without grows expands to one** (Section 15), when no word is empty. -/
theorem expandT_flat (hword : ∀ a, word a ≠ []) {w : List (Fin n)} {t : Expr S [] w}
    (ht : IsFlatTreeState t) : IsFlatTreeState (expandT B t) := by
  induction ht with
  | state k h =>
    rw [eqRec_dom_eq_castExpr, expandT_castExpr]
    simp only [expandT]
    rw [castExpr_castExpr]
    have hin : S'.input (B.emb k) = [] := (B.emb_input k).trans (by rw [h]; rfl)
    have e : castExpr ((B.emb_input k).trans (congrArg (flatWord word) h))
        ((B.emb_output k).trans (congrArg (flatWord word) (rfl : S.output k = S.output k)))
        (Expr.coupon (B.emb k)) = castExpr rfl (B.emb_output k) (castExpr hin rfl (Expr.coupon (B.emb k))) := by
      rw [castExpr_castExpr]
      rfl
    rw [e]
    refine flat_castExpr rfl _ ?_
    rw [← eqRec_dom_eq_castExpr]
    exact IsFlatTreeState.state (B.emb k) hin
  | @insert l r s k h hs ih =>
    rw [eqRec_dom_eq_castExpr]
    simp only [expandT, readLayerOf_coupon_dom]
    have hin : S'.input (B.emb k) = [] := (B.emb_input k).trans (by rw [h]; rfl)
    refine flat_insert_heq _ ih (flatWord word l) (flatWord word r) (B.emb k) hin
      (by simp [flatWord_append]) (by rw [B.emb_output]; simp [flatWord_append]) _ ?_
    refine (castExpr_heq _ _ _).trans (heq_tensor ?_ ?_ rfl rfl ?_ HEq.rfl)
    · simp
    · rw [B.emb_output]; simp [flatWord_append]
    · refine (castExpr_heq _ _ _).trans (heq_tensor rfl rfl ?_ (B.emb_output k).symm HEq.rfl ?_)
      · rfl
      · rw [expandT_castExpr]
        simp only [expandT]
        exact (castExpr_heq _ _ _).trans ((castExpr_heq _ _ _).trans (castExpr_heq _ _ _).symm)
  | @read l r a s hs ih =>
    change IsFlatTreeState (Expr.comp (expandT B s) (readLayerE (S' := S') (word := word) l a r))
    unfold readLayerE
    apply flat_comp_castExpr
    exact flat_readHead _ _ _ _ (flat_castExpr rfl _ ih) (hword a)
  | juxtapose s s' _ _ ih ih' =>
    exact flat_castExpr rfl _ (IsFlatTreeState.juxtapose _ _ ih ih')

/-- **A cap system expands to a cap system** (Section 15). -/
theorem expandT_capSystem {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    IsCapSystem (expandT B c) := by
  induction hc with
  | done => exact IsCapSystem.done
  | @cap l r k hk rest hr ih =>
    rw [eqRec_cod_eq_castExpr]
    simp only [expandT, readLayerOf_capSystem hr]
    have hk' : S'.output (B.emb k) = [] := (B.emb_output k).trans (by rw [hk]; rfl)
    refine cap_heq _ _ (flatWord word l) (flatWord word r) (B.emb k) hk'
      (by rw [B.emb_input]; simp [flatWord_append]) (by simp [flatWord_append]) ?_ ih
    refine (castExpr_heq _ _ _).trans (heq_tensor ?_ ?_ rfl rfl ?_ HEq.rfl)
    · rw [B.emb_input]; simp [flatWord_append]
    · simp
    · refine (castExpr_heq _ _ _).trans (heq_tensor rfl rfl (B.emb_input k).symm ?_ HEq.rfl ?_)
      · rfl
      · rw [expandT_castExpr]
        simp only [expandT]
        exact (castExpr_heq _ _ _).trans ((castExpr_heq _ _ _).trans (castExpr_heq _ _ _).symm)

end Shapes

end SymPlGH.Evaluation.Odd.Record.Legs
