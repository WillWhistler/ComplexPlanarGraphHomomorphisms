module

public import SymPlGH.Evaluation.Odd.Record.LegsX.Words
public import SymPlGH.Evaluation.Odd.Record.Legs.Trees

/-!
# The leg expansion into another alphabet, on tree states and cap systems

See Section 15.

As `Legs.expandT` with the expanded words in a second alphabet (`LegsX.expandT`): readers of reader layers go to
readers of the first letter of the expanded word; the expansion intertwines the expansion maps (`value_expandT`),
keeps tree states without grows (`expandT_flat`) when no word is empty, and keeps cap systems (`expandT_capSystem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.LegsX

open Matrix SymPlGH.Evaluation.Odd.Record.Bend
open SymPlGH.Evaluation.Odd.Record.Legs (ReadLayer readLayerOf readHead castExpr_heq heq_tensor
  eqRec_dom_eq_castExpr eqRec_cod_eq_castExpr readLayerOf_coupon_dom readLayerOf_capSystem castExpr_castExpr
  flat_castExpr flat_insert_heq flat_comp_castExpr flat_readHead cap_heq value_castExpr_eq_one value_readHead)
open scoped BigOperators Kronecker

variable {n m : ℕ} {S : CouponSignature n} {S' : CouponSignature m}

variable {word : Fin n → List (Fin m)}

theorem flatWord_layer (l : List (Fin n)) (a : Fin n) (r : List (Fin n)) :
    flatWord word l ++ word a ++ flatWord word r = flatWord word (l ++ [a] ++ r) := by
  rw [flatWord_append, flatWord_append, flatWord_singleton]

/-- The expanded reader layer: a reader on the first letter of the word of `a`. -/
def readLayerE (l : List (Fin n)) (a : Fin n) (r : List (Fin n)) :
    Expr S' (flatWord word (l ++ [a] ++ r)) (flatWord word (l ++ [a] ++ r)) :=
  castExpr (flatWord_layer l a r) (flatWord_layer l a r) (readHead (flatWord word l) (word a) (flatWord word r))

/-- **The leg expansion of a plane expression with reader steps kept on single letters** (for
Lemma 15.23): as `expandExpr`, with the reader of a reader layer on the first letter of the expanded word. -/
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

variable {dt : Fin m → ℕ} {dim : Fin n → ℕ} {𝕜 : Type} [CommRing 𝕜]

theorem value_readLayerE (mat : ∀ k, Matrix (WordIdx dt (S'.output k)) (WordIdx dt (S'.input k)) 𝕜)
    (l : List (Fin n)) (a : Fin n) (r : List (Fin n)) :
    Expr.value dt mat (readLayerE (S' := S') (word := word) l a r) = 1 :=
  value_castExpr_eq_one mat _ _ _ (value_readHead mat _ _ _)

variable (word) (iso : ∀ a, Matrix (WordIdx dt (word a)) (Fin (dim a)) 𝕜) (B : ExpandSig S S' word)

/-- **The expansion with reader steps kept intertwines the expansion maps** (Lemma 15.17). -/
theorem value_expandT (conj : 𝕜 →+* 𝕜) (hiso : ∀ a, (iso a)ᵀ.map conj * iso a = 1)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (mat' : ∀ k, Matrix (WordIdx dt (S'.output k)) (WordIdx dt (S'.input k)) 𝕜)
    (hmat : ∀ k y x, mat' (B.emb k) y x =
      (wordIso dt dim word iso (S.output k) * mat k * (wordIso dt dim word iso (S.input k))ᵀ.map conj)
        (cast (congrArg (WordIdx dt) (B.emb_output k)) y) (cast (congrArg (WordIdx dt) (B.emb_input k)) x)) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      Expr.value dt mat' (expandT B e) * wordIso dt dim word iso u =
        wordIso dt dim word iso v * Expr.value dim mat e
  | _, _, .coupon k => by
    have hc : Expr.value dt mat' (expandT B (.coupon k)) =
        wordIso dt dim word iso (S.output k) * mat k * (wordIso dt dim word iso (S.input k))ᵀ.map conj := by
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
      change Expr.value dt mat' (castExpr rfl rfl (readLayerE l a r)) * Expr.value dt mat' (expandT B f) * _ =
        _ * (Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) *
          Expr.value dim mat f)
      rw [value_readBlock, Matrix.one_mul, Matrix.mul_assoc, hf]
      rw [show Expr.value dt mat' (castExpr rfl rfl (readLayerE (S' := S') (word := word) l a r)) = 1 from
        value_readLayerE mat' l a r, Matrix.one_mul]
    · change Expr.value dt mat' (expandT B g) * Expr.value dt mat' (expandT B f) * _ =
        _ * (Expr.value dim mat g * Expr.value dim mat f)
      rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, value_expandT conj hiso mat mat' hmat g, Matrix.mul_assoc]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    have hf := value_expandT conj hiso mat mat' hmat f
    have hg := value_expandT conj hiso mat mat' hmat g
    ext y z
    simp only [expandT, Matrix.mul_apply]
    simp only [value_castExpr]
    change ∑ x, Expr.value dt mat' (Expr.tensor (expandT B f) (expandT B g)) _ _ * _ =
      ∑ m, _ * Expr.value dim mat (Expr.tensor f g) m z
    simp only [Expr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, appendEquiv_cast_flat,
      wordIso_append word iso]
    rw [← (flatAppendEquiv (dt := dt) word u u').symm.sum_comp,
      ← (appendEquiv dim v v').symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    have ef := fun y₁ z₁ => congrFun (congrFun hf y₁) z₁
    have eg := fun y₂ z₂ => congrFun (congrFun hg y₂) z₂
    simp only [Matrix.mul_apply] at ef eg
    have l : ∀ (a : WordIdx dt (flatWord word u)) (b : WordIdx dt (flatWord word u')),
        Expr.value dt mat' (expandT B f) (flatAppendEquiv (dt := dt) word v v' y).1 a *
            Expr.value dt mat' (expandT B g) (flatAppendEquiv (dt := dt) word v v' y).2 b *
          (wordIso dt dim word iso u a (appendEquiv dim u u' z).1 *
            wordIso dt dim word iso u' b (appendEquiv dim u u' z).2) =
        (Expr.value dt mat' (expandT B f) (flatAppendEquiv (dt := dt) word v v' y).1 a *
            wordIso dt dim word iso u a (appendEquiv dim u u' z).1) *
          (Expr.value dt mat' (expandT B g) (flatAppendEquiv (dt := dt) word v v' y).2 b *
            wordIso dt dim word iso u' b (appendEquiv dim u u' z).2) := fun _ _ => by ring
    have r : ∀ (a : WordIdx dim v) (b : WordIdx dim v'),
        wordIso dt dim word iso v (flatAppendEquiv (dt := dt) word v v' y).1 a *
            wordIso dt dim word iso v' (flatAppendEquiv (dt := dt) word v v' y).2 b *
          (Expr.value dim mat f a (appendEquiv dim u u' z).1 *
            Expr.value dim mat g b (appendEquiv dim u u' z).2) =
        (wordIso dt dim word iso v (flatAppendEquiv (dt := dt) word v v' y).1 a *
            Expr.value dim mat f a (appendEquiv dim u u' z).1) *
          (wordIso dt dim word iso v' (flatAppendEquiv (dt := dt) word v v' y).2 b *
            Expr.value dim mat g b (appendEquiv dim u u' z).2) := fun _ _ => by ring
    simp_rw [l, r, ← Finset.mul_sum, ← Finset.sum_mul, ef, eg]

end Value

section Shapes

variable (B : ExpandSig S S' word)

theorem expandT_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) :
    expandT B (castExpr hu hv e) = castExpr (congrArg _ hu) (congrArg _ hv) (expandT B e) := by
  subst hu hv; rfl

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

end SymPlGH.Evaluation.Odd.Record.LegsX
